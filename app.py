import gzip
import json
import re
import os
import threading
import time
from pathlib import Path
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from urllib.error import HTTPError, URLError
import sys

if getattr(sys, "frozen", False):
    BASE_DIR = Path(sys.executable).resolve().parent
else:
    BASE_DIR = Path(__file__).resolve().parent

os.chdir(BASE_DIR)
sys.path.insert(0, str(BASE_DIR))
from walk_engine3 import WalkEngine  # noqa: E402
ENGINE = None

HOST = "0.0.0.0"                         # 클라우드(Render)에서는 외부 접속을 받아야 함
PORT = int(os.environ.get("PORT", "5173"))  # Render가 정해주는 포트 사용
# 브라우저에 공개해도 되는 파일만 허용 (파이썬 코드·설정 파일은 노출 안 함)
PUBLIC_FILES = {"/manifest.json", "/icon-180.png", "/icon-192.png", "/icon-512.png", "/bugi.png", "/bugi_anim.webp", "/favicon.ico", "/sw.js", "/bugi_maint.webp"}
HTML_FILE = BASE_DIR / "hansung_walkability_prototype_v9.7.9.html"
GRAPH_FILE = BASE_DIR / "data" / "walk_graph_v10_2.json.gz"
CONFIG_FILE = BASE_DIR / "config.json"
MARKER = "__KAKAO_JS_KEY__"

# ---------- v9.7: 나의 보행 지침 기록 - 적은 글 전체와 이해 결과 (서비스 개선용, 서버가 다시 켜지면 메모리 기록은 지워지고 로그에는 남음) ----------
from collections import deque  # noqa: E402
GUIDE_LOG = deque(maxlen=500)


def _guide_clean(t, n=120):
    t = re.sub(r"\s*[\r\n]+\s*", " / ", str(t).strip())   # 줄바꿈은 ' / '로
    t = re.sub(r"[\x00-\x1f\x7f]", " ", t)
    return t.strip()[:n]


GUIDE_SHEET_URL = os.environ.get("GUIDE_SHEET_URL", "").strip()        # Render 환경변수: 구글 시트(Apps Script 웹 앱) 주소
GUIDE_SHEET_SECRET = os.environ.get("GUIDE_SHEET_SECRET", "").strip()  # Apps Script의 SECRET과 같은 값
GUIDE_SITE = os.environ.get("SITE_LABEL", "").strip() or "본 서버"


def _guide_to_sheet(item):
    """v9.7: 구글 시트에 한 줄씩 쌓기 (서버가 다시 켜져도 남음). 실패해도 화면에는 영향 없음"""
    if not GUIDE_SHEET_URL or not GUIDE_SHEET_SECRET:
        return
    def send():
        try:
            data = json.dumps(dict(item, secret=GUIDE_SHEET_SECRET, site=GUIDE_SITE, ver=HTML_FILE.stem.split("_")[-1]), ensure_ascii=False).encode("utf-8")
            req = Request(GUIDE_SHEET_URL, data=data, headers={"Content-Type": "application/json", "User-Agent": "Mozilla/5.0 (teumgil-server)"})
            with urlopen(req, timeout=15) as r:
                res = r.read(300).decode("utf-8", "replace")
            if '"ok":true' not in res.replace(" ", ""):
                print("[지침] 구글 시트 응답:", res[:200].replace("\n", " "), flush=True)   # 예: {"ok":false,"error":"secret"} → 비밀값이 서로 다름
        except HTTPError as e:
            body = ""
            try:
                body = e.read(300).decode("utf-8", "replace")
            except Exception:
                pass
            print("[지침] 구글 시트 저장 실패:", e.code, e.reason, "| 주소가 /exec로 끝나는지, 배포 액세스가 '모든 사용자'인지 확인 |", re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", body))[:150], flush=True)
        except Exception as e:
            print("[지침] 구글 시트 저장 실패:", e, flush=True)
    threading.Thread(target=send, daemon=True).start()


# ---------- v9.7.4: 교내 지도 표시 모드 → 구글 시트 '교내 표시' 탭 ----------
CAMPUS_LAST = {}
def _campus_to_sheet(who, rows, gone):
    """교내 표시를 시트에 바로 보내고 결과를 돌려줌 (팀원이 저장됐는지 화면에서 확인할 수 있게)"""
    if not GUIDE_SHEET_URL or not GUIDE_SHEET_SECRET:
        return False, "sheet_off"
    t = time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime(time.time() + 9 * 3600))
    data = json.dumps({"kind": "campus", "secret": GUIDE_SHEET_SECRET, "site": GUIDE_SITE, "ver": HTML_FILE.stem.split("_")[-1],
                       "t": t, "who": who, "rows": rows, "gone": gone}, ensure_ascii=False).encode("utf-8")
    try:
        req = Request(GUIDE_SHEET_URL, data=data, headers={"Content-Type": "application/json", "User-Agent": "Mozilla/5.0 (teumgil-server)"})
        with urlopen(req, timeout=25) as r:
            res = r.read(500).decode("utf-8", "replace")
        if '"ok":true' in res.replace(" ", ""):
            return True, res
        print("[교내] 구글 시트 응답:", res[:200].replace("\n", " "), flush=True)
        return False, "sheet_error"
    except Exception as e:
        print("[교내] 구글 시트 저장 실패:", e, flush=True)
        return False, "sheet_fail"

# v9.7.9: 교내 표시 모드 왼쪽 창 - 시트 '교내 표시'에 저장된 기록 읽기 (Apps Script kind='campus_list', 같은 ID는 최신 줄만·삭제 뺌)
CAMPUS_LIST = {"t": 0, "data": None}
def _campus_pts(txt):
    pts = []
    for q in str(txt or "").split(";"):
        try:
            lat, lon = [float(x) for x in q.strip().split(",")[:2]]
        except Exception:
            continue
        if 126.9 < lon < 127.1 and 37.5 < lat < 37.66:
            pts.append([lon, lat])
    return pts

def _campus_list(fresh=False):
    if not GUIDE_SHEET_URL or not GUIDE_SHEET_SECRET:
        return None, "sheet_off"
    now = time.time()
    if CAMPUS_LIST["data"] is not None and now - CAMPUS_LIST["t"] < (5 if fresh else 60):
        return CAMPUS_LIST["data"], None
    data = json.dumps({"kind": "campus_list", "secret": GUIDE_SHEET_SECRET}).encode("utf-8")
    try:
        req = Request(GUIDE_SHEET_URL, data=data, headers={"Content-Type": "application/json", "User-Agent": "Mozilla/5.0 (teumgil-server)"})
        with urlopen(req, timeout=25) as r:
            d = json.loads(r.read(6_000_000).decode("utf-8", "replace"))
    except Exception as e:
        print("[교내] 시트 목록 읽기 실패:", e, flush=True)
        return None, "sheet_fail"
    if not d.get("ok"):
        print("[교내] 시트 목록 응답:", str(d)[:200], flush=True)
        return None, "sheet_error"
    if "rows" not in d:
        return None, "old_script"   # Apps Script가 예전 버전 (campus_list를 모름)
    rows = []
    for r in d.get("rows") or []:
        if not isinstance(r, list) or len(r) < 11:
            continue
        r = [str(x if x is not None else "") for x in r[:11]]
        if not r[2] or r[3] == "삭제":
            continue
        rows.append({"t": r[0], "who": r[1], "id": r[2], "sect": r[3], "type": r[4], "b": r[5], "f": r[6], "name": re.sub(r"^(\d+)\.0$", r"\1", r[7].lstrip("'")),
                     "pts": _campus_pts(r[8]), "acc": r[9], "memo": r[10]})
    out = {"ok": True, "at": time.strftime("%m-%d %H:%M", time.gmtime(now + 9 * 3600)), "rows": rows}
    CAMPUS_LIST.update(t=now, data=out)
    return out, None

SMOKE_BASE = [[127.009759, 37.583312, "한성대학교 학송관 옆 흡연부스"],
              # v9.8.5: 교내 표시 시트(2026-11-20) 교내 흡연장 (학송관은 위와 같은 곳)
              [127.009552, 37.581667, "공학관 B동 흡연장"], [127.010495, 37.582438, "미래관(학술정보관) 흡연장"], [127.010402, 37.58317, "우촌관(대학본부) 흡연장"]]   # 서울특별시 성북구_흡연구역(2026.2.23) 중 서비스 범위 안 (나머지는 건물 옥상·실내·범위 밖)
def _smoke_points():
    pts = [list(p) for p in SMOKE_BASE]
    d = CAMPUS_LIST.get("data")
    if d is None:
        try:
            d, _ = _campus_list()
        except Exception:
            d = None
    for r in (d or {}).get("rows") or []:
        if "흡연" in (r.get("type") or "") and r.get("pts"):
            x, y = r["pts"][0][0], r["pts"][0][1]
            if all(abs(x - p[0]) > 0.00012 or abs(y - p[1]) > 0.0001 for p in pts):
                pts.append([x, y, ((r.get("b") or "") + " 흡연장").strip()])
    return pts

def _near_list(paths, items, R, fmt):
    """v9.8: 경로(들) 꼭짓점에서 R m 안(반경이 있으면 반경+R)인 항목 [fmt(항목, 거리)]"""
    import math as _m
    c = _m.cos(_m.radians(37.58)); out = []
    pts = [p for pa in (paths or []) for p in pa]
    for x, y, it in items:
        d = min((_m.hypot((p[0] - x) * c, p[1] - y) * 111320 for p in pts), default=1e9)
        r = (it[5] if isinstance(it, list) and len(it) > 5 and isinstance(it[5], (int, float)) and it is not None and len(it) == 8 else 0) or 0
        if d <= R + r:
            out.append(fmt(it, d))
    return out

def _campus_clean_rows(body):
    rows, n_pts = [], 0
    for o in (body.get("rows") or [])[:400]:
        if not isinstance(o, dict):
            continue
        pts = []
        for q in (o.get("pts") or [])[:200]:
            try:
                lon, lat = float(q[0]), float(q[1])
            except Exception:
                continue
            if 126.9 < lon < 127.1 and 37.5 < lat < 37.66:
                pts.append("%.6f,%.6f" % (lat, lon))
        n_pts += len(pts)
        rows.append([_guide_clean(o.get("id") or "", 20), _guide_clean(o.get("sect") or "", 10), _guide_clean(o.get("type") or "", 30),
                     _guide_clean(o.get("b") or "", 30), _guide_clean(o.get("f") or "", 10), _guide_clean(o.get("name") or "", 60),
                     "; ".join(pts), _guide_clean(o.get("acc") or "", 10), _guide_clean(o.get("memo") or "", 200)])
    gone = [_guide_clean(x, 20) for x in (body.get("gone") or [])[:400] if str(x).strip()]
    return rows, gone
# ---------- v9.6.3: 점검 모드 ----------
# Render → Environment 에서 MAINTENANCE=1 로 저장하면 모든 접속자에게 '업데이트 중' 화면 (0이면 평소)
# MAINT_KEY=팀만 아는 비밀값 → 사이트주소/?key=비밀값 으로 한 번 들어가면 쿠키로 기억해서 점검 중에도 새 버전 확인 가능
import hashlib, hmac  # noqa: E402
MAINTENANCE = os.environ.get("MAINTENANCE", "0").strip() == "1"
MAINT_KEY = os.environ.get("MAINT_KEY", "").strip()
MAINT_COOKIE = "tg_maint"
MAINT_TOKEN = hashlib.sha256(("teumgil-maint|" + MAINT_KEY).encode("utf-8")).hexdigest() if MAINT_KEY else ""
MAINT_OPEN = {"/bugi.png", "/bugi_maint.webp", "/favicon.ico", "/manifest.json", "/icon-180.png", "/icon-192.png", "/icon-512.png", "/sw.js", "/api/health"}
MAINT_PAGE = '<!doctype html><html lang="ko"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta http-equiv="refresh" content="60"><title>틈길 · 점검 중</title>\n<style>body{margin:0;font-family:system-ui,-apple-system,"Malgun Gothic","Apple SD Gothic Neo",sans-serif;background:#f8f9fa;color:#212529;text-align:center;word-break:keep-all}main{max-width:520px;margin:0 auto;padding:48px 20px}img{height:170px;width:auto}h1{font-size:22px;margin:16px 0 8px}p{font-size:15px;color:#495057;line-height:1.6;margin:0}#others{margin-top:28px;font-size:12px;color:#868e96;line-height:1.7}#others div{margin:4px 0}[dir=rtl]{direction:rtl}</style></head>\n<body><main><img src="/bugi_maint.webp" onerror="this.onerror=null;this.src=\'/bugi.png\'" alt=""><h1 id="t"></h1><p id="s"></p><div id="others"></div></main>\n<script>const M={"ko": ["틈길을 업데이트하고 있어요", "잠시 후 다시 열어 주세요. 1분마다 자동으로 다시 확인해요."], "en": ["Teumgil is being updated", "Please come back in a moment. This page checks again every minute."], "vi": ["Teumgil đang được cập nhật", "Vui lòng quay lại sau ít phút. Trang này tự kiểm tra lại mỗi phút."], "my": ["Teumgil ကို အပ်ဒိတ်လုပ်နေပါသည်", "ခဏအကြာတွင် ပြန်ဖွင့်ပါ။ ဤစာမျက်နှာသည် တစ်မိနစ်တိုင်း အလိုအလျောက် ပြန်စစ်ပါသည်။"], "bn": ["Teumgil আপডেট করা হচ্ছে", "একটু পরে আবার খুলুন। এই পেজটি প্রতি মিনিটে নিজে থেকে আবার দেখে।"], "uz": ["Teumgil yangilanmoqda", "Birozdan keyin qayta oching. Bu sahifa har daqiqada avtomatik tekshiradi."], "zh": ["Teumgil 正在更新", "请稍后再打开。本页面每分钟自动重新检查一次。"], "tw": ["Teumgil 正在更新", "請稍後再開啟。本頁面每分鐘自動重新檢查一次。"], "mn": ["Teumgil шинэчлэгдэж байна", "Түр хүлээгээд дахин нээнэ үү. Энэ хуудас минут тутам автоматаар дахин шалгана."], "ne": ["Teumgil अपडेट हुँदैछ", "केही बेरपछि फेरि खोल्नुहोस्। यो पेज हरेक मिनेट आफैँ फेरि जाँच गर्छ।"], "ja": ["Teumgil を更新しています", "しばらくしてからもう一度開いてください。このページは1分ごとに自動で確認します。"], "tr": ["Teumgil güncelleniyor", "Lütfen biraz sonra tekrar açın. Bu sayfa her dakika kendiliğinden yeniden kontrol eder."], "ru": ["Teumgil обновляется", "Пожалуйста, зайдите чуть позже. Страница проверяет обновление каждую минуту."], "ar": ["يجري تحديث Teumgil", "يرجى العودة بعد قليل. تتحقق هذه الصفحة تلقائيًا كل دقيقة."], "fr": ["Teumgil est en cours de mise à jour", "Veuillez revenir dans un instant. Cette page vérifie à nouveau chaque minute."]};let l=\'ko\';try{l=localStorage.getItem(\'tg_lang\')||\'\'}catch(e){}if(!M[l]){const n=(navigator.language||\'ko\').toLowerCase();l=/^zh-(tw|hk|hant)/.test(n)?\'tw\':n.slice(0,2);if(!M[l])l=\'ko\'}\ndocument.getElementById(\'t\').textContent=M[l][0];document.getElementById(\'s\').textContent=M[l][1];if(l===\'ar\'){document.getElementById(\'t\').dir=\'rtl\';document.getElementById(\'s\').dir=\'rtl\'}\nconst o=document.getElementById(\'others\');Object.keys(M).filter(k=>k!==l).forEach(k=>{const d=document.createElement(\'div\');d.textContent=M[k][0];if(k===\'ar\')d.dir=\'rtl\';o.appendChild(d)});</script></body></html>'


def load_config():
    # 1순위: 환경변수 (Render의 Environment에 입력) / 2순위: config.json (내 PC에서 실행할 때)
    js = os.environ.get("KAKAO_JS_KEY", "").strip()
    rest = os.environ.get("KAKAO_REST_KEY", "").strip()
    if (not js or not rest) and CONFIG_FILE.exists():
        with open(CONFIG_FILE, "r", encoding="utf-8-sig") as f:
            cfg = json.load(f)
        js = js or str(cfg.get("javascriptKey", "")).strip()
        rest = rest or str(cfg.get("restApiKey", "")).strip()
    if not js or js.startswith("여기에") or js == "발급받은_자바스크립트_키":
        raise ValueError("KAKAO_JS_KEY(JavaScript 키)가 설정되지 않았습니다.")
    if not rest or rest.startswith("여기에") or rest == "발급받은_REST_API_키":
        raise ValueError("KAKAO_REST_KEY(REST API 키)가 설정되지 않았습니다.")
    return js, rest



# ---------- v9.7.2: 실시간 날씨 (기상청 단기예보 조회서비스 - 초단기실황·초단기예보) ----------
#  인증키: Render 환경변수 DATA_GO_KR_KEY 또는 config.json의 "dataGoKrKey" (공공데이터포털 일반 인증키)
#  10분마다 한 번만 기상청에 물어보고(격자별), 그 사이에는 저장해 둔 값을 돌려줌
import math as _math  # noqa: E402
from datetime import datetime as _dt, timedelta as _td, timezone as _tz  # noqa: E402
WX_CACHE = {}
WX_LOCK = threading.Lock()
WX_TTL = 600
WX_HOT_C = 28.0   # 이 기온 이상이면 '더운 날' (지침에 그늘 말이 없어도 편한 길에 그늘 반영)



# ---------- v9.7.2 2차: 실시간 혼잡 (서울 열린데이터광장 '서울시 실시간 인구데이터' citydata_ppltn) ----------
#  인증키: Render 환경변수 SEOUL_OPEN_KEY 또는 config.json의 "seoulOpenKey" (서울 열린데이터광장 일반인증키)
#  10분마다 범위 안 '인구밀집지역·발달상권' 영역(혜화역·성신여대입구역 등)의 혼잡도를 받아 붐비는 곳 벌점에 반영
#  키가 없거나 응답이 없으면 예전처럼 11~21시에만 시간대 평균으로 반영
CROWD_TTL = 600
CROWD_STATE = {"t": 0.0, "levels": {}, "ok": False, "reason": ""}


def load_seoul_key():
    k = os.environ.get("SEOUL_OPEN_KEY", "").strip()
    if not k and CONFIG_FILE.exists():
        try:
            with open(CONFIG_FILE, "r", encoding="utf-8-sig") as f:
                k = str(json.load(f).get("seoulOpenKey", "")).strip()
        except Exception:
            k = ""
    return k


def _find_key(obj, key):
    if isinstance(obj, dict):
        if key in obj:
            return obj[key]
        for v in obj.values():
            r = _find_key(v, key)
            if r is not None:
                return r
    elif isinstance(obj, list):
        for v in obj:
            r = _find_key(v, key)
            if r is not None:
                return r
    return None


def refresh_crowd():
    key = load_seoul_key()
    if not key:
        CROWD_STATE.update({"t": time.time(), "ok": False, "reason": "no_key"})
        return
    from urllib.parse import quote as _q
    levels = {}
    for nm, cd in ENGINE.crowd_names:
        try:
            url = "http://openapi.seoul.go.kr:8088/%s/json/citydata_ppltn/1/5/%s" % (_q(key), _q(cd or nm))
            with urlopen(Request(url, headers={"User-Agent": "teumgil"}), timeout=6) as r:
                d = json.loads(r.read().decode("utf-8"))
            lv = _find_key(d, "AREA_CONGEST_LVL")
            if lv:
                levels[nm] = str(lv).strip()
        except Exception as e:
            CROWD_STATE["reason"] = str(e)[:120]
    ENGINE.set_crowd_live(levels)
    CROWD_STATE.update({"t": time.time(), "levels": levels, "ok": bool(levels)})


def crowd_loop():
    while True:
        try:
            refresh_crowd()
        except Exception as e:
            CROWD_STATE["reason"] = str(e)[:120]
        time.sleep(CROWD_TTL)


def load_data_key():
    k = os.environ.get("DATA_GO_KR_KEY", "").strip()
    if not k and CONFIG_FILE.exists():
        try:
            with open(CONFIG_FILE, "r", encoding="utf-8-sig") as f:
                k = str(json.load(f).get("dataGoKrKey", "")).strip()
        except Exception:
            k = ""
    return k


def kma_grid(lat, lon):
    """위경도 → 기상청 동네예보 격자(5km) 번호 nx, ny (기상청 Lambert 정각원추도법 변환식)"""
    RE, GRID, SLAT1, SLAT2, OLON, OLAT, XO, YO = 6371.00877, 5.0, 30.0, 60.0, 126.0, 38.0, 43, 136
    D = _math.pi / 180.0
    re = RE / GRID; s1, s2, ol, oa = SLAT1 * D, SLAT2 * D, OLON * D, OLAT * D
    sn = _math.log(_math.cos(s1) / _math.cos(s2)) / _math.log(_math.tan(_math.pi * 0.25 + s2 * 0.5) / _math.tan(_math.pi * 0.25 + s1 * 0.5))
    sf = _math.tan(_math.pi * 0.25 + s1 * 0.5) ** sn * _math.cos(s1) / sn
    ro = re * sf / _math.tan(_math.pi * 0.25 + oa * 0.5) ** sn
    ra = re * sf / _math.tan(_math.pi * 0.25 + lat * D * 0.5) ** sn
    th = lon * D - ol
    th = th - 2 * _math.pi if th > _math.pi else th + 2 * _math.pi if th < -_math.pi else th
    th *= sn
    return int(ra * _math.sin(th) + XO + 0.5), int(ro - ra * _math.cos(th) + YO + 0.5)


def _kma_call(op, key, base_date, base_time, nx, ny):
    q = urlencode({"serviceKey": key, "numOfRows": 100, "pageNo": 1, "dataType": "JSON",
                   "base_date": base_date, "base_time": base_time, "nx": nx, "ny": ny})
    url = "https://apis.data.go.kr/1360000/VilageFcstInfoService_2.0/%s?%s" % (op, q)
    with urlopen(Request(url, headers={"User-Agent": "teumgil"}), timeout=6) as r:
        d = json.loads(r.read().decode("utf-8"))
    hd = d["response"]["header"]
    if hd.get("resultCode") != "00":
        raise RuntimeError("KMA %s %s" % (hd.get("resultCode"), hd.get("resultMsg")))
    return d["response"]["body"]["items"]["item"]


def _pty_kind(v):
    v = int(float(v or 0))
    return "rain" if v in (1, 5) else "snow" if v in (3, 7) else "sleet" if v in (2, 6) else None


def kma_summary(ncst, fcst, now):
    """실황(지금)·초단기예보(다음 1~3시간) → 화면에 쓸 요약"""
    cur = {it["category"]: it.get("obsrValue") for it in ncst}
    t = float(cur["T1H"]) if cur.get("T1H") not in (None, "") else None
    pty_now = _pty_kind(cur.get("PTY"))
    soon, t_max = None, t
    sky, sky_t = None, None   # v9.7.3: 하늘 상태 (1 맑음, 3 구름많음, 4 흐림) - 가장 가까운 예보 시각 값
    lim = now + _td(hours=3)
    for it in fcst:
        ft = _dt.strptime(it["fcstDate"] + it["fcstTime"], "%Y%m%d%H%M").replace(tzinfo=now.tzinfo)
        if ft > lim:
            continue
        if it["category"] == "PTY" and ft <= now + _td(hours=1, minutes=10) and not soon:
            soon = _pty_kind(it.get("fcstValue"))
        if it["category"] == "SKY" and (sky_t is None or ft < sky_t):
            try:
                sky, sky_t = int(float(it["fcstValue"])), ft
            except (TypeError, ValueError):
                pass
        if it["category"] == "T1H":
            try:
                v = float(it["fcstValue"]); t_max = v if t_max is None else max(t_max, v)
            except (TypeError, ValueError):
                pass
    return {"ok": True, "temp": t, "temp_max3h": t_max, "humidity": cur.get("REH"), "rain_1h": cur.get("RN1"),
            "precip_now": pty_now, "precip_soon": None if pty_now else soon,
            "hot": bool(t is not None and max(t, t_max or t) >= WX_HOT_C),
            "sky": sky, "hour": now.hour, "base": now.strftime("%H:%M")}


def get_weather(lat=37.5826, lon=127.0106):
    key = load_data_key()
    if not key:
        return {"ok": False, "reason": "no_key"}
    nx, ny = kma_grid(lat, lon)
    now = _dt.now(_tz(_td(hours=9)))
    ck = (nx, ny)
    with WX_LOCK:
        c = WX_CACHE.get(ck)
        if c and time.time() - c[0] < WX_TTL:
            return c[1]
    try:
        b1 = now - _td(hours=1) if now.minute < 40 else now          # 실황: 매시 정각 자료, 40분 뒤부터 조회
        b2 = (now - _td(hours=1)) if now.minute < 45 else now        # 초단기예보: 매시 30분 자료, 45분 뒤부터 조회
        ncst = _kma_call("getUltraSrtNcst", key, b1.strftime("%Y%m%d"), b1.strftime("%H00"), nx, ny)
        try:
            fcst = _kma_call("getUltraSrtFcst", key, b2.strftime("%Y%m%d"), b2.strftime("%H30"), nx, ny)
        except Exception:
            fcst = []
        res = kma_summary(ncst, fcst, now)
        res.update({"nx": nx, "ny": ny, "base": b1.strftime("%H:00")})
    except Exception as e:
        res = {"ok": False, "reason": str(e)[:120]}
    with WX_LOCK:
        WX_CACHE[ck] = (time.time() if res.get("ok") else time.time() - WX_TTL + 60, res)   # 실패하면 1분 뒤 다시 시도
    return res


# ---------- v9.7.3: 미세먼지 (서울 열린데이터광장 '서울시 실시간 대기환경 현황' RealtimeCityAir, 구별 측정소) ----------
#  인증키: 실시간 혼잡과 같은 서울시 키 (SEOUL_OPEN_KEY / config.json "seoulOpenKey"), 10분마다 한 번만 물어봄
AIR_CACHE = {"t": 0, "rows": {}}
AIR_LOCK = threading.Lock()
GU_XY = {"종로구": (37.5735, 126.9790), "중구": (37.5638, 126.9976), "성북구": (37.5894, 127.0167), "동대문구": (37.5744, 127.0400),
         "강북구": (37.6397, 127.0256), "성동구": (37.5634, 127.0369), "서대문구": (37.5791, 126.9368), "도봉구": (37.6688, 127.0471),
         "중랑구": (37.6063, 127.0926), "노원구": (37.6542, 127.0568), "은평구": (37.6027, 126.9291), "용산구": (37.5326, 126.9905),
         "광진구": (37.5385, 127.0823), "마포구": (37.5663, 126.9019)}
def _air_grade(v, cuts):
    if v is None:
        return None
    return "좋음" if v <= cuts[0] else "보통" if v <= cuts[1] else "나쁨" if v <= cuts[2] else "매우나쁨"
# ---------- v9.8: 공사·통제 알림 (서울 열린데이터광장 '실시간 돌발정보' AccInfo, TOPIS) ----------
#  같은 서울시 키(SEOUL_OPEN_KEY), 10분마다 한 번. 좌표는 GRS80 중부원점(EPSG:5181) → 경위도로 바꿈. 한성대 반경 3km 안만
INC_CACHE = {"t": 0.0, "items": [], "ok": False, "reason": ""}
INC_LOCK = threading.Lock()
ACC_TYPE = {"A01": "교통사고", "A02": "차량고장", "A03": "보행사고", "A04": "공사", "A05": "낙하물", "A06": "버스사고", "A07": "지하철사고", "A08": "화재",
            "A09": "기상·재난", "A10": "집회·행사", "A11": "기타", "A12": "제보", "A13": "단순정보"}
def _tm5181_to_wgs(x, y):
    import math as m
    a = 6378137.0; f = 1 / 298.257222101; e2 = f * (2 - f); ep2 = e2 / (1 - e2)
    lat0, lon0, k0, FE, FN = m.radians(38.0), m.radians(127.0), 1.0, 200000.0, 500000.0
    def M(p):
        return a * ((1 - e2 / 4 - 3 * e2 ** 2 / 64 - 5 * e2 ** 3 / 256) * p - (3 * e2 / 8 + 3 * e2 ** 2 / 32 + 45 * e2 ** 3 / 1024) * m.sin(2 * p)
                    + (15 * e2 ** 2 / 256 + 45 * e2 ** 3 / 1024) * m.sin(4 * p) - (35 * e2 ** 3 / 3072) * m.sin(6 * p))
    M1 = M(lat0) + (y - FN) / k0
    mu = M1 / (a * (1 - e2 / 4 - 3 * e2 ** 2 / 64 - 5 * e2 ** 3 / 256)); e1 = (1 - m.sqrt(1 - e2)) / (1 + m.sqrt(1 - e2))
    p1 = mu + (3 * e1 / 2 - 27 * e1 ** 3 / 32) * m.sin(2 * mu) + (21 * e1 ** 2 / 16 - 55 * e1 ** 4 / 32) * m.sin(4 * mu) + (151 * e1 ** 3 / 96) * m.sin(6 * mu) + (1097 * e1 ** 4 / 512) * m.sin(8 * mu)
    C1 = ep2 * m.cos(p1) ** 2; T1 = m.tan(p1) ** 2; N1 = a / m.sqrt(1 - e2 * m.sin(p1) ** 2); R1 = a * (1 - e2) / (1 - e2 * m.sin(p1) ** 2) ** 1.5
    D = (x - FE) / (N1 * k0)
    lat = p1 - (N1 * m.tan(p1) / R1) * (D ** 2 / 2 - (5 + 3 * T1 + 10 * C1 - 4 * C1 ** 2 - 9 * ep2) * D ** 4 / 24 + (61 + 90 * T1 + 298 * C1 + 45 * T1 ** 2 - 252 * ep2 - 3 * C1 ** 2) * D ** 6 / 720)
    lon = lon0 + (D - (1 + 2 * T1 + C1) * D ** 3 / 6 + (5 - 2 * C1 + 28 * T1 - 3 * C1 ** 2 + 8 * ep2 + 24 * T1 ** 2) * D ** 5 / 120) / m.cos(p1)
    return m.degrees(lon), m.degrees(lat)
def get_incidents():
    key = load_seoul_key()
    if not key:
        return {"ok": False, "reason": "no_key", "items": []}
    with INC_LOCK:
        if time.time() - INC_CACHE["t"] > CROWD_TTL:
            try:
                url = "http://openapi.seoul.go.kr:8088/%s/xml/AccInfo/1/1000/" % key   # AccInfo 는 xml 만 됨
                with urlopen(Request(url, headers={"User-Agent": "teumgil"}), timeout=8) as r:
                    import xml.etree.ElementTree as _ET
                    root = _ET.fromstring(r.read())
                rows = [{c.tag: (c.text or "").strip() for c in row} for row in root.iter("row")]
                items = []
                import math as _m
                for it in rows:
                    try:
                        lon, lat = _tm5181_to_wgs(float(it.get("grs80tm_x")), float(it.get("grs80tm_y")))
                    except Exception:
                        continue
                    if _m.hypot((lon - 127.0102) * 88200, (lat - 37.5826) * 111320) > 3000:
                        continue
                    t = str(it.get("acc_type") or "")
                    def dt(dd, tt):
                        dd = str(dd or ""); tt = str(tt or ""); tt = tt.zfill(4) if len(tt) <= 4 else tt.zfill(6)
                        return (dd[:4] + "-" + dd[4:6] + "-" + dd[6:8] + " " + tt[:2] + ":" + tt[2:4]) if len(dd) == 8 else ""
                    items.append({"id": str(it.get("acc_id") or ""), "type": ACC_TYPE.get(t, t), "info": " ".join(str(it.get("acc_info") or "").split())[:200],
                                  "start": dt(it.get("occr_date"), it.get("occr_time")), "end": dt(it.get("exp_clr_date"), it.get("exp_clr_time")),
                                  "x": round(lon, 6), "y": round(lat, 6)})
                INC_CACHE.update({"t": time.time(), "items": items, "ok": True, "reason": "", "n_all": len(rows)})
            except Exception as e:
                INC_CACHE.update({"t": time.time() - CROWD_TTL + 60, "ok": False, "reason": str(e)[:120]})
        return {"ok": INC_CACHE["ok"], "reason": INC_CACHE["reason"], "items": INC_CACHE["items"], "n_all": INC_CACHE.get("n_all", 0)}

def get_air(lat, lon):
    key = load_seoul_key()
    if not key:
        return {"ok": False, "reason": "no_key"}
    with AIR_LOCK:
        if time.time() - AIR_CACHE["t"] > CROWD_TTL:
            try:
                url = "http://openapi.seoul.go.kr:8088/%s/json/RealtimeCityAir/1/25/" % key
                with urlopen(Request(url, headers={"User-Agent": "teumgil"}), timeout=6) as r:
                    d = json.loads(r.read().decode("utf-8"))
                rows = {}
                for it in d["RealtimeCityAir"]["row"]:
                    rows[it.get("MSRSTN_NM")] = it
                AIR_CACHE.update({"t": time.time(), "rows": rows})
            except Exception as e:
                AIR_CACHE["t"] = time.time() - CROWD_TTL + 60   # 실패하면 1분 뒤 다시
                if not AIR_CACHE["rows"]:
                    return {"ok": False, "reason": str(e)[:80]}
        rows = AIR_CACHE["rows"]
    gu = min((g for g in GU_XY if g in rows), key=lambda g: (GU_XY[g][0] - lat) ** 2 + ((GU_XY[g][1] - lon) * 0.79) ** 2, default=None)
    if not gu:
        return {"ok": False, "reason": "no_station"}
    it = rows[gu]
    def num(v):
        try:
            return float(v)
        except (TypeError, ValueError):
            return None
    pm, fpm = num(it.get("PM")), num(it.get("FPM"))
    t = str(it.get("MSRMT_DT") or "")
    return {"ok": pm is not None or fpm is not None, "station": gu, "pm10": pm, "pm25": fpm,
            "pm10_grade": _air_grade(pm, (30, 80, 150)), "pm25_grade": _air_grade(fpm, (15, 35, 75)),
            "time": (t[8:10] + ":" + t[10:12]) if len(t) >= 12 else ""}



# ---------- v9.7.2: 반려견과 함께 (한국관광공사 반려동물 동반여행 서비스 KorPetTourService2) ----------
#  인증키: 기상청과 같은 공공데이터포털 키 (DATA_GO_KR_KEY / config.json "dataGoKrKey")
#          따로 쓰고 싶으면 환경변수 TOUR_API_KEY 또는 config.json "tourApiKey"가 먼저 쓰임
#  개발계정은 하루 1,000건 제한 → 목록은 6시간, 장소별 동반 조건은 7일 동안 저장해 두고 다시 묻지 않음
PET_LIST = {}
PET_DETAIL = {}
PET_LOCK = threading.Lock()
PET_LIST_TTL = 6 * 3600
PET_DETAIL_TTL = 7 * 86400
PET_TYPES = {"12": "관광지", "14": "문화시설", "15": "축제·행사", "25": "여행코스", "28": "레포츠",
             "32": "숙박", "38": "쇼핑", "39": "음식점"}


def load_tour_key():
    k = os.environ.get("TOUR_API_KEY", "").strip()
    if not k and CONFIG_FILE.exists():
        try:
            with open(CONFIG_FILE, "r", encoding="utf-8-sig") as f:
                k = str(json.load(f).get("tourApiKey", "")).strip()
        except Exception:
            k = ""
    return k or load_data_key()


def _tour_call(op, key, **q):
    from urllib.parse import unquote as _uq
    if "%" in key:          # 인코딩 키를 넣었어도 동작하게
        key = _uq(key)
    p = {"serviceKey": key, "MobileOS": "ETC", "MobileApp": "Teumgil", "_type": "json"}
    p.update({k: v for k, v in q.items() if v not in (None, "")})
    url = "https://apis.data.go.kr/B551011/KorPetTourService2/%s?%s" % (op, urlencode(p))
    try:
        with urlopen(Request(url, headers={"User-Agent": "teumgil"}), timeout=8) as r:
            text = r.read().decode("utf-8", "replace")
    except HTTPError as e:
        text = e.read().decode("utf-8", "replace") if hasattr(e, "read") else ""
        m = re.search(r"<returnAuthMsg>([^<]+)<|\"returnAuthMsg\"\s*:\s*\"([^\"]+)\"", text)
        raise RuntimeError("TOUR HTTP %s %s" % (e.code, (m.group(1) or m.group(2)) if m else ""))
    try:
        d = json.loads(text)
    except ValueError:      # 키 오류 등은 XML로 옴
        m = re.search(r"<returnAuthMsg>([^<]+)<", text) or re.search(r"<errMsg>([^<]+)<|<resultMsg>([^<]+)<", text)
        raise RuntimeError("TOUR %s" % (next(g for g in m.groups() if g) if m else text[:80]))
    hd = (d.get("response") or {}).get("header") or {}
    if hd and not re.fullmatch(r"0+", str(hd.get("resultCode", "0"))):
        raise RuntimeError("TOUR %s %s" % (hd.get("resultCode"), hd.get("resultMsg")))
    body = (d.get("response") or {}).get("body") or {}
    items = body.get("items")
    it = items.get("item") if isinstance(items, dict) else items if isinstance(items, list) else None
    return [] if not it else it if isinstance(it, list) else [it]


def _pet_clean(s, n=160):
    s = re.sub(r"<[^>]+>", " ", str(s or "")).replace("&nbsp;", " ")
    s = re.sub(r"\s+", " ", s).strip()
    return s[:n]


def _pet_detail(key, cid):
    now = time.time()
    with PET_LOCK:
        c = PET_DETAIL.get(cid)
        if c and now - c[0] < PET_DETAIL_TTL:
            return c[1]
    try:
        its = _tour_call("detailPetTour2", key, contentId=cid)
        it = its[0] if its else {}
        res = {"zone": _pet_clean(it.get("acmpyTypeCd"), 60), "animals": _pet_clean(it.get("acmpyPsblCpam")),
               "need": _pet_clean(it.get("acmpyNeedMtr")), "etc": _pet_clean(it.get("etcAcmpyInfo")),
               "facility": _pet_clean(it.get("relaPosesFclty"), 120)}
        with PET_LOCK:
            PET_DETAIL[cid] = (now, res)
        return res
    except Exception:
        return None          # 실패는 저장하지 않음 (다음에 다시 시도)


def get_pet_places(lat, lon, r):
    key = load_tour_key()
    if not key:
        return {"ok": False, "reason": "no_key"}
    rq = next((b for b in (500, 1000, 1500, 2000, 3000) if r <= b), 3000)   # 반경을 몇 단계로 묶어 저장해 둔 목록을 재사용
    ck = (round(lat, 3), round(lon, 3), rq)
    now = time.time()
    with PET_LOCK:
        c = PET_LIST.get(ck)
    if c and now - c[0] < PET_LIST_TTL:
        lst = c[1]
    else:
        try:
            raw = _tour_call("locationBasedList2", key, numOfRows=60, pageNo=1, arrange="E",
                             mapX="%.6f" % lon, mapY="%.6f" % lat, radius=rq)
        except Exception as e:
            return {"ok": False, "reason": str(e)[:120]}
        lst = []
        for it in raw:
            try:
                x, y = float(it.get("mapx")), float(it.get("mapy"))
            except (TypeError, ValueError):
                continue
            img = str(it.get("firstimage2") or it.get("firstimage") or "")
            lst.append({"id": str(it.get("contentid")), "name": _pet_clean(it.get("title"), 60), "x": x, "y": y,
                        "type": PET_TYPES.get(str(it.get("contenttypeid")), "기타"),
                        "addr": _pet_clean((it.get("addr1") or "") + " " + (it.get("addr2") or ""), 80),
                        "img": re.sub(r"^http://", "https://", img) if img.startswith("http") else "",
                        "dist": float(it.get("dist") or 0)})
        with PET_LOCK:
            PET_LIST[ck] = (now, lst)
    near = [p for p in lst if p["dist"] <= r * 1.05][:30]
    from concurrent.futures import ThreadPoolExecutor as _TPE
    with _TPE(6) as ex_:
        dets = list(ex_.map(lambda p: _pet_detail(key, p["id"]), near))
    out = [dict(p, pet=d) for p, d in zip(near, dets)]
    return {"ok": True, "items": out, "radius": r}


def make_html(host=""):
    js_key, _ = load_config()
    raw = HTML_FILE.read_text(encoding="utf-8")
    if MARKER not in raw:
        raise ValueError("HTML 파일의 설정 자리표시자를 찾지 못했습니다.")
    raw = raw.replace(MARKER, js_key)
    # v9.7.6: 이스터에그(포격 모드) 끄기 - Render → Environment 에서 BOMB_MODE=0 (없거나 1이면 켜짐)
    if os.environ.get("BOMB_MODE", "1").strip() == "0":
        raw = raw.replace("const BOMB_OFF=false;", "const BOMB_OFF=true;", 1)
    # 사이트 구분 표시: Render 환경변수 SITE_LABEL (예: 테스트)이 있으면 제목·화면에 표시
    label = os.environ.get("SITE_LABEL", "").strip()
    if os.environ.get("SHOW_LABEL", "1").strip() == "0":   # v9.8.6: SHOW_LABEL=0이면 화면 표시만 끔 (시트 기록 GUIDE_SITE는 그대로 SITE_LABEL)
        label = ""
    m = re.search(r"<title>(.*?)</title>", raw)
    title = m.group(1) if m else "틈길"
    if label:
        title = f"[{label}] " + title
        raw = raw.replace(m.group(0), f"<title>{title}</title>", 1) if m else raw
        badge = (f'<div id="siteLabel" style="position:fixed;left:50%;top:6px;transform:translateX(-50%);z-index:99999;background:#e8590c;color:#fff;'
                 f'font:700 12px sans-serif;padding:3px 12px;border-radius:12px;pointer-events:none;opacity:.92">{label} 버전</div>')
        bm = re.search(r"<body[^>]*>", raw)   # v9.8.3: <body class="notranslate"> 처럼 속성이 붙어도 바로 뒤에 넣음
        raw = (raw[:bm.end()] + badge + raw[bm.end():]) if bm else raw.replace("</header>", "</header>" + badge, 1)
    # 카카오톡·SNS 링크 미리보기용 정보
    base = f"https://{host}" if host else ""
    og = (f'<meta property="og:title" content="{title}">'
          f'<meta property="og:description" content="남는 시간에 맞춰, 걷기 좋은 곳으로 - 한성대 주변 보행 접근성 지도{" (" + label + "용)" if label else ""}">'
          f'<meta property="og:image" content="{base}/icon-512.png"><meta property="og:type" content="website">'
          f'<meta name="description" content="남는 시간에 맞춰, 걷기 좋은 곳으로 - 한성대 주변 보행 접근성 지도">')
    return raw.replace("</title>", "</title>" + og, 1)



# ---------- v9.6: 주요 역 출구 미리 찾아 두기 (서버가 켜질 때 카카오 장소 검색으로 한 번만, 결과는 메모리에 보관) ----------
#  화면에서 역을 고를 때마다 카카오에 출구 15개를 검색하던 시간(약 0.4초)을 없앰. 서버가 다시 켜지면 다시 찾음
STATION_LIST = [("한성대입구역", 127.0059, 37.5884), ("혜화역", 127.0020, 37.5822), ("성신여대입구역", 127.0166, 37.5925),
                ("보문역", 127.0193, 37.5851), ("창신역", 127.0153, 37.5797), ("동묘앞역", 127.0167, 37.5733),
                ("동대문역", 127.0098, 37.5711), ("신설동역", 127.0232, 37.5760), ("안암역", 127.0287, 37.5865),
                ("고려대역", 127.0360, 37.5899), ("길음역", 127.0251, 37.6035), ("정릉역", 127.0134, 37.6028),
                ("종로3가역", 126.9921, 37.5712), ("안국역", 126.9852, 37.5762), ("종각역", 126.9833, 37.5704)]
STATION_EXITS = {}
STATION_EXITS_STATE = {"ready": False, "started": None, "done": None, "error": None}


def _kw_search(rest, query, x, y):
    url = "https://dapi.kakao.com/v2/local/search/keyword.json?" + urlencode({"query": query, "x": x, "y": y, "radius": 1500, "size": 5})
    req = Request(url, headers={"Authorization": "KakaoAK " + rest, "Accept": "application/json"})
    with urlopen(req, timeout=10) as resp:
        return json.loads(resp.read().decode("utf-8")).get("documents", [])


def _station_exits(rest, base, x, y):
    """화면의 findExits와 같은 규칙: '○○역 N번출구' 이름, 카테고리에 '출구', 역에서 700m 안"""
    import math
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(5) as ex_:
        rs = list(ex_.map(lambda i: _kw_search(rest, f"{base} {i}번출구", x, y), range(1, 16)))
    c = math.cos(math.radians(y)); seen = set(); out = []
    for data in rs:
        for r in data:
            nm = re.sub(r"\s", "", r.get("place_name", ""))
            mm = re.fullmatch(re.escape(base) + r"(?:\d+호선|[가-힣A-Za-z]+선)?(\d+(?:-\d+)?)번출구", nm)   # v9.6.3: 카카오 이름은 '한성대입구역 4호선 2번출구'처럼 노선이 들어감   # v9.6.1: 이름이 정확히 '역 이름+번호+번출구'일 때만 (동대문역 ↔ 동대문역사문화공원역 섞임 방지)
            dm = math.hypot((float(r["x"]) - x) * c, float(r["y"]) - y) * 111320
            if mm and "출구" in (r.get("category_name") or "") and dm < 700 and mm.group(1) not in seen:
                seen.add(mm.group(1)); out.append({"no": mm.group(1), "x": float(r["x"]), "y": float(r["y"])})
    out.sort(key=lambda e: float(e["no"].split("-")[0]) + (0.1 if "-" in e["no"] else 0))
    return out


def warm_station_exits():
    STATION_EXITS_STATE["started"] = time.time()
    try:
        _, rest = load_config()
        for base, x, y in STATION_LIST:
            try:
                ex = _station_exits(rest, base, x, y)
                if ex:
                    STATION_EXITS[base] = ex
            except Exception as e:
                STATION_EXITS_STATE["error"] = f"{base}: {e}"
        STATION_EXITS_STATE["ready"] = True
    except Exception as e:
        STATION_EXITS_STATE["error"] = str(e)
    STATION_EXITS_STATE["done"] = time.time()
    print(f"주요 역 출구 미리 찾기: {len(STATION_EXITS)}/{len(STATION_LIST)}개 역", flush=True)

class Handler(SimpleHTTPRequestHandler):
    extensions_map = dict(SimpleHTTPRequestHandler.extensions_map, **{".json": "application/json", ".webmanifest": "application/manifest+json", ".png": "image/png", ".webp": "image/webp", ".mp3": "audio/mpeg"})

    def end_headers(self):
        # v9.8.1: 캐시 정리 - 화면(html)은 do_GET에서 직접 'no-cache'(저장하되 매번 바뀌었는지 확인), 여기서는 그 밖의 응답
        p = self.path.split("?", 1)[0]
        if getattr(self, "_cc", None):
            self.send_header("Cache-Control", self._cc)
        elif p.startswith("/voice/"):   # 음성은 화면이 ?v=버전 을 붙여 부름 → 7일 저장 (버전이 바뀌면 새 주소라 새로 받음)
            self.send_header("Cache-Control", "public, max-age=604800")
        elif p in ("/bugi.png", "/bugi_anim.webp", "/bugi_maint.webp", "/icon-180.png", "/icon-192.png", "/icon-512.png", "/favicon.ico"):
            self.send_header("Cache-Control", "public, max-age=86400")   # 이미지는 ?v= 없이 부르므로 1일만 (바꾼 그림이 늦어도 하루 뒤 반영)
        else:   # API·sw.js·manifest.json 등은 저장하지 않음
            self.send_header("Cache-Control", "no-store, no-cache, must-revalidate")
        super().end_headers()

    def send_json(self, status, obj):
        data = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def maint_pass(self):
        """v9.6.3: 점검 중에 통과시킬지 (점검 아님 / 쿠키에 맞는 값)"""
        if not MAINTENANCE:
            return True
        if not MAINT_TOKEN:
            return False
        for part in (self.headers.get("Cookie", "") or "").split(";"):
            k, _, v = part.strip().partition("=")
            if k == MAINT_COOKIE and hmac.compare_digest(v.strip(), MAINT_TOKEN):
                return True
        return False

    def maint_block_get(self):
        """v9.6.3: 점검 중이면 점검 화면을 보내고 True"""
        if not MAINTENANCE:
            return False
        p, _, q = self.path.partition("?")
        if MAINT_TOKEN and q:
            from urllib.parse import parse_qs, urlencode as _ue
            qs = parse_qs(q, keep_blank_values=True)
            key = (qs.get("key") or [""])[0]
            if key and hmac.compare_digest(key.encode("utf-8"), MAINT_KEY.encode("utf-8")):
                qs.pop("key", None)
                rest = _ue([(k, v) for k, vs in qs.items() for v in vs])
                secure = "; Secure" if (self.headers.get("X-Forwarded-Proto", "") or "").lower() == "https" else ""
                self.send_response(302)
                self.send_header("Set-Cookie", f"{MAINT_COOKIE}={MAINT_TOKEN}; Path=/; Max-Age=43200; HttpOnly; SameSite=Lax{secure}")
                self.send_header("Location", p + ("?" + rest if rest else ""))   # 주소창에 비밀값이 남지 않게 빼고 다시 열기
                self.send_header("Content-Length", "0")
                self.end_headers()
                return True
        if p in MAINT_OPEN or self.maint_pass():
            return False
        if p.startswith("/api/"):
            self.send_json(503, {"error": "maintenance"})
            return True
        data = MAINT_PAGE.encode("utf-8")
        self.send_response(503)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Retry-After", "60")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)
        return True

    def do_GET(self):
        self._cc = None
        if self.maint_block_get():
            return
        try:
            if self.path.split("?", 1)[0] in ("/", "/index.html"):   # v9.6.1: ?fast=0 같은 주소 뒤 설정도 받음
                data = make_html(self.headers.get("Host", "")).encode("utf-8")
                # v9.8.1: 화면 파일은 저장하되 매번 확인 → 바뀌지 않았으면 304 (2.6MB를 다시 받지 않음)
                etag = 'W/"' + hashlib.sha1(data).hexdigest()[:20] + '"'
                self._cc = "no-cache"
                inm = self.headers.get("If-None-Match", "") or ""
                if etag in [t.strip() for t in inm.split(",")]:
                    self.send_response(304)
                    self.send_header("ETag", etag)
                    self.send_header("Vary", "Accept-Encoding")
                    self.end_headers()
                    return
                gz = "gzip" in (self.headers.get("Accept-Encoding", "") or "")
                if gz:  # v9.2.9: 다국어 사전으로 커진 화면 파일을 압축해서 보냄 (약 690KB → 200KB 정도)
                    data = gzip.compress(data, 6)
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("ETag", etag)
                self.send_header("Vary", "Accept-Encoding")
                if gz:
                    self.send_header("Content-Encoding", "gzip")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)
                return

            if self.path == "/api/health":
                try:
                    js, rest = load_config()
                    self.send_json(
                        200,
                        {
                            "ok": True,
                            "javascriptKeyLoaded": bool(js),
                            "restApiKeyLoaded": bool(rest),
                        },
                    )
                except Exception as e:
                    self.send_json(500, {"ok": False, "error": str(e)})
                return

            if self.path.split("?")[0] == "/api/guide_log":   # v9.7: 기록 보기 - 주소/api/guide_log?key=비밀값 (MAINT_KEY와 같은 값)
                from urllib.parse import parse_qs
                key = (parse_qs(self.path.partition("?")[2]).get("key") or [""])[0]
                if not MAINT_KEY or not hmac.compare_digest(key.encode("utf-8"), MAINT_KEY.encode("utf-8")):
                    self.send_json(403, {"error": "key"})
                    return
                self.send_json(200, {"count": len(GUIDE_LOG), "items": list(GUIDE_LOG)[::-1]})
                return

            if self.path.split("?")[0] == "/api/campus_list":   # v9.7.9: 교내 표시 모드 왼쪽 창 (저장된 기록)
                d, err = _campus_list("fresh=1" in self.path)
                self.send_json(200 if d else 502, d if d else {"ok": False, "error": err})
                return

            if self.path.split("?")[0] == "/api/crowd":   # v9.7.2 2차: 실시간 혼잡도 확인용
                self.send_json(200, {"ok": CROWD_STATE.get("ok"), "levels": CROWD_STATE.get("levels"), "reason": CROWD_STATE.get("reason"),
                                     "age_s": round(time.time() - CROWD_STATE.get("t", 0)) if CROWD_STATE.get("t") else None,
                                     "areas": [nm for nm, cd in ENGINE.crowd_names]})
                return

            if self.path.split("?")[0] == "/api/weather":   # v9.7.2: 실시간 날씨 (기상청)
                from urllib.parse import parse_qs as _pq
                q = _pq(self.path.partition("?")[2])
                try:
                    lat = float((q.get("lat") or ["37.5826"])[0]); lon = float((q.get("lon") or ["127.0106"])[0])
                    if not (37.4 < lat < 37.75 and 126.75 < lon < 127.25):
                        lat, lon = 37.5826, 127.0106
                except ValueError:
                    lat, lon = 37.5826, 127.0106
                res = dict(get_weather(lat, lon))
                try:
                    res["air"] = get_air(lat, lon)   # v9.7.3: 미세먼지도 같이
                except Exception as e:
                    res["air"] = {"ok": False, "reason": str(e)[:80]}
                self.send_json(200, res)
                return

            if self.path.split("?")[0] == "/api/incidents":   # v9.8: 공사·통제 알림 (서울 실시간 돌발정보)
                self.send_json(200, get_incidents())
                return

            if self.path.split("?")[0] == "/api/pet_places":   # v9.7.2: 반려동물 동반 가능 장소 (한국관광공사)
                from urllib.parse import parse_qs as _pq
                q = _pq(self.path.partition("?")[2])
                try:
                    lat = float((q.get("lat") or [""])[0]); lon = float((q.get("lon") or [""])[0])
                    r = max(100, min(3000, int(float((q.get("r") or ["1000"])[0]))))
                except ValueError:
                    self.send_json(400, {"error": "lat/lon"})
                    return
                if not (37.4 < lat < 37.75 and 126.75 < lon < 127.25):
                    self.send_json(200, {"ok": False, "reason": "out_of_area"})
                    return
                self.send_json(200, get_pet_places(lat, lon, r))
                return

            if self.path.split("?")[0] == "/api/bikes":   # v9.8.5: 홈 칩 '따릉이' - 대여소 [경도, 위도, 이름] (남은 자전거 수 자료는 없음)
                self.send_json(200, {"bikes": ENGINE.bikes})
                return

            if self.path.split("?")[0] == "/api/stream_layer":   # v9.7.2: 지도에 그릴 성북천 산책로·출입구
                self.send_json(200, ENGINE.stream_layer())
                return

            if self.path.split("?")[0] == "/api/station_exits":   # v9.7.5: 더 이상 저장하지 않음 (예전 화면 호환용 빈 응답)
                self.send_json(200, {"ready": True, "exits": {}})
                return

            p = self.path.split("?")[0]
            if p in PUBLIC_FILES or re.fullmatch(r"/voice/[a-z]{2}\.(mp3|json)", p):   # v9.4: 워킹부기 음성
                return super().do_GET()
            self.send_error(404)
            return
        except Exception as e:
            self.send_json(500, {"error": str(e)})
            return

    def do_POST(self):
        if not self.maint_pass():   # v9.6.3: 점검 중에는 경로 계산 등 막음
            self.send_json(503, {"error": "maintenance"})
            return
        if self.path == "/api/campus_save":   # v9.7.4: 교내 지도 표시 모드 → 구글 시트
            try:
                ip = (self.headers.get("X-Forwarded-For", "") or self.client_address[0]).split(",")[0].strip()
                now = time.time()
                if now - CAMPUS_LAST.get(ip, 0) < 5:
                    self.send_json(429, {"ok": False, "error": "wait"})
                    return
                CAMPUS_LAST[ip] = now
                length = min(int(self.headers.get("Content-Length", "0")), 400000)
                body = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
                who = _guide_clean(body.get("who") or "", 20)
                rows, gone = _campus_clean_rows(body)
                if not who or (not rows and not gone):
                    self.send_json(400, {"ok": False, "error": "empty"})
                    return
                ok, info = _campus_to_sheet(who, rows, gone)
                print("[교내]", who, "보냄", len(rows), "줄, 지움", len(gone), "줄 →", "성공" if ok else info, flush=True)
                self.send_json(200 if ok else 502, {"ok": ok, "added": len(rows) + len(gone)} if ok else {"ok": False, "error": info})
            except Exception as e:
                self.send_json(400, {"ok": False, "error": str(e)[:80]})
            return
        if self.path == "/api/guide_log":   # v9.7: 나의 보행 지침 - 적은 글 전체(원문) + 반영된 항목 / 못 알아들은 문장 / 아직 지원하지 않는 조건
            try:
                length = min(int(self.headers.get("Content-Length", "0")), 6000)
                body = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
                text = _guide_clean(body.get("text") or "", 300)
                hits = list(dict.fromkeys(re.sub(r"[^a-z]", "", str(x))[:8] for x in (body.get("hits") or [])[:15]))
                unk = [_guide_clean(u) for u in (body.get("unknown") or [])[:5] if str(u).strip()]
                todo = [re.sub(r"[^a-z]", "", str(x))[:12] for x in (body.get("todo") or [])[:13]]
                if text or unk or todo:
                    item = {"t": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime(time.time() + 9 * 3600)), "text": text, "hits": hits, "unknown": unk, "todo": todo}   # 한국 시간
                    GUIDE_LOG.append(item)
                    _guide_to_sheet(item)
                    print("[지침] 원문:", json.dumps(text, ensure_ascii=False), "반영:", ",".join(hits), "미인식:", json.dumps(unk, ensure_ascii=False), "미지원:", ",".join(todo), flush=True)
                self.send_json(200, {"ok": True})
            except Exception as e:
                self.send_json(400, {"error": str(e)})
            return
        if self.path == "/api/branch":
            # v9.2.5: 모의 주행 '일부러 벗어나기' - 실제 옆길 좌표
            try:
                length = int(self.headers.get("Content-Length", "0"))
                body = json.loads(self.rfile.read(length).decode("utf-8"))
                path = ENGINE.wrong_turn(float(body["x"]), float(body["y"]), float(body["bearing"]), body.get("route") or [])
                self.send_json(200, {"path": path})
            except Exception as e:
                self.send_json(500, {"error": str(e)})
            return
        if self.path == "/api/recommend":
            # v8.6: 약속 장소 → 후보 장소들의 접근성 경로·지수 한꺼번에 계산
            try:
                length = int(self.headers.get("Content-Length", "0"))
                body = json.loads(self.rfile.read(length).decode("utf-8"))
                places = body.get("places") or []
                ENGINE._tl.night = bool(body.get("night")); ENGINE._tl.night_hit = False   # v9.8.5
                if len(places) > 60:
                    places = places[:60]
                res = ENGINE.recommend(float(body["start_x"]), float(body["start_y"]), places, s_exits=body.get("s_exits") or None,
                                       w_terrain=float(body.get("w_terrain", 1.0)), w_cross_sig=float(body.get("w_cross", 1.0)), w_dist=float(body.get("w_dist", 1.0)))
                self.send_json(200, {"results": res})
            except Exception as e:
                self.send_json(500, {"error": str(e)})
            return
        if self.path == "/api/route":
            # 보행 접근성 모델(walk_engine)로 최단거리 경로와 접근성 경로를 함께 계산
            try:
                length = int(self.headers.get("Content-Length", "0"))
                body = json.loads(self.rfile.read(length).decode("utf-8"))
                ENGINE._tl.legacy = bool(body.get("legacy"))   # v9.6.1: 비교 모드(?fast=0) - 예전 탐색 방식
                ENGINE._tl.night = bool(body.get("night")); ENGINE._tl.night_hit = False   # v9.8.5: 밤 23~7시(휴대폰 시각, 한국 시간)엔 연결통로 빼기
                try:
                    ENGINE._tl.shade = max(0.0, min(2.0, float(body.get("w_shade", 0) or 0)))   # v9.7.2: 지침 '그늘진 길' (0 없음, 1 보통, 2 강하게)
                except (TypeError, ValueError):
                    ENGINE._tl.shade = 0.0
                ex = {}   # v9.7.2: 지침 추가 조건 (0 없음 ~ 2 강하게)
                for bk, ek in (("w_green", "wg"), ("w_light", "wl"), ("w_noise", "wn"), ("w_crowd", "wq"), ("w_blind", "wb"), ("w_stream", "ws"), ("w_bike", "wk"), ("w_acc", "wa"), ("w_smoke", "wm")):
                    try:
                        v = max(0.0, min(2.0, float(body.get(bk, 0) or 0)))
                    except (TypeError, ValueError):
                        v = 0.0
                    if v > 0:
                        ex[ek] = v
                hr = _dt.now(_tz(_td(hours=9))).hour
                crowd_live = bool(CROWD_STATE.get("ok")) and time.time() - CROWD_STATE.get("t", 0) < 3 * CROWD_TTL   # v9.7.2 2차: 실시간 혼잡도가 있으면 시간과 상관없이 그 값으로
                crowd_on = crowd_live or 11 <= hr <= 21   # 붐비는 곳 피하기는 사람이 많은 시간(S-DoT 유동인구 시간대별 평균 기준 11~21시)에만
                if "wq" in ex and not crowd_on:
                    ex.pop("wq")
                if "wm" in ex:   # v9.8: 흡연장 = 성북구 흡연구역(2026.2) 중 경로 범위 + 교내 표시 시트의 '흡연장'
                    ENGINE.set_smoke(_smoke_points())
                ENGINE._tl.extra = ex
                wps = (body.get("waypoints") or [])[:3]   # v9.5.1: 경유지 (최대 3곳)
                if wps:
                    pts = [{"x": body["start_x"], "y": body["start_y"], "exits": body.get("s_exits")}] + \
                          [{"x": w["x"], "y": w["y"], "exits": w.get("exits")} for w in wps] + \
                          [{"x": body["end_x"], "y": body["end_y"], "exits": body.get("e_exits")}]
                    calc = lambda: ENGINE.compare_multi(pts, w_terrain=float(body.get("w_terrain", 1.0)), w_cross_sig=float(body.get("w_cross", 1.0)),
                                               w_dist=float(body.get("w_dist", 1.0)), s_elev=body.get("s_elev") or None, e_elev=body.get("e_elev") or None)
                else:
                    calc = lambda: ENGINE.compare4(float(body["start_x"]), float(body["start_y"]), float(body["end_x"]), float(body["end_y"]),
                                     w_terrain=float(body.get("w_terrain", 1.0)), w_cross_sig=float(body.get("w_cross", 1.0)), w_dist=float(body.get("w_dist", 1.0)),
                                     s_exits=body.get("s_exits") or None, e_exits=body.get("e_exits") or None,
                                     s_elev=body.get("s_elev") or None, e_elev=body.get("e_elev") or None)
                res = calc()
                if "error" not in res:
                    res["crowd_on"] = crowd_on
                    if ENGINE._tl.night and getattr(ENGINE._tl, "night_hit", False):   # 밤에 연결통로를 만났으면 낮 결과와 견줘 경로가 바뀐 때만 화면에 안내
                        ENGINE._tl.night = False
                        try:
                            day_ = calc()
                        finally:
                            ENGINE._tl.night = True
                        pth = lambda r_, k_: r_[k_].get("path") if isinstance(r_.get(k_), dict) else None
                        if any(pth(day_, k_) != pth(res, k_) for k_ in ("accessible", "shortest", "safe", "barrier_free")):
                            res["night_off"] = True
                    if crowd_live and "wq" in ex:
                        res["crowd_live"] = CROWD_STATE.get("levels") or {}
                    if float(body.get("w_crowd", 0) or 0) > 0:   # v9.7.2 2차: 지도에 붐비는 곳 영역·혼잡도 표시 + 편한 길이 지나는 길이 (반영 안 하는 시간에도 영역은 보여 줌)
                        acc_ = res.get("accessible") if isinstance(res.get("accessible"), dict) else {}
                        res["crowd_areas"] = ENGINE.crowd_info(acc_.get("path"))
                        if CROWD_STATE.get("t") and crowd_live:
                            res["crowd_time"] = _dt.fromtimestamp(CROWD_STATE["t"], _tz(_td(hours=9))).strftime("%H:%M")
                    paths_ = [res[k]["path"] for k in ("accessible", "shortest", "safe", "barrier_free") if isinstance(res.get(k), dict) and res[k].get("path")]
                    if body.get("want_toilets"):   # v9.7.2: 경로 150m 안 공중화장실 + (2차) 200m 안 쉼터
                        res["toilets"] = ENGINE.near_toilets(paths_)
                        res["shelters"] = ENGINE.near_shelters(paths_, month=_dt.now(_tz(_td(hours=9))).month)
                    acc_path = (res.get("accessible") or {}).get("path") if isinstance(res.get("accessible"), dict) else None
                    if "wa" in ex or body.get("want_acc"):   # v9.8: 경로 근처 보행자 교통사고 다발지역
                        res["acc_areas"] = _near_list(paths_, [(a[3], a[4], a) for a in ENGINE.ACC], 60, lambda a, d: {"type": a[0], "year": a[1], "name": a[2], "x": a[3], "y": a[4], "r": a[5], "n": a[6], "dead": a[7], "on": d <= a[5]})
                    if "wg" in ex:   # v9.8: 경로 근처 볼거리 (문화재·관광지·문화시설)
                        res["sights"] = _near_list(paths_, [(t[2], t[3], t) for t in ENGINE.SIGHTS], 120, lambda t, d: {"name": t[0], "kind": t[1], "x": t[2], "y": t[3], "en": t[4], "zh": t[5], "d": round(d)})
                    if "wm" in ex:
                        res["smoke"] = _near_list(paths_, [(p[0], p[1], p) for p in ENGINE.smoke_pts], 60, lambda p, d: {"name": p[2] if len(p) > 2 else "흡연장", "x": p[0], "y": p[1], "d": round(d)})
                    if body.get("want_bikes"):   # v9.7.2 2차: 경로 200m 안 따릉이 대여소
                        res["bikes"] = ENGINE.near_bikes(paths_)
                self.send_json(200 if "error" not in res else 404, res)
            except Exception as e:
                self.send_json(500, {"error": str(e)})
            return
        # v9.7.5: 카카오 도보 길찾기(/api/walk) 삭제 - 공식 REST API가 아니고 화면에서도 쓰지 않음. 틈길 경로는 자체 엔진(/api/route)으로 계산
        self.send_error(404)
        return


if __name__ == "__main__":
    try:
        load_config()
        print("설정 확인 완료 (JavaScript 키 / REST API 키 로드됨)")
    except Exception as e:
        print("설정 오류:", e)
        raise SystemExit(1)

    print("보행 네트워크 불러오는 중...")
    ENGINE = WalkEngine(GRAPH_FILE)
    # v9.7.5: 카카오 장소 검색 결과를 서버에 모아 두고 나눠 주던 기능 중지 (카카오 API 결과 저장·재사용 금지 정책)
    # threading.Thread(target=warm_station_exits, daemon=True).start()
    threading.Thread(target=crowd_loop, daemon=True).start()   # v9.7.2 2차: 실시간 혼잡도 (키가 있을 때만 서울시에 물어봄)
    print(f"보행 네트워크 로드 완료 (노드 {len(ENGINE.node_off):,}개, 링크 {len(ENGINE.links):,}개)")
    if MAINTENANCE:   # v9.6.3
        print("점검 모드 켜짐 (MAINTENANCE=1)" + ("" if MAINT_KEY else " - MAINT_KEY가 없어 팀원도 들어갈 수 없음"), flush=True)
    print(f"서버 시작: 포트 {PORT}", flush=True)
    ThreadingHTTPServer((HOST, PORT), Handler).serve_forever()
