"""틈길 v9.7.9 - Vercel용 진입점 (Render와 같은 app.py를 그대로 씀)
- Vercel은 요청마다 이 파일의 handler 클래스를 부름. 서버를 직접 켜지(serve_forever) 않음
- 보행 네트워크(ENGINE)는 처음 요청 때 한 번 불러와 같은 인스턴스가 살아 있는 동안 재사용
- 실시간 혼잡도는 상주 스레드 대신, 요청이 올 때 10분이 지났으면 뒤에서 한 번 새로 받음
- vercel.json이 모든 주소를 /api/index?__p=원래주소 로 넘김 → 여기서 원래 주소로 되돌림
"""
import os, sys, time, threading
from pathlib import Path
from urllib.parse import urlsplit, parse_qs, urlencode, quote

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import app as T   # app.py (Render용과 같은 파일)
from walk_engine3 import WalkEngine

_LOCK = threading.Lock()
_CROWD = {"busy": False}


def _engine():
    if T.ENGINE is None:
        with _LOCK:
            if T.ENGINE is None:
                T.load_config()
                T.ENGINE = WalkEngine(T.GRAPH_FILE)
    return T.ENGINE


def _crowd_tick():
    """상주 스레드 대신: 마지막 갱신 뒤 CROWD_TTL이 지났으면 뒤에서 한 번만 새로 받음"""
    st = T.CROWD_STATE
    if _CROWD["busy"] or time.time() - (st.get("t") or 0) < T.CROWD_TTL:
        return
    _CROWD["busy"] = True
    def run():
        try:
            T.refresh_crowd()
        except Exception as e:
            st["reason"] = str(e)[:120]
            st["t"] = time.time()
        finally:
            _CROWD["busy"] = False
    threading.Thread(target=run, daemon=True).start()


class handler(T.Handler):
    def _fix_path(self):
        """vercel.json이 붙인 __p를 빼고 원래 주소로 맞춤.
        Vercel은 (1) /api/index?__p=/원래주소 로 주거나 (2) 원래 주소 뒤에 ?__p=... 를 덧붙여 줄 수 있어 둘 다 처리"""
        u = urlsplit(self.path)
        q = parse_qs(u.query, keep_blank_values=True)
        p = q.pop("__p", [None])[0]
        if p is not None:
            q.pop("path", None)   # vercel.json의 :path* 값을 Vercel이 ?path=... 로 덧붙임 → 함께 뺌
        path = u.path or "/"
        if path.rstrip("/") in ("/api/index", "/api/index.py") or path == "":
            path = p or "/"
        if not path.startswith("/"):
            path = "/" + path
        rest = urlencode(q, doseq=True)
        self.path = quote(path, safe="/%:@&=+$,;~-._") + ("?" + rest if rest else "")

    def _prep(self):
        self._fix_path()
        _engine()
        _crowd_tick()

    def do_GET(self):
        self._prep()
        return super().do_GET()

    def do_HEAD(self):
        self._prep()
        return super().do_HEAD()

    def do_POST(self):
        self._prep()
        return super().do_POST()
