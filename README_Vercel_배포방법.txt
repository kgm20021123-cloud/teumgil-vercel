틈길 v9.7.9 - Vercel 예비 서버 배포 방법
==========================================

[이 폴더에 들어 있는 것]
  api/index.py      Vercel이 요청마다 부르는 입구 (app.py를 그대로 사용)
  vercel.json       주소 연결 규칙, 함수 설정(최대 60초, 메모리 2GB)
  requirements.txt  비어 있음 (파이썬 기본 기능만 사용)
  app.py, walk_engine3.py, hansung_walkability_prototype_v9.7.9.html  (Render용과 같은 파일)

[직접 복사해 넣을 것]  ※ 바탕화면 v9.7.8_vercel 폴더에서 그대로 복사 (v9.7.9에서 바뀐 것 없음)
  data/walk_graph_v10_2.json.gz     → 이 폴더 안 data/ 에
  public/ 폴더를 만들고 그 안에:
     voice/ 폴더 통째로 (워킹부기 음성)
     manifest.json, sw.js, favicon.ico
     icon-180.png, icon-192.png, icon-512.png
     bugi.png, bugi_anim.webp, bugi_maint.webp

  최종 모양
    v9.7.9_vercel/
      api/index.py
      data/walk_graph_v10_2.json.gz
      public/voice/...  public/icon-192.png ...
      app.py  walk_engine3.py  hansung_walkability_prototype_v9.7.9.html
      vercel.json  requirements.txt

  ※ config.json(키 파일)은 넣지 말 것. 키는 Vercel 환경변수로만.

[이미 teumgil-vercel 저장소가 있다면 (v9.7.8에서 업데이트)]
  저장소에서 hansung_walkability_prototype_v9.7.8.html 을 지우고, 아래 파일만 덮어 올리면 됨
     app.py, walk_engine3.py, hansung_walkability_prototype_v9.7.9.html, vercel.json, api/index.py
  data/, public/ 은 그대로 둠

[처음 올릴 때]
  1. GitHub에 새 저장소(예: teumgil-vercel, Private)를 만들고 위 폴더 내용을 올림
  2. vercel.com 로그인 → Add New → Project → 그 저장소 Import
     Framework Preset: Other / Root Directory: 그대로 / Build 설정: 건드리지 않음
  3. Environment Variables에 Render와 같은 값 입력 (값은 Render → Environment에서 복사)
       KAKAO_JS_KEY, KAKAO_REST_KEY, DATA_GO_KR_KEY, SEOUL_OPEN_KEY, TOUR_API_KEY,
       GUIDE_SHEET_URL, GUIDE_SHEET_SECRET, MAINT_KEY
       SITE_LABEL=Vercel   (화면에 'Vercel 버전' 표시, 지침 기록에도 이 이름으로 남음)
       (필요할 때만) MAINTENANCE=1, BOMB_MODE=0
  4. Deploy → 주소(예: https://teumgil-vercel.vercel.app) 확인

[꼭 할 것]
  - 카카오 개발자 콘솔 → 내 애플리케이션 → 플랫폼 → Web 사이트 도메인에
    새 Vercel 주소를 추가해야 지도가 뜸 (안 하면 지도 자리가 빈 화면)

[Render와 다른 점]
  - 잠들지 않음. 다만 한동안 요청이 없다가 처음 들어오면 보행 네트워크를 불러오느라
    2~5초 정도 걸림 (Render 무료는 50초 이상)
  - 실시간 혼잡도는 상주 프로그램 대신, 요청이 올 때 10분이 지났으면 뒤에서 새로 받음
  - 지침 기록(구글 시트)은 대부분 남지만, 요청 직후 서버가 멈추면 가끔 빠질 수 있음
  - Vercel 무료(Hobby)는 비상업 용도만 허용 → 학교 과제·시연은 해당 없음
