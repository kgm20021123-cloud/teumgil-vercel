// 틈길 서비스 워커 (v9.2) - 안드로이드·PC 크롬 '앱 설치'용
// 캐시하지 않고 항상 서버에서 최신 파일을 받음 (수정 사항이 바로 반영되도록)
self.addEventListener('install', e => self.skipWaiting());
self.addEventListener('activate', e => e.waitUntil(self.clients.claim()));
self.addEventListener('fetch', e => {
  if (e.request.method !== 'GET') return;
  e.respondWith(fetch(e.request).catch(() => new Response(
    '<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><body style="font-family:sans-serif;padding:40px 20px;text-align:center"><h2>틈길</h2><p>인터넷 연결을 확인한 뒤 다시 열어 주세요.</p></body>',
    {headers: {'Content-Type': 'text/html; charset=utf-8'}})));
});
