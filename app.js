'use strict';
(() => {
const $ = id => document.getElementById(id);
const EN_LIGNE = document.documentElement.dataset.mode === 'ligne';
const TR = window.TRACES, DIR = window.DIRECTIONS, PREUVES = window.PREUVES, CONNU = window.CONNU, PISTES = window.PISTES;
const calme = matchMedia('(prefers-reduced-motion:reduce)').matches;
const ARRET = TR.known[TR.known.length - 1], CLUB = [7.8185512, 48.5771211];
const DEPART = 285;                       // 4 h 45
const COUL = { sure: '#6ea3ff', i: '#ffa259', t: '#dba2ff', g: '#cbd5e8' };
const STATUTS = { todo: 'À vérifier', doing: 'En cours', clear: 'Rien trouvé', clue: 'Indice trouvé' };
const TRAIN = 393;                        // premier départ, 6 h 33
const VOITURE = 600, RAIL = 1000;         // m/min

/* ---------- géométrie ---------- */
const RAD = Math.PI / 180, MX = 111320 * Math.cos(48.574 * RAD), MY = 111200;
const dist = (a, b) => Math.hypot((b[0] - a[0]) * MX, (b[1] - a[1]) * MY);
const cumul = l => l.reduce((c, p, k) => (c.push(k ? c[k - 1] + dist(l[k - 1], p) : 0), c), []);
function couper(l, c, d) {                // début de la ligne, jusqu'à d mètres
  if (d <= 0) return [l[0]];
  const out = [l[0]];
  for (let k = 1; k < l.length; k++) {
    if (c[k] <= d) { out.push(l[k]); continue; }
    const f = (d - c[k - 1]) / (c[k] - c[k - 1] || 1);
    out.push([l[k - 1][0] + (l[k][0] - l[k - 1][0]) * f, l[k - 1][1] + (l[k][1] - l[k - 1][1]) * f]);
    break;
  }
  return out;
}
const heure = m => { m = Math.round(m); return `${Math.floor(m / 60)}\u00a0h\u00a0${String(m % 60).padStart(2, '0')}`; };
const metres = m => m < 1000 ? `${Math.round(m / 10) * 10}\u00a0m` : `${(m / 1000).toFixed(1).replace('.', ',')}\u00a0km`;

for (const p of [CONNU, ...PISTES]) {
  for (const k of ['pour', 'contre', 'verifier']) p[k] = p[k].replace(/(\d) h(?: (\d\d))?/g, (_, h, m) => `${h}\u00a0h${m ? '\u00a0' + m : ''}`);
  p.c = COUL[p.preuve];
  if (!p.trace) continue;
  p.l = TR[p.trace]; p.cu = cumul(p.l); p.L = p.cu[p.cu.length - 1];
  if (p.suite) { p.l2 = TR[p.suite]; p.cu2 = cumul(p.l2); p.L2 = p.cu2[p.cu2.length - 1]; }
  p.fin = (p.l2 || p.l).at(-1);
}
const LIEUX = PISTES.filter(p => p.l);

/* ---------- caméras ---------- */
const CAMS = window.CAMERAS;
const NIVEAUX = { presse: 'Citées par la presse', sure: 'Recensées', probable: 'À confirmer' };
const STATUTS_CAM = { todo: 'À demander', doing: 'Demandée', clear: 'Rien trouvé', clue: 'Indice trouvé', lost: 'Images effacées' };
const PRES = 60;                          // une caméra compte pour un trajet à moins de 60 m
function proche(l, cu, q) {               // distance à la ligne, et position le long de la ligne
  let best = [1e9, 0];
  for (let k = 1; k < l.length; k++) {
    const ax = l[k - 1][0] * MX, ay = l[k - 1][1] * MY, bx = l[k][0] * MX - ax, by = l[k][1] * MY - ay, n = bx * bx + by * by || 1;
    const f = Math.min(1, Math.max(0, ((q[0] * MX - ax) * bx + (q[1] * MY - ay) * by) / n));
    const d = Math.hypot(ax + f * bx - q[0] * MX, ay + f * by - q[1] * MY);
    if (d < best[0]) best = [d, cu[k - 1] + f * (cu[k] - cu[k - 1])];
  }
  return best;
}
for (const c of CAMS) {
  c.d = dist(ARRET, c.ll);
  c.sur = [CONNU, ...LIEUX].filter(p => !p.symbolique).map(p => { const [d, le] = proche(p.l, p.cu, c.ll); return { p, d, le }; }).filter(x => x.d <= PRES);
}
CAMS.sort((a, b) => a.d - b.d);
// Créneau de passage, entre 3 et 5 km/h, pour les trajets à pied qui longent la caméra.
function creneau(c) {
  const h = c.sur.flatMap(({ p, le }) => p === CONNU ? [280 + le / p.L * 5] : p.mode === 'voiture' ? [] : [DEPART + le / (5000 / 60), DEPART + le / 50]);
  return h.length ? [Math.floor(Math.min(...h)), Math.ceil(Math.max(...h))] : null;
}

/* ---------- état ---------- */
// sel : scénario affiché. cam : caméra ouverte par-dessus, le scénario reste sélectionné dessous.
let sel = null, cam = null, dir = null, onglet = 'p', survol = null, camsOn = true, filtreCam = 'trajet', cherche = '', camsOuvertes = false, noteOuverte = false;
let t = DEPART, lecture = false, kmh = 4, suivi = {}, tPrec = 0, garde = 0;
const petit = () => matchMedia('(max-width:820px)').matches;
const vm = () => kmh * 1000 / 60;
const vit = p => p.mode === 'voiture' ? VOITURE : vm();
const arrivee = p => p.symbolique || !p.l ? null : p.mode === 'train' ? TRAIN : DEPART + p.L / vit(p);
const eta = p => { const a = arrivee(p); return a === null ? '?' : p.mode === 'train' ? `dès ${heure(a)}` : heure(a); };
const statut = p => suivi[p.id]?.statut || 'todo';
const courant = () => cam || sel;
const parId = id => [CONNU, ...PISTES].find(p => p.id === id);
const camId = id => CAMS.find(c => c.id === id);
const base = () => dir ? LIEUX.filter(p => p.dir === dir) : LIEUX;
const visibles = () => sel ? (sel === CONNU || !sel.l ? [] : [sel]) : cam ? cam.sur.map(x => x.p).filter(p => p !== CONNU) : base();
const suite = () => cam ? listeCams() : [CONNU, ...DIR.flatMap(d => PISTES.filter(p => p.dir === d.id && (!dir || d.id === dir)))];
function bornes() {
  if (sel === CONNU) return [220, DEPART];
  if (sel?.mode === 'train') return [DEPART, TRAIN + 2];
  if (sel && !sel.l) return [DEPART, DEPART];
  const v = visibles().filter(p => p.mode !== 'train');
  return v.length ? [DEPART, Math.max(...v.map(p => DEPART + p.L / vit(p)))] : [DEPART, DEPART];
}
function parcours(p, h) {                 // partie déjà parcourue à l'heure h
  if (p === CONNU) return couper(p.l, p.cu, (h - 280) / 5 * p.L);
  const l = couper(p.l, p.cu, (h - DEPART) * vit(p));
  return p.l2 && h > TRAIN ? l.concat(couper(p.l2, p.cu2, (h - TRAIN) * RAIL)) : l;
}
const heureA = (p, le) => p === CONNU ? 280 + le / p.L * 5 : DEPART + le / vit(p);
const camsDe = p => CAMS.map(c => ({ c, x: c.sur.find(x => x.p === p) })).filter(o => o.x).map(o => ({ c: o.c, le: o.x.le })).sort((a, b) => a.le - b.le);

/* ---------- carte ---------- */
// L'orthophoto IGN s'arrête à l'est de Kehl. Au-delà, on la rend transparente, avec un bord fondu.
const BORD = [[7.8275, 48.560], [7.83015, 48.590]];
const lonTuile = (x, z) => x / 2 ** z * 360 - 180;
const latTuile = (y, z) => Math.atan(Math.sinh(Math.PI * (1 - 2 * y / 2 ** z))) / RAD;
const bordA = lat => BORD[0][0] + (lat - BORD[0][1]) / (BORD[1][1] - BORD[0][1]) * (BORD[1][0] - BORD[0][0]) - 0.0002;
// En local, le serveur garde les photos sur le disque. En ligne, elles viennent directement de l'IGN.
async function photo(z, x, y, signal) {
  const url = EN_LIGNE ? 'https://data.geopf.fr/wmts?SERVICE=WMTS&REQUEST=GetTile&VERSION=1.0.0&LAYER=ORTHOIMAGERY.ORTHOPHOTOS&STYLE=normal&FORMAT=image/jpeg&TILEMATRIXSET=PM&TILEMATRIX=' + z + '&TILEROW=' + y + '&TILECOL=' + x : `/ign/${z}/${x}/${y}`;
  for (let essai = 0; ; essai++) {
    try { const r = await fetch(url, { signal }); if (r.ok) return r; throw new Error('Image indisponible'); }
    catch (e) { if (signal.aborted || !EN_LIGNE || essai === 2) throw e; await new Promise(ok => setTimeout(ok, 400 * (essai + 1))); }
  }
}
maplibregl.addProtocol('ign', async (req, ctrl) => {
  const [z, x, y] = req.url.replace('ign://', '').split('/').map(Number);
  const r = await photo(z, x, y, ctrl.signal);
  const o = lonTuile(x, z), e = lonTuile(x + 1, z), h = bordA(latTuile(y, z)), b = bordA(latTuile(y + 1, z));
  if (e < Math.min(h, b) - 0.0006) return { data: await r.arrayBuffer() };
  const cv = document.createElement('canvas'); cv.width = cv.height = 256;
  const g = cv.getContext('2d'), px = lon => (lon - o) / (e - o) * 256;
  g.drawImage(await createImageBitmap(await r.blob()), 0, 0);
  // Le dégradé est perpendiculaire au bord : on incline le repère le long de celui-ci.
  const fondu = 0.0006 / (e - o) * 256;
  g.globalCompositeOperation = 'destination-out';
  g.setTransform(1, 0, (px(b) - px(h)) / 256, 1, px(h), 0);
  const gr = g.createLinearGradient(-fondu, 0, 0, 0);
  gr.addColorStop(0, 'rgba(0,0,0,0)'); gr.addColorStop(1, '#000');
  g.fillStyle = gr; g.fillRect(-fondu, -1, 1e5, 258);
  const png = await new Promise(ok => cv.toBlob(ok, 'image/png'));
  return { data: await png.arrayBuffer() };
});
const ESRI = 'https://server.arcgisonline.com/ArcGIS/rest/services/';
const vide = { type: 'FeatureCollection', features: [] };
const ligneMap = (id, source, paint, cap = 'round') => ({ id, type: 'line', source, layout: { 'line-cap': cap, 'line-join': 'round' }, paint });
const map = new maplibregl.Map({
  container: 'map', attributionControl: false, dragRotate: false, pitchWithRotate: false, touchPitch: false, keyboard: false,
  center: [7.8145, 48.5735], zoom: 14.6, minZoom: 13, maxZoom: 19, maxBounds: [[7.74, 48.5555], [7.89, 48.597]],
  style: { version: 8, sources: {
    esri: { type: 'raster', tiles: [ESRI + 'World_Imagery/MapServer/tile/{z}/{y}/{x}'], tileSize: 256, maxzoom: 19, bounds: [7.822, 48.52, 7.92, 48.63], attribution: 'Bord est : Esri, Maxar' },
    ign: { type: 'raster', tiles: ['ign://{z}/{x}/{y}'], tileSize: 256, maxzoom: 19, attribution: 'Photo aérienne © <a href="https://geoservices.ign.fr/bdortho">IGN</a>' },
    rues: { type: 'raster', tiles: [ESRI + 'Reference/World_Transportation/MapServer/tile/{z}/{y}/{x}'], tileSize: 256, maxzoom: 19 },
    cams: { type: 'geojson', data: vide }, cercle: { type: 'geojson', data: vide }, traces: { type: 'geojson', data: vide }, faits: { type: 'geojson', data: vide },
    connu: { type: 'geojson', data: { type: 'Feature', properties: {}, geometry: { type: 'LineString', coordinates: CONNU.l } }, attribution: 'Tracés © <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a>' }
  }, layers: [
    { id: 'fond', type: 'background', paint: { 'background-color': '#2a3431' } },
    { id: 'esri', type: 'raster', source: 'esri', paint: { 'raster-saturation': -0.35, 'raster-brightness-min': 0.08, 'raster-fade-duration': 0 } },
    { id: 'ign', type: 'raster', source: 'ign', paint: { 'raster-fade-duration': 120 } },
    { id: 'rues', type: 'raster', source: 'rues', layout: { visibility: 'none' } },
    ligneMap('cercle', 'cercle', { 'line-color': '#fff', 'line-width': 1.5, 'line-opacity': .75 }),
    ligneMap('traces-o', 'traces', { 'line-color': '#0b0f1a', 'line-width': 7, 'line-opacity': ['*', ['get', 'op'], .6] }),
    { ...ligneMap('traces', 'traces', { 'line-color': ['get', 'c'], 'line-width': ['get', 'w'], 'line-opacity': ['get', 'op'], 'line-dasharray': [1.7, 1] }, 'butt') },
    ligneMap('connu-o', 'connu', { 'line-color': '#fff', 'line-width': 9 }),
    ligneMap('connu', 'connu', { 'line-color': '#3572ff', 'line-width': 5.5 }),
    ligneMap('faits-o', 'faits', { 'line-color': '#0b0f1a', 'line-width': 9, 'line-opacity': .85 }),
    ligneMap('faits', 'faits', { 'line-color': ['get', 'c'], 'line-width': 5 }),
    ligneMap('touche', 'traces', { 'line-color': '#000', 'line-width': 20, 'line-opacity': 0 }),
    { id: 'cams', type: 'symbol', source: 'cams', layout: { 'icon-image': ['get', 'ico'], 'icon-allow-overlap': true, 'icon-ignore-placement': true, 'symbol-sort-key': ['get', 'tri'],
      'icon-size': ['interpolate', ['linear'], ['zoom'], 13, ['*', .5, ['get', 'k']], 14.6, ['*', .62, ['get', 'k']], 16.5, ['get', 'k']] }, paint: { 'icon-opacity': ['get', 'op'] } }
  ] }
});
map.touchZoomRotate.disableRotation();
map.addControl(new maplibregl.AttributionControl({ compact: false }), 'bottom-right');
map.addControl(new maplibregl.ScaleControl({ maxWidth: 110 }), 'bottom-left');
window.carte = map;

let echecs = 0, pret = false;
const alerter = x => { $('alerte').hidden = false; $('alerte').textContent = x; };
map.on('error', e => {
  if (e.sourceId !== 'ign' && e.sourceId !== 'esri') { console.error(e.error); return; }
  if (++echecs >= 3) alerter('Des images de la carte ne se chargent pas. Vérifiez la connexion internet, puis rechargez la page.');
});

// Bleu plein : caméra recensée. Jaune : citée par la presse. Sombre : à confirmer.
function icones() {
  const fond = { presse: '#ffd257', sure: '#3572ff', probable: '#0b0f1a' }, coin = { doing: ['#3572ff', '…', '#fff'], clear: ['#4cd98d', '✓', '#0b0f1a'], clue: ['#ffd257', '!', '#0b0f1a'], lost: ['#ff8080', '×', '#0b0f1a'] };
  for (const n in fond) for (const s of ['todo', ...Object.keys(coin)]) {
    const cv = document.createElement('canvas'); cv.width = cv.height = 64; const g = cv.getContext('2d');
    g.beginPath(); g.roundRect(9, 9, 46, 46, 14); g.fillStyle = fond[n]; g.fill(); g.lineWidth = 3.5; g.strokeStyle = n === 'presse' ? '#0b0f1a' : '#fff';
    g.stroke();
    g.fillStyle = n === 'presse' ? '#0b0f1a' : '#fff'; g.beginPath(); g.roundRect(17, 23, 20, 18, 3.5); g.fill(); g.beginPath(); g.moveTo(39, 30); g.lineTo(47, 25); g.lineTo(47, 39); g.lineTo(39, 34); g.fill();
    if (coin[s]) { g.beginPath(); g.arc(51, 13, 12, 0, 7); g.fillStyle = coin[s][0]; g.fill(); g.lineWidth = 2.5; g.strokeStyle = '#fff'; g.stroke(); g.fillStyle = coin[s][2]; g.font = 'bold 18px sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(coin[s][1], 51, 14); }
    map.addImage(n + '-' + s, g.getImageData(0, 0, 64, 64), { pixelRatio: 2 });
  }
}
// Un scénario ouvert met en avant les caméras de son trajet ; les autres restent visibles, en petit.
function majCams() {
  if (!map.hasImage('sure-todo') || !map.getSource('cams')) return;
  const cible = sel ? c => c.sur.some(x => x.p === sel) : dir ? c => c.sur.some(x => x.p.dir === dir) : null;
  map.getSource('cams').setData({ type: 'FeatureCollection', features: CAMS.filter(c => camsOn || c === cam).map(c => {
    const fort = c === cam || (cible ? cible(c) : onglet === 'c');
    return { type: 'Feature', geometry: { type: 'Point', coordinates: c.ll }, properties: { id: c.id, ico: c.niveau + '-' + statut(c), tri: { probable: 0, sure: 1, presse: 2 }[c.niveau] + (fort ? 3 : 0), op: fort || !cible ? 1 : .45, k: fort ? 1 : cible ? .6 : .78 } };
  }) });
}
const force = p => p === survol || p === sel ? 1 : sel ? .38 : cam ? (cam.sur.some(x => x.p === p) ? 1 : .22) : onglet === 'c' ? .5 : .95;
function majTraces() {
  if (!map.getSource('traces')) return;
  const fort = p => p === sel || p === survol;
  map.getSource('traces').setData({ type: 'FeatureCollection', features: [...base()].concat(sel?.l && sel !== CONNU && !base().includes(sel) ? sel : []).sort((a, b) => fort(a) - fort(b))
    .map(p => ({ type: 'Feature', properties: { id: p.id, c: p.c, op: force(p), w: fort(p) ? 4.5 : 3.2 }, geometry: { type: 'LineString', coordinates: p.l2 ? p.l.concat(p.l2) : p.l } })) });
}

/* ---------- étiquettes ---------- */
const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const pts = [];
function point(o) {
  const e = document.createElement('div');
  e.className = 'pt ' + (o.cls || ''); e.style.setProperty('--c', o.c || '#fff');
  e.innerHTML = '<i></i>' + (o.html !== undefined ? `<span>${o.html}</span>` : '');
  $('etiquettes').append(e);
  const q = { ...o, e, s: e.querySelector('span') }; pts.push(q); return q;
}
const pArret = point({ ll: ARRET, cls: 'last', c: '#3572ff', html: 'Dernière image <b>4&nbsp;h&nbsp;45</b>', prio: 0 });
const pLu = point({ ll: ARRET, cls: 'lu', c: '#3572ff' });
const pClub = point({ ll: CLUB, cls: 'last club', c: '#3572ff', html: 'Gold Club', prio: 1 });
for (const p of LIEUX) {
  p.pt = point({ ll: p.fin, p, c: p.c, cls: p.symbolique ? 'sym' : '', html: p.court, prio: 2 });
  p.pt.e.onclick = () => ouvrir(p); p.pt.e.onmouseenter = () => survoler(p); p.pt.e.onmouseleave = () => survoler(null);
}
for (const [nom, lon, lat, eau] of [['Le Rhin', 7.8026, 48.5712, 1], ['Kinzig', 7.8238, 48.5790, 1], ['Centre-ville', 7.8118, 48.5728], ['Strasbourg', 7.7965, 48.5738]])
  point({ ll: [lon, lat], cls: 'ctx' + (eau ? ' eau' : ''), html: nom, prio: 3, ctx: true });
const pCam = point({ ll: ARRET, cls: 'cam', html: '', prio: 0 });
function montrerCam(c) { pCam.cam = c || cam; pCam.e.classList.toggle('ouverte', !!pCam.cam && pCam.cam === cam); if (pCam.cam) { pCam.ll = pCam.cam.ll; pCam.s.innerHTML = esc(pCam.cam.nom); pCam.s.hidden = pCam.cam.type === 'nightclub'; } }
pClub.e.onclick = () => ouvrirCam(CAMS.find(c => c.type === 'nightclub'));
pArret.e.onclick = () => ouvrir(CONNU);

function survoler(p) {
  if (survol === p) return;
  survol = p; for (const q of LIEUX) q.pt.e.classList.toggle('hov', q === p); majTraces();
}
const sousSouris = pt => { const f = map.queryRenderedFeatures(pt, { layers: ['cams', 'touche'] }); return f.find(x => x.layer.id === 'cams') || f[0]; };
map.on('mousemove', e => {
  if (!map.getLayer('cams')) return;
  const f = sousSouris(e.point), c = f?.layer.id === 'cams' ? camId(f.properties.id) : null, p = f && !c ? parId(f.properties.id) : null;
  map.getCanvas().style.cursor = f ? 'pointer' : ''; survoler(p);
  if (pCam.cam !== (c || cam)) { montrerCam(c); poser(); }
});
map.on('mouseout', () => { survoler(null); if (pCam.cam !== cam) { montrerCam(null); poser(); } });
map.on('click', e => { const f = sousSouris(e.point); if (f) f.layer.id === 'cams' ? ouvrirCam(camId(f.properties.id)) : ouvrir(parId(f.properties.id)); });

function poser() {
  const z = $('zone').getBoundingClientRect(), W = z.width, H = z.height, b = base();
  const pris = ['panneau', 'kpis', 'outils', 'fiche', 'temps'].map(id => $(id).getBoundingClientRect()).map(r => ({ x: r.left - z.left, y: r.top - z.top, w: r.width, h: r.height }));
  for (const q of pts) {
    q.on = q.p ? b.includes(q.p) || q.p === sel : q === pCam ? !!pCam.cam : true;
    q.e.hidden = !q.on; q.xy = map.project(q.ll);
    if (q.p) { q.pale = q.p !== sel && force(q.p) < .9; q.e.classList.toggle('pale', q.pale); q.e.classList.toggle('sel', q.p === sel); }
    if (q.on && !q.ctx && q !== pLu && !q.pale) pris.push({ x: q.xy.x - 9, y: q.xy.y - 9, w: 18, h: 18, q });
  }
  const libre = (r, q) => r.x > 4 && r.y > 4 && r.x + r.w < W - 4 && r.y + r.h < H - 4 &&
    !pris.some(o => o.q !== q && !(o.q && q.prio === 0) && r.x < o.x + o.w + 4 && o.x < r.x + r.w + 4 && r.y < o.y + o.h + 4 && o.y < r.y + r.h + 4);
  for (const q of [...pts].sort((a, b) => (a.p === sel ? .5 : a.prio ?? 9) - (b.p === sel ? .5 : b.prio ?? 9))) {
    if (!q.on || !q.s) continue;
    const w = q.s.offsetWidth, h = q.s.offsetHeight, { x, y } = q.xy;
    const essais = q.ctx ? [[-w / 2, -h / 2]] : [[15, -h / 2], [-w - 15, -h / 2], [-w / 2, -h - 14], [-w / 2, 14], [10, 10], [10, -h - 10], [-w - 10, 10], [-w - 10, -h - 10], [-w / 2, 38], [-w / 2, -h - 38]];
    const ok = essais.find(([a, b]) => libre({ x: x + a, y: y + b, w, h }, q)), [a, b] = ok || essais[0];
    q.e.classList.toggle('cache', !ok);
    q.s.style.left = a + 'px'; q.s.style.top = b + 'px';
    if (ok && !q.pale) pris.push({ x: x + a, y: y + b, w, h });
  }
  suivreCarte();
}
function suivreCarte() { for (const q of pts) if (q.on !== false) { const { x, y } = map.project(q.ll); q.e.style.transform = `translate(${x}px,${y}px)`; } }
map.on('move', suivreCarte); map.on('moveend', poser); map.on('resize', poser);

/* ---------- temps ---------- */
let passages = [];
function phrase() {
  if (sel === CONNU) return t < 280 ? 'Devant le club' : t < DEPART ? 'Part seul, à pied' : 'Dernière image';
  if (sel && !sel.l) return 'Lieu inconnu';
  if (sel?.symbolique) return 'Heure réelle inconnue';
  if (!sel && cam && !visibles().length) return 'Aucun scénario ne passe ici';
  if (t <= DEPART) return 'Dernière image';
  if (!sel) return `${metres((t - DEPART) * vm())} de marche au plus`;
  if (sel.mode === 'train' && t >= DEPART + sel.L / vm()) return t < TRAIN ? 'Attente à la gare' : 'Dans le train ?';
  if (t >= bornes()[1] - .01) return 'Arrivée estimée';
  const [a, b] = bornes(), c = passages.find(o => Math.abs(o.h - t) < (b - a) * .035);
  return c ? `Passerait près de ${c.c.nom}` : sel.mode === 'voiture' ? 'En voiture' : 'À pied';
}
function dessiner() {
  const [a, b] = bornes(); t = Math.min(b, Math.max(a, t));
  $('h').textContent = sel && (!sel.l || sel.symbolique) ? '?' : heure(t);
  $('hs').textContent = phrase();
  $('t').value = t; $('t').setAttribute('aria-valuetext', heure(t)); $('t').style.setProperty('--p', b > a ? (t - a) / (b - a) * 100 + '%' : '0%');
  if (map.getSource('faits')) {
    const enCours = sel === CONNU ? [CONNU] : visibles();
    map.getSource('faits').setData({ type: 'FeatureCollection', features: enCours.map(p => [p, parcours(p, t)]).filter(x => x[1].length > 1).map(([p, l]) => ({ type: 'Feature', properties: { c: p.c }, geometry: { type: 'LineString', coordinates: l } })) });
    const r = !sel && t > DEPART ? (t - DEPART) * vm() : 0;
    map.getSource('cercle').setData(r ? { type: 'Feature', properties: {}, geometry: { type: 'LineString', coordinates: Array.from({ length: 97 }, (_, k) => [ARRET[0] + Math.cos(k / 48 * Math.PI) * r / MX, ARRET[1] + Math.sin(k / 48 * Math.PI) * r / MY]) } } : vide);
  }
  pLu.e.style.visibility = sel?.l ? '' : 'hidden';
  if (sel?.l) pLu.ll = parcours(sel, t).at(-1);
  suivreCarte();
}
const S = d => `<svg viewBox="0 0 24 24">${d}</svg>`;
const ICO = { lire: S('<path d="M7 4.5v15l12.500-7.500z"/>'), pause: S('<path d="M6 5h4v14H6zM14 5h4v14h-4z"/>'), x: S('<path d="m6 6 12 12M18 6 6 18"/>'), g: S('<path d="m14.500 6-6 6 6 6"/>'), d: S('<path d="m9.500 6 6 6-6 6"/>'),
  clear: S('<path d="m5 12.500 4.500 4.500L19 7.500"/>'), clue: S('<path d="M12 5v8M12 18.500v.1"/>'), doing: S('<path d="M12 6v6.500l4 2"/>'), lost: S('<path d="m7 7 10 10M17 7 7 17"/>'), moins: S('<path d="M6 12h12"/>'), plus: S('<path d="M12 6v12M6 12h12"/>'), oeil: S('<circle cx="11" cy="11" r="6"/><path d="m20 20-4.500-4.500"/>'), lieu: S('<path d="M12 21s-6.500-6-6.500-11a6.500 6.500 0 0 1 13 0c0 5-6.500 11-6.500 11z"/>'), info: S('<path d="M12 11v7M12 6.500v.1"/>') };
function jouer(on) {
  const [a, b] = bornes(); if (on && a === b) on = false;
  if (on && t >= b - .01) t = a;
  lecture = on; tPrec = 0;
  $('lire').innerHTML = (on ? ICO.pause : ICO.lire) + `<span>${on ? 'Pause' : 'Lancer'}</span>`; $('lire').setAttribute('aria-label', on ? 'Mettre en pause' : 'Lancer le trajet');
  $('lire').disabled = a === b;
  if (on) requestAnimationFrame(image);
}
function image(n) {
  if (!lecture) return;
  const [a, b] = bornes();
  if (tPrec) t += Math.min(1000, n - tPrec) / 1000 * (b - a) / (sel ? 5 : 9);
  tPrec = n; dessiner();
  if (t >= b) jouer(false); else requestAnimationFrame(image);
}
function reglerTemps() {
  const [a, b] = bornes(); $('t').min = a; $('t').max = b; $('t').disabled = a === b; $('t0').textContent = heure(a); $('t1').textContent = a === b ? '' : heure(b);
  passages = sel?.l && !sel.symbolique ? camsDe(sel).map(o => ({ c: o.c, h: heureA(sel, o.le) })) : [];
  $('reperes').innerHTML = passages.map(o => `<i style="left:${((o.h - a) / (b - a) * 100).toFixed(1)}%"></i>`).join('');
}

/* ---------- cadrage ---------- */
function marges() {
  if (petit()) return { top: 30, bottom: 26, left: 34, right: 64 };
  const r = id => $(id).getBoundingClientRect();
  return { top: Math.max(56, r('kpis').bottom + 34), bottom: innerHeight - r('temps').top + 34, left: r('panneau').right + 48, right: innerWidth - r('outils').left + 40 };
}
function cadrer(duree = 650) {
  const m = marges(), d = calme ? 0 : duree;
  if (cam) return map.easeTo({ center: cam.ll, zoom: Math.max(16.6, Math.min(17.6, map.getZoom())), offset: [(m.left - m.right) / 2, (m.top - m.bottom) / 2], duration: d });
  const b = new maplibregl.LngLatBounds(); b.extend(ARRET); b.extend(CLUB);
  for (const p of sel === CONNU ? [CONNU] : sel && !sel.l ? LIEUX : visibles()) for (const q of p.l.concat(p.l2 || [])) b.extend(q);
  map.fitBounds(b, { padding: m, maxZoom: 17.6, duration: d });
}

/* ---------- liste ---------- */
const pionStatut = s => s === 'todo' ? '' : `<i class="pion ${s}">${ICO[s]}</i>`;
const rang = p => `<button class="rang" data-id="${p.id}" style="--c:${p.c}"><i class="pion"></i><b title="${esc(p.nom)}">${esc(p.nom)}</b><em>${p === CONNU ? '' : eta(p)}</em>${pionStatut(statut(p))}</button>`;
const rangCam = (c, sous, h) => `<button class="rang" data-cam="${c.id}"><i class="ic ${c.niveau}"></i><span><b title="${esc(c.nom)}">${esc(c.nom)}</b><small>${sous || c.genre}${c.nuit ? ', <span class="nuit">ouvert à 4 h 45</span>' : ''}</small></span><em>${h || metres(c.d)}</em>${pionStatut(statut(c))}</button>`;
const kehl = c => c.niveau !== 'probable' && c.ll[0] > 7.8012;
const SUR = CAMS.filter(c => c.sur.length);
const plat = s => s.normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase();
const listeCams = () => { const q = plat(cherche.trim()); return Object.keys(NIVEAUX).flatMap(n => (q || filtreCam === 'tout' ? CAMS : SUR).filter(c => c.niveau === n && (!q || plat(`${c.nom} ${c.genre} ${c.adresse || ''}`).includes(q)))); };
function majListe() {
  $('ong-p').setAttribute('aria-pressed', onglet === 'p'); $('ong-c').setAttribute('aria-pressed', onglet === 'c');
  if (onglet === 'p') {
    $('liste').innerHTML = (dir ? '' : `<section class="grp">${rang(CONNU)}</section>`) +
      DIR.filter(d => !dir || d.id === dir).map(d => `<section class="grp"><h2>${d.nom}<span>${d.lieu}</span></h2>${PISTES.filter(p => p.dir === d.id).map(rang).join('')}</section>`).join('');
  } else {
    const l = listeCams();
    $('liste').innerHTML = Object.entries(NIVEAUX).map(([n, nom]) => { const x = l.filter(c => c.niveau === n); return x.length ? `<section class="grp"><h2>${nom}<span>${x.length}</span></h2>${x.map(c => rangCam(c)).join('')}</section>` : ''; }).join('') || `<p class="vide">Aucune caméra ne correspond à « ${esc(cherche)} ».</p>`;
  }
  const faits = PISTES.filter(p => ['clear', 'clue'].includes(statut(p))).length;
  $('k-sc').textContent = `${faits} sur ${PISTES.length}`;
  $('k-ca').textContent = `${SUR.filter(c => ['clear', 'clue', 'lost'].includes(statut(c))).length} sur ${SUR.length}`;
  marquer(); majCams();
}
function majFiltres() {
  $('filtres').innerHTML = onglet === 'p'
    ? `<div class="seg" role="group" aria-label="Direction">${[{ id: '', nom: 'Toutes les directions', c: 'Toutes' }, ...DIR.filter(d => d.de !== undefined).map(d => ({ ...d, c: { nord: 'N', est: 'E', sud: 'S', so: 'SO', ouest: 'O' }[d.id] }))].map(d => `<button data-dir="${d.id}" aria-pressed="${(dir || '') === d.id}" aria-label="${d.nom}" title="${d.nom}">${d.c}</button>`).join('')}</div>`
    : `<input id="cherche" type="search" placeholder="Chercher un lieu, une rue" aria-label="Chercher une caméra" value="${esc(cherche)}"><button class="puce" data-f="trajet" aria-pressed="${filtreCam === 'trajet'}">Sur les trajets (${SUR.length})</button><button class="puce" data-f="tout" aria-pressed="${filtreCam === 'tout'}">Toutes (${CAMS.length})</button>`;
}
function marquer(montrer) {
  const bande = petit();
  document.querySelectorAll('#liste .rang').forEach(b => {
    const on = b.dataset.cam ? b.dataset.cam === cam?.id : b.dataset.id === sel?.id;
    b.setAttribute('aria-current', on);
    if (on && montrer) { const L = $('liste'), r = b.getBoundingClientRect(), l = L.getBoundingClientRect();
      if (bande) L.scrollBy({ left: r.left - l.left - (l.width - r.width) / 2, behavior: calme ? 'auto' : 'smooth' });
      else if (r.top < l.top + 34) L.scrollTop += r.top - l.top - 40; else if (r.bottom > l.bottom - 8) L.scrollTop += r.bottom - l.bottom + 14; }
  });
}

/* ---------- actions ---------- */
function rafraichir() { reglerTemps(); majTraces(); majCams(); dessiner(); poser(); cadrer(); marquer(true); }
function changerOnglet(o) { if (onglet === o) return; onglet = o; dir = null; cherche = ''; majFiltres(); majListe(); $('liste').scrollTo(0, 0); }
function ouvrir(p) {
  enregistrerNote(); clearTimeout(garde);
  sel = p; cam = null; survol = null; for (const q of LIEUX) q.pt.e.classList.remove('hov');
  if (dir && p.dir !== dir) dir = null, majFiltres(), majListe();
  if (onglet !== 'p') changerOnglet('p');
  t = calme ? 1e4 : 0; montrerCam(null); jouer(false); fiche(); rafraichir();
  if (!calme && p.l && !p.symbolique) garde = setTimeout(() => sel === p && !cam && jouer(true), 700);
}
function ouvrirCam(c) {
  if (cam === c) return;
  enregistrerNote(); clearTimeout(garde); jouer(false); cam = c; montrerCam(null); fiche(); rafraichir();
}
function fermer() {
  enregistrerNote(); clearTimeout(garde); jouer(false);
  if (cam) cam = null; else sel = null, t = DEPART;
  montrerCam(null); fiche(); rafraichir();
}
function voisin(n) {
  const l = suite(), k = l.indexOf(courant());
  const x = l[k < 0 ? (n > 0 ? 0 : l.length - 1) : (k + n + l.length) % l.length]; if (!x) return;
  cam ? ouvrirCam(x) : ouvrir(x);
}
function allerOnglet(o) { enregistrerNote(); clearTimeout(garde); jouer(false); sel = cam = null; t = DEPART; if (o === 'c') camsOn = true; $('z-cam').setAttribute('aria-pressed', camsOn); changerOnglet(o); montrerCam(null); fiche(); rafraichir(); }

/* ---------- fiche ---------- */
function mesures(p) {
  const m = p === CONNU ? [['Durée', '1 h 05'], ['Distance', metres(p.L)], ['Dernière image', '4 h 45']]
    : !p.l ? [] : p.symbolique ? [['Lieu', 'Non public'], ['Heure', 'Inconnue']]
    : p.mode === 'train' ? [['Jusqu\'à la gare', metres(p.L)], ['Arrivée', heure(DEPART + p.L / vm())], ['1er train', heure(TRAIN)]]
    : [['Distance', metres(p.L)], [p.mode === 'voiture' ? 'En voiture' : 'À pied', `${Math.max(1, Math.round(arrivee(p) - DEPART))} min`], ['Arrivée', eta(p)]];
  return m.map(([a, b]) => `<div><dt>${a}</dt><dd>${b}</dd></div>`).join('');
}
const NOTES_CAM = {
  nightclub: 'Selon France Jeunes (24 décembre), le club a collecté ses images pour la police dès l\'alerte de la famille. Elles le montrent, puis ne le montrent plus.',
  arret: 'Des images le montrent près de cet arrêt. La presse ne dit pas quelle caméra l\'a filmé. Côté allemand, il est tenu pour acquis qu\'il n\'est pas monté dans le tram.',
  tram_stop: 'Selon le père, les images de la CTS n\'ont été visionnées qu\'au bout de quatre jours.',
  prive: 'Le père dit avoir vu des vidéos de concessionnaires, de supermarchés et d\'une station de lavage que la police n\'avait jamais demandées. La presse ne précise pas lesquels.',
  radar: 'Un radar ne photographie que les véhicules en infraction.',
  plaques: 'Cet appareil lit les plaques des véhicules, il ne filme pas les piétons.',
  interieur: 'Caméra à l\'intérieur du bâtiment : elle ne voit la rue que par les vitrines.'
};
const noteCam = c => c.type === 'nightclub' ? NOTES_CAM.nightclub : c.type === 'tram_stop' && c.niveau === 'presse' ? NOTES_CAM.arret : ['car', 'supermarket', 'car_wash'].includes(c.type) ? NOTES_CAM.prive : NOTES_CAM[c.type] || '';
const CERTITUDE = { presse: 'Images signalées dans la presse', sure: 'Caméra recensée dans OpenStreetMap', probable: 'Lieu souvent équipé : aucune caméra confirmée' };
const plage = c => { const k = creneau(c); return k ? (k[0] === k[1] ? heure(k[0]) : `${heure(k[0])} à ${heure(k[1])}`) : null; };
const point3 = (cls, ico, titre, txt) => `<li class="${cls}"><i>${ICO[ico]}</i><div><h3>${titre}</h3><p>${txt}</p></div></li>`;
const barre = titre => `<header class="f-nav"><span>${titre}</span><button class="ib" data-a="prec" aria-label="Précédent" title="Précédent">${ICO.g}</button><button class="ib" data-a="suiv" aria-label="Suivant" title="Suivant">${ICO.d}</button><button class="ib" data-a="fermer" aria-label="Fermer" title="Fermer">${ICO.x}</button></header>`;
const blocSuivi = (p, noms, titre) => `<section class="bloc"><h3>${titre}</h3><div class="choix">${Object.entries(noms).map(([k, v]) => `<button class="puce" data-s="${k}" aria-pressed="${k === statut(p)}">${v}</button>`).join('')}</div>${EN_LIGNE ? '<p class="etat">Vos réponses et vos notes restent sur cet appareil. Personne d\'autre ne les voit.</p>' : ''}<p class="etat" id="etat" role="status">${dateMaj(p)}</p></section>
  <details class="bloc" data-d="note"${noteOuverte || suivi[p.id]?.note ? ' open' : ''}><summary>Notes</summary><textarea id="note" aria-label="Notes" placeholder="Qui a vérifié, quand, ce qui a été vu">${esc(suivi[p.id]?.note || '')}</textarea></details>`;
function ficheScenario(p) {
  const d = DIR.find(x => x.id === p.dir), m = mesures(p), l = p.l && !p.symbolique ? camsDe(p) : [];
  return `${barre(p === CONNU ? 'Point de départ' : d.id === 'aucune' ? d.nom : 'Vers ' + ({ nord: 'le nord', est: 'l\'est', sud: 'le sud', so: 'le sud-ouest', ouest: 'l\'ouest' })[d.id])}
  <h2>${p.nom}</h2><p class="preuve">${p.source}</p>${m ? `<dl class="mes" id="mes">${m}</dl>` : ''}
  <ul class="arg">${point3('pour', 'plus', 'Pour', p.pour)}${point3('contre', 'moins', 'Contre', p.contre)}${point3('av', 'oeil', 'À vérifier', p.verifier)}</ul>
  ${p === CONNU ? '' : blocSuivi(p, STATUTS, 'Où en est la vérification')}
  ${l.length ? `<details class="bloc" data-d="cams"${camsOuvertes ? ' open' : ''}><summary>Caméras sur ce trajet (${l.length})</summary><div class="camsp" id="camsp">${listeCamsp(p, l)}</div></details>` : ''}
  <button class="grand" data-a="copier">Copier la fiche</button>`;
}
const listeCamsp = (p, l) => l.map(({ c, le }) => rangCam(c, c.genre, heure(heureA(p, le)))).join('');
function ficheCam(c) {
  const n = noteCam(c);
  return `${barre('Caméra')}<h2>${esc(c.nom)}</h2><p class="preuve cam"><i class="ic ${c.niveau}"></i>${CERTITUDE[c.niveau]}</p>
  <dl class="mes"><div><dt>Dernière image à</dt><dd>${metres(c.d)}</dd></div><div><dt>Passage possible</dt><dd>${plage(c) || 'Hors trajet'}</dd></div></dl>
  <ul class="arg">${point3('', 'lieu', c.genre, `${c.adresse ? esc(c.adresse) : 'Adresse non relevée'}${c.horaires ? `<br>${esc(c.horaires)}` : ''}${c.nuit ? '<br><span class="nuit">Ouvert à 4 h 45 selon ces horaires</span>' : ''}`)}
  ${n ? point3('', 'info', 'À savoir', n) : ''}${point3('av', 'oeil', 'À demander', `${c.niveau === 'probable' ? 'Y a-t-il une caméra ? ' : ''}Les images de la nuit ont-elles été sauvegardées ? Ont-elles été remises à la police ?`)}</ul>
  ${blocSuivi(c, STATUTS_CAM, 'Où en sont les images')}
  ${c.sur.length ? `<details class="bloc"${c.sur.length < 6 ? ' open' : ''}><summary>Scénarios qui passent à moins de ${PRES} m (${c.sur.length})</summary><div class="puces" style="margin-top:8px">${c.sur.map(x => `<button class="puce" data-piste="${x.p.id}" style="--c:${x.p.c}">${x.p.nom}</button>`).join('')}</div></details>` : ''}<button class="grand" data-a="demande">Copier la demande d'images</button>`;
}
const legCams = () => [['presse', 'Citées par la presse', CAMS.filter(c => c.niveau === 'presse').length], ['sure', 'Recensées', CAMS.filter(c => c.niveau === 'sure').length], ['probable', 'À confirmer', CAMS.filter(c => c.niveau === 'probable').length]].map(([n, x, k]) => `<li><i class="ic ${n}"></i>${x}<em>${k}</em></li>`).join('');
const police = '<div class="bloc mob"><h3>Une information ? La police :</h3><p class="tel"><a href="tel:+33390231305">03 90 23 13 05</a><a href="tel:+49781212820">+49 781 21 2820</a></p><button class="lien" data-a="sources">Sources et limites</button></div>';
function ficheAccueil() {
  if (onglet === 'c') return `<header class="f-nav"><span>Caméras</span></header><h2>Qui a pu le filmer ?</h2>
  <p class="intro">En Allemagne, les images sont en principe effacées après 72 heures. Demandez d'abord si elles ont été sauvegardées, ou déjà remises à la police.</p>
  <ul class="leg">${legCams()}</ul><p class="intro">${CAMS.filter(kehl).length} caméras attestées sont à Kehl, ${CAMS.filter(c => c.niveau !== 'probable' && !kehl(c)).length} côté Strasbourg.</p>${police}`;
  const n = k => PISTES.filter(p => p.preuve === k).length;
  return `<header class="f-nav"><span>Vue d'ensemble</span></header><h2>Où est-il allé après 4 h 45 ?</h2>
  <p class="intro">La dernière image le montre à l'arrêt de tram Hochschule / Läger. ${PISTES.length} scénarios partent de là. Cliquez dans la liste ou sur la carte.</p>
  <ul class="leg"><li style="--c:#3572ff"><i class="tr"></i>Trajet connu<em>1</em></li>${['i', 't', 'g'].map(k => `<li style="--c:${COUL[k]}"><i class="tr pt"></i>${PREUVES[k]}<em>${n(k)}</em></li>`).join('')}</ul>
  <button class="grand fort" data-a="connu">Voir le trajet connu</button>
  <p class="etat bur" style="margin-top:10px">Flèches ↑ ↓ : changer de scénario. Échap : fermer.</p>${police}`;
}
function fiche() {
  $('fiche').style.setProperty('--c', cam ? (cam.niveau === 'presse' ? '#ffd257' : cam.niveau === 'sure' ? '#8db4ff' : '#cbd5e8') : sel ? sel.c : '');
  $('fiche').innerHTML = `<div>${cam ? ficheCam(cam) : sel ? ficheScenario(sel) : ficheAccueil()}</div>`; $('fiche').scrollTop = 0;
}

/* ---------- suivi ---------- */
// En local : fichier suivi.json. En ligne : mémoire du navigateur, propre à chaque appareil.
const CLE = 'refindr-suivi';
const lireSuivi = async () => {
  if (EN_LIGNE) return JSON.parse(localStorage.getItem(CLE) || '{}');
  const r = await fetch('/api/suivi'); if (!r.ok) throw new Error(r.status); return r.json();
};
async function ecrireSuivi(id, st, note) {
  if (EN_LIGNE) { const tout = await lireSuivi(), e = { statut: st, note: note.slice(0, 5000), maj: new Date().toISOString() }; tout[id] = e; localStorage.setItem(CLE, JSON.stringify(tout)); return e; }
  const r = await fetch('/api/suivi', { method: 'PUT', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ id, statut: st, note }) });
  if (!r.ok) throw new Error(r.status); return r.json();
}
const dateMaj = p => suivi[p.id]?.maj ? (EN_LIGNE ? 'Enregistré sur cet appareil le ' : 'Enregistré le ') + new Date(suivi[p.id].maj).toLocaleString('fr-FR', { day: 'numeric', month: 'long', hour: '2-digit', minute: '2-digit' }) : '';
async function enregistrer(p, st, note) {
  const dire = (x, err) => { const e = $('etat'); if (e && courant() === p) { e.textContent = x; e.classList.toggle('err', !!err); } };
  dire('Enregistrement…');
  try {
    suivi[p.id] = await ecrireSuivi(p.id, st, note); dire(dateMaj(p));
    if (courant() === p) document.querySelectorAll('.choix button').forEach(b => b.setAttribute('aria-pressed', b.dataset.s === statut(p)));
    majListe();
  } catch { const x = EN_LIGNE ? 'Non enregistré : ce navigateur refuse de garder les notes.' : 'Non enregistré : le serveur local ne répond pas. Relancez lancer.cmd.'; dire(x, true); if (courant() !== p) alerter(`${p.nom} : ${x}`); }
}
let tn = 0;
function enregistrerNote() {
  clearTimeout(tn); const n = $('note'), p = courant(); if (!n || !p || n.value === (suivi[p.id]?.note || '')) return;
  enregistrer(p, statut(p), n.value);
}
async function copier(b, txt, fait) {
  const avant = b.textContent;
  try { await navigator.clipboard.writeText(txt); b.textContent = fait; } catch { b.textContent = 'Copie refusée par le navigateur'; }
  b.disabled = true; setTimeout(() => { b.textContent = avant; b.disabled = false; }, 1600);
}
const texteDemande = c => `Disparition de Luka, Kehl, nuit du 11 au 12 décembre 2026 : images à vérifier

Lieu : ${c.nom} (${c.genre})${c.adresse ? `, ${c.adresse}` : ''}
Coordonnées : ${c.ll[1]}, ${c.ll[0]}
Caméra : ${CERTITUDE[c.niveau]}
Créneau à regarder : 12 décembre 2026, de 3 h 30 à 7 h${plage(c) ? `, en priorité ${plage(c)}` : ''}
${c.niveau === 'probable' ? 'Y a-t-il une caméra sur place ?\n' : ''}Les images de cette nuit ont-elles été sauvegardées ?
Ont-elles été demandées par la police, ou remises à elle ?

Police : 03 90 23 13 05 (Strasbourg), +49 781 21 2820 (Offenburg)`;
const texteFiche = p => `${p.nom} (${p.source})${p.l && !p.symbolique ? `\nPoint d'arrivée sur la carte : ${(p.mode === 'train' ? p.l.at(-1) : p.fin).slice().reverse().join(', ')}` : ''}\nPour : ${p.pour}\nContre : ${p.contre}\nÀ vérifier : ${p.verifier}` + (p === CONNU ? '' : `\nÉtat : ${STATUTS[statut(p)]}${$('note').value ? `\nNotes : ${$('note').value}` : ''}`);

/* ---------- commandes ---------- */
$('fiche').addEventListener('input', e => { if (e.target.id === 'note') { clearTimeout(tn); tn = setTimeout(enregistrerNote, 700); } });
$('fiche').addEventListener('toggle', e => { const d = e.target.dataset.d; if (d === 'cams') camsOuvertes = e.target.open; if (d === 'note' && !$('note').value) noteOuverte = e.target.open; }, true);
$('fiche').addEventListener('click', e => {
  const b = e.target.closest('button'); if (!b) return; const { s, cam: c, piste, a } = b.dataset;
  if (s) { clearTimeout(tn); return enregistrer(courant(), s, $('note').value); }
  if (c) return ouvrirCam(camId(c));
  if (piste) return ouvrir(parId(piste));
  if (a === 'fermer') fermer(); else if (a === 'prec') voisin(-1); else if (a === 'suiv') voisin(1); else if (a === 'connu') ouvrir(CONNU); else if (a === 'sources') $('sources').showModal();
  else if (a === 'demande') copier(b, texteDemande(cam), 'Demande copiée'); else if (a === 'copier') copier(b, texteFiche(sel), 'Fiche copiée');
  if (a === 'prec' || a === 'suiv') document.querySelector(`#fiche [data-a=${a}]`)?.focus({ preventScroll: true });
});
$('liste').addEventListener('click', e => { const b = e.target.closest('.rang'); if (!b) return; if (b.dataset.cam) { sel = null; ouvrirCam(camId(b.dataset.cam)); } else ouvrir(parId(b.dataset.id)); });
$('liste').addEventListener('mouseover', e => { const id = e.target.closest('.rang')?.dataset.id, p = id && parId(id); survoler(p && p.l && p !== CONNU ? p : null); });
$('liste').addEventListener('mouseleave', () => survoler(null));
$('filtres').addEventListener('click', e => {
  const b = e.target.closest('button'); if (!b) return;
  if (b.dataset.f) { filtreCam = b.dataset.f; cherche = ''; majFiltres(); majListe(); $('liste').scrollTop = 0; return; }
  enregistrerNote(); clearTimeout(garde); jouer(false); dir = b.dataset.dir || null; sel = cam = null; t = DEPART; majFiltres(); majListe(); montrerCam(null); fiche(); rafraichir();
});
$('filtres').addEventListener('input', e => { cherche = e.target.value; majListe(); $('liste').scrollTop = 0; });
$('ong-p').onclick = $('k-p').onclick = () => allerOnglet('p');
$('ong-c').onclick = $('k-c').onclick = () => allerOnglet('c');
$('lire').onclick = () => { clearTimeout(garde); jouer(!lecture); };
$('t').addEventListener('input', () => { clearTimeout(garde); const v = +$('t').value, [a, b] = bornes(); jouer(false); t = v > b - (b - a) * .005 ? b : v; dessiner(); });
$('vit').innerHTML = [3, 4, 5].map(v => `<button data-v="${v}" aria-pressed="${v === kmh}">${v} km/h</button>`).join('');
$('vit').onclick = e => {
  const b = e.target.closest('button'); if (!b) return; kmh = +b.dataset.v;
  $('vit').querySelectorAll('button').forEach(x => x.setAttribute('aria-pressed', x === b));
  majListe(); if (sel && !cam) { if ($('mes')) $('mes').innerHTML = mesures(sel); if ($('camsp')) $('camsp').innerHTML = listeCamsp(sel, camsDe(sel)); }
  reglerTemps(); dessiner(); poser();
};
$('z-plus').onclick = () => map.zoomIn(); $('z-moins').onclick = () => map.zoomOut(); $('z-cadre').onclick = () => cadrer();
$('z-rues').onclick = e => { const on = e.currentTarget.getAttribute('aria-pressed') !== 'true'; e.currentTarget.setAttribute('aria-pressed', on); map.setLayoutProperty('rues', 'visibility', on ? 'visible' : 'none'); };
$('z-cam').onclick = () => { camsOn = !camsOn; $('z-cam').setAttribute('aria-pressed', camsOn); montrerCam(null); poser(); majCams(); };
$('b-sources').onclick = () => $('sources').showModal(); $('f-sources').onclick = () => $('sources').close();
$('sources').onclick = e => { if (e.target === $('sources')) { const r = $('sources').getBoundingClientRect(); if (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom) $('sources').close(); } };
addEventListener('keydown', e => {
  if ($('sources').open || e.ctrlKey || e.metaKey || e.altKey) return;
  const champ = e.target.matches?.('input,textarea');
  if (e.key === 'Escape' && courant()) return fermer();
  if (champ) return;
  if (e.key === 'ArrowDown' || e.key === 'ArrowUp') { e.preventDefault(); if (onglet === 'c' && !courant()) { const l = listeCams(); if (l.length) ouvrirCam(l[e.key === 'ArrowDown' ? 0 : l.length - 1]); } else voisin(e.key === 'ArrowDown' ? 1 : -1); }
  if (e.key === ' ' && !e.target.closest?.('button,a,summary')) { e.preventDefault(); $('lire').click(); }
});
addEventListener('pagehide', enregistrerNote);

/* ---------- départ ---------- */
const jours = Math.floor((Date.now() - new Date(2026, 11, 12)) / 864e5);
$('k-jours').textContent = `${jours} jour${jours > 1 ? 's' : ''}`;
$('nb-p').textContent = PISTES.length; $('nb-c').textContent = CAMS.length;
majFiltres(); majListe(); fiche(); reglerTemps(); jouer(false); dessiner();
lireSuivi().then(d => { suivi = d; majListe(); if (courant()) fiche(); })
  .catch(() => alerter(EN_LIGNE ? 'Les notes gardées sur cet appareil n\'ont pas pu être lues.' : 'Le suivi enregistré n\'a pas pu être lu. Relancez lancer.cmd avant de noter quoi que ce soit.'));
// Dès que le style est prêt : ne pas attendre les photos, lentes sur une petite connexion.
map.once('style.load', () => { pret = true; icones(); reglerTemps(); majTraces(); majCams(); dessiner(); poser(); cadrer(0); });
document.fonts?.ready.then(() => pret && poser());
})();
