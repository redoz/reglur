// Recover the original integer token before the rounded Number becomes a
// key. Emit it unquoted again for comparisons, grouping and JSON displays.
function readBook(source) {
  if (!/\d{16}/.test(source)) return JSON.parse(source);
  return JSON.parse(source,(_,v,context)=>{
    if (typeof v!=='number' || Math.abs(v)<=Number.MAX_SAFE_INTEGER) return v;
    if (!context?.source || !JSON.rawJSON) {
      document.querySelector('article').prepend('For interactive features, open this book in a browser with lossless JSON support.');
      throw new Error('Cannot read exact numbers in this browser');
    }
    return /^-?\d+$/.test(context.source) ? BigInt(context.source) : v;
  });
}
const exactJson = (value,indent)=>JSON.stringify(value,(_,v)=>
  typeof v==='bigint'?JSON.rawJSON(String(v)):v,indent);
const book = readBook(document.getElementById('book').textContent);
const number = n => String(n).padStart(2,'0');
const items = kind => (book.catalog ?? []).filter(x => x.kind === kind);
const entities = items('entity'), relations = items('relationship'), lives = items('lifecycle');
for (const reading of book.fieldReadings ?? []) {
  const field=entities.find(e=>e.id===reading.entity)?.fields.find(f=>f.name===reading.field);
  if (field) field.formatted=reading.values;
}
function descendants(parent) {
  return book.chapters.filter(c=>c.parent===parent).flatMap(c=>[c,...descendants(c.id)]);
}
const chapters = [{id:null,title:'Across the book'}, ...descendants(null)];
const proofs = items('proof'), scenarios = items('scenario');
const article = document.querySelector('article'), nav = document.querySelector('nav');
const add = (element, html) => element.insertAdjacentHTML('beforeend',html);
const destinations = new Map();
const requirements = new Map(), stepCodes = new Map();
for (const el of article.querySelectorAll('[data-source]')) {
  const source = el.dataset.source;
  if (/^[AE]/.test(el.id)) stepCodes.set(source,el.id);
  else requirements.set(source,{code:el.id,title:el.querySelector('[data-note]').textContent});
}
for (const el of article.querySelectorAll('[data-domain]')) {
  if (destinations.has(el.dataset.domain)) continue;
  el.id = `domain-${destinations.size+1}`;
  destinations.set(el.dataset.domain,el.id);
}
for (const life of lives) {
  if (lives.filter(l=>l.stateType===life.stateType).length!==1) continue;
  for (const name of [life.initial,...life.terminal,...life.edges.flat()])
    destinations.set(`${life.stateType}.${name}`,destinations.get(life.id));
}
const inlineCode = new RegExp(book.inlineCodePattern,'gu');
const escapeText = text => String(text).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
const words = text => escapeText(String(text).replace(/([a-z])([A-Z])/g,(_,a,b)=>a+' '+b.toLowerCase()).replaceAll('_',' '));
const label = text => words(text).replace(/^./, c => c.toUpperCase());
const endName = name => name.split('.').pop();
function range({min,max}) {
  if (min===max) return min===1 ? 'Exactly 1' : `Exactly ${min}`;
  if (max===null) return min===0 ? '0 or more' : `${min} or more`;
  return `${min} to ${max}`;
}
function literal(html) {
  return `<span class="literal-value">${html}</span>`;
}
// Match quoted values first so numbers inside strings keep their exact spelling.
function readingText(text) {
  return escapeText(text).replace(/“([^”]*)”|"(?:\\.|[^"\\])*"|(?<![\p{L}\p{N}_])(?:[-−]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null)(?![\p{L}\p{N}_])/gu,
    (token,choice)=>literal(choice ?? token));
}
function noteText(text) {
  let html='', start=0;
  for (const {0:part,index} of text.matchAll(inlineCode)) {
    html+=escapeText(text.slice(start,index));
    html+=`<code class="inline-code">${escapeText(part.startsWith('`') ? part.slice(1,-1) : part)}</code>`;
    start=index+part.length;
  }
  return html+escapeText(text.slice(start));
}
function highlightJson(input) {
  return highlightJsonText(exactJson(input,2));
}
function highlightJsonText(source) {
  const json = escapeText(source);
  return json.replace(/"(?:\\.|[^"\\])*"|-?\d+(?:\.\d+)?(?:e[+-]?\d+)?|true|false|null/g,
    (token,index)=>{
      const kind = token.startsWith('"') ? (json[index+token.length]===':' ? 'field' : 'literal')
        : /^(true|false|null)$/.test(token) ? 'keyword' : 'operator';
      return `<span class="${kind}">${token}</span>`;
    });
}
function value(v,isString=false) {
  if (v?.$handle) return literal(escapeText(`${v.$handle.kind} ${v.$handle.index}`));
  if (v?.$own) return value(v.$own.text,true);
  return literal(typeof v==='string' && !isString ? label(v) : escapeText(exactJson(v)));
}
function responseSummary(b,cases) {
  const r = b.response;
  if (r && typeof r==='object' && !Array.isArray(r) && Object.keys(r).length===1) {
    const [tag,fields] = Object.entries(r)[0];
    const variant = cases.find(c=>c.name===tag);
    if (variant && fields && typeof fields==='object') {
      const extra = variant.fields.map(({name,type})=>{
        const v = fields[name];
        if (Array.isArray(v)) return `${label(name)}: ${value(v.length)}`;
        if (type.handle) return `${label(name)}: ${value(v.$handle.index)}`;
        return value(v,type==='string');
      });
      return value(tag)+(extra.length?' · '+extra.join(', '):'');
    }
  }
  return value(r,b.stringResponse);
}
for (const el of article.querySelectorAll('[data-note]')) el.innerHTML=noteText(el.textContent);
for (const el of article.querySelectorAll('[data-reading]')) el.innerHTML=readingText(el.textContent);
for (const el of article.querySelectorAll('[data-step-title]'))
  el.innerHTML=escapeText(el.textContent).replace(/\{([^{}]+)\}/g,'<em>{$1}</em>');
for (const figure of article.querySelectorAll(':is(#actions,#use-cases) .illustration')) {
  const links = figure.querySelectorAll('figcaption a');
  figure.querySelectorAll('g.request').forEach((g,i)=>{
    const link = document.createElementNS(g.namespaceURI,'a');
    link.setAttribute('href',links[i].hash);
    g.replaceWith(link);
    link.append(g);
  });
  for (const title of figure.querySelectorAll('text > title')) {
    const target = title.closest('a') || title.parentElement;
    target.dataset.tip = title.textContent;
    target.setAttribute('aria-label',title.textContent);
    if (!target.matches('a')) target.setAttribute('tabindex','0');
    title.remove();
  }
}
// A link can open several nested disclosures. Fade them in at their final
// size so the destination stays in view as its ancestors open.
function revealDisclosure(el) {
  // The browser may already have started opening an ancestor for the fragment.
  el.classList.add('revealing');
  el.open=true;
  requestAnimationFrame(()=>el.classList.remove('revealing'));
}
function revealDetails(target) {
  for (let el=target.closest('details'); el; el=el.parentElement.closest('details')) revealDisclosure(el);
}
const grip = document.getElementById('resize');
const reading = document.getElementById('reading');
function resizeBook(width) {
  const max = document.documentElement.clientWidth;
  document.body.style.setProperty('--spread',Math.min(max,Math.max(840,width))+'px');
}
const paneSize = new ResizeObserver(()=>{
  if (!grip.offsetWidth) return;
  const sidebar = document.querySelector('aside').offsetWidth;
  grip.setAttribute('aria-valuemin',840-sidebar);
  grip.setAttribute('aria-valuemax',document.documentElement.clientWidth-sidebar);
  grip.setAttribute('aria-valuenow',reading.offsetWidth);
});
paneSize.observe(reading);
paneSize.observe(document.documentElement);
grip.onpointerdown = event=>{
  if (event.button!==0 || !event.isPrimary) return;
  grip.setPointerCapture(event.pointerId);
  const width = document.body.offsetWidth;
  // Both edges move equally because the spread stays centred.
  grip.onpointermove = move=>resizeBook(width+2*(move.clientX-event.clientX));
};
grip.onlostpointercapture = ()=>{ grip.onpointermove=null; };
grip.ondblclick = ()=>document.body.style.removeProperty('--spread');
grip.onkeydown = event=>{
  if (event.key==='Enter') grip.ondblclick();
  else if (event.key==='ArrowLeft' || event.key==='ArrowRight')
    resizeBook(document.body.offsetWidth+(event.key==='ArrowLeft'?-32:32));
  else return;
  event.preventDefault();
};
