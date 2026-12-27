const keywords = new Set('def theorem structure inductive where deriving private protected abbrev partial fun λ if then else let in have show from match with by do return for forall exists ∀ ∃ ∃!'.split(' '));
const leanTokens = /--[^\n]*|\/-.*?-\/|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|«[^»]*»|[\p{L}_][\p{L}\p{M}\p{N}_'?!]*|0[xX][\da-fA-F]+|\d+(?:\.\d+)?|∃!|[\p{Sm}+:*/%-]+|./gsu;
const explanations = new Map(Object.entries({
  fun:'Names the inputs to a function. Its result follows the arrow.',
  '=>':'What follows is the result for these inputs or this case.',
  '∀':'For every value that fits the conditions that follow.',
  '∃':'There is at least one such value.', '∃!':'There is exactly one such value.',
  '∈':'Is a member of the collection on the right.', '∉':'Is not a member of the collection on the right.',
  '→':'In a condition, read this as “if … then …”. In a type, it separates input from output.',
  '↔':'Each side implies the other.', '∧':'Both conditions must hold.', '∨':'At least one condition must hold.',
  '¬':'The following statement must be false.', '=':'Both sides have the same value.',
  '≠':'The two values differ.', '≤':'Less than or equal to.', '≥':'Greater than or equal to.',
  '<':'Less than.', '>':'Greater than.', '==':'Checks equality and returns a Boolean value.',
  '!=':'Checks whether the values differ and returns a Boolean value.',
  '&&':'Both Boolean values must be true.', '||':'At least one Boolean value must be true.',
  '!':'Reverses a Boolean value.', '++':'Appends the right side to the left side.',
  '::':'Adds the item on the left to the front of the list on the right.',
  '←':'Names the result of the operation on the right.', '|':'Introduces a case.',
  'Prop':'The type of statements that can be proved or disproved.',
  'Nat':'A whole number starting at zero.', 'Bool':'Either true or false.',
  'Option':'A value that can be present or absent.', 'List':'An ordered collection that can contain repeated values.',
  'by':'The proof steps follow.', 'have':'Introduces a local fact or value.',
  ':':'The type of the value comes next.', ':=':'Gives a name to the expression on the right.',
  if:'Tests a condition.', then:'Use this result when the condition holds.', else:'Use this result otherwise.',
  let:'Names a value for use in the rest of the expression.', match:'Choose a case based on this value.',
  with:'The possible cases follow.', 'List.map':'Applies a function to each item in a list, in order.'
}));
const definitions = book.catalog.filter(x=>x.statement).map(x=>x.sourceView ? {id:x.id,...x.sourceView} : x);
const definitionIndex = new Map(definitions.map((d,i)=>[d.id,i]));
let nextSourceId = 0;
function highlightLean(source,{refs=[],path=[],hovers=[],interactive=true}={}) {
  const sourceId = nextSourceId++;
  const targets = new Map();
  for (const [end,name] of refs) {
    if ((destinations.has(name) || originals.has(name)) && !targets.has(end)) targets.set(end,name);
  }
  // Lean sends nested ranges, children first. Open outer ranges first at
  // each offset and keep the innermost matching one on top.
  const pending = hovers.map((_,i)=>i).sort((a,b)=>hovers[b][0]-hovers[a][0] || hovers[a][1]-hovers[b][1] || a-b);
  const active = [];
  return source.replace(leanTokens,(token,offset) => {
    if (!token.trim()) return token;
    if (token.startsWith('--') || token.startsWith('/-') || token.includes('\n')) {
      const style = token.startsWith('"') ? 'literal' : 'comment';
      return token.split('\n').map(s=>`<span class="${style}">${escapeText(s)}</span>`).join('\n');
    }
    while (pending.length && hovers[pending.at(-1)][0]<=offset) active.push(pending.pop());
    const end = offset+token.length;
    while (active.length && hovers[active.at(-1)][1]<end) active.pop();
    const index = active.at(-1);
    let hover = index===undefined ? '' : ` data-hover="${index}"`;
    // In a call, keep the function's signature and show the result inferred
    // for this use. The enclosing term must have the same compiler-resolved head.
    const head = hovers[index]?.[2];
    if (head && endName(head)===token) {
      const call = active.findLast(i=>i!==index && hovers[i][2]===head && hovers[i][1]>=end);
      if (call!==undefined && hovers[call][3]!==hovers[index][3]) hover+=` data-call="${call}"`;
    }
    let kind;
    if (keywords.has(token)) kind = 'keyword';
    else if (/^["'\d]/.test(token)) kind = 'literal';
    else if (/^\p{Lu}/u.test(token)) kind = 'type';
    else if (source[offset-1]==='.' && /^\p{L}/u.test(token)) kind = 'field';
    else if (/^[\p{Sm}+:*/%-]/u.test(token)) kind = 'operator';
    const text = escapeText(token);
    const styled = kind ? `<span class="${kind}">${text}</span>` : text;
    if (!interactive) return styled;
    const name = targets.get(end);
    if (name && endName(name)===token) {
      const title = escapeText(name).replaceAll('"','&quot;');
      if (destinations.has(name))
        return `<a class="${kind || 'field'}" href="#${destinations.get(name)}"${hover} data-tip="View ${title} in the domain model">${text}</a>`;
      const index = definitionIndex.get(name);
      if (!path.includes(index))
        return `<button type="button" class="${kind || 'field'}" data-definition="${index}" aria-label="Definition of ${title}" aria-expanded="false" aria-controls="definition-${sourceId}-${index}"${hover}${hover ? ' data-tip' : ''}>${text}</button>`;
    }
    const tip = explanations.get(token==='map' && source.slice(Math.max(0,offset-5),offset)==='List.' ? 'List.map' : token);
    if (tip || (hover && !/^[.,;()[\]{}]$/.test(token)))
      return `<span class="${kind || ''}" tabindex="0"${hover} data-tip="${escapeText(tip || '').replaceAll('"','&quot;')}">${text}</span>`;
    return styled;
  });
}
function decorateLean(block,path) {
  const view = definitions[path.at(-1)];
  block.dataset.path=path.join(',');
  const pre = block.querySelector('pre');
  const html = highlightLean(view.statement,{refs:view.refs,path,hovers:view.hovers});
  if (pre.classList.contains('source')) {
    const lines = html.split('\n');
    [...pre.children].forEach((line,i)=>line.innerHTML=lines[i]);
  } else pre.innerHTML=html;
}
// Clone Lean's unhighlighted markup so each expansion has its own controls and link IDs.
const originals = new Map([...document.getElementById('lean-helpers').content.children].map(el=>[el.dataset.decl,el]));
const leanBlocks = article.querySelectorAll('.lean[data-decl]');
for (const block of leanBlocks) {
  const id = block.dataset.decl;
  if (!originals.has(id)) originals.set(id,block.cloneNode(true));
}
for (const block of leanBlocks)
  decorateLean(block,[definitionIndex.get(block.dataset.decl)]);
for (const pre of article.querySelectorAll('pre[data-language]')) {
  if (pre.dataset.language==='lean') pre.innerHTML=highlightLean(pre.textContent);
  if (pre.dataset.language==='json') pre.innerHTML=highlightJsonText(pre.textContent);
}
article.addEventListener('click',event=>{
  const button = event.target.closest('button[data-definition]');
  if (!button) return;
  hideTip();
  const block = button.closest('.lean');
  const index = Number(button.dataset.definition);
  const entry = definitions[index];
  const id = button.getAttribute('aria-controls');
  let panel = document.getElementById(id);
  const open = !panel || panel.hidden;
  if (!panel) {
    const path = block.dataset.path.split(',').map(Number);
    panel = document.createElement('div');
    panel.id = id;
    panel.className = 'definition';
    const copy = originals.get(entry.id).cloneNode(true);
    decorateLean(copy,[...path,index]);
    panel.append(copy);
    block.append(panel);
  }
  panel.hidden = !open;
  for (const use of block.querySelectorAll(`button[aria-controls="${id}"]`))
    use.setAttribute('aria-expanded',String(open));
});
const leanTip = document.getElementById('lean-tip');
let tooltip = leanTip;
const typePreviews = new Map(book.catalog.map(x=>[x.id,x.preview ?? x.sourceView?.statement]));
const fieldPreviews = new Map([...article.querySelectorAll('[data-domain][data-preview]')]
  .map(row=>[row.dataset.domain,row.dataset.preview]));
let tipOwner, tipScrollY, tipPanelScroll, tipOpen, tipClose;
// Closing a popover restores focus to its link. That focus change must
// not immediately open the preview again.
let closingPanel;
article.addEventListener('beforetoggle',event=>{
  if (event.newState!=='closed' || !event.target.matches('.case-panel')) return;
  closingPanel = event.target;
  requestAnimationFrame(()=>{closingPanel=null});
},true);
function positionTip(token) {
  const field = token.getBoundingClientRect();
  const entity = token.closest('.node,.edge')?.getBoundingClientRect();
  const margin = 8, gap = 8;
  const width = document.documentElement.clientWidth, height = innerHeight;
  const clamp = (x,limit)=>Math.max(margin,Math.min(x,limit-margin));
  tooltip.style.maxWidth = '';
  tooltip.style.maxHeight = `${height-2*margin}px`;
  if (entity) {
    const right = width-entity.right-gap-margin, left = entity.left-gap-margin;
    const room = Math.max(left,right);
    if (room>=tooltip.offsetWidth || (room>=240 &&
        Math.max(entity.top,height-entity.bottom)<tooltip.offsetHeight+gap+margin)) {
      if (room<tooltip.offsetWidth) tooltip.style.maxWidth = `${room}px`;
      tooltip.style.left = `${right>=left ? entity.right+gap : entity.left-gap-tooltip.offsetWidth}px`;
      tooltip.style.top = `${clamp(field.top+(field.height-tooltip.offsetHeight)/2,height-tooltip.offsetHeight)}px`;
      return;
    }
  }
  const outside = entity && Math.max(entity.top,height-entity.bottom)>=Math.min(96,tooltip.offsetHeight)+gap+margin;
  const anchor = outside ? entity : field;
  const space = outside ? gap : 0;
  const above = anchor.top-space-margin, below = height-anchor.bottom-space-margin;
  tooltip.style.maxHeight = `${Math.max(above,below,0)}px`;
  const x = field.left+(field.width-tooltip.offsetWidth)/2;
  tooltip.style.left = `${clamp(x,width-tooltip.offsetWidth)}px`;
  const fitsAbove = tooltip.offsetHeight<=above || above>=below;
  tooltip.style.top = `${fitsAbove ? anchor.top-space-tooltip.offsetHeight : anchor.bottom+space}px`;
}
function showTip(event) {
  const token = event.target.closest('[data-tip],[data-tip-panel]');
  if (token || tooltip.contains(event.target)) clearTimeout(tipClose);
  const hover = event.type==='pointermove';
  if (!token || (token===tipOwner && (hover || !tipOpen))) return;
  hideTip();
  if (event.type==='focusin' && closingPanel && token.dataset.tipPanel===closingPanel.id) return;
  if (article.querySelector('.case-panel:popover-open')) return;
  tipOwner = token;
  tipScrollY = scrollY;
  if (hover && token.dataset.tipPanel) {
    tipOpen = setTimeout(()=>{
      tipOpen = null;
      openTip(token);
      if (!matchMedia('(prefers-reduced-motion: reduce)').matches)
        tooltip.animate({opacity:[0,1]},{duration:100,easing:'ease-out'});
    },350);
  } else openTip(token);
}
function openTip(token) {
  if (token.dataset.tipPanel) {
    tooltip = document.getElementById(token.dataset.tipPanel);
    tooltip.classList.add('preview');
    tooltip.showPopover();
  } else {
    // Code hints must appear above their enclosing dialog or source popover.
    const layer = token.closest('.source-panel,dialog') || document.body;
    if (tooltip.parentElement!==layer) layer.append(tooltip);
    describeTerm(token);
    tooltip.hidden = false;
    tipPanelScroll = layer.scrollTop;
  }
  tooltip.scrollTop = 0;
  token.setAttribute('aria-describedby',tooltip.id);
  positionTip(token);
}
function describeTerm(token) {
  tooltip.replaceChildren();
  function line(tag,content,style='') {
    const part = document.createElement(tag);
    part.className = style;
    if (tag==='code') part.innerHTML = highlightLean(content,{interactive:false});
    else part.textContent = content;
    tooltip.append(part);
    return part;
  }
  let hint = token.dataset.tip;
  let preview = typePreviews.get(token.dataset.preview);
  if (preview) {
    line('code',hint);
    hint = '';
  }
  if (token.dataset.hover!==undefined) {
    const view = definitions[token.closest('.lean').dataset.path.split(',').at(-1)];
    const [start,end,name,type] = view.hovers[token.dataset.hover];
    const call = view.hovers[token.dataset.call];
    const typeId = view.typeRefs?.[token.dataset.call ?? token.dataset.hover];
    preview = typePreviews.get(fieldPreviews.get(name) ?? typeId);
    const term = call ? view.statement.slice(call[0],call[1]) : view.statement.slice(start,end);
    const subject = term.length<=100 && !term.includes('\n') ? term : 'Expression';
    const signature = (term,type)=>`${term} : ${type.length>280 ? type.slice(0,277)+'…' : type}`;
    if (call) {
      line('code',signature(subject,call[3]));
      line('code',signature(name,type),'origin');
    } else {
      line('code',signature(subject,type));
      if (name && name!==subject) line('code',name,'origin');
    }
    const doc = view.hoverDocs[name];
    if (typeof doc==='string' && (!hint || token.matches('a') || endName(name)===token.textContent)) {
      line('div',doc.length>180 ? doc.slice(0,177)+'…' : doc);
      if (!token.matches('a')) hint = '';
    }
  }
  if (preview) {
    // Keep the declaration compact; its opening documentation already has a summary.
    line('code',preview.replace(/^\/--[\s\S]*?-\/\s*/,''),'type-preview');
  }
  if (token.matches('a')) {
    const link = line('a',hint,'hint');
    link.href = token.getAttribute('href');
  } else if (hint) line('div',hint);
  tooltip.role = token.matches('a') ? 'group' : 'tooltip';
}
function hideTip() {
  clearTimeout(tipClose);
  clearTimeout(tipOpen);
  tipOpen = null;
  if (!tipOwner) return;
  tipOwner.removeAttribute('aria-describedby');
  tipOwner = null;
  if (tooltip===leanTip) tooltip.hidden = true;
  else {
    tooltip.hidePopover();
    tooltip.classList.remove('preview');
    tooltip.removeAttribute('style');
    tooltip = leanTip;
  }
}
function leaveTip(event) {
  if (!tipOwner || !(tipOwner.contains(event.target) || tooltip.contains(event.target))) return;
  const next = event.relatedTarget;
  if (next instanceof Node && (tipOwner.contains(next) || tooltip.contains(next))) return;
  if (!tipOpen && event.type==='pointerout' && tipOwner.closest('.node,.edge,[data-tip-panel]')) tipClose = setTimeout(hideTip,200);
  else hideTip();
}
leanTip.addEventListener('pointerenter',()=>clearTimeout(tipClose));
// Closing a source window can uncover a field under a stationary pointer.
article.addEventListener('pointermove',showTip);
article.addEventListener('focusin',showTip);
document.addEventListener('pointerout',leaveTip);
document.addEventListener('focusout',leaveTip);
leanTip.addEventListener('click',event=>{if (event.target.closest('a')) hideTip()});
// Focusing an off-screen token scrolls it into view before focusin, but
// delivers the scroll event after the tooltip has already been positioned.
for (const panel of article.querySelectorAll('.source-panel')) {
  panel.addEventListener('beforetoggle',hideTip);
  panel.addEventListener('scroll',()=>{if (panel.scrollTop!==tipPanelScroll) hideTip()},{passive:true});
}
addEventListener('keydown',event=>{if (event.key==='Escape') hideTip()});
addEventListener('scroll',()=>{if (scrollY!==tipScrollY) hideTip()},{passive:true});
addEventListener('resize',hideTip);
