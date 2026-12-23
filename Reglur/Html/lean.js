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
const definitions = book.catalog.filter(x=>x.statement);
const definitionIndex = new Map(definitions.map((d,i)=>[d.id,i]));
function highlightLean(source,refs,path,hovers=[]) {
  const targets = new Map();
  for (const [end,name] of refs) {
    if ((destinations.has(name) || originals.has(name)) && !targets.has(end)) targets.set(end,name);
  }
  // Lean sends nested ranges, children first. Open outer ranges first at
  // each offset and keep the innermost matching one on top.
  const pending = hovers.map((_,i)=>i).sort((a,b)=>hovers[b][0]-hovers[a][0] || a-b);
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
    const hover = index===undefined ? '' : ` data-hover="${index}"`;
    let kind;
    if (keywords.has(token)) kind = 'keyword';
    else if (/^["'\d]/.test(token)) kind = 'literal';
    else if (/^\p{Lu}/u.test(token)) kind = 'type';
    else if (source[offset-1]==='.' && /^\p{L}/u.test(token)) kind = 'field';
    else if (/^[\p{Sm}+:*/%-]/u.test(token)) kind = 'operator';
    const text = escapeText(token);
    const name = targets.get(end);
    if (name && endName(name)===token) {
      const title = escapeText(name).replaceAll('"','&quot;');
      if (destinations.has(name))
        return `<a class="${kind || 'field'}" href="#${destinations.get(name)}"${hover} data-tip="View ${title} in the domain model">${text}</a>`;
      const index = definitionIndex.get(name);
      if (!path.includes(index))
        return `<button type="button" class="${kind || 'field'}" data-definition="${index}" aria-expanded="false" aria-controls="definition-${nextPanel()}"${hover} data-tip="Show definition of ${title}">${text}</button>`;
    }
    const tip = explanations.get(token==='map' && source.slice(Math.max(0,offset-5),offset)==='List.' ? 'List.map' : token);
    if (tip || (hover && !/^[.,;()[\]{}]$/.test(token)))
      return `<span class="${kind || ''}" tabindex="0"${hover} data-tip="${escapeText(tip || '').replaceAll('"','&quot;')}">${text}</span>`;
    return kind ? `<span class="${kind}">${text}</span>` : text;
  });
}
function decorateLean(block,path) {
  const entry = definitions[path.at(-1)];
  block.dataset.path=path.join(',');
  for (const pre of block.querySelectorAll('pre')) {
    const source = pre.classList.contains('source');
    const view = source ? entry.sourceView : entry;
    const html = highlightLean(view.statement,view.refs,path,view.hovers);
    if (source) {
      const lines = html.split('\n');
      [...pre.children].forEach((line,i)=>line.innerHTML=lines[i]);
    } else pre.innerHTML=html;
  }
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
  if (pre.dataset.language==='lean') pre.innerHTML=highlightLean(pre.textContent,[],[]);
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
  const open = button.getAttribute('aria-expanded')==='false';
  panel.hidden = !open;
  button.setAttribute('aria-expanded',String(open));
  button.dataset.tip = `${open?'Hide':'Show'} definition of ${entry.id}`;
});
const tooltip = document.getElementById('lean-tip');
let tipOwner, tipScrollY;
function showTip(event) {
  const token = event.target.closest('[data-tip]');
  if (!token) return;
  hideTip();
  tipOwner = token;
  tooltip.replaceChildren();
  function line(tag,content,style='') {
    const part = document.createElement(tag);
    part.className = style;
    part.textContent = content;
    tooltip.append(part);
  }
  let hint = token.dataset.tip;
  if (token.dataset.hover!==undefined) {
    const entry = definitions[token.closest('.lean').dataset.path.split(',').at(-1)];
    const source = token.closest('pre').classList.contains('source');
    const view = source ? entry.sourceView : entry;
    const [start,end,name,type] = view.hovers[token.dataset.hover];
    const term = view.statement.slice(start,end);
    // The source index identifies declarations. Only the elaborated expression
    // carries the inferred type in its local context.
    const subject = source ? name : term.length<=60 && !term.includes('\n') ? term : 'Expression';
    line('code',`${subject} : ${type.length>280 ? type.slice(0,277)+'…' : type}`);
    if (name && name!==subject) line('div',name,'origin');
    const doc = view.hoverDocs[name];
    if (typeof doc==='string' && (!hint || token.matches('a,button') || endName(name)===token.textContent)) {
      line('div',doc.length>180 ? doc.slice(0,177)+'…' : doc);
      if (!token.matches('a,button')) hint = '';
    }
  }
  if (hint) line('div',hint,token.matches('a,button')?'hint':'');
  tooltip.hidden = false;
  token.setAttribute('aria-describedby',tooltip.id);
  tipScrollY = scrollY;
  const rect = token.getBoundingClientRect();
  const x = rect.left + (rect.width-tooltip.offsetWidth)/2;
  tooltip.style.left = `${Math.max(8,Math.min(x,innerWidth-tooltip.offsetWidth-8))}px`;
  const above = rect.top-15, below = innerHeight-rect.bottom-15;
  tooltip.style.maxHeight = `${Math.max(above,below,0)}px`;
  const fitsAbove = tooltip.offsetHeight<=above || above>=below;
  tooltip.style.top = `${fitsAbove ? rect.top-tooltip.offsetHeight-7 : rect.bottom+7}px`;
}
function hideTip() {
  if (!tipOwner) return;
  tooltip.hidden = true;
  tipOwner.removeAttribute('aria-describedby');
  tipOwner = null;
}
article.addEventListener('pointerover',showTip);
article.addEventListener('pointerout',hideTip);
article.addEventListener('focusin',showTip);
article.addEventListener('focusout',hideTip);
addEventListener('keydown',event=>{if (event.key==='Escape') hideTip()});
// Focusing an off-screen token scrolls it into view before focusin, but
// delivers the scroll event after the tooltip has already been positioned.
addEventListener('scroll',()=>{if (scrollY!==tipScrollY) hideTip()},{passive:true});
addEventListener('resize',hideTip);
