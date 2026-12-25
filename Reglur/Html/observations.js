// Index the first worked example of each transition while comparing the model views.
const illustrations = new Map();
function fieldValue(field,v) {
  const shown=field.formatted?.[exactJson(v)];
  return shown===undefined ? value(v,field.type==='String') : literal(escapeText(shown));
}
function recordName(entity,row) {
  const names = entity.fields.filter(f=>f.type==='String' && f.name!==entity.key);
  return names.length===1 ? escapeText(row[names[0].name]) : label(entity.name);
}
function viewChanges(view,stepLink) {
  const changes = [];
  function compare(a,b,path,fields=[],property) {
    if (exactJson(a)===exactJson(b)) return;
    if (a && b && typeof a==='object' && typeof b==='object' && Array.isArray(a)===Array.isArray(b)) {
      if (Array.isArray(a)) {
        const matches = entities.filter(e => [...a,...b].every(x => x && typeof x==='object' &&
          e.fields.every(f => Object.hasOwn(x,f.name))));
        const entity = matches[0];
        if (entity) {
          const byId = rows => new Map(rows.map(x => [exactJson(x[entity.key]), x]));
          const left = byId(a), right = byId(b);
          const added = b.length-a.length;
          const unchangedAt = offset => a.every((row,i)=>exactJson(row)===exactJson(b[i+offset]));
          if (matches.length===1 && right.size===b.length && added>0 &&
              (unchangedAt(0) || unchangedAt(added))) {
            for (const row of b.filter(x=>!left.has(exactJson(x[entity.key])))) {
              const details = entity.fields.filter(f=>f.name!==entity.key).map(f=>
                `${label(f.name)}: ${fieldValue(f,row[f.name])}`);
              changes.push(`<span>${label(entity.name)} ${value(row[entity.key],true)} added</span><strong>${details.join(' · ')}</strong>`);
            }
            return;
          }
          if (left.size===a.length && right.size===b.length && [...left.keys()].every(k=>right.has(k)) &&
              [...right.keys()].every(k=>left.has(k))) {
            for (const [k,v] of left) {
              const next = right.get(k);
              if (matches.length===1 && Object.hasOwn(v,entity.key)) {
                for (const life of lives.filter(l => l.entity===entity.id)) {
                  const edge = life.edges.find(([a,b]) => a===v[life.field] && b===next[life.field] && a!==b);
                  if (edge && !illustrations.has(edge)) illustrations.set(edge,stepLink);
                }
              }
              compare(v,next,`${recordName(entity,v)} · ${value(v[entity.key],true)}`,entity.fields);
            }
            if ([...left.keys()].some((k,i)=>k!==exactJson(b[i][entity.key]))) changes.push(`${path}: order changed`);
            return;
          }
        }
      } else {
        for (const field of new Set([...Object.keys(a),...Object.keys(b)]))
          compare(a[field],b[field],`${path} ${words(field)}`,[],fields.find(f=>f.name===field));
        return;
      }
    }
    const text = path==='' && book.stringViews?.includes(view.name);
    const format = v=>property?fieldValue(property,v):value(v,text);
    const old = format(a), current = format(b);
    changes.push(`<span>${path}</span><strong><s>${old}</s> → ${current}</strong>`);
  }
  const unchanged = Object.hasOwn(view,'before') && Object.hasOwn(view,'after') &&
    exactJson(view.before)===exactJson(view.after);
  if (!unchanged) compare(view.before,view.after,'');
  const name = label(view.name);
  return `<div class="view"><header>${name} · ${unchanged?'No change':'Before → After'}</header>
    ${changes.map(c=>`<div class="change">${c}</div>`).join('')}</div>`;
}
function inputDetails(name,input) {
  const names = new Map();
  for (const item of [...entities,...relations]) {
    const short = label(item.name);
    if (book.catalog.filter(x=>x.name===item.name).length===1) names.set(item.id,short);
  }
  const display = v=>{
    if (Array.isArray(v)) return v.length ? v.map(display).join(', ') : 'None';
    if (v && typeof v==='object' && Object.keys(v).length===2 &&
        Number.isInteger(v.minimum) && (v.maximum===null || Number.isInteger(v.maximum))) {
      if (v.maximum!==null && v.minimum>v.maximum) return `Minimum ${value(v.minimum)} exceeds maximum ${value(v.maximum)}`;
      return readingText(range({min:v.minimum,max:v.maximum}));
    }
    if (v && typeof v==='object') return Object.entries(v).map(([k,x])=>`${label(k)}: ${display(x)}`).join(' · ');
    return names.get(v) ?? value(v,true);
  };
  const notes = [];
  function group(title,rows) {
    if (!rows.length) return `<p>${label(title)}: None</p>`;
    const keys = [...new Set(rows.flatMap(row=>Object.keys(row)))];
    const matches = entities.filter(e=>e.fields.length===keys.length &&
      e.fields.every(f=>rows.every(row=>Object.hasOwn(row,f.name))));
    const entity = matches.length===1 ? matches[0] : null;
    const fields = entity ? [entity.key,...entity.fields.map(f=>f.name).filter(k=>k!==entity.key)] : keys;
    const positions = new Map();
    if (entity) {
      rows.forEach((row,i)=>{
        const key = exactJson(row[entity.key]);
        if (!positions.has(key)) positions.set(key,[]);
        positions.get(key).push(i+1);
      });
      for (const indices of positions.values()) {
        if (indices.length<2) continue;
        const key = rows[indices[0]-1][entity.key];
        const numbers = `${indices.slice(0,-1).join(', ')} and ${indices.at(-1)}`;
        notes.push(`<p>Rows ${numbers} in ${label(title)} share the same ${words(entity.key)}: <strong>${display(key)}</strong>.</p>`);
      }
    }
    const cells = (row,i)=>`<tr><td>${i+1}</td>${fields.map(k=>{
      const repeated = entity?.key===k && positions.get(exactJson(row[k])).length>1;
      return `<td${repeated?' class="repeat"':''}>${Object.hasOwn(row,k)?display(row[k]):'—'}</td>`;
    }).join('')}</tr>`;
    return `<table><caption>${label(title)}</caption><thead><tr><th>#</th>${fields.map(k=>`<th>${label(k)}</th>`).join('')}</tr></thead>
      <tbody>${rows.map(cells).join('')}</tbody></table>`;
  }
  const entries = Object.entries(input);
  const records = rows=>Array.isArray(rows) && rows.every(row=>row && typeof row==='object' && !Array.isArray(row));
  const tables = records(input) ? group(name,input) :
    !Array.isArray(input) && entries.length && entries.every(([,rows])=>records(rows)) ?
      entries.map(([k,rows])=>group(k,rows)).join('') : group('Input',[{[name]:input}]);
  return `<div class="view inputs">${notes.join('')}${tables}
    <details class="formal"><summary>View original input</summary><pre>${highlightJson(input)}</pre></details></div>`;
}
for (const [i,example] of book.examples.entries()) {
  for (const [j,step] of example.steps.entries()) {
    const row = document.getElementById(`step-${i+1}-${j+1}`);
    const detail = row.nextElementSibling;
    const title = row.querySelector('.step-title');
    let action = title.innerHTML, details = '';
    const link = `<a href="#${row.id}">${action}</a>`;
    for (const [name,input] of Object.entries(step.inputs||{})) {
      if (Array.isArray(input) && input.every(v=>typeof v==='string')) {
        action += `: ${input.length ? input.map(v=>value(v,step.stringLists?.includes(name))).join(', ') : 'None'}`;
      } else details += inputDetails(name,input);
    }
    if (!step.setup && Object.hasOwn(step,'response')) {
      const response = responseSummary(step,book.responseCases);
      row.querySelector('[data-response]').innerHTML=response;
      if (response!==value(step.response,step.stringResponse))
        details += `<details class="formal"><summary>View full expected response</summary><pre>${highlightJson(step.response)}</pre></details>`;
    }
    details += (step.views||[]).map(view=>viewChanges(view,link)).join('');
    detail.querySelector('[data-observation]').innerHTML=details;
    detail.hidden=true;
    if (detail.textContent.trim()) {
      title.innerHTML=`<button aria-controls="${detail.id}" aria-expanded="false">${action}</button>`;
    } else {
      row.removeAttribute('data-expand');
      title.innerHTML=action;
    }
  }
}
// Read the same tree from top to bottom when the reading column is narrow.
function fitLifecycle(svg) {
  const {width,height}=svg.viewBox.baseVal;
  svg.style.maxWidth=`${width}px`;
  if (!svg.querySelector('.tree')) return;
  const column=svg.parentElement;
  function fit() {
    const narrow=column.clientWidth < width*2/3;
    if (svg.classList.contains('portrait')===narrow) return;
    svg.classList.toggle('portrait',narrow);
    svg.setAttribute('viewBox',narrow ? `0 0 ${height} ${width*2/3}` : `0 0 ${width} ${height}`);
    svg.style.maxWidth=`${narrow ? height : width}px`;
  }
  fit();
  // Changing orientation also changes the measured column's height.
  new ResizeObserver(()=>requestAnimationFrame(fit)).observe(column);
}
article.querySelectorAll('.life').forEach((el,i)=>{
  const svg=el.querySelector('.diagram svg');
  if (svg) fitLifecycle(svg);
  lives[i].edges.forEach((edge,j)=>{
    const panel=document.getElementById(`transition-${i+1}-${j+1}`);
    const example=illustrations.get(edge);
    if (example) add(panel,`<p>Scenario · ${example}</p>`);
    const control=svg?.querySelector(`[data-edge="${j}"]`);
    if (!control) return;
    const caption=control.querySelector('.edge-label')?.textContent;
    control.setAttribute('aria-label',edge.map(label).join(' → ')+(caption ? ': '+caption : ''));
    if (!panel.querySelector('summary ~ *')) {
      control.setAttribute('role','img');
      return;
    }
    panel.classList.add('linked');
    control.classList.add('edge-control');
    control.setAttribute('role','button');
    control.setAttribute('tabindex','0');
    control.setAttribute('aria-controls',panel.id);
    control.setAttribute('aria-expanded',String(panel.open));
    panel.ontoggle=()=>{
      control.setAttribute('aria-expanded',String(panel.open));
      if (!panel.open && panel.contains(document.activeElement)) control.focus();
    };
    function inspect() {
      const open=!panel.open;
      for (const other of el.querySelectorAll('.edge-info[open]')) other.open=false;
      if (open) {
        panel.open=true;
        panel.querySelector('summary').focus({preventScroll:true});
        panel.scrollIntoView({block:'nearest'});
      }
    }
    control.onclick=inspect;
    control.onkeydown=event=>{
      if (['Enter',' '].includes(event.key)) {
        event.preventDefault();
        inspect();
      }
    };
  });
});
function expandRow(row,open) {
  const button = row.querySelector('button');
  if (!button) return;
  button.setAttribute('aria-expanded',String(open));
  document.getElementById(button.getAttribute('aria-controls')).hidden = !open;
}
article.addEventListener('click',event=>{
  if (event.target.closest('a')) return;
  const row = event.target.closest('.step[data-expand]');
  if (row) expandRow(row,row.nextElementSibling.hidden);
});
