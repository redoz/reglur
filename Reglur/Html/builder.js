function stepLinks(ids) {
  return ids.map(id=>stepCodes.get(id)).filter(Boolean).map(code=>
    `<a href="#${code}">${code} · ${code.startsWith('E')?'Event':'Action'}</a>`).join(' · ');
}
function participantName(person) {
  return person.name==null ? escapeText(person.role) : `${escapeText(person.name)} (${escapeText(person.role)})`;
}
function sequenceDiagram(steps,choices,overview = null) {
  const people = new Map();
  const key = p=>JSON.stringify([p.role,p.name]);
  const add = p=>people.set(key(p),p);
  const system = (steps[0] ?? choices[0]).interaction.system;
  for (const {interaction} of steps) {
    if (interaction.requester) add(interaction.requester);
    for (const n of interaction.notifications) add(n.recipient);
  }
  for (const {interaction} of choices) if (interaction.requester) add(interaction.requester);
  const keys = [...people.keys()];
  const from = p=>`style="--from:${100*keys.indexOf(key(p))/keys.length}%"`;
  const headings = [...people.values()].map(p=>p.name==null?escapeText(p.role):
    `${escapeText(p.name)}<small>${escapeText(p.role)}</small>`);
  headings.push(`${escapeText(system)}<small>System</small>`);
  function requestLine({requester,kind},action) {
    return requester ?
      `<div class="message" ${from(requester)}><span>${action}</span></div>` :
      `<div class="event">${label(kind)} · ${action}</div>`;
  }
  function responseLines({requester,notifications},response) {
    const reply = `<span>Expected response ${response}</span>`;
    const result = requester ? `<div class="reply" ${from(requester)}>${reply}</div>` :
      `<div class="interaction-note">${reply}</div>`;
    const notices = notifications.map(n=>`<div class="reply notice" ${from(n.recipient)}>
      <span>To ${escapeText(n.recipient.name??n.recipient.role)} · ${escapeText(n.message)}</span></div>`).join('');
    return result+notices;
  }
  const exchanges = overview ? overview(requestLine,responseLines) : steps.map(({interaction,action,response,summary,details},i)=>{
    return `<li class="exchange">${requestLine(interaction,action)}${responseLines(interaction,response)}
      <details class="flow-note"><summary><span>${summary}</span></summary>${details}</details>
      <button class="rewind" data-keep="${i}">Change step ${i+1}</button></li>`;
  }).join('');
  const options = choices.map((b,i)=>{
    const sender = b.interaction.requester;
    const option = sender ? `<span class="possible" ${from(sender)}>${escapeText(b.label)}</span>` :
      `<span class="route">${label(b.interaction.kind)}</span>${escapeText(b.label)}`;
    const route = sender ? `${participantName(sender)} to ${escapeText(system)}: ` : `${label(b.interaction.kind)}: `;
    const aria = (route+escapeText(b.label)).replaceAll('"','&quot;');
    const examples = b.examples.map(n=>'S'+number(n)).join(', ');
    return `<button data-choice="${i}" aria-label="${aria}">${option}
      <small class="coverage-note">${examples || 'No scenario'}</small></button>`;
  });
  const prompt = choices.length===1?'One choice available':`Choose one of ${choices.length} alternatives`;
  return `<div class="sequence business${headings.length===1?' solo':''}" style="--lanes:${headings.length};--gaps:${headings.length-1}">
    ${steps.some(s=>s.interaction.notifications.length)?'<p class="interaction-note">Blue arrows show expected notifications in order. Their timing relative to the response is unspecified.</p>':''}
    <div class="participants">${headings.map(h=>`<span>${h}</span>`).join('')}</div>
    <ol aria-label="Requests and expected responses">${exchanges}</ol>
    ${options.length?`<fieldset class="next-actions"><legend>Step ${steps.length+1} · ${prompt}</legend>${options.join('')}</fieldset>`:''}</div>`;
}
function processOverview(process) {
  // Show initially available actions before those that require earlier steps.
  const occurrences = process.choices.map(branch=>({branch,path:[]}));
  for (const {branch,path} of occurrences) {
    for (const next of branch.choices) occurrences.push({branch:next,path:[...path,branch]});
  }
  const answer = b=>responseSummary(b,process.responseCases);
  const frame = (kind,title,body,inset)=>`<div class="frame" style="--inset:${inset}px">
    <div class="frame-title"><b>${kind}</b>${title}</div>${body}</div>`;
  const alt = (arms,title,inset)=>arms.length===1 ? arms[0] :
    frame('alt',title,arms.map(a=>`<div class="arm">${a}</div>`).join(''),inset);
  const diagram = sequenceDiagram(occurrences.map(o=>o.branch),[],(request,reply)=>{
    const send = b=>{
      const code = stepCodes.get(b.source);
      const title = escapeText(b.label);
      return request(b.interaction,code?`<a href="#${code}">${title}</a>`:title);
    };
    const receive = b=>reply(b.interaction,answer(b));
    function sequence(position,level) {
      const inset = Math.max(6,40-level*8);
      const arms = position.choices.map(b=>`<div class="exchange">${send(b)}${receive(b)}</div>${sequence(b,level+1)}`);
      if (!arms.length && !position.cutoff) return '';
      const body = position.cutoff ? '<div class="interaction-note">Step limit · further steps not shown</div>' :
        alt(arms,'One of these alternatives',inset);
      return position.canEnd ? frame('opt','Continue or stop',body,inset+6) : body;
    }
    if (!process.repeatsInputs) return `<li>${sequence(process,0)}</li>`;

    // Keep the histories behind each outcome instead of unrolling the same loop at every depth.
    const requests = Map.groupBy(occurrences,({branch:b})=>exactJson([b.label,b.action,b.interaction.requester]));
    const arms = Array.from(requests.values(),group=>{
      const outcomes = Map.groupBy(group,({branch:b})=>exactJson([b.response,b.interaction.notifications]));
      const results = Array.from(outcomes.values(),matches=>{
        const histories = matches.map(({path,branch})=>{
          const prior = path.map(b=>`${escapeText(b.label)} → ${answer(b)}`).join('<br>');
          return `<div class="history">${prior || 'At the start'}${branch.cutoff?' · Step limit reached':''}</div>`;
        }).join('');
        const b = matches[0].branch;
        return `${receive(b)}<details class="flow-note"><summary>When does this happen? · ${matches.length} ${matches.length===1?'path':'paths'}</summary>
          ${histories}<details class="formal"><summary>${label(b.interaction.kind)} and expected response</summary>
          <pre>${highlightJson(b.action)}</pre><pre>${highlightJson(b.response)}</pre></details></details>`;
      });
      return `<div class="exchange">${send(group[0].branch)}${alt(results,'Outcome depends on the state',12)}</div>`;
    });
    return `<li>${frame('loop','Zero or more times · check available steps again',alt(arms,'One available step',28),46)}</li>`;
  });
  return `<p class="interaction-note">Selected inputs · up to ${process.depth} steps per path.${
    process.repeatsInputs?' Open an outcome to see the paths that led to it.':''}</p>${diagram}`;
}
function printedPaths(process) {
  function printTree(choices) {
    if (!choices.length) return '';
    return '<ol>'+choices.map(branch=>{
      const examples = branch.examples.map(n=>'S'+number(n)).join(', ');
      const notices = branch.interaction.notifications.map(n=>`${participantName(n.recipient)}: ${escapeText(n.message)}`);
      return `<li><div>${branch.interaction.kind==='event'?'Event · ':''}${escapeText(branch.label)} → ${responseSummary(branch,process.responseCases)}
        <small>${examples || 'No scenario'}${branch.cutoff?' · Further steps not shown':''}</small>
        ${notices.map(n=>`<div>${n}</div>`).join('')}</div>${printTree(branch.choices)}</li>`;
    }).join('')+'</ol>';
  }
  return `<h4>${escapeText(process.title)}</h4>${printTree(process.choices)}`;
}
function scenarioBuilder(process,root) {
  const illustrated = book.examples.flatMap((ex,i)=>process.choices.some(b=>b.examples.includes(i+1))?
    [`<option value="${i+1}">S${number(i+1)} · ${escapeText(ex.title)}</option>`]:[]);
  root.innerHTML = `<p>Choose a request or event to see the expected response. Explore up to ${process.depth} steps using selected inputs.</p>
    <div class="process-tools"><button data-restart>Start over</button>
    <label><input class="coverage" type="checkbox"> Show coverage</label>
    ${illustrated.length?`<select aria-label="Follow a written scenario"><option value="">Explore freely</option>${illustrated.join('')}</select>`:''}</div>
    <div class="process-diagram" aria-live="polite"></div>
    <details class="formal"><summary>View possible paths</summary>
      <p>Alternatives (alt) are separated by a dashed line. An optional part (opt) can be skipped. A loop can repeat.</p>
      <div class="process-diagram overview"></div></details>`;
  const restart = root.querySelector('[data-restart]');
  const select = root.querySelector('select');
  const diagram = root.querySelector('.process-diagram');
  const overview = root.querySelector('.overview');
  overview.parentElement.addEventListener('toggle',()=>{
    if (overview.parentElement.open && !overview.childElementCount) overview.innerHTML=processOverview(process);
  });
  const path = [];
  const current = ()=>path.at(-1) ?? process;
  function show(focus=false) {
    const branch = current();
    restart.disabled = !path.length;
    const steps = path.map(b=>{
      const checks = b.checks.map(j=>{
        const rule = requirements.get(book.checkSources[j]);
        const code = rule?.code ?? 'C'+number(j+1);
        return `<a href="#${code}">${code} · ${noteText(rule?.title ?? book.checks[j])}</a>`;
      }).join('');
      const refs = b.examples.map(n=>`<a href="#S${number(n)}">S${number(n)} · ${escapeText(book.examples[n-1].title)}</a>`).join('');
      const details = `<div class="view">${stepLinks([b.source])}${refs || 'No written scenario follows this path.'}${checks}
        <details class="formal"><summary>${label(b.interaction.kind)} and expected response</summary>
        <pre>${highlightJson(b.action)}</pre><pre>${highlightJson(b.response)}</pre></details></div>`;
      return {interaction:b.interaction,action:escapeText(b.label),response:responseSummary(b,process.responseCases),
        summary:`Details · ${b.checks.length} checks`,details};
    });
    const example = select?.value && book.examples[+select.value-1];
    const match = example && example.steps.length>path.length ?
      `Matched ${path.length} of ${example.steps.length} steps. <a href="#S${number(+select.value)}">Read the full scenario</a><br>` : '';
    const end = !path.length ? '' : branch.cutoff ?
      `Step limit reached. ${branch.canEnd?'This scenario can end here.':'This scenario still needs another step.'}` :
      branch.choices.length ? (branch.canEnd?'You can finish here or choose another step.':'Another step is required.') :
      'This scenario is complete.';
    const draft = branch.draft ? `<div class="draft"><button data-copy>Copy Lean scenario</button>
      <details><summary>Preview Lean</summary><pre>${highlightLean(branch.draft,[],[])}</pre></details>
      <p class="interaction-note">This draft checks the final expected response. It is not saved in the book.</p></div>` : '';
    diagram.innerHTML = sequenceDiagram(steps,branch.choices)+
      `<div class="process-status" tabindex="-1">${match}${end}</div>${draft}`;
    if (focus) {
      const target = diagram.querySelector('[data-choice],.process-status');
      target.focus({preventScroll:true});
      target.scrollIntoView({block:'nearest'});
    }
  }
  root.addEventListener('click',async event=>{
    const b = event.target.closest('button');
    if (!b) return;
    if (b.hasAttribute('data-copy')) {
      try {
        await navigator.clipboard.writeText(current().draft);
        b.textContent='Copied';
      } catch {
        if (!b.isConnected) return;
        const preview = diagram.querySelector('.draft details');
        preview.open=true;
        getSelection().selectAllChildren(preview.querySelector('pre'));
        b.textContent='Selected · Copy with your keyboard';
      }
      return;
    }
    if (b===restart) path.length=0;
    else if (b.hasAttribute('data-keep')) path.length=+b.dataset.keep;
    else if (b.hasAttribute('data-choice')) path.push(current().choices[+b.dataset.choice]);
    else return;
    if (select) select.value='';
    show(true);
  });
  if (select) select.onchange=()=>{
    path.length=0;
    while (select.value) {
      const next = current().choices.find(b=>b.examples.includes(+select.value));
      if (!next) break;
      path.push(next);
    }
    show();
  };
  show();
}
function addBuilder() {
  const root = document.getElementById('builder');
  root.hidden=false;
  const options = book.processes.map((p,i)=>`<option value="${i}">${escapeText(p.title)}</option>`);
  const selector = options.length>1 ? `<label for="starting-point">Starting point</label>
    <select id="starting-point">${options.join('')}</select>` : escapeText(book.processes[0].title);
  add(root,`<div class="process-tools">${selector}</div>`);
  const select = root.querySelector('select');
  const panels = book.processes.map(()=>{
    const panel = document.createElement('div');
    panel.className='builder';
    root.append(panel);
    return panel;
  });
  function choose() {
    const index = select?.selectedIndex ?? 0;
    panels.forEach((panel,i)=>panel.hidden=i!==index);
    if (!panels[index].childElementCount) scenarioBuilder(book.processes[index],panels[index]);
  }
  if (select) select.onchange=choose;
  choose();
}
if (book.processes.length) {
  addBuilder();
  add(document.getElementById('scenarios'),`<div class="process-print"><h3>Selected paths</h3>${book.processes.map(printedPaths).join('')}</div>`);
}
