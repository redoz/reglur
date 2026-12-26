function installNavigation() {
  // Keep a single set of anchors and item numbers in both reading modes.
  const sections = [...article.querySelectorAll('section')];
  const sectionLinks = [...nav.querySelectorAll('a')];
  const owner = id=>book.catalog.find(x=>x.id===id)?.chapter;
  const parts = new Map();
  function registerPart(element,owners) {
    parts.set(element,new Set(owners.filter(Boolean)));
  }
  for (const el of article.querySelectorAll('.chapter')) registerPart(el,[chapters[el.dataset.owner]?.id]);
  // A chapter includes the endpoints of its relationships, and each
  // relationship incident on an entity it owns. Share the endpoint once.
  const map = article.querySelector('#concept-map');
  const subjects = new Map([...article.querySelectorAll('.graph .subject')].map(el=>[el.firstElementChild.dataset.domain,el]));
  for (const [id,el] of subjects) registerPart(el,[owner(id)]);
  for (const el of article.querySelectorAll('.graph .association')) {
    const {from,to} = el.dataset;
    const owners = [from,to,el.firstElementChild.dataset.domain].map(owner).filter(Boolean);
    registerPart(el,owners);
    for (const id of [from,to]) for (const name of owners) parts.get(subjects.get(id))?.add(name);
  }
  article.querySelectorAll('.life').forEach((el,i)=>registerPart(el,[lives[i].chapter,owner(lives[i].entity)]));
  article.querySelectorAll('.example').forEach((el,i)=>registerPart(el,[scenarios[i]?.chapter]));
  article.querySelectorAll('.checks li').forEach((el,i)=>registerPart(el,[owner(book.checkSources[i])]));
  article.querySelectorAll('#proofs .claim').forEach((el,i)=>registerPart(el,[proofs[i].chapter,...proofs[i].targets.map(owner)]));
  const scopes = new Map(chapters.slice(1).map(c=>[c,new Set([c.id,...descendants(c.id).map(x=>x.id)])]));
  const includes = (c,id)=>scopes.get(c).has(id);
  function hasSection(chapter,section) {
    return !chapter || [...parts].some(([el,ids])=>
      section.contains(el) && [...ids].some(id=>includes(chapter,id)));
  }
  const available = chapters.slice(1).filter(c=>[...parts.values()].some(ids=>[...ids].some(id=>includes(c,id))));
  const chapterHash = c=>'chapter-'+encodeURIComponent(c.id);
  if (available.length) {
    add(nav,`<div class="chapters"><span class="label">Chapters</span>
      <a href="#whole"><span class="title">Whole book</span></a>${available.map(c=>
        `<a href="#${chapterHash(c)}" class="${c.parent?'nested':''}"><span class="title">${noteText(c.title)}</span></a>`).join('')}</div>`);
  }
  const heading = document.createElement('header');
  heading.id='chapter-heading';
  article.querySelector('h1').after(heading);
  function previewDestination() {
    const link = nav.querySelector('a.wider:hover') || nav.querySelector('a.wider:focus-visible');
    const page = link?.hash.split('/')[0];
    const destination = page?.startsWith('#chapter-') ? page : '#whole';
    for (const chapter of nav.querySelectorAll('.chapters a')) {
      chapter.classList.toggle('destination',!!link && chapter.hash===destination);
    }
  }
  for (const link of sectionLinks) {
    for (const event of ['pointerenter','pointerleave','focus','blur']) {
      link.addEventListener(event,previewDestination);
    }
  }
  function showChapter(chapter) {
    heading.hidden = !chapter;
    heading.innerHTML = chapter ? `<h2>${noteText(chapter.title)}</h2><p>${noteText(chapter.description)}</p>` : '';
    for (const [el,ids] of parts) {
      el.hidden = !!chapter && ![...ids].some(id=>includes(chapter,id));
      const current = !!chapter && ids.has(chapter.id);
      if (current && el.matches('details.chapter:not(.current)')) revealDetails(el);
      el.classList.toggle('current',current);
    }
    if (map) {
      map.hidden = !map.querySelector('.subject:not([hidden]),.association:not([hidden])');
      map.toggleAttribute('data-filtered',!!chapter);
    }
    sections.forEach((section,i)=>{
      let destination = chapter;
      while (!hasSection(destination,section)) {
        destination = book.chapters.find(c=>c.id===destination.parent);
      }
      section.hidden = destination!==chapter;
      const link = sectionLinks[i];
      link.href = '#'+(destination?chapterHash(destination)+'/':'')+section.id;
      link.classList.toggle('wider',section.hidden);
      if (section.hidden) {
        link.title = `View ${link.querySelector('.title').textContent} in ${destination?.title || 'Whole book'}`;
        link.setAttribute('aria-label',link.title);
      } else {
        link.removeAttribute('title');
        link.removeAttribute('aria-label');
      }
    });
    for (const link of nav.querySelectorAll('.chapters a')) {
      const active = link.hash==='#'+(chapter?chapterHash(chapter):'whole');
      link.classList.toggle('active',active);
      if (active) link.setAttribute('aria-current','page'); else link.removeAttribute('aria-current');
    }
    previewDestination();
    for (const link of article.querySelectorAll('a[href^="#"]')) {
      const id = link.getAttribute('href').split('/').at(-1).replace(/^#/,'');
      const target = document.getElementById(id);
      const part = target?.closest('.chapter,.subject,.association,.life,.example,.checks li,#proofs .claim');
      const destination = chapter && part ? (part.hidden ? available.find(c=>parts.get(part)?.has(c.id)) : chapter) : null;
      link.setAttribute('href','#'+(destination?chapterHash(destination)+'/':'')+id);
    }
  }
  let destinationFlash;
  function revealTarget() {
    destinationFlash?.cancel();
    if (typeof hideTip==='function') hideTip();
    for (const panel of article.querySelectorAll('[popover]')) panel.hidePopover?.();
    const [page,fragment] = location.hash.slice(1).split('/');
    const chapter = available.find(c=>chapterHash(c)===page);
    showChapter(chapter);
    highlight();
    const anchor = chapter && !fragment ? heading : page==='whole' ? article.querySelector('h1') :
      document.getElementById((fragment || page)==='processes'?'builder':fragment || page);
    const target = anchor?.matches('section') ? anchor.firstElementChild : anchor;
    const viewer = article.querySelector('.map dialog[open]');
    if (viewer && !viewer.contains(target)) viewer.querySelector('.map-close').click();
    const restore = Number.isFinite(history.state?.readingPosition);
    if (target && !restore) revealDetails(target);
    if (map) {
      const item = target?.closest('.graph') ? target : null;
      const mode = item ? 'full' : history.state?.mapMode ?? map.dataset.mode;
      map.dispatchEvent(new CustomEvent('domainview',{detail:{mode,target:item}}));
    }
    if (restore) {
      scrollTo(0,history.state.readingPosition);
      highlight();
    }
    if (target?.matches('.case-panel')) {
      const link = article.querySelector(`.map svg a[href="#${target.id}"]`);
      if (!restore && !link?.closest('dialog')) link?.scrollIntoView({block:'nearest'});
      target.showPopover();
      target.querySelector('button').focus({preventScroll:true});
      return;
    }
    if (restore || !target) return;
    if (target.matches('.source-panel')) {
      const button=article.querySelector(`.source-button[popovertarget="${target.id}"]`);
      if (!button?.closest('dialog')) button?.scrollIntoView({block:'center'});
      target.showPopover?.({source:button});
      return;
    }
    if (target.matches('.step')) expandRow(target,true);
    if (target===heading || page==='whole') scrollTo(0,0);
    else if (!target.closest('dialog')) target.scrollIntoView({block:target.matches('details')?'start':'center'});
    const focus = target.querySelector(':scope > summary,:scope > h2') || target;
    const reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
    const color = 'color-mix(in srgb,var(--teal) 24%,var(--paper))';
    destinationFlash = focus.animate([
      {backgroundColor:color,offset:0},
      {backgroundColor:color,offset:reduced ? 1 : .25}
    ],reduced ? 900 : 1900);
  }
  addEventListener('hashchange',revealTarget);
  document.addEventListener('click',event=>{
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey || event.defaultPrevented) return;
    const link = event.target.closest('a[href^="#"]');
    if (!link) return;
    if (location.hash && link.getAttribute('href') === location.hash) {
      history.replaceState(null,'');
      revealTarget();
    } else history.replaceState({readingPosition:scrollY,mapMode:map?.dataset.mode},'');
  });
  revealTarget();
  function highlight() {
    const links = sectionLinks.filter((_,i)=>!sections[i].hidden);
    const atEnd = scrollY > 0 && scrollY + innerHeight >= document.documentElement.scrollHeight - 2;
    const current = atEnd ? links.at(-1) : links.filter(a => sections[sectionLinks.indexOf(a)].getBoundingClientRect().top<=75).pop() || links[0];
    for (const a of sectionLinks) {
      a.classList.toggle('active',a===current);
      if (a===current) a.setAttribute('aria-current','location');
      else a.removeAttribute('aria-current');
    }
  }
  addEventListener('scroll',highlight,{passive:true});
  highlight();
  const contents = document.getElementById('contents');
  function toggleContents(open) {
    document.querySelector('aside').classList.toggle('expanded',open);
    contents.setAttribute('aria-expanded',String(open));
  }
  contents.onclick = () => toggleContents(contents.getAttribute('aria-expanded')!=='true');
  nav.onclick = event => {
    if (event.target.closest('a[href]')) toggleContents(false);
  };
}
let folded = [];
addEventListener('beforeprint',()=> {
  folded = [...document.querySelectorAll('details:not([open],.branch,.implication,.model-checks,.formal:not(.fallback))')];
  folded.forEach(d=>d.open=true);
});
addEventListener('afterprint',()=>folded.forEach(d=>d.open=false));

installNavigation();
