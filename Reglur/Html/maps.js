// Lean fixes the order and endpoints. Measure the rendered rows so arrows
// follow wrapped fields, notes and chapter selections.
function connectDomain(graph) {
  const drawing = graph.querySelector('.connections');
  const bands = [...graph.querySelectorAll('.domain-band')];
  const edges = [...graph.querySelectorAll('.association')];
  const nodes = new Map([...graph.querySelectorAll('.node')].map(el=>[el.dataset.domain,el]));
  const {width:networkWidth,positions} = book.conceptMap;
  const position = el=>positions[el.firstElementChild.dataset.domain];
  if (networkWidth) graph.classList.add('network');
  const scale = 2;
  const groups = (book.conceptMap?.groups ?? []).map(({title,members,above,titleX})=>{
    const cards = members.map(id=>nodes.get(id)?.closest('.subject'));
    const links = networkWidth ? [] : edges.filter(e=>members.includes(e.dataset.from) && members.includes(e.dataset.to));
    return {title,above,cards,links,titleX};
  });
  function boundary({title,above,cards,links,titleX}) {
    if (cards.some(card=>!card?.offsetWidth)) return '';
    const parts = cards.concat(links.filter(edge=>edge.offsetWidth));
    const left = Math.min(...parts.map(el=>el.offsetLeft))-16;
    const right = Math.max(...parts.map(el=>el.offsetLeft+el.offsetWidth))+16;
    const top = Math.min(...parts.map(el=>el.offsetTop))-(networkWidth ? 78 : above ? 36 : 26);
    const bottom = Math.max(...parts.map(el=>el.offsetTop+el.offsetHeight))+(networkWidth ? 58 : above ? 26 : 36);
    const x = titleX ? titleX*scale : (left+right)/2;
    return `<rect class="snapshot" x="${left}" y="${top}" width="${right-left}" height="${bottom-top}"/>
      <text class="snapshot-title" x="${x}" y="${above ? top+19 : bottom-11}">${escapeText(title)}</text>`;
  }
  // Stretch the compact drawing between its tracks. Each track grows just
  // enough for the visible properties and notes, including on filtered maps.
  function network(visible) {
    const items = [...graph.querySelectorAll('.subject,.association')].filter(el=>el.offsetWidth);
    const levels = new Map();
    for (const el of items) {
      const {y,route} = position(el);
      if (!levels.has(y)) levels.set(y,[]);
      levels.get(y).push(el);
      if (route && !levels.has(route.bendY)) levels.set(route.bendY,[]);
    }
    const tracks = new Map();
    let top = 24;
    for (const y of [...levels.keys()].sort((a,b)=>a-b)) {
      const row = levels.get(y);
      const cards = row.some(el=>el.classList.contains('subject'));
      const centers = row.map(el=>cards ? el.offsetHeight/2 :
        el.firstElementChild.offsetTop+el.firstElementChild.offsetHeight/2);
      if (cards) top+=82;
      top+=Math.max(6,...centers);
      tracks.set(y,top);
      for (const [i,el] of row.entries()) {
        el.style.left = (position(el).x*scale-el.offsetWidth/2)+'px';
        el.style.top = (top-centers[i])+'px';
      }
      top+=Math.max(6,...row.map((el,i)=>el.offsetHeight-centers[i]))+(cards ? 70 : 20);
    }
    graph.style.width = networkWidth*scale+'px';
    graph.style.height = top+'px';
    let paths = groups.map(boundary).join('');
    const counts = [];
    for (const edge of visible) {
      const {y,route:{sourceX,bendX,bendY,targetX}} = position(edge);
      const port = (key,end,level,at)=>{
        const card = nodes.get(edge.dataset[key]).parentElement;
        const above = level<position(card).y;
        const count = edge.querySelector(`[data-end="${end}"]`);
        const side = card.offsetTop+(above ? 0 : card.offsetHeight);
        counts.push({edge,count,side,above,x:scale*at});
        return side;
      };
      const start = port('from','source',y,sourceX), stop = port('to','target',bendY,targetX);
      const tip = stop>tracks.get(bendY) ? 'm-5 -8 l5 8 5 -8' : 'm-5 8 l5 -8 5 8';
      paths+=`<path d="M${sourceX*scale} ${start} V${tracks.get(y)} H${bendX*scale} V${tracks.get(bendY)} H${targetX*scale} V${stop} ${tip}"/>`;
    }
    // Stagger the bounds where several arrows meet the same side.
    const lanes = new Map();
    for (const {edge,count,side,above,x} of counts.sort((a,b)=>a.x-b.x)) {
      const left = x-count.offsetWidth/2;
      const ends = lanes.get(side) ?? [];
      let level = ends.findIndex(right=>right+3<left);
      if (level<0) level = ends.length;
      ends[level] = left+count.offsetWidth;
      lanes.set(side,ends);
      const offset = 12+level*(count.offsetHeight+3);
      count.style.left = (left-edge.offsetLeft)+'px';
      count.style.top = (side-edge.offsetTop+(above ? -offset-count.offsetHeight : offset))+'px';
    }
    drawing.innerHTML = paths;
  }
  function draw() {
    if (graph.hidden) return;
    const visible = edges.filter(el=>el.offsetWidth);
    if (networkWidth) return network(visible);
    if (!graph.offsetWidth) return;
    const rows = bands.filter(el=>el.offsetWidth);
    const center = el=>el.offsetLeft+el.offsetWidth/2;
    const middle = el=>el.offsetTop+el.offsetHeight/2;
    const width = graph.clientWidth;
    let paths = groups.map(boundary).join('');
    function count(edge,end,x,y,left,above) {
      const el = edge.querySelector(`[data-end="${end}"]`);
      el.style.left = (left ? x-el.offsetWidth-8 : x+8)+'px';
      el.style.top = (above ? y-el.offsetHeight-5 : y+5)+'px';
    }
    // Order incident lines by label position, leaving room for each count.
    function port(node,edge,key) {
      const group = visible.filter(e=>e.dataset.column!=='across' && e.dataset[key]===edge.dataset[key]);
      const label = center(edge.firstElementChild);
      if (group.length<=2 && Math.abs(label-center(node))<node.offsetWidth*.38) return label;
      if (group.length>1 && edge.dataset.column==='branch') {
        return center(node)+Math.sign(label-center(node))*node.offsetWidth*.4;
      }
      group.sort((a,b)=>center(a.firstElementChild)-center(b.firstElementChild));
      return node.offsetLeft+node.offsetWidth*(group.indexOf(edge)+.5)/group.length;
    }
    const down = ' m-4 -6 l4 6 4 -6';
    for (const [i,edge] of visible.entries()) {
      const {from,to,column} = edge.dataset;
      const a = nodes.get(from), b = nodes.get(to), label = edge.firstElementChild;
      if (!a?.offsetWidth || !b?.offsetWidth) continue;
      const left = label.offsetLeft, right = left+label.offsetWidth, mid = middle(label);
      let start, end;
      if (column==='across') {
        const x = a.offsetLeft+a.offsetWidth, y = b.offsetLeft;
        const level = el=>Math.max(el.offsetTop+14,Math.min(mid,el.offsetTop+el.offsetHeight-14));
        count(edge,'source',x,level(a),false,true);
        count(edge,'target',y,level(b),true,true);
        start = `M${x} ${level(a)} H${x+84} L${left} ${mid}`;
        end = `M${right} ${mid} L${y-84} ${level(b)} H${y} m-6 -4 l6 4 -6 4`;
      } else {
        const x = port(a,edge,'from'), y = port(b,edge,'to');
        const top = a.offsetTop+a.offsetHeight, bottom = b.offsetTop;
        count(edge,'source',x,top,x<center(a),false);
        count(edge,'target',y,bottom,y<center(b),true);
        if (column==='branch') {
          start = `M${x} ${top} V${mid} H${x<y?left:right}`;
          end = `M${x<y?right:left} ${mid} H${y} V${bottom}`;
        } else {
          const row = edge.closest('.domain-band'), target = b.closest('.domain-band');
          const next = rows[rows.indexOf(row)+1];
          const bypass = column.startsWith('outer-');
          const first = bypass ? rows[rows.indexOf(a.closest('.domain-band'))+1] : row;
          const turn = first.offsetTop-29, approach = target.offsetTop-29;
          const cx = center(label);
          start = `M${x} ${top} V${turn-7} C${x} ${turn} ${cx} ${turn} ${cx} ${turn+7} V${label.offsetTop}`;
          end = `M${cx} ${label.offsetTop+label.offsetHeight}`;
          if (next===target || bypass) {
            end+=` V${approach-7} C${cx} ${approach} ${y} ${approach} ${y} ${approach+7} V${bottom}`;
          } else {
            // Return paths and skipped rows use the gutters, outside the notes.
            const inset = 6+i%3*5;
            const rail = cx+y<width ? inset : width-inset;
            end+=` V${(next?.offsetTop ?? graph.offsetHeight)-16} H${rail} V${approach} H${y} V${bottom}`;
          }
        }
        end+=down;
      }
      paths+=`<path d="${start}"/><path d="${end}"/>`;
    }
    drawing.innerHTML = paths;
  }
  const observer = new ResizeObserver(draw);
  for (const part of [graph,...bands,...nodes.values(),...edges]) observer.observe(part);
  return draw;
}

function mapLink(node,href,label) {
  const anchor = document.createElementNS(node.namespaceURI,'a');
  anchor.setAttribute('href',href);
  anchor.setAttribute('aria-label',label);
  node.replaceWith(anchor);
  anchor.append(node);
  return anchor;
}

function installUseCaseMap(map) {
  const codes = map.querySelector('[data-goals]').dataset.goals.split(' ');
  for (const panel of map.querySelectorAll('.case-panel')) {
    panel.popover = 'auto';
    panel.role = 'dialog';
  }
  for (const node of map.querySelectorAll('[data-goal]')) {
    const label = node.querySelector('title') || node.querySelector('text');
    const code = codes[node.dataset.goal];
    const link = mapLink(node,'#'+code,label.textContent);
    if (document.getElementById(code)?.matches('.case-panel')) {
      link.dataset.tipPanel = code;
      link.setAttribute('aria-haspopup','dialog');
    }
  }
  for (const node of map.querySelectorAll('[data-actor]')) {
    const actor = mapLink(node,'#actor-'+node.dataset.actor,book.useCaseMap.actors[node.dataset.actor]);
    actor.setAttribute('aria-haspopup','dialog');
  }
  for (const title of map.querySelectorAll('text > title')) {
    const target = title.closest('a') || title.parentElement;
    target.dataset.tip = title.textContent;
    target.setAttribute('aria-label',title.textContent);
    if (!target.matches('a')) target.setAttribute('tabindex','0');
    title.remove();
  }
  installMapViewer(map,{inlineLinks:true});
}

function installConceptMap(map) {
  const fields = map.querySelector('.map-fields');
  const frame = map.querySelector('.map-frame');
  const canvas = map.querySelector('.map-canvas');
  const graph = map.querySelector('.graph');
  const draw = connectDomain(graph);
  const preview = map.querySelector('.illustration');
  // The preview and viewer share the same drawing, including its line breaks.
  frame.setAttribute('role','img');
  frame.setAttribute('aria-label',book.conceptMap?.description || 'Domain model');
  // Filtered chapters use the flexible layout at both sizes.
  const headings = graph.querySelectorAll('.node > h4,.edge > b');
  for (const heading of headings) {
    const link = document.createElement('a');
    link.append(heading.firstChild);
    heading.prepend(link);
  }
  for (const node of map.querySelectorAll('g[data-concept],g[data-link]')) {
    const {concept,link} = node.dataset;
    const id = link === undefined ? book.conceptMap.entities[concept] : book.conceptMap.links[link].relationship;
    if (!destinations.has(id)) continue;
    mapLink(node,'#'+destinations.get(id),'View definition: '+node.querySelector('.identity,.edge-label').textContent);
  }
  preview?.setAttribute('role','group');
  const {viewer,reset,focusItem} = installMapViewer(map,{draw,controls:[fields]});
  function show(mode) {
    const compact = mode==='minimized';
    const fixed = compact && preview && !map.hasAttribute('data-filtered');
    if (preview) preview.hidden = !fixed;
    graph.hidden = !!fixed;
    canvas.classList.toggle('minimized',compact);
    const prefix = map.hasAttribute('data-filtered') ? location.hash.split('/')[0]+'/' : '#';
    for (const heading of headings) {
      const link = heading.firstElementChild;
      const description = link.querySelector('[data-tip]');
      if (description) description.tabIndex = compact ? -1 : 0;
      if (compact && !fixed) link.href = prefix+heading.parentElement.id;
      else link.removeAttribute('href');
    }
    fields.textContent = compact ? 'Show properties' : 'Hide properties';
    fields.setAttribute('aria-expanded',String(!compact));
    map.dataset.mode = mode;
    draw();
    reset();
  }
  fields.onclick = ()=>{
    const scrolled = !viewer.open && map.getBoundingClientRect().top<0;
    show(map.dataset.mode==='minimized' ? 'full' : 'minimized');
    if (scrolled) map.scrollIntoView({block:'start'});
    if (!matchMedia('(prefers-reduced-motion: reduce)').matches)
      canvas.animate([{opacity:.3},{opacity:1}],{duration:180});
  };
  map.addEventListener('domainview',e=>{
    const {mode,target} = e.detail;
    show(mode);
    if (target) {
      const item = target.closest('.subject,.association')?.firstElementChild;
      focusItem(item,target.matches('.row') ? target : item);
    }
  });
  show(relations.length ? 'minimized' : 'full');
}

// Move the same canvas between the reading pane and the dialog. Only the
// drawing knows how to lay itself out or what its links mean.
function installMapViewer(map,{draw,controls=[],inlineLinks=false}={}) {
  const header = map.querySelector('header');
  const open = map.querySelector('.map-open');
  const frame = map.querySelector('.map-frame');
  const canvas = map.querySelector('.map-canvas');
  const preview = canvas.querySelector('.illustration');
  if (preview) preview.style.width = (preview.querySelector('svg').viewBox.baseVal.width+32)+'px';
  const viewer = document.createElement('dialog');
  viewer.setAttribute('aria-label',map.dataset.title);
  viewer.innerHTML = `<div class="map-surface"></div>
    <button type="button" class="map-close" autofocus>×</button>
    <div class="map-zoom">
      <button type="button" aria-label="Zoom out">−</button>
      <button type="button" aria-label="Zoom in">+</button>
    </div>`;
  map.append(viewer);
  const surface = viewer.querySelector('.map-surface');
  const [close,smaller,larger] = viewer.querySelectorAll('button');
  close.setAttribute('aria-label','Close '+map.dataset.title.toLowerCase());
  canvas.inert = !inlineLinks;
  header.hidden = false;
  map.classList.add('ready');
  const pointers = new Map();
  let x = 0, y = 0, scale = 1, position = 0, dragged = false;
  const clamp = (v,limit) => Math.max(-limit,Math.min(v,limit));
  let maxScale = 8;
  // The canvas transform scales even SVG non-scaling strokes. Express one
  // screen pixel in drawing units, including the initial fit.
  function transformCanvas(factor) {
    if (!factor) return;
    canvas.style.setProperty('--inverse-scale',1/factor);
    canvas.style.transform = `translate(${x}px,${y}px) scale(${factor})`;
  }
  function render() {
    const width = canvas.offsetWidth, height = canvas.offsetHeight;
    if (!width || !height) return;
    if (!viewer.open) {
      const fit = frame.clientWidth/width;
      frame.style.height = Math.ceil(height*fit)+'px';
      transformCanvas(fit);
      return;
    }
    const fit = Math.min(surface.clientWidth/width,surface.clientHeight/height);
    if (!fit) return;
    maxScale = Math.max(8,2/fit);
    scale = Math.min(scale,maxScale);
    x = clamp(x,Math.max(0,(width*fit*scale-surface.clientWidth)/2));
    y = clamp(y,Math.max(0,(height*fit*scale-surface.clientHeight)/2));
    transformCanvas(fit*scale);
    smaller.disabled = scale===1;
    larger.disabled = scale===maxScale;
  }
  function reset() {
    x = y = 0;
    scale = 1;
    render();
  }
  // Keep the same point of the drawing under the moving pinch centre.
  function zoom(factor,from={x:0,y:0},to=from) {
    hideTip();
    const next = Math.max(1,Math.min(maxScale,scale*factor));
    x = to.x + (x-from.x)*next/scale;
    y = to.y + (y-from.y)*next/scale;
    scale = next;
    render();
  }
  const point = e => {
    const rect = surface.getBoundingClientRect();
    return {x:e.clientX-rect.x-rect.width/2,y:e.clientY-rect.y-rect.height/2};
  };
  function gesture() {
    const [a,b] = pointers.values();
    if (!b) return {...a,span:1};
    return {x:(a.x+b.x)/2,y:(a.y+b.y)/2,span:Math.max(1,Math.hypot(a.x-b.x,a.y-b.y))};
  }
  surface.onpointerdown = e=>{
    if (e.button!==0 || pointers.size===2 || e.target.closest('[popover]')) return;
    dragged = pointers.size>0;
    const start = point(e);
    (e.target.closest('button,a[href],[data-tip]') || surface).setPointerCapture(e.pointerId);
    pointers.set(e.pointerId,{...start,start});
  };
  surface.onpointermove = e=>{
    if (!pointers.has(e.pointerId)) return;
    const {start} = pointers.get(e.pointerId), current = point(e);
    if (!dragged && Math.hypot(current.x-start.x,current.y-start.y)<4) return;
    dragged = true;
    e.stopPropagation();
    const before = gesture();
    pointers.set(e.pointerId,{...current,start});
    const after = gesture();
    zoom(after.span/before.span,before,after);
  };
  surface.addEventListener('click',e=>{
    if (dragged && e.detail && !e.target.closest('[popover]')) {
      e.preventDefault();
      e.stopPropagation();
    }
  },true);
  surface.onlostpointercapture = surface.onpointercancel = surface.onpointerup = e=>pointers.delete(e.pointerId);
  surface.addEventListener('wheel',e=>{
    if (e.target.closest('[popover]')) return;
    e.preventDefault();
    zoom(Math.exp(-e.deltaY*(e.deltaMode ? .05 : .002)),point(e));
  },{passive:false});
  const resize = new ResizeObserver(()=>render());
  resize.observe(canvas);
  resize.observe(header);
  resize.observe(surface);
  addEventListener('resize',render);
  open.onclick = ()=>{
    hideTip();
    position = scrollY;
    viewer.prepend(...controls);
    surface.append(canvas);
    canvas.inert = false;
    viewer.showModal();
    draw?.();
    reset();
  };
  frame.onclick = e=>{
    if (!e.target.closest('a,[data-tip],[popover]')) open.click();
  };
  function restore() {
    if (canvas.parentElement===frame) return;
    pointers.clear();
    header.prepend(...controls);
    frame.append(canvas);
    canvas.inert = !inlineLinks;
    draw?.();
    reset();
    scrollTo(0,position);
  }
  close.onclick = ()=>{
    hideTip();
    viewer.close();
    restore();
  };
  viewer.oncancel = e=>{
    e.preventDefault();
    close.click();
  };
  function focusItem(item,target) {
    if (!viewer.open) open.click();
    if (!item?.offsetWidth) return;
    const view = surface.getBoundingClientRect(), box = item.getBoundingClientRect();
    const factor = Math.min(item.offsetWidth,view.width-16)/box.width;
    const focus = target.getBoundingClientRect();
    zoom(Math.max(1,factor),{
      x:box.left+box.width/2-view.left-view.width/2,
      y:focus.top+focus.height/2-view.top-view.height/2
    },{x:0,y:0});
  }
  // A browser can suppress the click immediately after a pinch or drag.
  viewer.addEventListener('touchend',e=>{
    const button = e.target.closest('button');
    if (!button || surface.contains(button) || e.touches.length) return;
    const touch = e.changedTouches[0];
    if (document.elementFromPoint(touch.clientX,touch.clientY)!==button) return;
    e.preventDefault();
    button.click();
  },{passive:false});
  smaller.onclick = ()=>zoom(1/1.5);
  larger.onclick = ()=>zoom(1.5);
  viewer.onkeydown = e=>{
    if (e.target.closest('[popover]') || e.ctrlKey || e.metaKey || e.altKey) return;
    if (e.key==='+' || e.key==='=') zoom(1.5);
    else if (e.key==='-') zoom(1/1.5);
    else if (e.key==='0') zoom(1/scale);
    else if (e.key==='ArrowRight') x-=50;
    else if (e.key==='ArrowLeft') x+=50;
    else if (e.key==='ArrowDown') y-=50;
    else if (e.key==='ArrowUp') y+=50;
    else return;
    hideTip();
    e.preventDefault();
    render();
  };
  reset();
  return {viewer,reset,focusItem};
}
const conceptMap = article.querySelector('#concept-map');
if (conceptMap) installConceptMap(conceptMap);
const useCaseMap = article.querySelector('#use-case-map');
if (useCaseMap) installUseCaseMap(useCaseMap);
