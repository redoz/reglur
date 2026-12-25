// Lean fixes the order and endpoints. Measure the rendered rows so arrows
// follow wrapped fields, notes and chapter selections.
function connectDomain(graph) {
  const drawing = graph.querySelector('.connections');
  const bands = [...graph.querySelectorAll('.domain-band')];
  const edges = [...graph.querySelectorAll('.association')];
  const nodes = new Map([...graph.querySelectorAll('.node')].map(el=>[el.dataset.domain,el]));
  const groups = (book.conceptMap?.groups ?? []).map(({title,members,above})=>{
    const cards = members.map(id=>nodes.get(id)?.closest('.subject'));
    if (cards[0]?.closest('.domain-sheet')) {
      return {title,above,cards:cards.map(card=>card.closest('.domain-band')),links:[]};
    }
    const links = edges.filter(e=>members.includes(e.dataset.from) && members.includes(e.dataset.to));
    return {title,above,cards,links};
  });
  function boundary({title,above,cards,links}) {
    if (cards.some(card=>!card?.offsetWidth)) return '';
    const parts = cards.concat(links.filter(edge=>edge.offsetWidth));
    const left = Math.min(...parts.map(el=>el.offsetLeft))-16;
    const right = Math.max(...parts.map(el=>el.offsetLeft+el.offsetWidth))+16;
    const top = Math.min(...parts.map(el=>el.offsetTop))-(above ? 36 : 26);
    const bottom = Math.max(...parts.map(el=>el.offsetTop+el.offsetHeight))+(above ? 26 : 36);
    return `<rect class="snapshot" x="${left}" y="${top}" width="${right-left}" height="${bottom-top}"/>
      <text class="snapshot-title" x="${(left+right)/2}" y="${above ? top+23 : bottom-11}">${escapeText(title)}</text>`;
  }
  function draw() {
    if (!graph.offsetWidth) return;
    const rows = bands.filter(el=>el.offsetWidth);
    const center = el=>el.offsetLeft+el.offsetWidth/2;
    const middle = el=>el.offsetTop+el.offsetHeight/2;
    const visible = edges.filter(el=>el.offsetWidth);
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
      const destination = edge.nextElementSibling;
      if (destination?.hasAttribute('data-destination')) {
        const x = a.offsetLeft+a.offsetWidth, y = destination.offsetLeft-10;
        const source = Math.max(a.offsetTop+14,Math.min(mid,a.offsetTop+a.offsetHeight-14));
        count(edge,'source',x+42,mid,false,true);
        count(edge,'target',y,mid,true,true);
        start = `M${x} ${source} C${x+24} ${source} ${x+16} ${mid} ${x+48} ${mid} H${left}`;
        end = `M${right} ${mid} H${y} m-6 -4 l6 4 -6 4`;
      } else if (column==='across') {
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

function installConceptMap(map) {
  const header = map.querySelector('header');
  const fields = map.querySelector('.map-fields');
  const frame = map.querySelector('.map-frame');
  const canvas = map.querySelector('.map-canvas');
  const graph = map.querySelector('.graph');
  const draw = connectDomain(graph);
  const preview = map.querySelector('.illustration');
  // The preview and viewer share the same drawing, including its line breaks.
  frame.setAttribute('role','img');
  frame.setAttribute('aria-label',book.conceptMap?.description || 'Domain model');
  canvas.inert = true;
  // Filtered chapters use the flexible layout at both sizes.
  const headings = graph.querySelectorAll('.node > h4,.edge > b');
  for (const heading of headings) {
    const link = document.createElement('a');
    link.append(heading.firstChild);
    heading.prepend(link);
  }
  const viewer = document.createElement('dialog');
  viewer.setAttribute('aria-label', 'Domain model');
  viewer.innerHTML = `<div class="map-surface"></div>
    <button type="button" class="map-close" aria-label="Close domain model" autofocus>×</button>
    <div class="map-zoom">
      <button type="button" aria-label="Zoom out">−</button>
      <button type="button" aria-label="Zoom in">+</button>
    </div>`;
  map.append(viewer);
  const surface = viewer.querySelector('.map-surface');
  for (const reference of graph.querySelectorAll('[data-destination]')) {
    const id = destinations.get(reference.dataset.destination);
    if (id) reference.href = '#'+id;
  }
  for (const node of map.querySelectorAll('g[data-concept],g[data-link],g[data-target]')) {
    const {concept,link,target} = node.dataset;
    const id = link === undefined ? book.conceptMap.entities[concept ?? target] : book.conceptMap.links[link].relationship;
    if (!destinations.has(id)) continue;
    const anchor = document.createElementNS(node.namespaceURI,'a');
    anchor.setAttribute('href','#'+destinations.get(id));
    anchor.setAttribute('aria-label','View definition: '+node.querySelector('.identity,.edge-label,.target-name').textContent);
    node.replaceWith(anchor);
    anchor.append(node);
  }
  preview?.setAttribute('role','group');
  const open = map.querySelector('.map-open');
  header.hidden = false;
  const [close,smaller,larger] = viewer.querySelectorAll('button');
  const pointers = new Map();
  let x = 0, y = 0, scale = 1, position = 0, dragged = false;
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
    reset();
    draw();
  }
  fields.onclick = ()=>{
    const scrolled = !viewer.open && map.getBoundingClientRect().top<0;
    show(map.dataset.mode==='minimized' ? 'full' : 'minimized');
    if (scrolled) map.scrollIntoView({block:'start'});
    if (!matchMedia('(prefers-reduced-motion: reduce)').matches)
      canvas.animate([{opacity:.3},{opacity:1}],{duration:180});
  };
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
      const top = frame.getBoundingClientRect().top + scrollY;
      const available = Math.max(innerHeight*.65,innerHeight-top-24);
      const fit = Math.min(1,frame.clientWidth/width,available/height);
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
    position = scrollY;
    viewer.prepend(fields);
    surface.append(canvas);
    canvas.inert = false;
    viewer.showModal();
    reset();
    draw();
  };
  frame.onclick = ()=>open.click();
  function restore() {
    if (canvas.parentElement===frame) return;
    pointers.clear();
    header.prepend(fields);
    frame.append(canvas);
    canvas.inert = true;
    reset();
    draw();
    scrollTo(0,position);
  }
  close.onclick = ()=>{
    viewer.close();
    restore();
  };
  viewer.oncancel = e=>{
    e.preventDefault();
    close.click();
  };
  // A link to a specific field or declaration should be readable immediately.
  function focusItem(target) {
    const item = target.closest('.subject,.association')?.firstElementChild;
    if (!item?.offsetWidth) return;
    const view = surface.getBoundingClientRect(), box = item.getBoundingClientRect();
    const factor = Math.min(item.offsetWidth,view.width-16)/box.width;
    const focus = target.matches('.row') ? target.getBoundingClientRect() : box;
    zoom(Math.max(1,factor),{
      x:box.left+box.width/2-view.left-view.width/2,
      y:focus.top+focus.height/2-view.top-view.height/2
    },{x:0,y:0});
  }
  map.addEventListener('domainview',e=>{
    const {mode,target} = e.detail;
    if (!target && viewer.open) close.click();
    show(mode);
    if (target) {
      if (!viewer.open) open.click();
      focusItem(target);
    }
  });
  show(relations.length ? 'minimized' : 'full');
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
}
const conceptMap = article.querySelector('#concept-map');
if (conceptMap) installConceptMap(conceptMap);
