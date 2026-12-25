function installConceptMap(map) {
  const preview = map.querySelector('.illustration');
  const svg = preview.querySelector('svg');
  const viewer = document.createElement('dialog');
  viewer.setAttribute('aria-label', 'Concept map');
  viewer.innerHTML = `<div class="map-surface"></div>
    <button type="button" class="map-close" aria-label="Close concept map" autofocus>×</button>
    <div class="map-zoom">
      <button type="button" aria-label="Zoom out">−</button>
      <button type="button" aria-label="Zoom in">+</button>
    </div>`;
  map.append(viewer);
  const surface = viewer.querySelector('.map-surface');
  const drawing = svg.cloneNode(true);
  surface.setAttribute('role','img');
  surface.setAttribute('aria-label',preview.getAttribute('aria-label'));
  surface.append(drawing);

  // Keep the original links in the book. Dragging over a label in the
  // enlarged drawing must never take the reader away from the map.
  for (const node of svg.querySelectorAll('g[data-concept],g[data-link]')) {
    const {concept,link} = node.dataset;
    const id = concept === undefined ? book.conceptMap.links[link].relationship : book.conceptMap.entities[concept];
    if (!destinations.has(id)) continue;
    const anchor = document.createElementNS(node.namespaceURI,'a');
    anchor.setAttribute('href','#'+destinations.get(id));
    anchor.setAttribute('aria-label','View definition: '+node.textContent);
    node.replaceWith(anchor);
    anchor.append(node);
  }
  preview.setAttribute('role','group');
  const open = map.querySelector('.map-open');
  open.hidden = false;
  const [close,smaller,larger] = viewer.querySelectorAll('button');
  const pointers = new Map();
  let x = 0, y = 0, scale = 1;
  const clamp = (v,limit) => Math.max(-limit,Math.min(v,limit));
  function render() {
    const {width,height} = drawing.viewBox.baseVal;
    const fit = Math.min(surface.clientWidth/width,surface.clientHeight/height);
    x = clamp(x,Math.max(0,(width*fit*scale-surface.clientWidth)/2));
    y = clamp(y,Math.max(0,(height*fit*scale-surface.clientHeight)/2));
    drawing.style.transform = `translate(${x}px,${y}px) scale(${scale})`;
    smaller.disabled = scale===1;
    larger.disabled = scale===8;
  }
  // Keep the same point of the drawing under the moving pinch centre.
  function zoom(factor,from={x:0,y:0},to=from) {
    const next = Math.max(1,Math.min(8,scale*factor));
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
    if (e.button!==0 || pointers.size===2) return;
    surface.setPointerCapture(e.pointerId);
    pointers.set(e.pointerId,point(e));
  };
  surface.onpointermove = e=>{
    if (!pointers.has(e.pointerId)) return;
    const before = gesture();
    pointers.set(e.pointerId,point(e));
    const after = gesture();
    zoom(after.span/before.span,before,after);
  };
  surface.onlostpointercapture = surface.onpointercancel = surface.onpointerup = e=>pointers.delete(e.pointerId);
  surface.addEventListener('wheel',e=>{
    e.preventDefault();
    zoom(Math.exp(-e.deltaY*(e.deltaMode ? .05 : .002)),point(e));
  },{passive:false});
  const resize = new ResizeObserver(render);
  open.onclick = ()=>{
    x = y = 0;
    scale = 1;
    viewer.showModal();
    render();
    resize.observe(surface);
  };
  preview.onclick = e=>{
    if (!e.target.closest('a')) open.click();
  };
  close.onclick = ()=>viewer.close();
  // A browser can suppress the click immediately after a pinch or drag.
  viewer.addEventListener('touchend',e=>{
    const button = e.target.closest('button');
    if (!button || e.touches.length) return;
    const touch = e.changedTouches[0];
    if (document.elementFromPoint(touch.clientX,touch.clientY)!==button) return;
    e.preventDefault();
    button.click();
  },{passive:false});
  viewer.onclose = ()=>{
    pointers.clear();
    resize.disconnect();
  };
  smaller.onclick = ()=>zoom(1/1.5);
  larger.onclick = ()=>zoom(1.5);
  viewer.onkeydown = e=>{
    if (e.key==='+' || e.key==='=') zoom(1.5);
    else if (e.key==='-') zoom(1/1.5);
    else if (e.key==='0') zoom(1/scale);
    else if (e.key==='ArrowRight') x-=50;
    else if (e.key==='ArrowLeft') x+=50;
    else if (e.key==='ArrowDown') y-=50;
    else if (e.key==='ArrowUp') y+=50;
    else return;
    e.preventDefault();
    render();
  };
}
const conceptMap = article.querySelector('#concept-map');
if (conceptMap) installConceptMap(conceptMap);
