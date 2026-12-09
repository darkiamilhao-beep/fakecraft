
(()=>{
 'use strict';
 const overlay=document.getElementById('fcJourneyOverlay');
 const canvas=document.getElementById('fcJourneyCanvas');
 const wrap=document.getElementById('fcJourneyMapWrap');
 const ctx=canvas&&canvas.getContext('2d');
 const coords=document.getElementById('fcJourneyCoords');
 const api=window.__fcJourneyMapData;
 if(!overlay||!canvas||!wrap||!ctx||!api)return;
 let radius=38,lastDraw=0,centerX=0,centerZ=0,followPlayer=true,dirty=true,lastRevision=-1;
 let drag=null,lastTap=null,pinchStart=0,pinchRadius=radius;
 const pointers=new Map(),tileCache=new Map();
 const textureTiles=new Map();
 const size=canvas.width;
 const clamp=(v,a,b)=>Math.max(a,Math.min(b,v));
 function getTextureTile(type){
  if(textureTiles.has(type))return textureTiles.get(type);
  const tile=document.createElement('canvas');tile.width=tile.height=16;
  const g=tile.getContext('2d'),img=api.textureImage(type);
  if(img&&(img.complete!==false||img.width)){try{g.drawImage(img,0,0,16,16)}catch(_){g.fillStyle=api.fallbackColor(type);g.fillRect(0,0,16,16)}}
  else{g.fillStyle=api.fallbackColor(type);g.fillRect(0,0,16,16)}
  textureTiles.set(type,tile);return tile;
 }
 function getTile(x,z){
  const key=x+','+z;
  let value=tileCache.get(key);
  if(!value){const top=api.getSurface(x,z);value={type:top.type,y:top.y};tileCache.set(key,value);if(tileCache.size>24000)tileCache.clear()}
  return value;
 }
 function draw(force=false){
  if(!overlay.classList.contains('open')||!api.isPlaying())return;
  const now=performance.now();if(!force&&!dirty&&now-lastDraw<380)return;
  if(!force&&now-lastDraw<380)return;
  lastDraw=now;dirty=false;
  const revision=api.revision();if(revision!==lastRevision){tileCache.clear();lastRevision=revision}
  if(followPlayer){centerX=Math.floor(api.player.x);centerZ=Math.floor(api.player.z)}
  const blocks=radius*2+1,cell=size/blocks;
  ctx.fillStyle='#0a100c';ctx.fillRect(0,0,size,size);
  for(let dz=-radius;dz<=radius;dz++)for(let dx=-radius;dx<=radius;dx++){
   const x=centerX+dx,z=centerZ+dz,tile=getTile(x,z),px=(dx+radius)*cell,pz=(dz+radius)*cell;
   ctx.drawImage(getTextureTile(tile.type),px,pz,cell+.25,cell+.25);
   const shade=clamp(.88+(tile.y-10)*.009,.68,1.08);
   if(shade<1){ctx.fillStyle='rgba(0,0,0,'+(1-shade).toFixed(3)+')';ctx.fillRect(px,pz,cell+.25,cell+.25)}
   else if(shade>1){ctx.fillStyle='rgba(255,255,255,'+((shade-1)*.42).toFixed(3)+')';ctx.fillRect(px,pz,cell+.25,cell+.25)}
  }
  // Grid discreta para ajudar a estimar distâncias.
  ctx.lineWidth=1;
  for(let i=0;i<=blocks;i+=5){const p=i*cell;ctx.strokeStyle='rgba(255,255,255,.13)';ctx.beginPath();ctx.moveTo(p,0);ctx.lineTo(p,size);ctx.moveTo(0,p);ctx.lineTo(size,p);ctx.stroke()}
  const monsters=api.monsters();
  if(Array.isArray(monsters))for(const m of monsters){
   const dx=m.x-centerX,dz=m.z-centerZ;if(Math.abs(dx)>radius||Math.abs(dz)>radius)continue;
   const x=(dx+radius+.5)*cell,z=(dz+radius+.5)*cell;
   ctx.fillStyle='#ed4545';ctx.strokeStyle='#260707';ctx.lineWidth=2;ctx.beginPath();ctx.arc(x,z,Math.max(2.5,cell*.25),0,Math.PI*2);ctx.fill();ctx.stroke();
  }
  ctx.save();ctx.translate((api.player.x-centerX+radius+.5)*cell,(api.player.z-centerZ+radius+.5)*cell);ctx.rotate(api.player.yaw);
  ctx.fillStyle='#ffdf36';ctx.strokeStyle='#211b00';ctx.lineWidth=3;ctx.beginPath();ctx.moveTo(0,-Math.max(9,cell*.7));ctx.lineTo(-Math.max(6,cell*.48),Math.max(7,cell*.55));ctx.lineTo(0,Math.max(4,cell*.25));ctx.lineTo(Math.max(6,cell*.48),Math.max(7,cell*.55));ctx.closePath();ctx.fill();ctx.stroke();ctx.restore();
  if(coords)coords.textContent='X: '+Math.floor(api.player.x)+' · Z: '+Math.floor(api.player.z)+' · Centro: '+centerX+', '+centerZ+' · '+blocks+'×'+blocks+' blocos';
 }
 function open(){if(!api.isPlaying())return;followPlayer=true;centerX=Math.floor(api.player.x);centerZ=Math.floor(api.player.z);dirty=true;overlay.classList.add('open');api.stopMovement();api.exitMouse();draw(true)}
 function close(){if(!overlay.classList.contains('open'))return;overlay.classList.remove('open');pointers.clear();drag=null;api.stopMovement();api.restoreMouse()}
 function toggle(){overlay.classList.contains('open')?close():open()}
 const toggleButton=document.getElementById('fcJourneyToggle');
 const closeButton=document.getElementById('fcJourneyClose');
 if(toggleButton)toggleButton.addEventListener('click',toggle);
 if(closeButton){
  closeButton.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();close()});
  closeButton.addEventListener('pointerup',e=>{if(e.pointerType==='touch'){e.preventDefault();e.stopPropagation();close()}},{passive:false});
  closeButton.addEventListener('touchend',e=>{e.preventDefault();e.stopPropagation();close()},{passive:false});
 }
 document.getElementById('fcJourneyPlus').addEventListener('click',()=>{radius=clamp(radius-7,12,100);dirty=true;draw(true)});
 document.getElementById('fcJourneyMinus').addEventListener('click',()=>{radius=clamp(radius+7,12,100);dirty=true;draw(true)});
 document.getElementById('fcJourneyCenter').addEventListener('click',()=>{followPlayer=true;centerX=Math.floor(api.player.x);centerZ=Math.floor(api.player.z);dirty=true;draw(true)});
 // O minimapa existente abre o mapa grande ao toque/clique.
 const mini=document.getElementById('liveMap');
 if(mini){mini.style.pointerEvents='auto';mini.style.cursor='pointer';mini.setAttribute('role','button');mini.setAttribute('tabindex','0');mini.setAttribute('aria-label','Abrir mapa completo');mini.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();toggle()});mini.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();toggle()}})}
 function onKey(e){
  const tag=(e.target&&e.target.tagName||'').toLowerCase();
  const editing=tag==='input'||tag==='textarea'||e.target?.isContentEditable;
  if(editing)return;
  if((e.key==='m'||e.key==='M'||e.code==='KeyM')&&!e.repeat&&!e.ctrlKey&&!e.altKey&&!e.metaKey){e.preventDefault();e.stopImmediatePropagation();toggle();return}
  if(overlay.classList.contains('open')){
   if(e.key==='Escape'){e.preventDefault();e.stopImmediatePropagation();close();return}
   e.preventDefault();e.stopImmediatePropagation();
  }
 }
 window.addEventListener('keydown',onKey,true);
 // Pan e zoom com mouse ou pointer; captura impede que o gesto chegue à câmera/jogador.
 function point(e){const r=canvas.getBoundingClientRect();return{x:e.clientX-r.left,y:e.clientY-r.top,w:r.width,h:r.height}}
 canvas.addEventListener('pointerdown',e=>{
  if(!overlay.classList.contains('open'))return;e.preventDefault();e.stopPropagation();
  canvas.setPointerCapture?.(e.pointerId);pointers.set(e.pointerId,{x:e.clientX,y:e.clientY});
  if(pointers.size===1){drag={x:e.clientX,y:e.clientY,moved:false};lastTap=point(e)}
  else if(pointers.size===2){const a=[...pointers.values()];pinchStart=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);pinchRadius=radius;drag=null}
 },{passive:false});
 canvas.addEventListener('pointermove',e=>{
  if(!pointers.has(e.pointerId))return;e.preventDefault();e.stopPropagation();
  const prev=pointers.get(e.pointerId);pointers.set(e.pointerId,{x:e.clientX,y:e.clientY});
  if(pointers.size>=2){const a=[...pointers.values()];const dist=Math.hypot(a[0].x-a[1].x,a[0].y-a[1].y);if(pinchStart>0){radius=clamp(Math.round(pinchRadius*pinchStart/Math.max(1,dist)),12,100);dirty=true;draw(true)}return}
  if(!drag)return;const dx=e.clientX-drag.x,dy=e.clientY-drag.y;if(Math.abs(dx)+Math.abs(dy)>3)drag.moved=true;
  const r=canvas.getBoundingClientRect(),worldPerPx=(radius*2+1)/Math.max(1,r.width);
  centerX-=dx*worldPerPx;centerZ-=dy*worldPerPx;drag.x=e.clientX;drag.y=e.clientY;followPlayer=false;dirty=true;draw(true);
 },{passive:false});
 function endPointer(e){
  if(!pointers.has(e.pointerId))return;e.preventDefault();e.stopPropagation();
  if(pointers.size===1&&drag&&!drag.moved){const p=point(e),blocks=radius*2+1,wx=Math.floor(centerX+(p.x/p.w-.5)*blocks),wz=Math.floor(centerZ+(p.y/p.h-.5)*blocks),tile=api.getSurface(wx,wz);if(coords)coords.textContent='Bloco: '+api.blockName(tile.type)+' · X: '+wx+' · Y: '+(tile.y-1)+' · Z: '+wz;}
  pointers.delete(e.pointerId);if(!pointers.size){drag=null;pinchStart=0}else if(pointers.size===1){const a=[...pointers.values()][0];drag={x:a.x,y:a.y,moved:true}}
 }
 canvas.addEventListener('pointerup',endPointer,{passive:false});canvas.addEventListener('pointercancel',endPointer,{passive:false});
 wrap.addEventListener('wheel',e=>{if(!overlay.classList.contains('open'))return;e.preventDefault();e.stopPropagation();radius=clamp(radius+(e.deltaY>0?5:-5),12,100);dirty=true;draw(true)},{passive:false});
 // Touch fallback para navegadores que ainda disparam touch events junto aos pointers.
 for(const name of ['touchstart','touchmove','touchend','touchcancel'])overlay.addEventListener(name,e=>{if(overlay.classList.contains('open')){e.preventDefault();e.stopPropagation()}},{passive:false,capture:true});
 // FPS fica dentro do minimapa, no canto superior direito; continua respeitando a opção Mostrar FPS.
 const fps=document.getElementById('fps');if(mini&&fps&&fps.parentElement!==mini){mini.appendChild(fps)}
 const loop=()=>{if(overlay.classList.contains('open'))draw();requestAnimationFrame(loop)};requestAnimationFrame(loop);
})();
