
(function(){
const SIZE=48,H=32;
const TYPES=[null,
 {n:"Grama",c:[0x5fa03a,0x8a5a30,0x7a5230]},
 {n:"Terra",c:[0x8a5a30]},
 {n:"Pedra",c:[0x8c8c8c]},
 {n:"Madeira",c:[0xb98a4e]},
 {n:"Folha",c:[0x2f7a2a]},
 {n:"Tijolo",c:[0xa8453a]},{n:"Areia",c:[0xe3d49a]}, {n:"Neve",c:[0xf2f6fa]},{n:"Obsidiana",c:[0x2b2340]},
 {n:"Tábuas",c:[0xb8874b]},{n:"Gravetos",c:[0x9a6a36]},{n:"Bancada de craft",c:[0x9b6536]},
 {n:"Pedregulho",c:[0x77766f]},{n:"Picareta de madeira",c:[0x9b7448]},{n:"Espada de madeira",c:[0x9b7448]},
 {n:"Picareta de pedra",c:[0x858585]},{n:"Espada de pedra",c:[0x858585]}];
const hex=c=>"#"+c.toString(16).padStart(6,"0");
const inv=Array(TYPES.length).fill(0),hot=[0,0,0,0,0,0,0,0,0];
const hotN=[0,0,0,0,0,0,0,0,0];
const bag=Array.from({length:27},()=>({t:0,n:0}));
function syncInvTotals(){
 for(let t=1;t<TYPES.length;t++)inv[t]=0;
 for(let i=0;i<9;i++){if(hot[i]&&hotN[i]>0)inv[hot[i]]=(inv[hot[i]]||0)+hotN[i];else if(!hotN[i])hot[i]=0}
 for(let i=0;i<27;i++){const s=bag[i];if(s.t&&s.n>0)inv[s.t]=(inv[s.t]||0)+s.n;else{s.t=0;s.n=0}}
}
function addToInventory(type,count){
 if(!type||!TYPES[type]||count<=0)return 0;
 let left=count;
 for(let i=0;i<9&&left>0;i++){if(hot[i]===type&&hotN[i]<MAX_STACK){const m=Math.min(MAX_STACK-hotN[i],left);hotN[i]+=m;left-=m}}
 for(let i=0;i<27&&left>0;i++){if(bag[i].t===type&&bag[i].n<MAX_STACK){const m=Math.min(MAX_STACK-bag[i].n,left);bag[i].n+=m;left-=m}}
 for(let i=0;i<9&&left>0;i++){if(!hot[i]||hotN[i]<=0){const m=Math.min(MAX_STACK,left);hot[i]=type;hotN[i]=m;left-=m}}
 for(let i=0;i<27&&left>0;i++){if(!bag[i].t||bag[i].n<=0){const m=Math.min(MAX_STACK,left);bag[i].t=type;bag[i].n=m;left-=m}}
 syncInvTotals();return count-left;
}
let cur=1,leafSrc=[],waterMesh=null;
// terreno
const world=new Uint8Array(SIZE*H*SIZE);
const idx=(x,y,z)=>x+SIZE*(z+SIZE*y);
// Gerenciador de chunks: dados compactos 16x300x16 e malha greedy por faces visíveis.
const CH=16, CHH=300;let infiniteWorld=false,worldSeed=7,chunkEdits={},legacyBlocks=null;
const chunkData=new Map(),chunkMeshes=new Map(),chunkWater=new Map(),chunkBuildQueue=[],chunkBuildSet=new Set(),chunkGenQueue=[],chunkGenSet=new Set();
let streamCenter='',streamRadius=2,lastFogDist=0;
const ck=(cx,cz)=>cx+','+cz, floorChunk=n=>Math.floor(n/CH), localCoord=n=>((n%CH)+CH)%CH;
const hash2=(x,z,seed=worldSeed)=>{let h=(Math.imul(x|0,374761393)+Math.imul(z|0,668265263)+Math.imul(seed|0,1442695041))|0;h=Math.imul(h^(h>>>13),1274126177);return ((h^(h>>>16))>>>0)/4294967296};
// Ruído determinístico 2D/3D: a seed controla todos os biomas e formas do relevo.
function mixHash(x,y,z=0,seed=worldSeed){
 let h=(Math.imul(x|0,374761393)+Math.imul(y|0,668265263)+Math.imul(z|0,2246822519)+Math.imul(seed|0,1442695041))|0;
 h=Math.imul(h^(h>>>13),1274126177);return ((h^(h>>>16))>>>0)/4294967295;
}
function smoothNoise2(x,z,seed=worldSeed){
 const ix=Math.floor(x),iz=Math.floor(z),fx=x-ix,fz=z-iz;const u=fx*fx*(3-2*fx),v=fz*fz*(3-2*fz);
 const a=hash2(ix,iz,seed),b=hash2(ix+1,iz,seed),c=hash2(ix,iz+1,seed),d=hash2(ix+1,iz+1,seed);
 return (a+(b-a)*u)*(1-v)+(c+(d-c)*u)*v;
}
function fbm2(x,z,seed=worldSeed){let sum=0,amp=.5,norm=0,f=.012;for(let i=0;i<5;i++){sum+=(smoothNoise2(x*f,z*f,seed+i*101)-.5)*2*amp;norm+=amp;amp*=.5;f*=2.05}return sum/norm}
function riverDistance(x,z){const phase=(worldSeed%100000)*.00017;const path=38*Math.sin((x+phase)*.0067)+19*Math.sin((x-phase)*.017)+((smoothNoise2(x*.004,z*.004,worldSeed+707)-.5)*34);return Math.abs(z-path)}
function terrainHeight(x,z){
 const continental=fbm2(x,z,worldSeed+11),detail=fbm2(x,z,worldSeed+29),ridge=1-Math.abs(fbm2(x,z,worldSeed+53));
 let h=13+continental*9+detail*3+Math.pow(Math.max(0,ridge-.28),2)*46;
 const rd=riverDistance(x,z),riverWidth=2.2+smoothNoise2(x*.009,z*.009,worldSeed+77)*1.8;
 if(rd<riverWidth+5){const t=Math.max(0,1-rd/(riverWidth+5));h-=Math.pow(t,2)*10}
 // Pequenos lagos de água doce em depressões naturais, espaçados pelo mundo.
 const gx=Math.floor(x/180),gz=Math.floor(z/180),lcx=gx*180+48+Math.floor(hash2(gx,gz,worldSeed+808)*84),lcz=gz*180+48+Math.floor(hash2(gx,gz,worldSeed+809)*84),ld=Math.hypot(x-lcx,z-lcz);
 if(ld<13){const bowl=6+Math.pow(ld/13,2)*5;h=Math.min(h,bowl)}
 return Math.max(2,Math.min(30,Math.floor(h)));
}
function caveAt(x,y,z){if(y<3||y>25)return false;const a=mixHash(Math.floor(x/5),Math.floor(y/4),Math.floor(z/5),worldSeed+311);const b=mixHash(Math.floor(x/9),Math.floor(y/7),Math.floor(z/9),worldSeed+919);return (a>.79&&b>.42)||(mixHash(x,y,z,worldSeed+1777)>.997)}
function chunkIndex(x,y,z){return x+CH*(z+CH*y)}
function makeChunkData(cx,cz){
 const data=new Uint8Array(CH*CHH*CH);
 const put=(x,y,z,v)=>{if(x>=0&&x<CH&&y>=0&&y<CHH&&z>=0&&z<CH)data[chunkIndex(x,y,z)]=v};
 const leafOK=(x,y,z)=>x>=0&&x<CH&&y>=0&&y<CHH&&z>=0&&z<CH&&data[chunkIndex(x,y,z)]===0;
 // Primeiro gera o terreno inteiro do chunk; a vegetação vem depois.
 for(let lx=0;lx<CH;lx++)for(let lz=0;lz<CH;lz++){
  const gx=cx*CH+lx,gz=cz*CH+lz,h=terrainHeight(gx,gz);
  const coldMountain=h>=22&&hash2(Math.floor(gx/96),Math.floor(gz/96),worldSeed+1207)<.22;
  for(let y=0;y<=h;y++){if(caveAt(gx,y,gz)&&y<h-2)continue;put(lx,y,lz,y===h?(h<=WL+1?7:coldMountain?8:1):(y>h-3?(h<=WL+1?7:2):3));}
  for(let y=h+1;y<=WL;y++)put(lx,y,lz,WAT);
 }
 // Examina uma margem externa: assim copas e troncos continuam corretamente
 // nos chunks vizinhos, em vez de serem cortados na borda de cada região.
 for(let tx=-3;tx<CH+3;tx++)for(let tz=-3;tz<CH+3;tz++){
  const gx=cx*CH+tx,gz=cz*CH+tz;if(hash2(gx,gz,worldSeed+91)>.026)continue;const h=terrainHeight(gx,gz);
  if(h<=WL+1)continue;
  // Evita árvores coladas umas nas outras e distribui melhor a floresta.
  let crowded=false;
  for(let ax=-2;ax<=2&&!crowded;ax++)for(let az=-2;az<=2;az++){
   if(!ax&&!az)continue;
   if(hash2(gx+ax,gz+az,worldSeed+91)<.026 && hash2(gx+ax,gz+az,worldSeed+92)<hash2(gx,gz,worldSeed+92)){crowded=true;break;}
  }
  if(crowded)continue;
  const th=5+Math.floor(hash2(gx,gz,worldSeed+17)*3);
  for(let t=1;t<=th;t++)put(tx,h+t,tz,4);
  // Copa em camadas arredondadas, com pequenas irregularidades naturais.
  for(let dy=-1;dy<=3;dy++){
   const ry=dy===3?1:dy===-1?1.55:2.35;
   const rx=dy===3?1:dy===-1?1.8:2.65;
   const rz=dy===3?1:dy===-1?1.8:2.45;
   for(let dx=-3;dx<=3;dx++)for(let dz=-3;dz<=3;dz++){
    const shape=(dx*dx)/(rx*rx)+(dz*dz)/(rz*rz)+(dy*dy)/8.5;
    const variation=hash2(gx+dx*3,gz+dz*3,worldSeed+dy*31);
    if(shape<=1.18 && variation>.10&&leafOK(tx+dx,h+th+dy,tz+dz))put(tx+dx,h+th+dy,tz+dz,5);
   }
  }
 }
 // Pequenas vilas determinísticas: casas de madeira e pedra, sem aldeões.
 const cellX=Math.floor(cx/8),cellZ=Math.floor(cz/8),villageHash=hash2(cellX,cellZ,worldSeed+404);
 const villageCX=cellX*8+2+Math.floor(hash2(cellX,cellZ,worldSeed+405)*4),villageCZ=cellZ*8+2+Math.floor(hash2(cellX,cellZ,worldSeed+406)*4);
 if(villageHash<.48&&cx===villageCX&&cz===villageCZ){
  const houses=[[2,2],[8,2],[5,9],[11,10]];
  for(let hi=0;hi<houses.length;hi++){
   if(hash2(cellX+hi,cellZ-hi,worldSeed+407)>.78)continue;
   const [hx,hz]=houses[hi],base=terrainHeight(cx*CH+hx+2,cz*CH+hz+2);let flat=true;
   for(let ax=0;ax<5;ax++)for(let az=0;az<5;az++)if(Math.abs(terrainHeight(cx*CH+hx+ax,cz*CH+hz+az)-base)>2)flat=false;
   if(!flat||base<WL+2||base>23)continue;
   for(let ax=0;ax<5;ax++)for(let az=0;az<5;az++){const x=hx+ax,z=hz+az;put(x,base,z,3);for(let y=1;y<=3;y++){const wall=ax===0||ax===4||az===0||az===4;if(wall&&!(az===0&&ax===2&&y<=2))put(x,base+y,z,4);}put(x,base+4,z,ax===0||ax===4||az===0||az===4?3:0);}
   for(let ax=-1;ax<=5;ax++)for(let az=0;az<5;az++){const roofY=base+4+Math.min(ax<2?ax+1:ax>3?5-ax:2,2);if(roofY<CHH)put(hx+ax,roofY,hz+az,3);}
  }
 }
 for(const k in chunkEdits){const a=k.split(',').map(Number),gx=a[0],y=a[1],gz=a[2];if(floorChunk(gx)===cx&&floorChunk(gz)===cz&&y>=0&&y<CHH)put(localCoord(gx),y,localCoord(gz),chunkEdits[k]);}
 chunkData.set(ck(cx,cz),data);return data;
}
function ensureChunk(cx,cz){const k=ck(cx,cz);return chunkData.get(k)||makeChunkData(cx,cz)}
function getInfinite(x,y,z){if(y<0||y>=CHH)return 0;if(legacyBlocks&&x>=0&&x<SIZE&&y<H&&z>=0&&z<SIZE)return legacyBlocks[idx(x,y,z)];const d=ensureChunk(floorChunk(x),floorChunk(z));return d[chunkIndex(localCoord(x),y,localCoord(z))]||0}
function setInfinite(x,y,z,v){if(y<0||y>=CHH)return;if(legacyBlocks&&x>=0&&x<SIZE&&y<H&&z>=0&&z<SIZE)legacyBlocks[idx(x,y,z)]=v;const cx=floorChunk(x),cz=floorChunk(z),d=ensureChunk(cx,cz);d[chunkIndex(localCoord(x),y,localCoord(z))]=v;chunkEdits[x+','+y+','+z]=v;markChunkDirty(cx,cz);if(localCoord(x)===0)markChunkDirty(cx-1,cz);if(localCoord(x)===CH-1)markChunkDirty(cx+1,cz);if(localCoord(z)===0)markChunkDirty(cx,cz-1);if(localCoord(z)===CH-1)markChunkDirty(cx,cz+1)}
function markChunkDirty(cx,cz){const k=ck(cx,cz);if(!chunkBuildSet.has(k)){chunkBuildSet.add(k);chunkBuildQueue.push([cx,cz])}}
function enableInfiniteWorld(seed,edits={},oldBlocks=null){infiniteWorld=true;for(const k in meshes){scene.remove(meshes[k]);delete meshes[k]}if(waterMesh){scene.remove(waterMesh);waterMesh.geometry.dispose();waterMesh=null;wBase=null}worldSeed=(Number.isFinite(Number(seed))?Number(seed):7)>>>0;if(typeof ocean!=='undefined')ocean.visible=false;lastFogDist=-1;chunkEdits=edits&&typeof edits==='object'?{...edits}:{};legacyBlocks=oldBlocks&&oldBlocks.length===world.length?new Uint8Array(oldBlocks):null;chunkData.clear();for(const [k,m] of chunkMeshes){scene.remove(m);m.geometry.dispose()}for(const [k,m] of chunkWater){scene.remove(m);m.geometry.dispose()}chunkMeshes.clear();chunkWater.clear();chunkBuildQueue.length=0;chunkBuildSet.clear();chunkGenQueue.length=0;chunkGenSet.clear();streamCenter='';const cx=floorChunk(P.x),cz=floorChunk(P.z);for(let dx=-1;dx<=1;dx++)for(let dz=-1;dz<=1;dz++)ensureChunk(cx+dx,cz+dz);}
var fcNetReady=false,fcNetApplying=false,fcNetPeer=null,fcNetIsHost=false,fcNetConnections=new Map(),fcNetRemotePlayers=new Map(),fcNetLastSend=0,fcNetRoomId='';
let fcMapWorldRevision=0;
const get=(x,y,z)=>{if(infiniteWorld)return getInfinite(Math.floor(x),Math.floor(y),Math.floor(z));return(x<0||y<0||z<0||x>=SIZE||y>=H||z>=SIZE)?0:world[idx(x,y,z)]};
const set=(x,y,z,v)=>{if(infiniteWorld){setInfinite(Math.floor(x),Math.floor(y),Math.floor(z),v)}else{if(x<0||y<0||z<0||x>=SIZE||y>=H||z>=SIZE)return;world[idx(x,y,z)]=v}fcMapWorldRevision++;if(fcNetReady&&!fcNetApplying)fcNetBroadcastBlock(Math.floor(x),Math.floor(y),Math.floor(z),v)};
const WAT=20,WL=9;
function hgt(x,z){let b=12+4*Math.sin(x*.18)+4*Math.cos(z*.15)+2*Math.sin((x+z)*.35);
 const z0=SIZE*.32+7*Math.sin(x*.13)+3*Math.sin(x*.31),d=Math.abs(z-z0),w=4.5;
 if(d<w+7){const f=Math.min(1,(w+7-d)/7),s=f*f*(3-2*f);b=b*(1-s)+(WL-4)*s}
 return Math.floor(b)}
for(let x=0;x<SIZE;x++)for(let z=0;z<SIZE;z++){
 const h=hgt(x,z);
 const coldMountain=h>=18&&hash2(Math.floor(x/24),Math.floor(z/24),worldSeed+1207)<.22;
 for(let y=0;y<=h;y++)set(x,y,z,y===h?(h<=WL+1?7:coldMountain?8:1):(y>h-3?(h<=WL+1?7:2):3));for(let y=h+1;y<=WL;y++)set(x,y,z,WAT);
}
let seed=7;const rnd=()=>(seed=(seed*16807)%2147483647)/2147483647;
for(let i=0;i<46;i++){
 const x=3+Math.floor(rnd()*(SIZE-6)),z=3+Math.floor(rnd()*(SIZE-6)),h=hgt(x,z);
 const TH=4+Math.floor(rnd()*3);if(h<=WL+1)continue;for(let t=1;t<=TH;t++)set(x,h+t,z,4);
 for(let dx=-2;dx<=2;dx++)for(let dz=-2;dz<=2;dz++)for(let dy=TH-1;dy<=TH+2;dy++)
  if(dx*dx+dz*dz+(dy-TH)*(dy-TH)*1.5<=6&&get(x+dx,h+dy,z+dz)===0)set(x+dx,h+dy,z+dz,5);
}
// render
const scene=new THREE.Scene();
scene.background=new THREE.Color(0x7fbfee);scene.fog=new THREE.Fog(0xa9d3ee,40,230);
const cam=new THREE.PerspectiveCamera(72,innerWidth/innerHeight,.1,600);
const isCoarseDevice=(window.matchMedia?window.matchMedia('(pointer:coarse)').matches:false);
let ren;
try{ren=new THREE.WebGLRenderer({antialias:!isCoarseDevice,powerPreference:isCoarseDevice?'low-power':'high-performance',failIfMajorPerformanceCaveat:false});}
catch(rendererError){try{ren=new THREE.WebGLRenderer({antialias:false,alpha:false,powerPreference:'default',failIfMajorPerformanceCaveat:false});}
catch(rendererFallbackError){const msg=document.createElement('div');msg.setAttribute('role','alert');msg.style.cssText='position:fixed;inset:0;z-index:999999;background:#172317;color:#fff;font:16px/1.5 Arial,sans-serif;padding:28px;display:flex;flex-direction:column;justify-content:center;box-sizing:border-box;text-align:center';msg.innerHTML='<h2>Não foi possível iniciar o FAKE CRAFT</h2><p>Este navegador ou dispositivo não conseguiu ativar o WebGL, necessário para desenhar o mundo 3D.</p><p>Ative a aceleração de hardware, atualize o navegador e tente novamente. Se estiver abrindo pelo WhatsApp, escolha <b>Abrir no navegador</b> ou baixe o arquivo HTML e abra-o no Chrome, Edge, Firefox ou Safari.</p>';document.body.appendChild(msg);return;}}
ren.setPixelRatio(Math.min(devicePixelRatio||1,isCoarseDevice?.85:1.5));ren.setSize(innerWidth,innerHeight);
ren.physicallyCorrectLights=true;
// Renderização aprimorada: cores com correção sRGB, tonemapping cinematográfico e sombras suaves.
ren.outputEncoding=THREE.sRGBEncoding;
ren.toneMapping=THREE.ACESFilmicToneMapping;
ren.toneMappingExposure=1.12;
ren.shadowMap.enabled=!matchMedia('(pointer:coarse)').matches;
ren.shadowMap.type=THREE.PCFSoftShadowMap;
document.body.prepend(ren.domElement);
const hemi=new THREE.HemisphereLight(0xe8f2ff,0x5a4a35,1.05);scene.add(hemi);
const sun=new THREE.DirectionalLight(0xfff1d8,1.55);sun.position.set(-35,65,28);sun.castShadow=ren.shadowMap.enabled;
sun.shadow.mapSize.set(matchMedia('(pointer:coarse)').matches?1024:2048,matchMedia('(pointer:coarse)').matches?1024:2048);sun.shadow.camera.left=-42;sun.shadow.camera.right=42;sun.shadow.camera.top=42;sun.shadow.camera.bottom=-42;sun.shadow.camera.near=.5;sun.shadow.camera.far=180;sun.shadow.bias=-.00018;sun.shadow.normalBias=.025;sun.shadow.radius=3;scene.add(sun);scene.add(sun.target);
// Materiais PBR com superfícies predominantemente foscas e leves reflexos naturais.
const _fcLambert=THREE.MeshLambertMaterial;
THREE.MeshLambertMaterial=function(params={}){return new THREE.MeshStandardMaterial({roughness:.9,metalness:0,...params})};
const geo=new THREE.BoxGeometry(1,1,1);

// Texturas do bloco grama/terra extraídas da referência enviada.
// Apenas duas texturas 128x128 são usadas: topo vegetal e laterais de solo.
const gTop=new THREE.MeshLambertMaterial({color:0xffffff}),gSide=new THREE.MeshLambertMaterial({color:0xffffff});
// ===== texturas procedurais de alta definição + relevo PBR =====
 // As texturas agora são 128x128 (antes 32x32); filtragem trilinear e mapas de relevo
 // reduzem o aspecto borrado/repetitivo sem alterar a geometria voxel do jogo.
const TS=128;
const hs=(x,y,s)=>{const n=Math.sin(x*127.1+y*311.7+s*74.7)*43758.5453;return n-Math.floor(n)};
function vn(x,y,c,s){const gx=x/c,gy=y/c,x0=Math.floor(gx),y0=Math.floor(gy),fx=gx-x0,fy=gy-y0,m=TS/c;
 const a=hs(x0%m,y0%m,s),b=hs((x0+1)%m,y0%m,s),d=hs(x0%m,(y0+1)%m,s),e=hs((x0+1)%m,(y0+1)%m,s),u=fx*fx*(3-2*fx),v=fy*fy*(3-2*fy);
 return a+(b-a)*u+(d-a)*v+(a-b-d+e)*u*v}
function mkTex(fn,rep){const c=document.createElement('canvas');c.width=c.height=TS;const g=c.getContext('2d'),im=g.createImageData(TS,TS);
 for(let y=0;y<TS;y++)for(let x=0;x<TS;x++){const p=fn(x,y),i=(y*TS+x)*4;im.data[i]=p[0];im.data[i+1]=p[1];im.data[i+2]=p[2];im.data[i+3]=p[3]===undefined?255:p[3]}
 g.putImageData(im,0,0);const t=new THREE.CanvasTexture(c);
  t.encoding=THREE.sRGBEncoding;t.anisotropy=Math.min(isCoarseDevice?2:8,ren.capabilities.getMaxAnisotropy());
  t.magFilter=THREE.LinearFilter;t.minFilter=THREE.LinearMipmapLinearFilter;t.generateMipmaps=true;
  t.wrapS=t.wrapT=THREE.RepeatWrapping;return t}
const nf=(x,y,s)=>vn(x,y,8,s)*.5+vn(x,y,4,s+1)*.3+hs(x,y,s+2)*.2;
const dirtC=(x,y)=>{const k=(.75+nf(x,y,1)*.5)*(hs(x,y,9)>.93?.7:1);return[121*k,86*k,58*k]};
const T={
 dirt:mkTex(dirtC),
 gside:mkTex((x,y)=>{const e=4+vn(x,0,4,5)*6+hs(x,0,6)*2;if(y<e){const k=.7+nf(x,y,2)*.6;return[78*k,138*k,46*k]}return dirtC(x,y)}),
 // Pedra sedimentar cinza-oliva: estratos horizontais irregulares, como na referência.
 stone:mkTex((x,y)=>{const tau=Math.PI*2,xx=x/TS,yy=y/TS;
  const strata=yy*6.2+Math.sin(xx*tau*2)*.16+Math.sin(xx*tau*5+1.4)*.055;
  const band=Math.pow(Math.max(0,Math.cos(strata*tau)),18);
  const fine=(Math.sin((xx*19+yy*23)*tau)+Math.sin((xx*31-yy*13)*tau+1.7)+Math.sin((xx*11+yy*37)*tau+2.2))/3;
  const grain=Math.sin((xx*47+yy*41)*tau+Math.sin(xx*tau*3)*.7)*.035;
  const seam=Math.pow(Math.max(0,Math.cos((yy*6.2+Math.sin(xx*tau*2)*.16)*tau)),42);
  const k=.79+fine*.105+grain-band*.13-seam*.10;
  const warm=Math.sin(strata*tau+1.1)*2.2;
  return[Math.max(0,Math.min(255,91*k+warm)),Math.max(0,Math.min(255,94*k+warm)),Math.max(0,Math.min(255,82*k))]},true),
 bark:mkTex((x,y)=>{
  const ridge=Math.sin(x*.34+Math.sin(y*.045+nf(x,y,5))*1.8)*.5+.5;
  const crack=Math.pow(Math.max(0,Math.sin(x*.22+nf(x,y,6)*2)),18);
  const grain=.72+nf(x,y,7)*.25+ridge*.12-crack*.20;
  return[112*grain,79*grain,47*grain];
 }),
 rings:mkTex((x,y)=>{
  const cc=TS/2-.5,dx=x-cc,dy=y-cc,d=Math.hypot(dx,dy),angle=Math.atan2(dy,dx);
  const ring=Math.sin(d*.48+Math.sin(angle*7)*1.4+nf(x,y,8)*.8);
  const knot=Math.exp(-Math.pow(d-7,2)/5)*.14;
  const k=.88+ring*.075-knot+nf(x,y,9)*.07;
  return d>61?[91*k,61*k,36*k]:[190*k,148*k,91*k];
 }),
 leaf:mkTex((x,y)=>{const k=.55+nf(x,y,4)*.8,h=hs(x,y,11)>.86&&vn(x,y,4,12)>.45;return[46*k,112*k,38*k,h?0:255]}),
 brick:mkTex((x,y)=>{const q=TS/32,o=(Math.floor(y/(8*q))%2)*8*q,bx=(x+o)%(16*q);if(y%(8*q)<q||bx<q)return[176,170,160];const k=.75+nf(x,y,13)*.5;return[160*k,72*k,56*k]}),
 sand:mkTex((x,y)=>{const k=.85+nf(x,y,14)*.3+Math.sin(y*.9*(32/TS)+nf(x,y,26)*3)*.04;return[226*k,208*k,150*k]}),
 snow:mkTex((x,y)=>{const k=.93+nf(x,y,15)*.1;return[236*k,242*k,250*k]}),
 obs:mkTex((x,y)=>{const k=.5+nf(x,y,16)*.6;return hs(x,y,17)>.94?[120,70,190]:[34*k,24*k,56*k]}),
 water:mkTex((x,y)=>{const r=Math.pow(Math.max(0,Math.sin((x*.55+y*.35)*(32/TS)+vn(x,y,8,19)*6)),3);const k=.8+vn(x,y,8,18)*.2+r*.35+(hs(x,y,25)>.975?.6:0);return[235*k,240*k,245*k]},true),
 mskin:mkTex((x,y)=>{const k=.55+nf(x,y,20)*.6-(vn(x,y,4,21)>.7?.15:0);return[96*k,98*k,108*k]}),
 mcape:mkTex((x,y)=>{const k=.5+vn(x,y,4,22)*.5+Math.sin(x*1.1+vn(x,y,8,23)*2)*.15;return[24*k,24*k,30*k]}),
 mhorn:mkTex((x,y)=>{const k=.6+Math.sin(y*1.3)*.2+hs(x,y,23)*.2;return[86*k,72*k,60*k]}),
 msteel:mkTex((x,y)=>{const k=.8+vn(x,y,4,24)*.3;return[190*k,196*k,206*k]})
};
// Texturas compactas da referência: 128x128, mipmaps e sem mapas de relevo extras.
function fcGrassTexture(b64){
 const c=document.createElement('canvas');c.width=c.height=128;
 const tx=new THREE.CanvasTexture(c);tx.encoding=THREE.sRGBEncoding;
 tx.magFilter=THREE.LinearFilter;tx.minFilter=THREE.LinearMipmapLinearFilter;
 tx.generateMipmaps=true;tx.anisotropy=Math.min(4,ren.capabilities.getMaxAnisotropy());tx.wrapS=tx.wrapT=THREE.RepeatWrapping;{const g0=c.getContext('2d');g0.fillStyle='#587a38';g0.fillRect(0,0,128,128)}
 const im=new Image();im.onload=()=>{const g=c.getContext('2d');g.drawImage(im,0,0,128,128);tx.needsUpdate=true};
 im.src='data:image/jpeg;base64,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';return tx;
}
const fcGrassTop=fcGrassTexture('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');
const fcGrassSide=fcGrassTexture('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');
// Texturas renovadas de terra e grama: detalhes orgânicos em 128x128, sem aumentar a geometria dos blocos.
const fcDirtColor=(x,y)=>{const n=nf(x,y,31),grain=hs(x,y,32),speck=hs(Math.floor(x/2),Math.floor(y/2),33);const k=.78+n*.34+(grain>.91?.13:0)-(speck>.94?.12:0);return[Math.max(0,Math.min(255,116*k)),Math.max(0,Math.min(255,79*k)),Math.max(0,Math.min(255,48*k))]};
const fcGrassColor=(x,y)=>{const n=nf(x,y,34),blade=hs(Math.floor(x/2),Math.floor(y/3),35),k=.78+n*.36;const fleck=blade>.82?1.16:blade<.12?.78:1;return[Math.max(0,Math.min(255,54*k*fleck)),Math.max(0,Math.min(255,119*k*fleck)),Math.max(0,Math.min(255,39*k*fleck))]};
const fcGrassEdge=(x,y)=>{const edge=5+vn(x,0,5,36)*7+hs(x,0,37)*3;if(y<edge){return fcGrassColor(x,y)}return fcDirtColor(x,y)};
const fcBump=(fn)=>{const t=mkTex((x,y)=>{const h=fn(x,y);return[h,h,h]},true);t.encoding=THREE.LinearEncoding;return t};
const fcDirtBump=fcBump((x,y)=>Math.round(105+nf(x,y,38)*92+(hs(x,y,39)>.9?28:0)));
const fcGrassBump=fcBump((x,y)=>Math.round(112+nf(x,y,40)*75+(hs(Math.floor(x/2),Math.floor(y/2),41)>.82?35:0)));
const fcGrassTopMap=mkTex(fcGrassColor,true),fcGrassSideMap=mkTex(fcGrassEdge,true),fcDirtMap=mkTex(fcDirtColor,true);
gTop.map=fcGrassTopMap;gTop.bumpMap=fcGrassBump;gTop.bumpScale=.105;gTop.color.set(0xffffff);gTop.roughness=.98;gTop.needsUpdate=true;
T.gside=fcGrassSideMap;T.dirt=fcDirtMap;
const fm=(t,bump=null,scale=.075)=>new THREE.MeshStandardMaterial({map:t,bumpMap:bump,bumpScale:scale,roughness:.98,metalness:0}),R=m=>[m,m,m,m,m,m];
const mD=fm(T.dirt,fcDirtBump,.095),mGS=fm(T.gside,fcGrassBump,.09),mBk=fm(T.bark),mRg=fm(T.rings);
const faceMats=[null,[mGS,mGS,gTop,mD,mGS,mGS],R(mD),R(fm(T.stone)),[mBk,mBk,mRg,mRg,mBk,mBk],R(new THREE.MeshLambertMaterial({map:T.leaf,alphaTest:.5})),R(fm(T.brick)),R(fm(T.sand)),R(fm(T.snow)),R(fm(T.obs))];
// Texturas voxel dos blocos e materiais de craft: geradas uma vez e compartilhadas.
const fcPlankTex=mkTex((x,y)=>{
 const row=Math.floor(y/32),localY=y%32,shift=(row%2)*13;
 const localX=(x+shift)%43;
 const seam=(localY<2||localX<2)?-48:0;
 const grain=Math.sin((localY*.42+nf(x,y,61)*2.4))*5+Math.sin((localX*.17+nf(x,y,62)*3))*3;
 const knot=Math.pow(Math.max(0,1-Math.hypot((localX-22)/7,(localY-15)/4)),5)*19;
 const k=.86+nf(x,y,63)*.19;
 return [178*k+grain+knot+seam,126*k+grain*.72+knot*.55+seam,68*k+grain*.42+knot*.25+seam];
});
const fcBenchSideTex=mkTex((x,y)=>{
 const band=(y<9||y>118)?-42:0,boardSeam=(y%32<2||x%43<2)?-35:0;
 const grain=Math.sin(y*.38+nf(x,y,64)*2)*5+Math.sin(x*.16+nf(x,y,65)*2)*3;
 const toolMark=(Math.abs(x-64)<3&&y>35&&y<94)?-24:0,k=.86+nf(x,y,66)*.18;
 return [151*k+grain+band+boardSeam+toolMark,94*k+grain*.7+band+boardSeam+toolMark,43*k+grain*.4+band+boardSeam+toolMark];
});
const fcBenchTopTex=mkTex((x,y)=>{
 const gx=x%43,gy=y%43,edge=(gx<3||gy<3||gx>39||gy>39)?-55:0;
 const cross=(Math.abs(gx-21)<2||Math.abs(gy-21)<2)?-25:0;
 const center=(Math.abs(gx-21)<8&&Math.abs(gy-21)<8)?18:0,k=.86+nf(x,y,67)*.16;
 return [164*k+edge+cross+center,105*k+edge+cross+center,49*k+edge+cross+center];
});
const fcCobbleTex=mkTex((x,y)=>{
 const cell=27,ix=Math.floor(x/cell),iy=Math.floor(y/cell);let best=99;
 for(let oy=-1;oy<=1;oy++)for(let ox=-1;ox<=1;ox++){
  const ax=ix+ox,ay=iy+oy,cx=(ax+.5+(hs(ax,ay,68)-.5)*.34)*cell;
  const cy=(ay+.5+(hs(ax,ay,69)-.5)*.34)*cell;
  const d=Math.hypot((x-cx)*(.92+hs(ax,ay,70)*.16),y-cy)/(cell*.52);if(d<best)best=d;
 }
 const mortar=best>.83,grain=nf(x,y,71)*.18+hs(x,y,72)*.09;
 const shade=Math.max(.54,Math.min(1.16,.83+grain-(mortar?.25:0)));
 const fleck=hs(Math.floor(x/4),Math.floor(y/4),73)>.91?9:0;
 return mortar?[65+fleck,63+fleck,59+fleck]:[132*shade+fleck,130*shade+fleck,123*shade+fleck];
});
const fcStickTex=mkTex((x,y)=>{
 const grain=Math.sin(x*.31+nf(x,y,74)*2)*7+Math.sin(x*.08+nf(x,y,75)*3)*4;
 const edge=(y<5||y>122)?-27:0,k=.9+nf(x,y,76)*.14;
 return [166*k+grain+edge,116*k+grain*.7+edge,55*k+grain*.35+edge];
});
const fcToolTex=mkTex((x,y)=>{const seam=(y%18<2||x%18<2)?-18:0,k=.82+nf(x,y,77)*.2;return[132*k+seam,132*k+seam,128*k+seam]});
for(const tx of [fcPlankTex,fcBenchSideTex,fcBenchTopTex,fcCobbleTex,fcStickTex,fcToolTex]){tx.magFilter=THREE.NearestFilter;tx.minFilter=THREE.NearestFilter;tx.generateMipmaps=false;tx.anisotropy=1}
const fcMat=tx=>new THREE.MeshStandardMaterial({map:tx,roughness:.96,metalness:0});
faceMats[10]=R(fcMat(fcPlankTex));faceMats[11]=R(fcMat(fcStickTex));
faceMats[12]=[fcMat(fcBenchSideTex),fcMat(fcBenchSideTex),fcMat(fcBenchTopTex),fcMat(fcBenchTopTex),fcMat(fcBenchSideTex),fcMat(fcBenchSideTex)];
faceMats[13]=R(fcMat(fcCobbleTex));
faceMats[14]=R(fcMat(fcPlankTex));faceMats[15]=R(fcMat(fcPlankTex));faceMats[16]=R(fcMat(fcToolTex));faceMats[17]=R(fcMat(fcToolTex));
const wMat=new THREE.MeshStandardMaterial({map:T.water,roughness:.22,metalness:.04,vertexColors:true,transparent:true,opacity:.78,side:THREE.DoubleSide,depthWrite:false});
function buildWater(){
 if(waterMesh){scene.remove(waterMesh);waterMesh.geometry.dispose()}
 const pos=[],uv=[],id=[],y=WL+.88;let n=0;
 for(let x=0;x<SIZE;x++)for(let z=0;z<SIZE;z++)if(get(x,WL,z)===WAT){pos.push(x,y,z,x+1,y,z,x+1,y,z+1,x,y,z+1);uv.push(x/4,z/4,(x+1)/4,z/4,(x+1)/4,(z+1)/4,x/4,(z+1)/4);id.push(n,n+2,n+1,n,n+3,n+2);n+=4}
 const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(pos,3));g.setAttribute('uv',new THREE.Float32BufferAttribute(uv,2));g.setIndex(id);g.computeVertexNormals();
 waterMesh=new THREE.Mesh(g,wMat);scene.add(waterMesh);
}
// Vegetação subaquática desativada: fundo dos rios fica limpo.
// ===== cenas de praia: coqueiros, pedras, píer, barco =====
(function(){let c=0;const lf=(a,b,d)=>{if(get(a,b,d)===0)set(a,b,d,5)};
 for(let i=0;i<500&&c<16;i++){const x=4+Math.floor(Math.random()*(SIZE-8)),z=4+Math.floor(Math.random()*(SIZE-8)),h=hgt(x,z),z0=SIZE*.32+7*Math.sin(x*.13)+3*Math.sin(x*.31);
  if(h<WL+1||h>WL+2||Math.abs(z-z0)>13||get(x,h+1,z)!==0)continue;c++;
  const TH=5+Math.floor(Math.random()*3),dx=Math.random()<.5?1:-1;let tx=x;
  for(let t=1;t<=TH;t++){if(t===3||t===5){set(tx,h+t,z,4);tx+=dx}set(tx,h+t,z,4)}
  const ty=h+TH;lf(tx,ty+1,z);
  for(const[a,b]of[[1,0],[-1,0],[0,1],[0,-1]])for(let k=1;k<=3;k++)lf(tx+a*k,ty+2-k,z+b*k);
  for(const[a,b]of[[1,1],[1,-1],[-1,1],[-1,-1]])for(let k=1;k<=2;k++)lf(tx+a*k,ty+2-k,z+b*k)}
})();
(function(){let c=0;for(let i=0;i<300&&c<10;i++){const x=3+Math.floor(Math.random()*(SIZE-6)),z=3+Math.floor(Math.random()*(SIZE-6)),h=hgt(x,z);if(h<WL||h>WL+2||get(x,h+1,z)!==0)continue;c++;
 for(const[a,b]of[[0,0],[1,0],[0,1],[-1,0],[1,1]])if(Math.random()<(a||b?.55:1)){const hh=hgt(x+a,z+b);if(hh>=WL&&get(x+a,hh+1,z+b)===0){set(x+a,hh+1,z+b,3);if(!a&&!b&&Math.random()<.5)set(x,hh+2,z,3)}}}})();
(function(){for(let n=0;n<40;n++){const x0=6+Math.floor(Math.random()*(SIZE-14));let zw=-1;
 for(let z=0;z<SIZE;z++)if(get(x0,WL,z)===WAT){zw=z;break}
 if(zw<6)continue;let ok=true;
 for(let z=zw+1;z<=zw+7;z++)for(const dx of[0,1,3,4,5])if(get(x0+dx,WL,z)!==WAT)ok=false;
 if(!ok)continue;
 for(let z=zw-4;z<=zw+7;z++)for(const x of[x0,x0+1]){set(x,WL+1,z,4);if(z>=zw&&z%2===0){let y=WL;while(y>0&&get(x,y,z)===WAT){set(x,y,z,4);y--}}}
 for(let x=x0+3;x<=x0+5;x++)for(let z=zw+2;z<=zw+6;z++){set(x,WL,z,4);if(x===x0+3||x===x0+5||z===zw+2||z===zw+6)set(x,WL+1,z,4)}
 break}})();
// mar ao redor da ilha + montanhas distantes
const oT=T.water.clone();oT.repeat.set(140,140);oT.needsUpdate=true;
// água realista (shader): reflexo do céu, brilho do sol, transparência por profundidade, espuma e lama
const wShM=new THREE.ShaderMaterial({transparent:true,side:THREE.DoubleSide,
 uniforms:{uT:{value:0},uMud:{value:0},uP:{value:new THREE.Vector3()},uSun:{value:new THREE.Vector3(.5,1,.3).normalize()},uSky:{value:new THREE.Vector3(.5,.75,.93)},uFog:{value:new THREE.Vector3(.663,.827,.933)},uFN:{value:40},uFF:{value:230}},
 vertexShader:`attribute float aDepth;attribute float aFoam;uniform float uT;varying vec3 vW;varying float vD;varying float vF;
void main(){vec4 w=modelMatrix*vec4(position,1.);w.y+=sin(w.x*1.1+uT*1.5)*.04+cos(w.z*.9+uT*1.2)*.035;vW=w.xyz;vD=aDepth;vF=aFoam;gl_Position=projectionMatrix*viewMatrix*w;}`,
 fragmentShader:`uniform float uT,uMud,uFN,uFF;uniform vec3 uSun,uSky,uFog,uP;varying vec3 vW;varying float vD;varying float vF;
float hh(vec2 p){return sin(p.x*1.7+uT*1.3)*.5+sin(p.y*2.1-uT*1.1)*.5+sin((p.x+p.y)*3.1+uT*1.9)*.35+sin((p.x-p.y)*5.3-uT*2.3)*.2;}
void main(){vec2 q=vW.xz;float e=.07,h0=hh(q);
 vec3 n=normalize(vec3(-(hh(q+vec2(e,0.))-h0)*.8,1.,-(hh(q+vec2(0.,e))-h0)*.8));
 vec3 v=normalize(cameraPosition-vW);float fr=pow(1.-max(dot(n,v),0.),3.);
 float dep=clamp(vD/3.,0.,1.);
 vec3 col=mix(vec3(.30,.66,.64),vec3(.02,.16,.30),dep);
 col=mix(col,uSky,clamp(fr*.8+.06,0.,1.));
 vec3 r=reflect(-v,n);col+=vec3(1.,.95,.85)*pow(max(dot(r,uSun),0.),120.)*1.6;
 float sw=.65+.35*sin(vW.x*3.+uT)*sin(vW.z*3.-uT*.8);
 float mud=clamp((1.-smoothstep(0.,1.4,vD))*.45+uMud*(1.-smoothstep(1.2,5.5,distance(vW.xz,uP.xz)))*sw,0.,1.);
 col=mix(col,vec3(.38,.29,.18),mud);
 float foam=smoothstep(.6,1.,vF)*(.55+.45*sin(vW.x*6.+vW.z*5.+uT*2.)*sin(vW.z*7.-uT*1.5));
 col=mix(col,vec3(.96,.98,1.),clamp(foam,0.,1.));
 float a=clamp(.32+dep*.55+fr*.25+foam*.5+mud*.4,0.,.97);
 float fd=clamp((length(cameraPosition-vW)-uFN)/(uFF-uFN),0.,1.);
 gl_FragColor=vec4(mix(col,uFog,fd),a);}`});
const og=new THREE.PlaneGeometry(1400,1400);og.setAttribute('aDepth',new THREE.Float32BufferAttribute([3,3,3,3],1));og.setAttribute('aFoam',new THREE.Float32BufferAttribute([0,0,0,0],1));
const ocean=new THREE.Mesh(og,wShM);
ocean.rotation.x=-Math.PI/2;ocean.renderOrder=2;ocean.position.set(SIZE/2,WL+.78,SIZE/2);scene.add(ocean);
// Montanhas artificiais distantes removidas para manter horizonte natural e sem pirâmides.
let wBase=null,wt=0;
// água estilo mar: turquesa raso -> azul-marinho fundo, espuma na beira, ondas suaves
function buildWater2(){
 if(waterMesh){scene.remove(waterMesh);waterMesh.geometry.dispose()}
 const dm=new Float32Array(SIZE*SIZE),dd=(x,z)=>(x<0||z<0||x>=SIZE||z>=SIZE)?0:dm[x+z*SIZE];
 for(let x=0;x<SIZE;x++)for(let z=0;z<SIZE;z++)if(get(x,WL,z)===WAT){let y=WL;while(y>0&&get(x,y,z)===WAT)y--;dm[x+z*SIZE]=WL-y}
 const pos=[],uv=[],col=[],id=[];let n=0;
 const cc=(cx,cz)=>{let s=0,c=0;for(const[a,b]of[[cx-1,cz-1],[cx,cz-1],[cx-1,cz],[cx,cz]]){const d=dd(a,b);s+=d;if(d>0)c++}
  const t=Math.min(1,s/4/2.6),f=(1-c/4)*.95;col.push((.28-.25*t)*(1-f)+.97*f,(.80-.66*t)*(1-f)+.98*f,(.76-.36*t)*(1-f)+f)};
 for(let x=0;x<SIZE;x++)for(let z=0;z<SIZE;z++)if(dd(x,z)>0){
  pos.push(x,0,z,x+1,0,z,x+1,0,z+1,x,0,z+1);uv.push(x/4,z/4,(x+1)/4,z/4,(x+1)/4,(z+1)/4,x/4,(z+1)/4);
  cc(x,z);cc(x+1,z);cc(x+1,z+1);cc(x,z+1);id.push(n,n+2,n+1,n,n+3,n+2);n+=4}
 const g=new THREE.BufferGeometry();wBase=new Float32Array(pos);
 g.setAttribute('position',new THREE.BufferAttribute(new Float32Array(pos),3));g.setAttribute('uv',new THREE.Float32BufferAttribute(uv,2));g.setAttribute('color',new THREE.Float32BufferAttribute(col,3));g.setIndex(id);g.computeVertexNormals();
 waterMesh=new THREE.Mesh(g,wMat);waterMesh.frustumCulled=false;scene.add(waterMesh);
}
function updWater(dt){if(!waterMesh||!wBase)return;wt+=dt;const p=waterMesh.geometry.attributes.position.array;
 for(let i=0;i<p.length;i+=3){const x=wBase[i],z=wBase[i+2];p[i+1]=WL+.88+Math.sin(x*1.1+wt*1.5)*.045+Math.cos(z*.9+wt*1.2)*.04+Math.sin((x+z)*2+wt*2.2)*.02}
 waterMesh.geometry.attributes.position.needsUpdate=true}
const meshes={};
const op=(a,b,c)=>{const v=get(a,b,c);return !v||v===WAT};
function exposed(x,y,z){return op(x+1,y,z)||op(x-1,y,z)||op(x,y+1,z)||op(x,y-1,z)||op(x,y,z+1)||op(x,y,z-1)}
function buildGreedyChunk(cx,cz){
 const key=ck(cx,cz),originX=cx*CH,originZ=cz*CH,dim=[CH,CHH,CH],arrays=Array.from({length:(TYPES.length-1)*6},()=>({p:[],n:[],uv:[]}));
 const voxel=(x,y,z)=>{const gx=originX+x,gz=originZ+z;if(y<0||y>=CHH)return 0;if(legacyBlocks&&gx>=0&&gx<SIZE&&y<H&&gz>=0&&gz<SIZE)return legacyBlocks[idx(gx,y,gz)];const ncx=floorChunk(gx),ncz=floorChunk(gz),nd=chunkData.get(ck(ncx,ncz));return nd?nd[chunkIndex(localCoord(gx),y,localCoord(gz))]||0:0};
 for(let d=0;d<3;d++){const u=(d+1)%3,v=(d+2)%3,qv=[0,0,0],mask=new Int16Array(dim[u]*dim[v]);
  for(let q=-1;q<dim[d];q++){let n=0;for(qv[v]=0;qv[v]<dim[v];qv[v]++)for(qv[u]=0;qv[u]<dim[u];qv[u]++){const a=q>=0?(qv[d]=q,voxel(qv[0],qv[1],qv[2])):0,b=q<dim[d]-1?(qv[d]=q+1,voxel(qv[0],qv[1],qv[2])):0;mask[n++]=(a&&a!==WAT&&(!b||b===WAT))?a:((b&&b!==WAT&&(!a||a===WAT))?-b:0)}
   n=0;for(let j=0;j<dim[v];j++)for(let i=0;i<dim[u];){const c=mask[n];if(!c){i++;n++;continue}let w=1;while(i+w<dim[u]&&mask[n+w]===c)w++;let h=1,done=false;while(j+h<dim[v]&&!done){for(let k=0;k<w;k++)if(mask[n+k+h*dim[u]]!==c){done=true;break}if(!done)h++}
    const side=c>0,t=Math.abs(c),face=d===0?(side?0:1):d===1?(side?2:3):(side?4:5),a=arrays[(t-1)*6+face],base=[0,0,0];base[d]=q+1;base[u]=i;base[v]=j;const p0=[...base],p1=[...base],p2=[...base],p3=[...base];p1[u]+=w;p2[u]+=w;p2[v]+=h;p3[v]+=h;const ids=side?[0,1,2,3]:[0,3,2,1],pts=ids.map(i=>[p0,p1,p2,p3][i]),normal=[0,0,0];normal[d]=side?1:-1;const order=[0,1,2,0,2,3];for(const oi of order){const pt=pts[oi];a.p.push(pt[0]+originX,pt[1],pt[2]+originZ);a.n.push(...normal);const cid=ids[oi],cu=(cid===1||cid===2)?w:0,cv2=cid>=2?h:0;if(d===0)a.uv.push(cv2,cu);else a.uv.push(cu,cv2)}
    for(let yy=0;yy<h;yy++)for(let xx=0;xx<w;xx++)mask[n+xx+yy*dim[u]]=0;i+=w;n+=w;
   }
  }
 }
 const positions=[],normals=[],uvs=[],groups=[],materials=faceMats.slice(1).flat();let vertex=0;
 for(let mi=0;mi<arrays.length;mi++){const a=arrays[mi];if(!a.p.length)continue;for(let j=0;j<a.p.length;j++)positions.push(a.p[j]);for(let j=0;j<a.n.length;j++)normals.push(a.n[j]);for(let j=0;j<a.uv.length;j++)uvs.push(a.uv[j]);groups.push({start:vertex,count:a.p.length/3,materialIndex:mi});vertex+=a.p.length/3}
 const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(positions,3));g.setAttribute('normal',new THREE.Float32BufferAttribute(normals,3));g.setAttribute('uv',new THREE.Float32BufferAttribute(uvs,2));for(const gr of groups)g.addGroup(gr.start,gr.count,gr.materialIndex);g.computeBoundingSphere();
 const old=chunkMeshes.get(key);if(old){scene.remove(old);old.geometry.dispose()}const mesh=new THREE.Mesh(g,materials);mesh.position.set(0,0,0);mesh.castShadow=true;mesh.receiveShadow=true;scene.add(mesh);chunkMeshes.set(key,mesh);
 // Superfície de água simples e barata, agrupada por chunk.
 const wp=[],wu=[],wi=[];let vi=0;for(let x=0;x<CH;x++)for(let z=0;z<CH;z++){const gx=originX+x,gz=originZ+z;if(voxel(x,WL,z)!==WAT||terrainHeight(gx,gz)>=WL)continue;const y=WL+.88;wp.push(gx,y,gz,gx+1,y,gz,gx+1,y,gz+1,gx,y,gz+1);wu.push(0,0,1,0,1,1,0,1);wi.push(vi,vi+2,vi+1,vi,vi+3,vi+2);vi+=4}
 const ow=chunkWater.get(key);if(ow){scene.remove(ow);ow.geometry.dispose()}if(wp.length){const wg=new THREE.BufferGeometry();wg.setAttribute('position',new THREE.Float32BufferAttribute(wp,3));wg.setAttribute('uv',new THREE.Float32BufferAttribute(wu,2));wg.setIndex(wi);wg.computeVertexNormals();const wm=new THREE.Mesh(wg,wMat);wm.frustumCulled=true;scene.add(wm);chunkWater.set(key,wm)}else chunkWater.delete(key);
}
function updateChunkStreaming(){if(!infiniteWorld||!playing)return;const cx=floorChunk(P.x),cz=floorChunk(P.z),radius=isCoarseDevice?(S.dist===1?1:S.dist===2?2:3):(S.dist===1?2:S.dist===2?3:4),key=cx+','+cz+','+radius;if(lastFogDist!==radius){lastFogDist=radius;scene.fog.near=radius*16*.45;scene.fog.far=radius*16*1.65;}wShM.uniforms.uFN.value=scene.fog.near;wShM.uniforms.uFF.value=scene.fog.far;if(key!==streamCenter){streamCenter=key;streamRadius=radius;const wanted=new Set();for(let dx=-radius;dx<=radius;dx++)for(let dz=-radius;dz<=radius;dz++){const x=cx+dx,z=cz+dz,k=ck(x,z);wanted.add(k);if(!chunkData.has(k)&&!chunkGenSet.has(k)){chunkGenSet.add(k);chunkGenQueue.push([x,z])}if(!chunkMeshes.has(k))markChunkDirty(x,z)}for(const [k,m] of chunkMeshes)if(!wanted.has(k)){scene.remove(m);m.geometry.dispose();chunkMeshes.delete(k);chunkBuildSet.delete(k);chunkBuildQueue.splice(0,chunkBuildQueue.length,...chunkBuildQueue.filter(([qx,qz])=>ck(qx,qz)!==k))}for(const [k,m] of chunkWater)if(!wanted.has(k)){scene.remove(m);m.geometry.dispose();chunkWater.delete(k)}for(const k of [...chunkData.keys()])if(!wanted.has(k)){chunkData.delete(k);chunkGenSet.delete(k);chunkGenQueue.splice(0,chunkGenQueue.length,...chunkGenQueue.filter(([qx,qz])=>ck(qx,qz)!==k))}}
 if(chunkGenQueue.length){const [x,z]=chunkGenQueue.shift(),k=ck(x,z);chunkGenSet.delete(k);ensureChunk(x,z);markChunkDirty(x,z);markChunkDirty(x-1,z);markChunkDirty(x+1,z);markChunkDirty(x,z-1);markChunkDirty(x,z+1)}
 if(chunkBuildQueue.length){const [x,z]=chunkBuildQueue.shift(),k=ck(x,z);chunkBuildSet.delete(k);if(chunkData.has(k)&&Math.abs(x-cx)<=radius&&Math.abs(z-cz)<=radius)buildGreedyChunk(x,z)}
}
function rebuild(){
 if(infiniteWorld){for(const k of chunkData.keys()){const [x,z]=k.split(',').map(Number);markChunkDirty(x,z)}return}
 for(const k in meshes){scene.remove(meshes[k]);delete meshes[k]}buildWater3();
 const lists=[];leafSrc=[];for(let t=1;t<TYPES.length;t++)lists[t]=[];
 for(let x=0;x<SIZE;x++)for(let y=0;y<H;y++)for(let z=0;z<SIZE;z++){const t=get(x,y,z);if(t&&t!==WAT&&exposed(x,y,z)){lists[t].push(x,y,z);if(t===5)leafSrc.push(x,y,z)}}
 for(let t=1;t<TYPES.length;t++){const l=lists[t],n=l.length/3;if(!n)continue;const m=new THREE.InstancedMesh(geo,faceMats[t],n),d=new THREE.Object3D();for(let i=0;i<n;i++){d.position.set(l[i*3]+.5,l[i*3+1]+.5,l[i*3+2]+.5);d.updateMatrix();m.setMatrixAt(i,d.matrix)}m.instanceMatrix.needsUpdate=true;scene.add(m);meshes[t]=m}
}
const baselineWorld=world.slice();
rebuild();
// hud
const hud=document.getElementById("hud");let sel=1;
window.__fcSlotMap=window.__fcSlotMap||new Map();
let fcHudDrag=null,fcLastClick={key:'',t:0};
const FC_DOUBLE_CLICK_MS=650;
hud.addEventListener('contextmenu',e=>{const slot=e.target.closest('.slot');if(!slot)return;e.preventDefault();const i=[...hud.children].indexOf(slot);if(i<0||i>=9)return;const t=hot[i],n=hotN[i]||0;if(!t||n<=1)return;const empty=hot.findIndex((v,j)=>!v||(hotN[j]||0)<=0);if(empty<0)return;hotN[i]=n-1;hot[empty]=t;hotN[empty]=1;syncInvTotals();refreshHud();if(invOpen)drawInv();saveActiveWorld()});
hud.addEventListener('pointerdown',e=>{const slot=e.target.closest('.slot');if(!slot||e.button!==0&&e.pointerType==='mouse')return;const i=[...hud.children].indexOf(slot);if(i<0||i>8)return;fcHudDrag={i};try{slot.setPointerCapture(e.pointerId)}catch(_){}e.preventDefault()});
hud.addEventListener('pointerup',e=>{if(!fcHudDrag)return;const el=document.elementFromPoint(e.clientX,e.clientY),dest=el&&el.closest('.fc-item-slot');if(dest&&window.__fcSlotMap){const d=window.__fcSlotMap.get(dest.dataset.fcSlot);if(d){const from={key:'hud-'+fcHudDrag.i,get:()=>hot[fcHudDrag.i]||0,n:hotN[fcHudDrag.i]||0,set:(t,n)=>{if(!t||!n){hot[fcHudDrag.i]=0;hotN[fcHudDrag.i]=0}else{hot[fcHudDrag.i]=t;hotN[fcHudDrag.i]=n}}};fcTransfer(from,d);refreshHud();if(invOpen)drawInv();saveActiveWorld()}}else{const hotDest=el&&el.closest('#hud .slot');if(hotDest){const j=[...hud.children].indexOf(hotDest);if(j>=0&&j<9){const v=hot[j];hot[j]=hot[fcHudDrag.i];hot[fcHudDrag.i]=v;refreshHud();if(invOpen)drawInv()}}}fcHudDrag=null});
hud.addEventListener('pointercancel',()=>fcHudDrag=null);

// A barra rápida é fixa em nove espaços; os tipos de itens não criam novos slots.
for(let i=0;i<9;i++){
 const s=document.createElement("div");s.className="slot"+(i===0?" on":"");
 s.title="Espaço "+(i+1);s.innerHTML='<b>'+(i+1)+'</b><u></u>';
 s.onclick=()=>pick(i+1);hud.appendChild(s);
}
hud.appendChild(document.getElementById('bInv'));
// Alinha os dez ícones de vida/fome do centro do slot 1 ao centro do slot 9.
function alignStatsToHotbar(){
 const slots=hud.querySelectorAll('.slot');if(slots.length<9)return;
 const first=slots[0].getBoundingClientRect(),last=slots[8].getBoundingClientRect();
 // Do centro do slot 1 ao centro do slot 9 fica apertado; usamos a borda externa
 // dos slots 1 e 9 para os corações começarem no 1 e terminarem no 9.
 const left=first.left, right=last.right;
 const width=Math.max(1,right-left);
 document.documentElement.style.setProperty('--fc-stats-left',left+'px');
 document.documentElement.style.setProperty('--fc-stats-width',width+'px');
}
requestAnimationFrame(alignStatsToHotbar);
addEventListener('resize',alignStatsToHotbar);
addEventListener('orientationchange',()=>setTimeout(alignStatsToHotbar,120));
setInterval(()=>{if(playing)alignStatsToHotbar()},1000);
function pick(t){if(layoutEditing)return;uiSnd();cur=Math.max(1,Math.min(9,t));sel=hot[cur-1]||0;[...hud.children].forEach((e,i)=>e.classList.toggle("on",i+1===cur));let n=document.getElementById('iname');if(!n){n=document.createElement('div');n.id='iname';n.style.cssText='position:fixed;left:50%;transform:translateX(-50%);bottom:calc(76px + env(safe-area-inset-bottom,0px));color:#fff;text-shadow:2px 2px 0 #000;font-size:16px;z-index:2;pointer-events:none;transition:opacity .4s';document.body.appendChild(n)}if(sel&&TYPES[sel]){n.textContent=TYPES[sel].n;n.style.opacity=1;clearTimeout(n._h);n._h=setTimeout(()=>n.style.opacity=0,1400)}else{n.textContent='';n.style.opacity=0}}
// jogador
const P={x:SIZE/2,y:30,z:SIZE/2,vx:0,vy:0,vz:0,yaw:0,pitch:0,ground:false},W=.3,HT=1.7;
function fcSpawnSurfaceAt(x,z,preferredY=null){
 const ix=Math.floor(x),iz=Math.floor(z);
 const estimate=infiniteWorld?terrainHeight(ix,iz)+1:topY(ix,iz);
 const from=preferredY==null?estimate+3:Math.min(estimate+3,Math.floor(preferredY)+2);
 const to=Math.max(1,estimate-5);
 for(let sy=from;sy>=to;sy--){
  const ground=get(ix,sy-1,iz);
  // Apenas superfícies firmes de chão: nunca água, troncos, folhas ou blocos de minério/parede.
  if(ground!==1&&ground!==2&&ground!==7&&ground!==8)continue;
  if(get(ix,sy,iz)!==0||get(ix,sy+1,iz)!==0||get(ix,sy+2,iz)!==0)continue;
  if(infiniteWorld&&sy<=WL+2)continue;
  let stable=true;
  for(const dx of[-.27,.27])for(const dz of[-.27,.27]){
   const gx=Math.floor(x+dx),gz=Math.floor(z+dz);
   if(get(gx,sy-1,gz)!==ground||get(gx,sy,gz)!==0||get(gx,sy+1,gz)!==0||get(gx,sy+2,gz)!==0)stable=false;
  }
  if(!stable)continue;
  return {x:x,y:sy+.06,z:z};
 }
 return null;
}
function fcIsSafeSpawn(pos){
 if(!pos||!Number.isFinite(Number(pos.x))||!Number.isFinite(Number(pos.y))||!Number.isFinite(Number(pos.z)))return false;
 const x=Number(pos.x),y=Number(pos.y),z=Number(pos.z),surface=fcSpawnSurfaceAt(x,z,y);
 return !!surface&&Math.abs(surface.y-y)<=.65;
}
function spawnPos(){
 const c=infiniteWorld?((worldSeed%200000)-100000):Math.floor(SIZE/2);
 // Busca em espiral por terreno plano, seco e com espaço livre para o corpo do jogador.
 for(let r=0;r<=96;r++){
  const count=r===0?1:Math.max(24,Math.ceil(2*Math.PI*r*1.5));
  for(let k=0;k<count;k++){
   const a=(k/count)*Math.PI*2+(r*.371);
   const x=c+Math.cos(a)*r,z=c+Math.sin(a)*r;
   if(!infiniteWorld&&(x<2||z<2||x>=SIZE-2||z>=SIZE-2))continue;
   const safe=fcSpawnSurfaceAt(x,z);
   if(safe)return safe;
  }
 }
 // Segunda busca em uma grade ampla, ainda exigindo chão sólido e espaço livre.
 for(let r=97;r<=220;r++)for(let x=c-r;x<=c+r;x+=2)for(const z of[c-r,c+r]){
  if(!infiniteWorld&&(x<2||x>=SIZE-2||z<2||z>=SIZE-2))continue;
  const safe=fcSpawnSurfaceAt(x+.5,z+.5);if(safe)return safe;
 }
 // Último recurso seguro: superfície central validada. Nunca posiciona o jogador dentro de um bloco.
 const fallback=fcSpawnSurfaceAt(c+.5,c+.5);
 if(fallback)return fallback;
 // Se o centro for água/parede, cria uma pequena plataforma de terra firme em área aberta.
 const px=c+.5,pz=c+.5,sy=Math.max(WL+4,Math.min(28,terrainHeight(c,c)+1));
 for(let dx=-1;dx<=1;dx++)for(let dz=-1;dz<=1;dz++){
  set(Math.floor(px)+dx,sy-1,Math.floor(pz)+dz,2);
  for(let yy=sy;yy<=sy+2;yy++)set(Math.floor(px)+dx,yy,Math.floor(pz)+dz,0);
 }
 return {x:px,y:sy+.06,z:pz};
}
Object.assign(P,spawnPos());
function solid(x,y,z){const v=get(Math.floor(x),Math.floor(y),Math.floor(z));return v>0&&v!==WAT}
function collides(x,y,z){
 for(const dx of[-W,W])for(const dz of[-W,W])for(const dy of[0,.9,HT])
  if(solid(x+dx,y+dy,z+dz))return true;
 return false;
}
const keys={},mv={x:0,z:0};let playing=false,placed=0; function safeRequestPointerLock(){try{if(!touch&&ren&&ren.domElement&&typeof ren.domElement.requestPointerLock==='function'){const r=ren.domElement.requestPointerLock();if(r&&typeof r.catch==='function')r.catch(()=>{});}}catch(_){}}
function syncMobileGameControls(){document.body.classList.toggle("game-playing",!!playing&&!paused&&!invOpen);if(typeof alignStatsToHotbar==='function')requestAnimationFrame(alignStatsToHotbar)}

const ua=navigator.userAgent||"";
const shortSide=Math.min(screen.width||innerWidth,screen.height||innerHeight);
const mobileDeviceUA=/Android|iPhone|iPad|iPod|Mobile/i.test(ua)||(/Macintosh/.test(ua)&&navigator.maxTouchPoints>1);
const touch=(window.matchMedia?window.matchMedia("(pointer:coarse)").matches:!!(navigator.maxTouchPoints>0)) && (mobileDeviceUA || (navigator.maxTouchPoints>0 && shortSide<=900));
if(touch)document.body.classList.add("touch");
document.body.classList.remove("game-playing");
addEventListener("keydown",e=>{
 if(e.code==="Escape"){
  e.preventDefault();e.stopImmediatePropagation();
  if(invOpen){toggleInv();return}
  if(paused){resumeWorld();return}
  if(playing){pauseWorld();return}
  return;
 }
 keys[e.code]=1;
 if(e.code>="Digit1"&&e.code<="Digit9"&&playing)pick(+e.code.slice(5));
 if(e.code==="KeyV"&&playing)cycleCam();
 if(e.code==="KeyE"&&(playing||invOpen))toggleInv();
 if(e.code==='Space'&&!e.repeat){const nw=performance.now();if(creative&&nw-lastSp<300)flying=!flying;lastSp=nw}
 if(e.code==="Space")e.preventDefault();
});
addEventListener("keyup",e=>keys[e.code]=0);
addEventListener("wheel",e=>{if(playing)pick(((cur-1+(e.deltaY>0?1:-1)+9)%9)+1)});
const menu=document.getElementById("menu");
let activeWorldId=null,worldAlwaysDay=false,paused=false;
function stopWorldAudio(){
 if(!ac)return;
 try{if(wGain&&ac.state==='running')wGain.gain.setTargetAtTime(0,ac.currentTime,.04);const q=ac.suspend();if(q&&q.catch)q.catch(()=>{})}catch(_){}
}
function resumeWorldAudio(){
 if(!ac||!S.snd)return;
 try{const q=ac.resume();if(q&&q.catch)q.catch(()=>{})}catch(_){}
}
function captureWorldCover(){
 if(!activeWorldId)return;
 const list=readWorlds(),w=list.find(x=>x.id===activeWorldId);if(!w||w.cover)return;
 try{
  ren.render(scene,cam);
  const source=ren.domElement,thumb=document.createElement('canvas');thumb.width=320;thumb.height=180;
  const ctx=thumb.getContext('2d');ctx.drawImage(source,0,0,thumb.width,thumb.height);
  w.cover=thumb.toDataURL('image/jpeg',.62);w.coverCreated=Date.now();
  writeWorlds(list);
 }catch(e){void e}
}
function pauseWorld(){
 if(!playing||invOpen||paused)return;
 saveActiveWorld();playing=false;paused=true;syncMobileGameControls();stopWorldAudio();
 document.getElementById('pauseScreen').style.display='flex';
 if(document.pointerLockElement&&document.exitPointerLock)document.exitPointerLock();
}
function resumeWorld(){
 if(!paused)return;
 paused=false;document.getElementById('pauseScreen').style.display='none';
 playing=true;syncMobileGameControls();resumeWorldAudio();keys.KeyW=keys.KeyA=keys.KeyS=keys.KeyD=keys.Space=0;
 if(!touch)safeRequestPointerLock();
}
function leaveToMainMenu(){
 captureWorldCover();saveActiveWorld();stopWorldAudio();paused=false;playing=false;mcCraftReturn();invOpen=false;syncMobileGameControls();
 document.getElementById('pauseScreen').style.display='none';document.getElementById('pauseScreen').classList.remove('death-screen');document.getElementById('inv').style.display='none';
 if(document.pointerLockElement&&document.exitPointerLock)document.exitPointerLock();
 menu.style.display='flex';
}
function openCreateFromPause(){
 captureWorldCover();saveActiveWorld();stopWorldAudio();paused=false;playing=false;syncMobileGameControls();
 document.getElementById('pauseScreen').style.display='none';
 if(document.pointerLockElement&&document.exitPointerLock)document.exitPointerLock();
 openWorldScreen();document.getElementById('wmNew').click();
}
const WORLDS_KEY='fakecraft_saved_worlds_v1';
function readWorlds(){try{const v=JSON.parse(localStorage.getItem(WORLDS_KEY)||'[]');return Array.isArray(v)?v:[]}catch(_){return[]}}
function writeWorlds(list){try{localStorage.setItem(WORLDS_KEY,JSON.stringify(list));return true}catch(e){say('Armazenamento cheio: não foi possível salvar o mundo.');return false}}
let lastWorldSaveWarning=0;
function saveActiveWorld(){
 if(!activeWorldId)return false;
 try{
  const list=readWorlds(),w=list.find(x=>x.id===activeWorldId);if(!w)return false;
  // Snapshot completo do estado atual: terreno, inventário e posição do jogador.
  w.infinite=!!infiniteWorld;w.seed=worldSeed;w.edits=infiniteWorld?chunkEdits:{};w.blocks=infiniteWorld?(legacyBlocks?Array.from(legacyBlocks):[]):Array.from(world);w.inventory=(creative&&invSave?invSave:inv).slice();w.hot=hot.slice();w.hotN=hotN.slice();w.bag=bag.map(q=>({t:q.t||0,n:q.n||0}));w.selected=cur;
  w.player={x:P.x,y:P.y,z:P.z,yaw:P.yaw,pitch:P.pitch};
  w.placed=placed;w.hunger=hunger;w.hungerElapsed=hungerElapsed;
  w.mode=creative?'creative':'survival';w.alwaysDay=!!worldAlwaysDay;w.updated=Date.now();
  const ok=writeWorlds(list);
  if(!ok&&Date.now()-lastWorldSaveWarning>10000){lastWorldSaveWarning=Date.now();say('Atenção: o navegador não conseguiu salvar. Verifique o espaço de armazenamento.');}
  return ok;
 }catch(err){
  
  if(Date.now()-lastWorldSaveWarning>10000){lastWorldSaveWarning=Date.now();say('Não foi possível salvar este mundo no navegador.');}
  return false;
 }
}
function renderWorldList(){
 const list=readWorlds(),host=document.getElementById('wmList');host.innerHTML='';
 if(!list.length){const empty=document.createElement('div');empty.className='wm-empty';empty.textContent='Ainda não há mundos salvos.';host.appendChild(empty);return}
 list.sort((a,b)=>(b.updated||b.created||0)-(a.updated||a.created||0));
 list.forEach(w=>{
  const card=document.createElement('div');card.className='wm-card';
  const thumb=document.createElement('div');thumb.className='wm-thumb';if(w.cover){const img=document.createElement('img');img.src=w.cover;img.alt='Imagem de capa do mundo '+(w.name||'');thumb.appendChild(img)}else{thumb.textContent='🌍'}
  const meta=document.createElement('div');meta.className='wm-meta';
  const name=document.createElement('div');name.className='wm-name';name.textContent=w.name||'Mundo sem nome';
  const desc=document.createElement('div');desc.className='wm-desc';desc.textContent=(w.mode==='creative'?'Criativo':'Sobrevivência')+' · '+(w.alwaysDay?'Sempre de Dia':'Ciclo Normal')+' · Seed: '+(Number.isFinite(Number(w.seed))?String(Number(w.seed)>>>0):'7');
  meta.append(name,desc);
  const enter=document.createElement('button');enter.className='wm-enter';enter.textContent='JOGAR';enter.onclick=()=>loadSavedWorld(w.id);
  const del=document.createElement('button');del.className='wm-delete';del.textContent='EXCLUIR';del.onclick=()=>{if(confirm('Excluir o mundo "'+(w.name||'Mundo sem nome')+'"? Essa ação não pode ser desfeita.')){writeWorlds(readWorlds().filter(x=>x.id!==w.id));renderWorldList()}};
  card.append(thumb,meta,enter,del);host.appendChild(card);
 });
}
function showWorldTab(tab){
 document.getElementById('wmWorldContent').style.display=tab==='worlds'?'block':'none';
 document.getElementById('wmFriendsContent').style.display=tab==='friends'?'block':'none';
 document.getElementById('wmCreateContent').style.display='none';
 document.getElementById('wmTabWorlds').classList.toggle('active',tab==='worlds');
 document.getElementById('wmTabFriends').classList.toggle('active',tab==='friends');
}
function openWorldScreen(){menu.style.display='none';document.getElementById('worldScreen').style.display='block';showWorldTab('worlds');renderWorldList();fcRenderProfile()}
function closeWorldScreen(){document.getElementById('worldScreen').style.display='none';menu.style.display='flex'}
function startWorldSession(){
 mcCraftReturn();paused=false;invOpen=false;document.getElementById('pauseScreen').style.display='none';document.getElementById('inv').style.display='none';
 document.getElementById('worldScreen').style.display='none';menu.style.display='none';
 setCameraMode(0,false,true);hungerDamageTimer=0;showHunger();
 playing=true;syncMobileGameControls();if(!touch)safeRequestPointerLock();if(touch)lockLand();
 initAudio();resumeWorldAudio();
}
function hashName(str){let h=2166136261;for(let i=0;i<str.length;i++){h^=str.charCodeAt(i);h=Math.imul(h,16777619)}return h>>>0}
function normalizeWorldSeed(raw){const value=String(raw??'').trim();if(!value)return (Math.floor(Math.random()*4294967295)>>>0);if(/^[+-]?\d+$/.test(value)){const n=Number(value);if(Number.isSafeInteger(n))return n>>>0;}return hashName(value)}
function restoreSavedInventory(w){
 hot.fill(0);hotN.fill(0);bag.forEach(q=>{q.t=0;q.n=0});
 if(Array.isArray(w.hot)&&Array.isArray(w.hotN)&&Array.isArray(w.bag)){
  for(let i=0;i<9;i++){const t=Math.floor(Number(w.hot[i])||0),n=Math.max(0,Math.floor(Number(w.hotN[i])||0));if(t>0&&t<TYPES.length&&n>0){const keep=Math.min(MAX_STACK,n);hot[i]=t;hotN[i]=keep;if(n>keep)addToInventory(t,n-keep)}}
  for(let i=0;i<27;i++){const q=w.bag[i]||{},t=Math.floor(Number(q.t)||0),n=Math.max(0,Math.floor(Number(q.n)||0));if(t>0&&t<TYPES.length&&n>0){const keep=Math.min(MAX_STACK,n);bag[i].t=t;bag[i].n=keep;if(n>keep)addToInventory(t,n-keep)}}
 }else if(Array.isArray(w.inventory)){
  for(let t=1;t<TYPES.length;t++){const n=Math.max(0,Math.floor(Number(w.inventory[t])||0));if(n)addToInventory(t,n)}
 }
 syncInvTotals();
}
function createSavedWorld(){
 for(let ii=1;ii<TYPES.length;ii++)inv[ii]=0;
 const name=(document.getElementById('wmName').value||'').trim()||'Meu Mundo';
 const mode=document.getElementById('wmMode').value,time=document.getElementById('wmTime').value;
 const seed=normalizeWorldSeed(document.getElementById('wmSeed').value);
 const w={id:'w'+Date.now().toString(36)+Math.random().toString(36).slice(2,7),name,mode,alwaysDay:time==='day',infinite:true,seed,edits:{},blocks:[],inventory:[...inv],selected:1,player:null,placed:0,hunger:20,hungerElapsed:0,created:Date.now(),updated:Date.now()};
 const list=readWorlds();list.push(w);if(!writeWorlds(list))return;
 activeWorldId=w.id;worldAlwaysDay=w.alwaysDay;enableInfiniteWorld(w.seed,w.edits||{},null);
 restoreSavedInventory(w);
 const sp=spawnPos();Object.assign(P,sp,{vx:0,vy:0,vz:0,yaw:0,pitch:0,ground:false});
 creative=false;flying=false;invSave=null;rebuild();pick(1);setCreative(mode==='creative');renderWorldList();startWorldSession();
}
function loadSavedWorld(id){
 const w=readWorlds().find(x=>x.id===id);if(!w)return;
 activeWorldId=id;worldAlwaysDay=!!w.alwaysDay;if(w.player&&Number.isFinite(Number(w.player.x))&&Number.isFinite(Number(w.player.z))){P.x=Number(w.player.x);P.z=Number(w.player.z)}
 if(w.infinite)enableInfiniteWorld(w.seed,w.edits||{},Array.isArray(w.blocks)&&w.blocks.length===world.length?w.blocks:null);else enableInfiniteWorld(w.seed??hashName(w.name||id),{},Array.isArray(w.blocks)&&w.blocks.length===world.length?w.blocks:null);
 restoreSavedInventory(w);
 cur=Math.max(1,Math.min(9,Number(w.selected)||1));placed=Number(w.placed)||0;
 const savedSpawn=w.player&&{x:Number(w.player.x),y:Number(w.player.y),z:Number(w.player.z)};
 const sp=fcIsSafeSpawn(savedSpawn)?savedSpawn:spawnPos();
 if(!fcIsSafeSpawn(savedSpawn))w.player={x:sp.x,y:sp.y,z:sp.z,yaw:0,pitch:0};
 Object.assign(P,{x:sp.x,y:sp.y,z:sp.z,yaw:Number(w.player&&w.player.yaw)||0,pitch:Number(w.player&&w.player.pitch)||0,vx:0,vy:0,vz:0,ground:false});
 hunger=Number.isFinite(w.hunger)?w.hunger:20;hungerElapsed=Number(w.hungerElapsed)||0;
 creative=false;flying=false;invSave=null;rebuild();pick(cur);setCreative(w.mode==='creative');showHunger();saveActiveWorld();startWorldSession();
}
document.getElementById('play').onclick=openWorldScreen;
document.getElementById('playC').onclick=()=>{openWorldScreen();document.getElementById('wmNew').click();document.getElementById('wmMode').value='creative'};
document.getElementById('wmTabWorlds').onclick=()=>showWorldTab('worlds');
document.getElementById('wmTabFriends').onclick=()=>showWorldTab('friends');
document.getElementById('wmNew').onclick=()=>{document.getElementById('wmWorldContent').style.display='none';document.getElementById('wmFriendsContent').style.display='none';document.getElementById('wmCreateContent').style.display='block';document.getElementById('wmName').value='';document.getElementById('wmSeed').value='';document.getElementById('wmName').focus()};
document.getElementById('wmCancel').onclick=()=>showWorldTab('worlds');
document.getElementById('wmCreate').onclick=createSavedWorld;
document.getElementById('wmBackMain').onclick=closeWorldScreen;
document.getElementById('pauseResume').onclick=resumeWorld;
document.getElementById('pauseHome').onclick=leaveToMainMenu;
document.getElementById('pauseNewWorld').onclick=openCreateFromPause;
document.getElementById('pauseExit').onclick=()=>{captureWorldCover();saveActiveWorld();stopWorldAudio();paused=false;playing=false;syncMobileGameControls();if(document.pointerLockElement&&document.exitPointerLock)document.exitPointerLock();document.getElementById('pauseScreen').style.display='none';document.getElementById('pauseScreen').classList.remove('death-screen');document.getElementById('pauseScreen').querySelector('h2').textContent='JOGO PAUSADO';const dr=document.getElementById('deathRespawn');if(dr)dr.style.display='none';document.getElementById('pauseResume').style.display='block';document.getElementById('pauseHome').style.display='block';document.getElementById('pauseNewWorld').style.display='block';menu.style.display='flex';try{window.close()}catch(_){}};
// Salvamento frequente e também quando a aba perde foco, é ocultada ou está sendo fechada.
addEventListener('pagehide',()=>saveActiveWorld());
addEventListener('beforeunload',()=>saveActiveWorld());
document.addEventListener('visibilitychange',()=>{if(document.visibilityState==='hidden')saveActiveWorld()});
addEventListener('blur',()=>{if(playing&&activeWorldId)saveActiveWorld()});
setInterval(()=>{if(playing&&activeWorldId)saveActiveWorld()},12000);
document.addEventListener("pointerlockchange",()=>{
 if(!touch&&document.pointerLockElement!==ren.domElement&&playing&&!invOpen&&!paused){pauseWorld()}
});
addEventListener("mousemove",e=>{if(document.pointerLockElement===ren.domElement){P.yaw-=e.movementX*.0022*S.sens;P.pitch=Math.max(-1.5,Math.min(1.5,P.pitch-e.movementY*.0022*S.sens))}});
addEventListener("mousedown",e=>{if(document.pointerLockElement!==ren.domElement)return;if(e.button===0)mineDown();if(e.button===2)act(true)});
addEventListener("contextmenu",e=>e.preventDefault());
// Controles mobile por Pointer Events: multitouch independente para direcional, pulo e câmera.
const dpadHeld = new Map();
function holdMobileKey(code, pointerId){
 if(!dpadHeld.has(code))dpadHeld.set(code,new Set());
 dpadHeld.get(code).add(pointerId);keys[code]=1;
}
function releaseMobileKey(code, pointerId){
 const set=dpadHeld.get(code);if(!set)return;
 set.delete(pointerId);if(!set.size){dpadHeld.delete(code);keys[code]=0}
}
function bindHoldButton(el, code){
 if(!el)return;
 el.addEventListener('pointerdown',e=>{
  if(!playing||layoutEditing)return;
  e.preventDefault();e.stopPropagation();holdMobileKey(code,e.pointerId);
  try{el.setPointerCapture(e.pointerId)}catch(_){}
 });
 const up=e=>{releaseMobileKey(code,e.pointerId);e.preventDefault();e.stopPropagation()};
 ['pointerup','pointercancel','lostpointercapture'].forEach(type=>el.addEventListener(type,up));
}
document.querySelectorAll('[data-mobile-key]').forEach(el=>bindHoldButton(el,el.dataset.mobileKey));
const mobileJumpButton=document.getElementById('mobileJump');
bindHoldButton(mobileJumpButton,'Space');
let lastMobileJumpTap=0;
mobileJumpButton.addEventListener('pointerdown',e=>{
 if(!playing||!creative)return;
 const now=performance.now();
 if(lastMobileJumpTap&&now-lastMobileJumpTap<330){flying=!flying;P.vy=0;say(flying?'Voo ativado':'Voo desativado');lastMobileJumpTap=0}
 else lastMobileJumpTap=now;
});
bindHoldButton(document.getElementById('dpadCenter'),'ShiftLeft');

const invButton=document.getElementById('bInv');
invButton.textContent='...';invButton.title='Inventário';invButton.ontouchstart=null;
invButton.onclick=()=>{if(!layoutEditing&&(playing||invOpen))toggleInv()};

// Touch screen interaction: tap places, long press mines, drag rotates view.
// Each pointer has independent state, so D-pad/jump and camera can be used simultaneously.
const cameraPointers=new Map();
const touchAim={active:false,x:0,y:0};
const touchRaycaster=new THREE.Raycaster();
const touchNdc=new THREE.Vector2();
const touchCross=document.getElementById('cross');
function showTouchAim(x,y){
 touchAim.active=true;touchAim.x=x;touchAim.y=y;
 if(touchCross){touchCross.style.visibility='visible';touchCross.style.left=x+'px';touchCross.style.top=y+'px';touchCross.style.transform='translate(-50%,-50%)';}
}
function hideTouchAim(){touchAim.active=false;if(touchCross){touchCross.style.visibility='hidden';touchCross.style.left='50%';touchCross.style.top='50%';touchCross.style.transform='';}}
const TOUCH_HOLD_MS=260, TOUCH_DRAG_PX=9;
ren.domElement.addEventListener('pointerdown',e=>{
 if(e.pointerType!=='touch'||!playing||layoutEditing)return;
 e.preventDefault();showTouchAim(e.clientX,e.clientY);
 const state={x:e.clientX,y:e.clientY,startX:e.clientX,startY:e.clientY,moved:false,mining:false,timer:null};
 state.timer=setTimeout(()=>{
  if(cameraPointers.get(e.pointerId)===state&&!state.moved&&playing){
   if(hitMonAtScreen(state.x,state.y)){state.attacked=true;hitT=.18}
   else{state.mining=true;mineDown(false)}
  }
 },TOUCH_HOLD_MS);
 cameraPointers.set(e.pointerId,state);
 try{ren.domElement.setPointerCapture(e.pointerId)}catch(_){}
},{passive:false});
ren.domElement.addEventListener('pointermove',e=>{
 const state=cameraPointers.get(e.pointerId);if(!state)return;
 const dx=e.clientX-state.x,dy=e.clientY-state.y;
 showTouchAim(e.clientX,e.clientY);
 const total=Math.hypot(e.clientX-state.startX,e.clientY-state.startY);
 if(total>TOUCH_DRAG_PX&&!state.moved){state.moved=true;clearTimeout(state.timer)}
 if(state.moved){
  P.yaw-=dx*.005*S.sens;
  P.pitch=Math.max(-1.5,Math.min(1.5,P.pitch-dy*.005*S.sens));
 }
 state.x=e.clientX;state.y=e.clientY;e.preventDefault();
},{passive:false});
function finishTouchPointer(e,cancelled){
 const state=cameraPointers.get(e.pointerId);if(!state)return;
 clearTimeout(state.timer);cameraPointers.delete(e.pointerId);
 if(state.mining)mineUp();
 else if(!cancelled&&!state.moved&&!state.attacked&&playing&&!layoutEditing){
  if(hitMonAtScreen(e.clientX,e.clientY))hitT=.18;
  else act(true);
 }
 if(cameraPointers.size===0)hideTouchAim();
}
ren.domElement.addEventListener('pointerup',e=>finishTouchPointer(e,false));
ren.domElement.addEventListener('pointercancel',e=>finishTouchPointer(e,true));
ren.domElement.addEventListener('lostpointercapture',e=>finishTouchPointer(e,true));

// PC: keep PointerLock as the primary mouse-look path. If the browser denies
// PointerLock (for example in an embedded preview), provide a canvas-only fallback.
let fallbackMousePos=null;
ren.domElement.addEventListener('mousemove',e=>{
 if(!playing||document.pointerLockElement===ren.domElement){fallbackMousePos=null;return}
 const rect=ren.domElement.getBoundingClientRect();
 if(e.clientX<rect.left||e.clientX>rect.right||e.clientY<rect.top||e.clientY>rect.bottom){fallbackMousePos=null;return}
 if(fallbackMousePos){
  const dx=e.clientX-fallbackMousePos.x,dy=e.clientY-fallbackMousePos.y;
  P.yaw-=dx*.0022*S.sens;
  P.pitch=Math.max(-1.5,Math.min(1.5,P.pitch-dy*.0022*S.sens));
 }
 fallbackMousePos={x:e.clientX,y:e.clientY};
});
ren.domElement.addEventListener('mouseenter',()=>{fallbackMousePos=null});
ren.domElement.addEventListener('mouseleave',()=>{fallbackMousePos=null});
ren.domElement.addEventListener('mousedown',e=>{
 if(!playing||document.pointerLockElement===ren.domElement||e.sourceCapabilities?.firesTouchEvents)return;
 if(e.button===0)mineDown();
 if(e.button===2)act(true);
});
// Try PointerLock again after the first direct click on the game canvas.
ren.domElement.addEventListener('click',()=>{
 if(!touch&&playing&&document.pointerLockElement!==ren.domElement){
  safeRequestPointerLock();
 }
});

// quebrar/colocar (raycast por passos)
function target(){
 let o,dir;
 if(touch&&touchAim.active){
  const rect=ren.domElement.getBoundingClientRect();
  touchNdc.set(((touchAim.x-rect.left)/rect.width)*2-1,-((touchAim.y-rect.top)/rect.height)*2+1);
  touchRaycaster.setFromCamera(touchNdc,cam);
  o=touchRaycaster.ray.origin.clone();dir=touchRaycaster.ray.direction.clone();
 }else{
  dir=new THREE.Vector3(0,0,-1).applyEuler(new THREE.Euler(P.pitch,P.yaw,0,"YXZ"));
  o=cm===2?new THREE.Vector3(P.x,P.y+1.6,P.z):cam.position;
 }
 let last=null;
 for(let d=0;d<10;d+=.05){
  const x=o.x+dir.x*d,y=o.y+dir.y*d,z=o.z+dir.z*d;
  if(solid(x,y,z))return{hit:[Math.floor(x),Math.floor(y),Math.floor(z)],prev:last};
  last=[Math.floor(x),Math.floor(y),Math.floor(z)];
 }
 return null;
}
function act(place){initAudio();hitT=.42;if(!place&&hitMon())return;
 const t=target();if(!t)return;
 if(!place){const[bx,by,bz]=t.hit,ty=get(bx,by,bz);set(bx,by,bz,0);spawnBlockDrop(ty===34?23:ty===26?29:ty===27?30:ty===28?31:ty,bx,by,bz)}
 else if(t.prev){
  const[x,y,z]=t.prev;
  const inside=Math.abs(P.x-(x+.5))<W+.5&&Math.abs(P.z-(z+.5))<W+.5&&y+1>P.y&&y<P.y+HT;
  const hi=cur-1;const bt=hot[hi]||sel;if(y<0||y>=CHH||inside)return;if(FC_CRAFT_NON_BLOCK[bt]){const st=document.getElementById('fcCraftStatus');if(st)st.textContent='Ferramentas não podem ser colocadas como blocos.';return}if(!creative){if(!bt||(hotN[hi]||0)<=0)return;hotN[hi]--;if(hotN[hi]<=0){hot[hi]=0;hotN[hi]=0}syncInvTotals()}set(x,y,z,bt);placeSnd(bt);placed++;refreshHud();if(invOpen)drawInv();document.getElementById("cnt").textContent=placed;
 }
 if(!infiniteWorld)rebuild();
}
// loop
// personagem de roupa branca (3ª pessoa)
const av=new THREE.Group(),rig=new THREE.Group(),bm=c=>new THREE.MeshLambertMaterial({color:c});av.add(rig);
const skin=bm(0x5b6577),dark=bm(0x15181d),bone=bm(0xe4dac0),boneD=bm(0xb3a78a),scarf=bm(0x3b4a36),strap=bm(0x5a3b24),cloth=bm(0x6a4a33),clothD=bm(0x4f3626),sash=bm(0x5e6b3f),pants=bm(0x2b2e35),wrap=bm(0xd9ceb0),boot=bm(0x303033),glove=bm(0x383c46),shMat=bm(0x6d7455),cyan=new THREE.MeshBasicMaterial({color:0x4ff3ff});
function part(w,h,d,m,x,y,z,top){const g=new THREE.BoxGeometry(w,h,d);if(top)g.translate(0,-h/2,0);const e=new THREE.Mesh(g,m);e.position.set(x,y,z);rig.add(e);return e}
const torso=part(.46,.62,.26,skin,0,1.1,0);part(.62,.16,.27,skin,0,1.34,0);
part(.52,.16,.31,scarf,0,1.46,0);part(.34,.3,.04,scarf,0,1.28,.15);part(.52,.12,.31,sash,0,.84,0);
part(.07,.82,.29,strap,0,1.1,0).rotation.z=.55;
const flapF=part(.34,.5,.04,cloth,0,.84,.16,true),flapB=part(.34,.45,.04,clothD,0,.84,-.16,true);
part(.4,.4,.4,bone,0,1.66,0);part(.3,.1,.36,boneD,0,1.45,.02);
part(.09,.09,.03,cyan,-.1,1.7,.205);part(.09,.09,.03,cyan,.1,1.7,.205);part(.05,.07,.03,dark,0,1.62,.205);
part(.2,.07,.07,bone,-.29,1.8,0);part(.07,.3,.07,bone,-.39,1.95,0);part(.2,.07,.07,bone,.29,1.8,0);part(.07,.3,.07,bone,.39,1.95,0);
part(.04,.2,.04,boneD,-.1,2,0);part(.04,.26,.04,boneD,0,2.03,0);part(.04,.2,.04,boneD,.1,2,0);
part(.3,.2,.34,bone,.4,1.46,0);part(.05,.2,.05,bone,.45,1.65,.09);part(.05,.2,.05,bone,.45,1.65,-.09);part(.05,.16,.05,bone,.33,1.62,0);
const sh=new THREE.Mesh(new THREE.CylinderGeometry(.21,.21,.05,14),shMat);sh.rotation.z=Math.PI/2;sh.position.set(.34,.66,-.1);rig.add(sh);

const arL=part(.17,.62,.18,skin,-.36,1.42,0,true),arR=part(.17,.62,.18,skin,.36,1.42,0,true);
[arL,arR].forEach(a=>{const w=new THREE.Mesh(new THREE.BoxGeometry(.2,.14,.21),wrap);w.position.set(0,-.43,0);a.add(w);const f=new THREE.Mesh(new THREE.BoxGeometry(.2,.17,.22),glove);f.position.set(0,-.62,.01);a.add(f)});
const lgL=part(.22,.78,.25,pants,-.13,.78,0,true),lgR=part(.22,.78,.25,pants,.13,.78,0,true);
[lgL,lgR].forEach(l=>{const u=new THREE.Mesh(new THREE.BoxGeometry(.28,.3,.3),pants);u.position.set(0,-.15,0);l.add(u);const w=new THREE.Mesh(new THREE.BoxGeometry(.24,.22,.26),wrap);w.position.set(0,-.46,0);l.add(w);const f=new THREE.Mesh(new THREE.BoxGeometry(.27,.2,.38),boot);f.position.set(0,-.68,.05);l.add(f)});
scene.add(av);
let cm=0,ang=Math.PI,walk=0,swing=0,tt=0,hitT=0,lean=0,sprinting=false;
function cameraName(mode){return ['1ª Pessoa','3ª Pessoa (traseira)','3ª Pessoa (frontal)'][mode]||'1ª Pessoa'}
function setCameraMode(mode,notify=true,persist=true){
 cm=Math.max(0,Math.min(2,Number(mode)||0));
 const cross=document.getElementById('cross');if(cross)cross.style.display=cm===2?'none':'block';
 if(persist){S.camera=cm;saveS()}
 if(notify){let t=document.getElementById('toast');if(!t){t=document.createElement('div');t.id='toast';t.style.cssText='position:fixed;top:60px;left:50%;transform:translateX(-50%);background:var(--panel);padding:6px 14px;border-radius:4px;z-index:20;font-size:14px';document.body.appendChild(t)}t.textContent='Câmera: '+cameraName(cm);t.style.display='block';clearTimeout(t._h);t._h=setTimeout(()=>t.style.display='none',1200)}
}
function cycleCam(){setCameraMode((cm+1)%3,true,true)}
function animate(dt,sw,moving){
 tt+=dt;const air=!P.ground,k=sprinting?1.35:1;
 lean+=((sprinting&&moving?.2:0)-lean)*Math.min(1,dt*8);rig.rotation.x=lean;
 let aL=sw*k*.8,aR=-sw*k*.8,lL=-sw*k,lR=sw*k;const b=Math.sin(tt*2.4);
 rig.rotation.y=moving?-sw*.09*k:0;rig.position.y=moving&&!air?Math.abs(Math.cos(walk))*.05*k:0;
 torso.scale.y=moving?1:1+.018*b;
 arL.rotation.z=moving?0:.04+.03*b;arR.rotation.z=moving?0:-.04-.03*b;
 if(air){const s=Math.max(-1,Math.min(1,P.vy/8)),r=Math.max(s,0),f=Math.max(-s,0);lL=-.3-.5*r;lR=.2+.15*r;aR=-.1-.55*r;aL=.05+.3*r;arL.rotation.z=-(.12+.5*f);arR.rotation.z=.12+.5*f}
 if(hitT>0){hitT=Math.max(0,hitT-dt);const phase=1-hitT/.42;aL=-.4-Math.sin(phase*Math.PI)*.5;aR=-Math.sin(phase*Math.PI)*.35;arR.rotation.z=-.04-Math.sin(phase*Math.PI)*.12}else{arR.rotation.z=moving?0:-.04-.03*b}
 arL.rotation.x=aL;arR.rotation.x=aR;lgL.rotation.x=lL;lgR.rotation.x=lR;
 const fl=Math.abs(sw*k)*.4;flapF.rotation.x=-fl;flapB.rotation.x=fl;
}
// ===== monstros (demônio de chifres com espada) + vida =====
const mSkin=fm(T.mskin),mDark=bm(0x1d1d22),mHorn=fm(T.mhorn),mCape=fm(T.mcape),mSteel=fm(T.msteel),mGrip=bm(0x5a3b24),mEye=new THREE.MeshBasicMaterial({color:0xff3b2f});
// ===== PULO = 1,25 bloco (padrao Minecraft) =====
// A gravidade do jogo e 26 blocos/s^2, entao a velocidade inicial
// para subir exatamente 1,25 bloco e sqrt(2 * 26 * 1,25) = 8,062 bloco/s.
// Mude FC_JUMP_HEIGHT e todo mundo (jogador e mobs) passa a pular essa altura.
const FC_GRAVITY=26;
const FC_JUMP_HEIGHT=1.25;
const FC_JUMP_SPEED=Math.sqrt(2*FC_GRAVITY*FC_JUMP_HEIGHT);
function fcJumpSpeed(){return FC_JUMP_SPEED}
const mons=[];let hp=20,kills=0;
let hunger=20,hungerElapsed=0,hungerDamageTimer=0;
const HUNGER_FULL='data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAEAAAABACAYAAACqaXHeAAAA9UlEQVR42u3aOwrCQBhF4URcgdiIktra2j1p6RIsdU+pra2DYiNuIdZaRGRm8iDf6YIQwmHuzT8TswzAmMlDb7BdzOuUD1g+nnnK+0/GvgIIGLuAaWjmD8Uq6QMes6xO2QkiQIA5IG7mi/Wy8ffqeg/rhOoWdU4QAQJ0QL8zn7oTRIAAe4EwQjO+Oe8/ri+7kxVAAAED6oCu+Z5T/j0/EAECdEC3tP3etwIIIKD5PCD0fKBtnAeIAAH9mgPK5+uzQ+YzK4AAAgY8B4TOBbE7wbdBESCg2w5oe68QO/NWAAEExO2AX50QvLfwX2ERIAAAAAAAYvMGZHVJ2ml+e+cAAAAASUVORK5CYII=';
const HUNGER_EMPTY='data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAEAAAABACAYAAACqaXHeAAAA5klEQVR42u3avQ2DMBRFYYiyBA01G6Tx+DTZgJrGY5A6UUQUPZsf8Z0ORULWke/lYdI0AK5MG73BMAxLzQVO09TWvP/t6juAgKsLuEczn1KqvcalZieIAAHmgLKZ7/t+9fd5nkMLHsex6JwgAgTogGNnvnYniAAB3gViRDOe0uMj0087gAACTtQBe/NlTvnr/EAECNAB+7L1c98OIICA9fOA6PnA9h3iPEAECDjSHJBzfrvuus4OIICAE88B0bmgdCf4NigCBOzbAVu/K5TOvB1AAAFlO+BXJ0TxX2ERIAAAAAAAivMCNWFJSiqNNjoAAAAASUVORK5CYII=';function showHunger(){const el=document.getElementById('hunger');if(!el)return;el.innerHTML=Array.from({length:10},(_,i)=>{const on=hunger>i*2;return '<span class="food '+(on?'full':'empty')+'">'+'<img alt="Fome" src="'+(on?HUNGER_FULL:HUNGER_EMPTY)+'">'+'</span>';}).join('');}
function mpart(grp,w,h,d,m,x,y,z,top){const g=new THREE.BoxGeometry(w,h,d);if(top)g.translate(0,-h/2,0);const e=new THREE.Mesh(g,m);e.position.set(x,y,z);grp.add(e);return e}
function makeMobHealthBar(){
 const c=document.createElement('canvas');c.width=128;c.height=20;const x=c.getContext('2d');
 function draw(v){x.clearRect(0,0,128,20);x.fillStyle='rgba(0,0,0,.72)';roundRect(x,0,0,128,20,9);x.fill();x.fillStyle='#351d1d';roundRect(x,3,3,122,14,7);x.fill();const w=116*Math.max(0,Math.min(1,v));if(w>0){x.fillStyle=v>.5?'#39d353':(v>.25?'#a6cf35':'#d93636');roundRect(x,6,5,w,10,5);x.fill()}tex.needsUpdate=true}
 function roundRect(ctx,a,b,w,h,r){ctx.beginPath();ctx.moveTo(a+r,b);ctx.arcTo(a+w,b,a+w,b+h,r);ctx.arcTo(a+w,b+h,a,b+h,r);ctx.arcTo(a,b+h,a,b,r);ctx.arcTo(a,b,a+w,b,r);ctx.closePath()}
 const tex=new THREE.CanvasTexture(c);tex.minFilter=THREE.LinearFilter;const mat=new THREE.SpriteMaterial({map:tex,transparent:true,depthTest:false});const spr=new THREE.Sprite(mat);spr.scale.set(1.12,.18,1);spr.position.set(0,2.48,0);draw(1);return{sprite:spr,draw};
}
function updateMobHealth(m){if(m.healthUI)m.healthUI.draw(m.hp/20)}
function makeMon(){
 const g=new THREE.Group(),rig=new THREE.Group();g.add(rig);rig.scale.setScalar(1.12);
 const p=(w,h,d,m,x,y,z,t)=>mpart(rig,w,h,d,m,x,y,z,t);
 p(.64,.7,.32,mSkin,0,1.12,0);p(.78,.3,.36,mSkin,0,1.36,0);p(.7,.14,.34,mDark,0,.78,0);
 p(.42,.44,.44,mSkin,0,1.82,0);p(.26,.2,.22,mDark,0,1.74,.3);
 p(.08,.07,.03,mEye,-.1,1.86,.225);p(.08,.07,.03,mEye,.1,1.86,.225);
 [-1,1].forEach(s=>{p(.2,.09,.09,mHorn,s*.32,1.95,0);p(.09,.24,.09,mHorn,s*.43,1.82,0);p(.09,.09,.18,mHorn,s*.43,1.68,.1);
  p(.3,.18,.36,mDark,s*.46,1.52,0);p(.05,.18,.05,mHorn,s*.5,1.7,.1);p(.05,.18,.05,mHorn,s*.5,1.7,-.1)});
 const capeA=p(.74,.7,.06,mCape,0,1.56,-.2,true),capeB=p(.98,.8,.06,mCape,0,.88,-.23,true);
 const healthUI=makeMobHealthBar();g.add(healthUI.sprite);
 const mkArm=s=>{const a=p(.22,.72,.24,mSkin,s*.5,1.5,0,true);const f=new THREE.Mesh(new THREE.BoxGeometry(.25,.2,.27),mDark);f.position.set(0,-.7,.02);a.add(f);return a};
 const arL=mkArm(-1),arR=mkArm(1);
 const sw=new THREE.Group();sw.position.set(0,-.7,.12);arR.add(sw);
 mpart(sw,.06,.1,.95,mSteel,0,0,.58);mpart(sw,.3,.08,.07,mDark,0,0,.1);mpart(sw,.07,.07,.2,mGrip,0,0,-.04);
 const mkLeg=s=>{const l=p(.27,.82,.29,mSkin,s*.17,.82,0,true);const h=new THREE.Mesh(new THREE.BoxGeometry(.3,.16,.34),mDark);h.position.set(0,-.74,.03);l.add(h);return l};
 return{g,rig,arL,arR,lgL:mkLeg(-1),lgR:mkLeg(1),capeA,capeB,healthUI};
}
function topY(x,z){for(let y=H-1;y>=0;y--)if(get(x,y,z))return y+1;return 1}
let mapTick=0;
function fcMapTextureImage(type){
 if(type===WAT)return wMat&&wMat.map&&wMat.map.image||null;
 const mats=faceMats[type];
 const top=Array.isArray(mats)?mats[2]:mats;
 return top&&top.map&&top.map.image||null;
}
function fcMapFallbackColor(type){
 const t=TYPES[type];if(t&&t.c&&t.c.length)return hex(t.c[0]);
 if(type===WAT)return '#2f7aa8';return '#3f6b32';
}
function fcDrawMapTile(ctx,type,x,y,size,shade){
 const image=fcMapTextureImage(type);
 if(image&&(image.complete!==false||image.width)){
  try{ctx.drawImage(image,x,y,size,size)}catch(_){ctx.fillStyle=fcMapFallbackColor(type);ctx.fillRect(x,y,size,size)}
 }else{ctx.fillStyle=fcMapFallbackColor(type);ctx.fillRect(x,y,size,size)}
 if(shade<1){ctx.fillStyle='rgba(0,0,0,'+(1-shade).toFixed(3)+')';ctx.fillRect(x,y,size,size)}
 else if(shade>1){ctx.fillStyle='rgba(255,255,255,'+Math.min(.16,(shade-1)*.5).toFixed(3)+')';ctx.fillRect(x,y,size,size)}
}
function updateLiveMap(dt){
 if(!playing)return;mapTick+=dt;if(mapTick<.35)return;mapTick=0;
 const cv=document.getElementById('liveMapCanvas');if(!cv)return;
 const c=cv.getContext('2d'),n=25,cell=cv.width/n,px=Math.floor(P.x),pz=Math.floor(P.z);
 c.fillStyle='#0b120e';c.fillRect(0,0,cv.width,cv.height);
 const half=(n-1)/2;
 for(let dz=-half;dz<=half;dz++)for(let dx=-half;dx<=half;dx++){
  const x=px+dx,z=pz+dz,ty=topY(x,z),b=get(x,Math.max(0,ty-1),z);
  const shade=Math.max(.68,Math.min(1.12,.82+(ty-WL)*.012));
  fcDrawMapTile(c,b,(dx+half)*cell,(dz+half)*cell,cell+.35,shade);
 }
 c.strokeStyle='rgba(255,255,255,.28)';c.lineWidth=1;c.strokeRect(.5,.5,cv.width-1,cv.height-1);
 const cx=cv.width/2,cz=cv.height/2;
 c.save();c.translate(cx,cz);c.rotate(P.yaw);
 c.fillStyle='#ffdf36';c.strokeStyle='#111';c.lineWidth=1.6;
 c.beginPath();c.moveTo(0,-8);c.lineTo(-5.5,6.5);c.lineTo(0,3);c.lineTo(5.5,6.5);c.closePath();c.fill();c.stroke();c.restore();
 const lab=document.getElementById('liveMapLabel');if(lab)lab.textContent='MAPA';
 const coords=document.getElementById('liveMapCoords');if(coords)coords.textContent=px+', '+pz;
}
// API somente de leitura para o mapa ampliado; não interfere nos controles do jogo.
window.__fcJourneyMapData={
 revision:()=>fcMapWorldRevision,
 getBlock:(x,y,z)=>get(Math.floor(x),Math.floor(y),Math.floor(z)),
 getSurface:(x,z)=>{const y=topY(Math.floor(x),Math.floor(z));return{y:y,type:get(Math.floor(x),Math.max(0,y-1),Math.floor(z))}},
 textureImage:fcMapTextureImage,
 fallbackColor:fcMapFallbackColor,
 blockName:t=>TYPES[t]&&TYPES[t].n|| (t===WAT?'Água':'Bloco '+t),
 player:P,
 monsters:()=>mons,
 isPlaying:()=>playing&&!paused&&!invOpen,
 stopMovement:()=>{keys.KeyW=keys.KeyA=keys.KeyS=keys.KeyD=keys.Space=keys.ArrowUp=keys.ArrowDown=keys.ArrowLeft=keys.ArrowRight=0},
 restoreMouse:()=>{if(!touch)safeRequestPointerLock()},
 exitMouse:()=>{if(document.pointerLockElement&&document.exitPointerLock)document.exitPointerLock()}
};
function spawnMon(){
 if(mons.length>=6)return;
 let x,z,n=0;do{const a=Math.random()*Math.PI*2,r=18+Math.random()*14;x=infiniteWorld?P.x+Math.cos(a)*r:2+Math.random()*(SIZE-4);z=infiniteWorld?P.z+Math.sin(a)*r:2+Math.random()*(SIZE-4);n++}while(Math.hypot(x-P.x,z-P.z)<14&&n<30);
 const m=makeMon();Object.assign(m,{x,z,y:topY(Math.floor(x),Math.floor(z))+.1,vy:0,hp:20,ang:0,walk:0,atk:0,cool:1,kb:0,kvx:0,kvz:0,hurt:0,pend:false});
 scene.add(m.g);mons.push(m);
}
function say(t){let e=document.getElementById('say');if(!e){e=document.createElement('div');e.id='say';e.style.cssText='position:fixed;top:30%;left:50%;transform:translateX(-50%);font-size:28px;color:#fff;text-shadow:2px 2px 0 #000;z-index:4;pointer-events:none;text-align:center';document.body.appendChild(e)}e.textContent=t;e.style.display='block';clearTimeout(e._h);e._h=setTimeout(()=>e.style.display='none',1600)}
let heartMood='happy';let heartMoodT=0;const HEART_HAPPY='data:image/png;base64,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';const HEART_SAD='data:image/png;base64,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';function showHp(mood){const el=document.getElementById('hp');if(!el)return;if(mood==='sad'){heartMood='sad';heartMoodT=performance.now()+900}else if(mood==='happy'){heartMood='happy';heartMoodT=0}else if(heartMood==='sad'&&performance.now()>heartMoodT){heartMood='happy'}const src=heartMood==='sad'?HEART_SAD:HEART_HAPPY;const heart=(i)=>'<span class="'+(hp>i*2?'full':'empty')+(heartMood==='sad'?' sad':' happy')+'"><img alt="Vida" src="'+src+'"></span>';let left='',right='';for(let i=0;i<5;i++)left+=heart(i);for(let i=5;i<10;i++)right+=heart(i);el.innerHTML='<div class="hp-left">'+left+'</div><span class="hp-gap" aria-hidden="true"></span><div class="hp-right">'+right+'</div>';if(typeof alignStatsToHotbar==='function')requestAnimationFrame(alignStatsToHotbar);}
const DAMAGE_AUDIO_DATA='data:audio/mpeg;base64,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qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqlRBR0RhbWFnZQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADIwMjQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD/';
const damageAudioBase=new Audio(DAMAGE_AUDIO_DATA);
function playDamageSound(){if(!S.snd)return;const a=damageAudioBase.cloneNode();a.volume=.85;a.play().catch(()=>{});}
function hurtPlayer(n,dx,dz){
 if(creative||S.diff===0)return;
 n*=[0,1,1.5,2][S.diff];
 playDamageSound();
 hp-=n;
 // Efeitos visuais de dano (configuráveis)
 if(S.dmgfx!==false){
  const f=document.getElementById('flash');
  const dmg=document.getElementById('dmgFx');
  const intensity=Math.min(1,.35+n*.12);
  if(f){
   f.style.transition='opacity .05s ease-in';
   f.style.opacity=String(.55+intensity*.4);
   clearTimeout(f._t1);clearTimeout(f._t2);
   f._t1=setTimeout(()=>{f.style.transition='opacity .22s ease-out';f.style.opacity='0'},90);
  }
  if(dmg){
   dmg.classList.add('on');
   dmg.style.opacity=String(.45+intensity*.4);
   clearTimeout(dmg._t);
   dmg._t=setTimeout(()=>{dmg.classList.remove('on');dmg.style.opacity='0'},280);
  }
  // Shake da câmera/tela
  document.body.classList.remove('dmg-shake');
  void document.body.offsetWidth;
  document.body.classList.add('dmg-shake');
  clearTimeout(window._dmgShakeT);
  window._dmgShakeT=setTimeout(()=>document.body.classList.remove('dmg-shake'),300);
  // Pulso nos corações
  const hpEl=document.getElementById('hp');
  if(hpEl){
   hpEl.classList.remove('dmg-pulse');
   void hpEl.offsetWidth;
   hpEl.classList.add('dmg-pulse');
   clearTimeout(hpEl._pulseT);
   hpEl._pulseT=setTimeout(()=>hpEl.classList.remove('dmg-pulse'),400);
  }
  // Vinheta vermelha extra se vida baixa
  const v=document.getElementById('vig');
  if(v&&hp<=6){
   const prev=v.style.opacity;
   v.style.transition='opacity .1s';
   v.style.opacity='0.85';
   clearTimeout(v._hurtT);
   v._hurtT=setTimeout(()=>{v.style.transition='opacity .6s';v.style.opacity=prev||'0'},400);
  }
 }else{
  const f=document.getElementById('flash');
  if(f){f.style.opacity=1;setTimeout(()=>f.style.opacity=0,120)}
 }
 if(!collides(P.x+dx*.9,P.y,P.z))P.x+=dx*.9;
 if(!collides(P.x,P.y,P.z+dz*.9))P.z+=dz*.9;
 P.vy=Math.min(6,fcJumpSpeed());P.ground=false;
 if(hp<=0){triggerDeath()}
 showHp('sad');
}
function triggerDeath(){
 if(paused)return;
 setCameraMode(0,false,true);saveActiveWorld();playing=false;paused=true;syncMobileGameControls();stopWorldAudio();
 if(!S.keep){for(let t=1;t<TYPES.length;t++)inv[t]=0;refreshHud()}
 const screen=document.getElementById('pauseScreen');screen.classList.add('death-screen');
 screen.querySelector('h2').textContent='VOCÊ MORREU!';
 document.getElementById('pauseResume').style.display='none';
 document.getElementById('pauseHome').style.display='none';
 document.getElementById('pauseNewWorld').style.display='none';
 document.getElementById('pauseExit').textContent='SAIR DO JOGO';
 let rb=document.getElementById('deathRespawn');
 if(!rb){rb=document.createElement('button');rb.id='deathRespawn';rb.textContent='RENASCER';screen.querySelector('.pause-panel').insertBefore(rb,document.getElementById('pauseExit'));}
 rb.style.display='block';rb.onclick=respawnPlayer;
 screen.style.display='flex';
 if(document.pointerLockElement&&document.exitPointerLock)document.exitPointerLock();
}
function respawnPlayer(){
 const screen=document.getElementById('pauseScreen');screen.style.display='none';screen.classList.remove('death-screen');screen.querySelector('h2').textContent='JOGO PAUSADO';
 document.getElementById('pauseResume').style.display='block';document.getElementById('pauseHome').style.display='block';document.getElementById('pauseNewWorld').style.display='block';document.getElementById('deathRespawn').style.display='none';
 Object.assign(P,spawnPos(),{vx:0,vy:0,vz:0,ground:false});hp=20;showHp();mons.forEach(m=>scene.remove(m.g));mons.length=0;spawnT=12;
 paused=false;playing=true;syncMobileGameControls();resumeWorldAudio();
}
function damageMon(best,fx,fz){
 if(!best)return false;
 const held=hot[cur-1]||0;const weaponDamage=held===15?7:held===17?9:6;
 ouch(95,380);best.hp=Math.max(0,best.hp-weaponDamage);updateMobHealth(best);best.hurt=.25;
 best.kvx=fx*6;best.kvz=fz*6;best.kb=.3;best.vy=4;
 if(best.hp<=0){scene.remove(best.g);mons.splice(mons.indexOf(best),1);kills++;document.getElementById('kills').textContent=kills}
 return true;
}
function hitMon(){
 // Ataque por direção da câmera, usado no mouse/teclado.
 const fx=-Math.sin(P.yaw),fz=-Math.cos(P.yaw);let best=null,bd=6.5;
 for(const m of mons){
  const dx=m.x-P.x,dz=m.z-P.z,d=Math.hypot(dx,dz)||1;
  const frente=(dx*fx+dz*fz)/d;
  if(d<bd&&frente>-.35&&Math.abs((m.y+.9)-(P.y+1.0))<3.4){best=m;bd=d}
 }
 return damageMon(best,fx,fz);
}
function hitMonAtScreen(x,y){
 // Toque direto no monstro: igual ao toque de ataque do Minecraft mobile.
 if(!touch||!mons.length)return false;
 const rect=ren.domElement.getBoundingClientRect();
 if(!rect.width||!rect.height)return false;
 touchNdc.set(((x-rect.left)/rect.width)*2-1,-((y-rect.top)/rect.height)*2+1);
 touchRaycaster.setFromCamera(touchNdc,cam);
 const hits=touchRaycaster.intersectObjects(mons.map(m=>m.g),true);
 if(!hits.length||hits[0].distance>8)return false;
 let root=hits[0].object;
 while(root.parent&&!mons.some(m=>m.g===root))root=root.parent;
 const mob=mons.find(m=>m.g===root);
 if(!mob)return false;
 const dx=mob.x-P.x,dz=mob.z-P.z,d=Math.hypot(dx,dz)||1;
 return damageMon(mob,dx/d,dz/d);
}

function updMons(dt){
 for(const m of mons){
  const dx=P.x-m.x,dz=P.z-m.z,d=Math.hypot(dx,dz)||1;
  m.cool-=dt;m.hurt-=dt;if(m.kb>0)m.kb-=dt;
  let vx=m.kvx,vz=m.kvz;m.kvx*=.88;m.kvz*=.88;
  const chase=d<30&&d>1.5&&m.kb<=0;
  if(chase){vx+=dx/d*2.8;vz+=dz/d*2.8}
  if(d<30){const t=Math.atan2(dx,dz),df=Math.atan2(Math.sin(t-m.ang),Math.cos(t-m.ang));m.ang+=df*Math.min(1,dt*8)}
  const nx=m.x+vx*dt,nz=m.z+vz*dt;let blocked=false;
  if(!collides(nx,m.y,m.z))m.x=nx;else blocked=true;
  if(!collides(m.x,m.y,nz))m.z=nz;else blocked=true;
  m.vy-=FC_GRAVITY*dt;const ny=m.y+m.vy*dt;let gr=false;
  if(!collides(m.x,ny,m.z))m.y=ny;else{if(m.vy<0)gr=true;m.vy=0}
  if(blocked&&gr&&chase)m.vy=fcJumpSpeed();
  if(m.y<-10){m.x=P.x+5;m.z=P.z+5;m.y=terrainHeight(Math.floor(m.x),Math.floor(m.z))+2;m.vy=0}
  if(d<2.3&&m.cool<=0&&m.atk<=0){m.atk=.55;m.cool=1.4;m.pend=true}
  if(m.atk>0){m.atk-=dt;if(m.pend&&m.atk<.3){m.pend=false;if(Math.hypot(P.x-m.x,P.z-m.z)<2.6)hurtPlayer(3,dx/d,dz/d)}}
  const mv=Math.hypot(vx,vz)>.3;if(mv)m.walk+=dt*8;
  const s=mv?Math.sin(m.walk)*.7:0;
  m.g.position.set(m.x,m.y,m.z);m.g.rotation.y=m.ang;
  m.lgL.rotation.x=-s;m.lgR.rotation.x=s;m.arL.rotation.x=s*.8;
  m.arR.rotation.x=m.atk>0?-2.4+(1-m.atk/.55)*2.2:-.7+s*.3;
  m.capeA.rotation.x=Math.abs(s)*.15;m.capeB.rotation.x=Math.abs(s)*.25;
  m.rig.rotation.x=m.hurt>0?-.35:0;
 }
}
// ===== inventário e folhas caindo =====
let invOpen=false,inW=false;
// Os ícones do inventário/hotbar usam os mesmos mapas de textura e a mesma
// distribuição de faces dos blocos 3D. O cache evita converter a mesma textura
// em PNG toda vez que a barra é redesenhada.
const fcIconTextureCache=new WeakMap();
let fcIconSerial=0;
function fcIconTextureData(material){
 const texture=material&&material.map;
 const image=texture&&(texture.image||(texture.source&&texture.source.data));
 if(!texture||!image)return null;
 const version=texture.version||0,cached=fcIconTextureCache.get(texture);
 if(cached&&cached.version===version)return cached.data;
 try{
  let canvas=image;
  if(typeof canvas.toDataURL!=='function'){
   const w=image.naturalWidth||image.videoWidth||image.width;
   const h=image.naturalHeight||image.videoHeight||image.height;
   if(!w||!h)return null;
   canvas=document.createElement('canvas');canvas.width=w;canvas.height=h;
   canvas.getContext('2d').drawImage(image,0,0,w,h);
  }
  const data=canvas.toDataURL('image/png');
  fcIconTextureCache.set(texture,{version,data});
  return data;
 }catch(e){return null}
}
function icon(t){
 const toolIcons={
  11:'<svg viewBox="0 0 32 32" aria-label="Gravetos" shape-rendering="crispEdges"><path d="M7 25L23 7l3 3L10 28Z" fill="#9b6735" stroke="#4b2d18" stroke-width="1.5"/><path d="M9 24L24 8" stroke="#d5a15c" stroke-width="2"/></svg>',
  14:'<svg viewBox="0 0 32 32" aria-label="Picareta de madeira" shape-rendering="crispEdges"><path d="M7 25L22 10l3 3L10 28Z" fill="#87542c" stroke="#422b18" stroke-width="1.4"/><path d="M7 8h6V5h12v4h3v6h-6v-3H13v3H7Z" fill="#b98245" stroke="#57391f" stroke-width="1.5"/><path d="M13 9h11v3H13Z" fill="#e0b36f"/></svg>',
  15:'<svg viewBox="0 0 32 32" aria-label="Espada de madeira" shape-rendering="crispEdges"><path d="M8 5L26 23l-4 4L5 9Z" fill="#b98245" stroke="#59391f" stroke-width="1.5"/><path d="M5 22l5-5 5 5-5 5Z" fill="#8b5a2b" stroke="#4b2d18" stroke-width="1.2"/><path d="M7 7l16 16" stroke="#e0b36f" stroke-width="2"/></svg>',
  16:'<svg viewBox="0 0 32 32" aria-label="Picareta de pedra" shape-rendering="crispEdges"><path d="M7 25L22 10l3 3L10 28Z" fill="#87542c" stroke="#422b18" stroke-width="1.4"/><path d="M6 8h7V5h13v4h3v7h-7v-3H13v3H6Z" fill="#92999c" stroke="#454c50" stroke-width="1.5"/><path d="M13 9h12v3H13Z" fill="#c4cbcd"/></svg>',
  17:'<svg viewBox="0 0 32 32" aria-label="Espada de pedra" shape-rendering="crispEdges"><path d="M8 5L26 23l-4 4L5 9Z" fill="#aeb5b8" stroke="#454c50" stroke-width="1.5"/><path d="M5 22l5-5 5 5-5 5Z" fill="#87542c" stroke="#422b18" stroke-width="1.2"/><path d="M7 7l16 16" stroke="#e3e8e9" stroke-width="2"/></svg>'
 };
 if(toolIcons[t])return toolIcons[t];
 const c=TYPES[t].c,tp=hex(c[0]),sd=hex(c[1]||c[0]);
 const sourceMats=faceMats[t];
 // Materiais únicos também precisam virar cubos texturizados nos slots.
 const mats=Array.isArray(sourceMats)?sourceMats:(sourceMats?[sourceMats,sourceMats,sourceMats,sourceMats,sourceMats,sourceMats]:[]);
 if(mats.length>=6){
  try{
   // BoxGeometry: face 2 é o topo; faces 4 e 0 são os dois lados visíveis.
   const top=fcIconTextureData(mats[2]),left=fcIconTextureData(mats[4]),right=fcIconTextureData(mats[0]);
   if(top&&left&&right){
    const id='fcitem'+(++fcIconSerial),topId=id+'t',leftId=id+'l',rightId=id+'r';
    const pat=(pid,src)=>`<pattern id="${pid}" patternUnits="objectBoundingBox" patternContentUnits="objectBoundingBox" width="1" height="1"><image href="${src}" width="1" height="1" preserveAspectRatio="none"/></pattern>`;
    return `<svg viewBox="0 0 32 32" aria-label="${String(TYPES[t].n).replace(/[&<>"']/g,'')}" shape-rendering="geometricPrecision"><defs>${pat(topId,top)}${pat(leftId,left)}${pat(rightId,right)}</defs><polygon points="16,3 29,10 16,17 3,10" fill="url(#${topId})"/><polygon points="3,10 16,17 16,30 3,23" fill="url(#${leftId})"/><polygon points="3,10 16,17 16,30 3,23" fill="#000" opacity=".22"/><polygon points="29,10 16,17 16,30 29,23" fill="url(#${rightId})"/><polygon points="29,10 16,17 16,30 29,23" fill="#000" opacity=".42"/></svg>`;
   }
  }catch(e){}
 }
 // Plano alternativo para tipos sem mapa de textura.
 return `<svg viewBox="0 0 32 32"><polygon points="16,3 29,10 16,17 3,10" fill="${tp}"/><polygon points="3,10 16,17 16,30 3,23" fill="${sd}"/><polygon points="3,10 16,17 16,30 3,23" fill="#000" opacity=".22"/><polygon points="29,10 16,17 16,30 29,23" fill="${sd}"/><polygon points="29,10 16,17 16,30 29,23" fill="#000" opacity=".42"/></svg>`;
}
function refreshHud(){[...hud.querySelectorAll('.slot')].forEach((s,i)=>{
 const t=hot[i]||0,n=hotN[i]||0;
 s.innerHTML=(t&&TYPES[t]&&n?fcSlotNameHTML(t)+icon(t):'')+'<b>'+(i+1)+'</b><u>'+(t&&n?n:'')+'</u>';
 s.classList.toggle('has-name',!!(t&&TYPES[t]&&n));
 s.style.opacity=(t&&n)?'1':'.72';
 // o nome aparece ao passar o mouse sobre o bloco da barra rápida
 fcWireNameTip(s,()=>hot[i]||0);
})}


// ===== Nome pequeno em cima de cada bloco + tooltip ao passar o mouse =====
function fcTypeName(t){const it=t&&TYPES[t];return it&&it.n?String(it.n):''}
function fcSlotNameHTML(t){const nm=fcTypeName(t);return nm?'<span class="fc-slot-name">'+nm.replace(/[&<>"]/g,'')+'</span>':''}
function fcStackCount(t,q){
 if(!t)return '';
 const stack=Math.max(1,Math.floor(MAX_STACK/ (TYPES[t].stack||1)) || 1);
 const groups=Math.ceil((q||0)/stack);
 const extra=groups>1?'  ('+groups+' grupos)':'';
 return 'Quantidade: '+(q||0)+' / '+MAX_STACK+extra;
}
// Tooltip único, reaproveitado por todos os slots (inventário, barra rápida e crafting).
let fcTip=null,fcTipOwner=null;
function fcNameTip(){
 if(!fcTip){fcTip=document.createElement('div');fcTip.className='fc-nametip';document.body.appendChild(fcTip)}
 return fcTip;
}
function fcShowNameTip(el,t){
 if(!el)return;
 const tip=fcNameTip();
 const nm=fcTypeName(t)||'Espaço vazio';
 tip.innerHTML='<b>'+nm.replace(/[&<>"]/g,'')+'</b>'+(t?'<i>'+fcStackCount(t, fcSlotQty(el), )+'</i>':'');
 tip.style.display='block';
 fcTipOwner=el;
}
function fcSlotQty(el){
 const u=el.querySelector('u');
 const v=u?parseInt(u.textContent,10):0;
 return isNaN(v)?0:v;
}
function fcHideNameTip(el){
 const tip=fcNameTip();
 if(!el||fcTipOwner===el){tip.style.display='none';fcTipOwner=null}
}
function fcPlaceNameTip(ev){
 const tip=fcNameTip();
 if(tip.style.display!=='block')return;
 const pad=14;
 let x=ev.clientX+pad,y=ev.clientY+pad;
 const r=tip.getBoundingClientRect();
 if(x+r.width>innerWidth-8)x=ev.clientX-r.width-pad;
 if(y+r.height>innerHeight-8)y=ev.clientY-r.height-pad;
 tip.style.left=Math.max(8,x)+'px';tip.style.top=Math.max(8,y)+'px';
}
// Liga o tooltip a um slot (elemento .slot, .fc-craft-cell ou .fc-craft-result-slot).
function fcWireNameTip(el,getType){
 if(!el||el.__fcTipWired)return;el.__fcTipWired=1;
 el.addEventListener('mouseenter',()=>fcShowNameTip(el,getType()));
 el.addEventListener('mousemove',fcPlaceNameTip);
 el.addEventListener('mouseleave',()=>fcHideNameTip(el));
 el.addEventListener('focus',()=>{const r=el.getBoundingClientRect();fcShowNameTip(el,getType());fcTip.style.left=r.left+'px';fcTip.style.top=(r.top-30)+'px'});
 el.addEventListener('blur',()=>fcHideNameTip(el));
 // no toque: segurar mostra o nome
 el.addEventListener('touchstart',()=>{const r=el.getBoundingClientRect();fcShowNameTip(el,getType());fcTip.style.left=Math.min(innerWidth-200,r.left)+'px';fcTip.style.top=Math.max(8,r.top-34)+'px'},{passive:true});
 el.addEventListener('touchend',()=>fcHideNameTip(el),{passive:true});
}

let fcDrag=null, fcDragMoved=false, fcLastTap={key:'',time:0};
const MAX_STACK=120;
function fcTransfer(from,dest){
 if(!from||!dest||from.key===dest.key)return false;
 const a=typeof from.get==='function'?{t:from.get()||0,n:from.n||0}:slotGet(from);
 if(!a.t||!a.n)return false;
 const b=slotGet(dest);
 let moved=false;
 if(!b.t){slotSet(dest,a.t,a.n);from.set(0,0);moved=true}
 else if(b.t===a.t&&b.n<MAX_STACK){const m=Math.min(MAX_STACK-b.n,a.n);slotSet(dest,b.t,b.n+m);from.set(a.t,a.n-m);moved=true}
 else{slotSet(dest,a.t,a.n);from.set(b.t,b.n);moved=true}
 syncInvTotals();return moved;
}
/* Junta o grupo clicado com outros grupos do mesmo item. Respeita o limite de 120:
   so recebe o que couber, o que sobrar continua onde esta. Se o grupo clicado tiver
   um item so, ele procura qualquer outro grupo do mesmo tipo (inventario ou barra). */
function fcMergeStacks(d){
 if(!d)return false;
 const selected=slotGet(d);
 if(!selected.t||selected.n<=0)return false;
 let total=selected.n,moved=0;
 const sources=[];
 for(let i=0;i<9;i++){if(d.kind==='hot'&&d.idx===i)continue;if(hot[i]===selected.t&&hotN[i]>0)sources.push({kind:'hot',idx:i})}
 for(let i=0;i<27;i++){if(d.kind==='inv'&&d.idx===i)continue;if(bag[i].t===selected.t&&bag[i].n>0)sources.push({kind:'inv',idx:i})}
 for(const src of sources){
  if(total>=MAX_STACK)break;
  const q=slotGet(src),take=Math.min(MAX_STACK-total,q.n);
  if(take<=0)continue;
  slotSet(src,q.t,q.n-take);total+=take;moved+=take;
 }
 slotSet(d,selected.t,total);
 syncInvTotals();saveActiveWorld();
 return moved>0;
}
let fcHeld={t:0,n:0};
let fcGhost=null;
function ensureFcGhost(){
 if(fcGhost)return fcGhost;
 const g=document.createElement('div');
 g.id='fcHeldGhost';
 g.style.cssText='position:fixed;left:0;top:0;width:44px;height:44px;pointer-events:none;z-index:100000;display:none;transform:translate(-40%,-40%);filter:drop-shadow(1px 2px 3px rgba(0,0,0,.85));opacity:.95';
 document.body.appendChild(g);fcGhost=g;return g;
}
function renderFcGhost(){
 const g=ensureFcGhost();
 if(!fcHeld.t||fcHeld.n<=0){g.style.display='none';g.innerHTML='';return}
 g.style.display='block';
 const ic=typeof icon==='function'?icon(fcHeld.t):'';
 g.innerHTML='<div style="position:relative;width:40px;height:40px">'+ic+'<span style="position:absolute;right:1px;bottom:0;color:#fff;font:bold 13px monospace;text-shadow:1px 1px 0 #000,-1px -1px 0 #000">'+fcHeld.n+'</span></div>';
}
function updateFcGhost(x,y){
 const g=ensureFcGhost();
 if(!fcHeld.t||fcHeld.n<=0){g.style.display='none';return}
 g.style.display='block';g.style.left=x+'px';g.style.top=y+'px';
}
function clearFcHeld(){fcHeld={t:0,n:0};renderFcGhost()}
function slotGet(d){
 if(d.kind==='craft')return {t:mcCraftT[d.idx]||0,n:mcCraftN[d.idx]||0};
 if(d.kind==='hot')return {t:hot[d.idx]||0,n:hotN[d.idx]||0};
 return {t:bag[d.idx].t||0,n:bag[d.idx].n||0};
}
function slotSet(d,t,n){
 if(n<=0){t=0;n=0}
 if(d.kind==='craft'){mcCraftT[d.idx]=t||0;mcCraftN[d.idx]=t?n:0}
 else if(d.kind==='hot'){hot[d.idx]=t||0;hotN[d.idx]=t?n:0}
 else{bag[d.idx].t=t||0;bag[d.idx].n=t?n:0}
}
function slotClear(d){slotSet(d,0,0)}
function fcLeftClick(d){
 const s=slotGet(d);
 if(fcHeld.t){
  if(!s.t){slotSet(d,fcHeld.t,fcHeld.n);clearFcHeld()}
  else if(s.t===fcHeld.t){const space=MAX_STACK-s.n;const m=Math.min(space,fcHeld.n);slotSet(d,s.t,s.n+m);fcHeld.n-=m;if(fcHeld.n<=0)clearFcHeld();else renderFcGhost()}
  else{const ht=fcHeld.t,hn=fcHeld.n;fcHeld={t:s.t,n:s.n};slotSet(d,ht,hn);renderFcGhost()}
 }else if(s.t){fcHeld={t:s.t,n:s.n};slotClear(d);renderFcGhost()}
 syncInvTotals();saveActiveWorld();
}
function fcRightClick(d){
 const s=slotGet(d);
 if(fcHeld.t){
  if(!s.t){slotSet(d,fcHeld.t,1);fcHeld.n--;if(fcHeld.n<=0)clearFcHeld();else renderFcGhost()}
  else if(s.t===fcHeld.t&&s.n<MAX_STACK){slotSet(d,s.t,s.n+1);fcHeld.n--;if(fcHeld.n<=0)clearFcHeld();else renderFcGhost()}
 }else if(s.t&&s.n>0){const half=Math.ceil(s.n/2);fcHeld={t:s.t,n:half};slotSet(d,s.t,s.n-half);renderFcGhost()}
 syncInvTotals();saveActiveWorld();
}
function fcBindSlot(el,descriptor){
 el.dataset.fcSlot=descriptor.key;
 el.style.touchAction='none';
 let fcClickTimer=0,fcClickPos=null,fcTouchHoldTimer=0,fcTouchHolding=false,fcTouchStart=null,fcPointerStart=null;
 function cancelFcTouchHold(){if(fcTouchHoldTimer){clearTimeout(fcTouchHoldTimer);fcTouchHoldTimer=0}}
 function cancelFcClick(){if(fcClickTimer){clearTimeout(fcClickTimer);fcClickTimer=0}fcClickPos=null}
 el.addEventListener('contextmenu',e=>{
  cancelFcClick();e.preventDefault();e.stopPropagation();
  fcRightClick(descriptor);refreshHud();if(invOpen)drawInv();
  updateFcGhost(e.clientX,e.clientY);renderFcGhost();
 });
 el.addEventListener('pointerdown',e=>{
  if(e.button!==0&&e.pointerType==='mouse')return;
  const nowMs=Date.now();
  if(e.pointerType==='mouse'&&!fcHeld.t&&fcLastClick.key===descriptor.key&&nowMs-fcLastClick.t<=FC_DOUBLE_CLICK_MS){
   fcLastClick={key:'',t:0};cancelFcClick();fcDrag=null;fcDragMoved=false;
   fcMergeStacks(descriptor);refreshHud();if(invOpen)drawInv();
   updateFcGhost(e.clientX,e.clientY);renderFcGhost();e.preventDefault();e.stopPropagation();return;
  }
  if(e.pointerType==='mouse')fcLastClick={key:descriptor.key,t:nowMs};
  else fcLastClick={key:'',t:0};
  fcDrag=descriptor;fcDragMoved=false;fcTouchHolding=false;fcPointerStart={x:e.clientX,y:e.clientY,id:e.pointerId};
  try{el.setPointerCapture(e.pointerId)}catch(_){}
  if(e.pointerType!=='mouse'){
   cancelFcTouchHold();fcTouchStart={x:e.clientX,y:e.clientY,id:e.pointerId};
   fcTouchHoldTimer=setTimeout(()=>{
    fcTouchHoldTimer=0;if(!fcDrag||fcDragMoved)return;
    const st=slotGet(descriptor);if(!st.t||st.n<=0)return;
    fcTouchHolding=true;fcDragMoved=true;
    fcRightClick(descriptor);refreshHud();if(invOpen)drawInv();
    updateFcGhost(fcTouchStart.x,fcTouchStart.y);renderFcGhost();
    if(navigator.vibrate)navigator.vibrate(25);
   },430);
  }
  e.preventDefault();
 });
 el.addEventListener('pointermove',e=>{
  if(fcDrag){
   let moved=false;
   if(fcPointerStart&&e.pointerId===fcPointerStart.id)moved=Math.hypot(e.clientX-fcPointerStart.x,e.clientY-fcPointerStart.y)>(e.pointerType==='touch'?8:5);
   if(moved){fcDragMoved=true;cancelFcTouchHold()}
  }
  updateFcGhost(e.clientX,e.clientY);
 });
 el.addEventListener('pointerup',e=>{
  if(e.button!==0&&e.pointerType==='mouse')return;
  cancelFcTouchHold();fcTouchStart=null;
  const targetEl=document.elementFromPoint(e.clientX,e.clientY);
  const slotEl=targetEl&&targetEl.closest&&targetEl.closest('[data-fc-slot]');
  const targetKey=slotEl&&slotEl.dataset.fcSlot;
  const dest=targetKey&&window.__fcSlotMap?window.__fcSlotMap.get(targetKey):null;
  if(fcDrag){
   if(dest&&dest.key!==fcDrag.key&&fcDragMoved){
    cancelFcClick();fcLastClick={key:'',t:0};
    if(fcHeld.t){fcLeftClick(dest)}
    else{
     const a=slotGet(fcDrag),b=slotGet(dest);
     if(a.t&&!b.t){slotSet(dest,a.t,a.n);slotClear(fcDrag)}
     else if(a.t&&b.t&&a.t===b.t){const space=MAX_STACK-b.n;const mv=Math.min(space,a.n);slotSet(dest,b.t,b.n+mv);slotSet(fcDrag,a.t,a.n-mv)}
     else if(a.t&&b.t){slotSet(fcDrag,b.t,b.n);slotSet(dest,a.t,a.n)}
     syncInvTotals();saveActiveWorld();
    }
    refreshHud();if(invOpen)drawInv();
   }else if(!fcDragMoved&&!fcTouchHolding){
    if(e.pointerType==='mouse'){
     cancelFcClick();const clickDest=dest&&dest.key!==fcDrag.key?dest:fcDrag;
     fcClickPos={x:e.clientX,y:e.clientY};
     fcClickTimer=setTimeout(()=>{
      fcClickTimer=0;fcLeftClick(clickDest);refreshHud();if(invOpen)drawInv();
      if(fcClickPos)updateFcGhost(fcClickPos.x,fcClickPos.y);renderFcGhost();fcClickPos=null;
     },FC_DOUBLE_CLICK_MS);
    }else{
     if(dest&&dest.key!==fcDrag.key)fcLeftClick(dest);else fcLeftClick(fcDrag);
     refreshHud();if(invOpen)drawInv();
    }
   }
  }
  fcDrag=null;fcDragMoved=false;fcTouchHolding=false;fcPointerStart=null;
  updateFcGhost(e.clientX,e.clientY);renderFcGhost();e.preventDefault();
 });
 el.addEventListener('pointercancel',()=>{cancelFcTouchHold();fcTouchStart=null;fcPointerStart=null;fcTouchHolding=false;fcDrag=null;fcDragMoved=false});
}
document.addEventListener('pointermove',e=>{if(fcHeld.t)updateFcGhost(e.clientX,e.clientY)});



function stopAvatarPreview(){
 const old=window.__fcAvatarPreview;if(!old)return;
 try{cancelAnimationFrame(old.raf)}catch(e){}
 try{old.renderer.dispose();old.renderer.forceContextLoss()}catch(e){}
 window.__fcAvatarPreview=null;
}
function startAvatarPreview(){
 stopAvatarPreview();
 const canvas=document.getElementById('fcAvatarCanvas');if(!canvas||!window.THREE||!av)return;
 try{
  const sc=new THREE.Scene();sc.background=new THREE.Color(0x000000);
  sc.add(new THREE.AmbientLight(0xffffff,.85));
  const kl=new THREE.DirectionalLight(0xffffff,.85);kl.position.set(-3,5,5);sc.add(kl);
  const pa=av.clone(true);pa.position.set(0,0,0);pa.rotation.set(0,Math.PI,0);sc.add(pa);
  const rig0=pa.children[0];if(rig0){rig0.rotation.set(0,0,0);rig0.position.set(0,0,0)}
  const L={};
  pa.traverse(o=>{const p=o.geometry&&o.geometry.parameters;if(!p||!p.width)return;const w=Math.round(p.width*100),hh=Math.round(p.height*100);
   if(w===17&&hh===62){o.rotation.set(0,0,0);L[o.position.x<0?'al':'ar']=o}
   if(w===22&&hh===78){o.rotation.set(0,0,0);L[o.position.x<0?'ll':'lr']=o}});
  const cam=new THREE.PerspectiveCamera(32,1,.1,30);cam.position.set(0,1.18,5.1);cam.lookAt(0,1.02,0);
  const r=new THREE.WebGLRenderer({canvas,alpha:false,antialias:true});r.setPixelRatio(Math.min(window.devicePixelRatio||1,2));r.setSize(Math.max(1,canvas.clientWidth),Math.max(1,canvas.clientHeight),false);
  const pv={renderer:r,scene:sc,camera:cam,avatar:pa,raf:0};
  const intro=window.__fcAvIntro!==false;window.__fcAvIntro=false;if(intro)window.__fcAvT=0;
  const t0=performance.now(),base=window.__fcAvT||0;
  const loop=now=>{
   if(window.__fcAvatarPreview!==pv)return;
   const t=base+(now-t0)/1000;window.__fcAvT=t;
   const k=Math.min(1,t/.9),e=1-Math.pow(1-k,3);
   pa.scale.setScalar(k<1?Math.max(.001,e*(1+Math.sin(k*Math.PI)*.1)):1);
   pa.position.y=(1-e)*-.5;
   pa.rotation.y=Math.PI+(1-e)*Math.PI*2+Math.sin(t*.9)*.55;
   const w=Math.sin(t*2.6)*.45;
   if(L.al)L.al.rotation.x=w;if(L.ar)L.ar.rotation.x=-w;if(L.ll)L.ll.rotation.x=-w*.8;if(L.lr)L.lr.rotation.x=w*.8;
   if(rig0)rig0.position.y=Math.abs(Math.sin(t*2.6))*.03;
   r.render(sc,cam);pv.raf=requestAnimationFrame(loop);
  };
  window.__fcAvatarPreview=pv;pv.raf=requestAnimationFrame(loop);
 }catch(e){void e}
}
// Crafting independente: usa o inventário existente, sem alterar a estrutura da hotbar.
const FC_CRAFT_NON_BLOCK={11:1,14:1,15:1,16:1,17:1};
// Receitas no padrão do Minecraft: grade 2x2 (bolso) e 3x3 (bancada),
// shape = leitura da grade linha a linha, 0 = espaço vazio.
const FC_CRAFT_RECIPES=[
 {name:'Tábuas',size:2,shape:[4],out:10,qty:4,need:{4:1}},
 {name:'Gravetos',size:2,shape:[10,10],out:11,qty:4,need:{10:2}},
 {name:'Bancada de craft',size:2,shape:[10,10,10,10],out:12,qty:1,need:{10:4}},
 {name:'Pedregulho',size:2,shape:[3],out:13,qty:1,need:{3:1}},
 {name:'Picareta de madeira',size:3,shape:[10,10,10,0,11,0,0,11,0],out:14,qty:1,need:{10:3,11:2}},
 {name:'Espada de madeira',size:3,shape:[10,0,0,10,0,0,11,0,0],out:15,qty:1,need:{10:2,11:1}},
 {name:'Picareta de pedra',size:3,shape:[13,13,13,0,11,0,0,11,0],out:16,qty:1,need:{13:3,11:2}},
 {name:'Espada de pedra',size:3,shape:[13,0,0,13,0,0,11,0,0],out:17,qty:1,need:{13:2,11:1}},
 {name:'Baú',size:3,shape:[10,10,10,10,0,10,10,10,10],out:0,qty:1,need:{10:8},locked:true},
 {name:'Tocha',size:2,shape:[9,10],out:0,qty:4,need:{9:1,10:1},locked:true},
 {name:'Vidro',size:2,shape:[7],out:0,qty:1,need:{7:1},locked:true},
 {name:'Escada',size:3,shape:[10,0,0,10,10,0,10,10,10],out:0,qty:4,need:{10:6},locked:true}
];
let fcCraftSize=2,fcCraftGrid=Array(9).fill(0),fcCraftSelected=0,fcCraftMatch=null;
function fcCraftCount(t){let n=0;for(let i=0;i<9;i++)if(hot[i]===t)n+=hotN[i]||0;for(let i=0;i<27;i++)if(bag[i].t===t)n+=bag[i].n||0;return n}
function fcCraftTake(t,n){let left=n;for(let i=0;i<27&&left;i++)if(bag[i].t===t){const q=Math.min(left,bag[i].n);bag[i].n-=q;left-=q;if(!bag[i].n)bag[i].t=0}for(let i=0;i<9&&left;i++)if(hot[i]===t){const q=Math.min(left,hotN[i]);hotN[i]-=q;left-=q;if(!hotN[i])hot[i]=0}syncInvTotals();return left===0}
function fcCraftCanGive(t,n){let room=0;for(let i=0;i<27;i++)room+=bag[i].t===t?MAX_STACK-bag[i].n:(!bag[i].t?MAX_STACK:0);for(let i=0;i<9;i++)room+=hot[i]===t?MAX_STACK-hotN[i]:(!hot[i]?MAX_STACK:0);return room>=n}
function fcCraftGive(t,n){if(!fcCraftCanGive(t,n))return false;let left=n;for(let i=0;i<27&&left;i++)if(bag[i].t===t&&bag[i].n<MAX_STACK){const q=Math.min(left,MAX_STACK-bag[i].n);bag[i].n+=q;left-=q}for(let i=0;i<27&&left;i++)if(!bag[i].t){const q=Math.min(MAX_STACK,left);bag[i].t=t;bag[i].n=q;left-=q}if(left)left-=addToInventory(t,left);syncInvTotals();return left===0}
function fcCraftFind(){const a=fcCraftGrid.slice(0,fcCraftSize*fcCraftSize);return FC_CRAFT_RECIPES.find(r=>r.size===fcCraftSize&&a.every((v,i)=>v===(r.shape[i]||0)))||null}
function fcCraftDrawSources(){const root=document.getElementById('fcCraftSources');if(!root)return;root.innerHTML='';for(let t=1;t<TYPES.length;t++){const n=fcCraftCount(t);if(!n)continue;const b=document.createElement('button');b.type='button';b.className='fc-craft-source'+(fcCraftSelected===t?' selected':'');b.innerHTML=icon(t)+'<span>'+TYPES[t].n+'</span><small>'+n+'</small>';b.onclick=()=>{fcCraftSelected=t;fcCraftDrawSources();const st=document.getElementById('fcCraftStatus');if(st)st.textContent='Selecionado: '+TYPES[t].n+'. Toque em um espaço vazio.'};root.appendChild(b)}}
function fcCraftDraw(){const root=document.getElementById('fcCraftGrid');if(!root)return;root.style.gridTemplateColumns='repeat('+fcCraftSize+',minmax(28px,42px))';root.innerHTML='';for(let i=0;i<fcCraftSize*fcCraftSize;i++){const b=document.createElement('button');b.type='button';b.className='fc-craft-cell';const t=fcCraftGrid[i];b.innerHTML=t?fcSlotNameHTML(t)+icon(t)+'<small>1</small>':'+';b.onclick=()=>{if(fcCraftGrid[i]){fcCraftGive(fcCraftGrid[i],1);fcCraftGrid[i]=0}else if(fcCraftSelected&&fcCraftTake(fcCraftSelected,1)){fcCraftGrid[i]=fcCraftSelected;fcCraftSelected=0}fcWireNameTip(b,()=>fcCraftGrid[i]||0);fcCraftDraw();fcCraftDrawSources();drawInvSlotsOnly()};root.appendChild(b)}fcCraftMatch=fcCraftFind();const out=document.getElementById('fcCraftResult');if(out){out.innerHTML=fcCraftMatch?fcSlotNameHTML(fcCraftMatch.out)+icon(fcCraftMatch.out)+'<small>'+fcCraftMatch.qty+'</small>':'?';out.classList.toggle('valid',!!fcCraftMatch);fcWireNameTip(out,()=>fcCraftMatch?fcCraftMatch.out:0)}document.getElementById('fcCraftMode2')?.classList.toggle('active',fcCraftSize===2);document.getElementById('fcCraftMode3')?.classList.toggle('active',fcCraftSize===3);const st=document.getElementById('fcCraftStatus');if(st)st.textContent=fcCraftMatch?'Receita válida: '+fcCraftMatch.name:'Selecione os ingredientes para ver a receita.'}
function fcCraftReturn(){for(const t of fcCraftGrid)if(t)fcCraftGive(t,1);fcCraftGrid.fill(0)}
function fcCraftMake(max){let made=0;while(fcCraftMatch){const r=fcCraftMatch;if(!fcCraftCanGive(r.out,r.qty))break;if(!fcCraftGive(r.out,r.qty))break;for(const [k,v] of Object.entries(r.need)){let n=v;for(let i=0;i<fcCraftGrid.length&&n;i++)if(fcCraftGrid[i]===Number(k)){fcCraftGrid[i]=0;n--}}made++;if(!max)break;let refilled=true;for(let i=0;i<r.shape.length;i++){const t=r.shape[i]||0;if(t){if(fcCraftTake(t,1))fcCraftGrid[i]=t;else{refilled=false;break}}}if(!refilled){for(let i=0;i<fcCraftGrid.length;i++)if(fcCraftGrid[i]&&!(r.shape[i]||0)){fcCraftGive(fcCraftGrid[i],1);fcCraftGrid[i]=0}break}fcCraftMatch=fcCraftFind();if(!fcCraftMatch)break}const st=document.getElementById('fcCraftStatus');if(st)st.textContent=made?'Craft concluído: '+made:'Sem receita, espaço ou ingredientes suficientes.';fcCraftDraw();fcCraftDrawSources();drawInvSlotsOnly();refreshHud()}
function fcCraftInit(){document.getElementById('fcCraftMode2')?.addEventListener('click',()=>{fcCraftReturn();fcCraftSize=2;fcCraftDraw();fcCraftDrawSources()});document.getElementById('fcCraftMode3')?.addEventListener('click',()=>{if(!fcCraftCount(12)){const st=document.getElementById('fcCraftStatus');if(st)st.textContent='Você precisa ter uma bancada no inventário.';return}fcCraftReturn();fcCraftSize=3;fcCraftDraw();fcCraftDrawSources()});document.getElementById('fcCraftOne')?.addEventListener('click',()=>fcCraftMake(false));document.getElementById('fcCraftMax')?.addEventListener('click',()=>fcCraftMake(true));document.getElementById('fcCraftResult')?.addEventListener('click',()=>fcCraftMake(false));document.getElementById('fcCraftClear')?.addEventListener('click',()=>{fcCraftReturn();fcCraftDraw();fcCraftDrawSources();drawInvSlotsOnly()});fcCraftDraw();fcCraftDrawSources()}
function drawInvSlotsOnly(){const g=document.getElementById('ig');if(!g)return;g.querySelectorAll('.slot').forEach((el,i)=>{const it=bag[i];el.innerHTML=it.t&&it.n?fcSlotNameHTML(it.t)+icon(it.t)+'<u>'+it.n+'</u>':'';fcWireNameTip(el,()=>bag[i].t||0)});refreshHud()}


// ===== LIVRO DE RECEITAS (estilo Minecraft) =====
// Mostra todas as receitas, quais estão disponíveis com o que você tem
// e coloca os ingredientes direto na grade de crafting ao escolher uma.
let fcBookQuery='',fcBookPick=null,fcBookReady=false;
function fcRecipeAvailable(r){
 if(r.locked)return false;
 return r.shape.some(t=>t&&fcCraftCount(t)>0);
}
function fcRecipeShapeSize(r){
 if(r.size===2)return 2;
 let max=0;for(let y=0;y<3;y++)for(let x=0;x<3;x++)if(r.shape[y*3+x])max=Math.max(max,Math.max(x,y)+1);
 return Math.max(2,max);
}
function fcBookList(){
 const q=fcBookQuery.trim().toLowerCase();
 return FC_CRAFT_RECIPES.filter(r=>!q||r.name.toLowerCase().indexOf(q)>=0);
}
function fcBookMiniCell(t,extra){
 if(!t)return '<div class="fc-rb-cell empty"></div>';
 return '<div class="fc-rb-cell'+extra+'">'+icon(t)+(extra||'')+'</div>';
}
function fcBookDrawMini(r,out){
 // grade compacta da receita (2x2 ou 3x3) + resultado
 const size=r.out===0?Math.max(2,Math.min(3,fcRecipeShapeSize(r))):Math.max(2,Math.min(3,Math.ceil(Math.sqrt(r.shape.length))||2));
 let cells='',k=0;
 for(let y=0;y<size;y++){for(let x=0;x<size;x++){cells+=fcBookMiniCell(r.shape[k++]||0)}}
 const outHTML=r.out?('<small>'+r.qty+'</small>'):'<small>?</small>';
 return '<div class="fc-rb-craft"><div class="fc-rb-mini" style="grid-template-columns:repeat('+size+',32px)">'+cells+'</div>'+
  '<span class="fc-rb-arrow">➜</span><div class="fc-rb-out" '+(r.out?'':'title="Item ainda não existe neste mundo"')+'>'+(r.out?icon(r.out):'?')+outHTML+'</div></div>';
}
function fcBookDragFill(r){
 // devolve o que estava na grade antes de preencher
 const before=fcCraftGrid.slice(0,9);
 fcCraftReturn();
 const size=r.out===0?Math.max(2,Math.min(3,fcRecipeShapeSize(r))):Math.max(2,Math.min(3,Math.ceil(Math.sqrt(r.shape.length))||2));
 fcCraftSize=size;
 fcCraftGrid=Array(9).fill(0);
 for(let i=0;i<size*size;i++){
  const t=r.shape[i]||0;
  if(!t)continue;
  if(fcCraftTake(t,1))fcCraftGrid[i]=t;
 }
 return before;
}
function fcBookDraw(){
 const grid=document.getElementById('fcRecipeBookGrid'),detail=document.getElementById('fcRecipeBookDetail');
 if(!grid||!detail)return;
 const list=fcBookList();
 grid.innerHTML='';
 if(!list.length){grid.innerHTML='<small style="grid-column:1/-1;color:#f5e9c9">Nenhuma receita encontrada.</small>';detail.innerHTML='<p class="fc-rb-title">Livro de Receitas</p><div class="fc-rb-status">Digite o nome de um item para filtrar.</div>';return}
 for(const r of list){
  const b=document.createElement('button');b.type='button';
  const can=fcRecipeAvailable(r);
  b.className='fc-rb-item'+(fcBookPick===r?' on':'')+(can?'':' locked');
  b.innerHTML=(r.out?icon(r.out):'?')+fcSlotNameHTML(r.out||0)+'<span class="fc-rb-name">'+r.name.replace(/[&<>"]/g,'')+'</span>';
  b.title=r.name+(r.locked?' — receita bloqueada nesta versão':(can?' — disponível':' — faltam ingredientes'));
  fcWireNameTip(b,()=>r.out||0);
  b.onclick=()=>{fcBookPick=r;fcBookDraw()};
  grid.appendChild(b);
 }
 if(!fcBookPick||fcBookList().indexOf(fcBookPick)<0)fcBookPick=list[0];
 const r=fcBookPick,can=fcRecipeAvailable(r);
 let ingr='';
 for(const [k,v] of Object.entries(r.need)){
  const t=Number(k),have=fcCraftCount(t),ok=have>=v;
  ingr+='<b class="'+(ok?'ok':'no')+'">'+icon(t)+' '+v+'× '+fcTypeName(t)+' <span>('+have+')</span></b>';
 }
 detail.innerHTML=
  '<p class="fc-rb-title">'+r.name.replace(/[&<>"]/g,'')+'</p>'+
  fcBookDrawMini(r)+
  '<div class="fc-rb-ingr">'+ingr+'</div>'+
  '<div class="fc-rb-ingr"><b class="'+(r.size===2?'ok':'')+'">Bolso 2×2</b><b class="'+(r.size===3?'ok':'')+'">Bancada 3×3</b></div>'+
  '<div class="fc-rb-btns">'+
   '<button type="button" class="fc-rb-main" id="fcRbFill"'+(can?'':' disabled')+'>Colocar na grade</button>'+
   '<button type="button" id="fcRbMake"'+(can&&r.out?'':' disabled')+'>Craftar 1</button>'+
   '<button type="button" id="fcRbMax"'+(can&&r.out?'':' disabled')+'>Máximo</button>'+
  '</div>'+
  '<div class="fc-rb-status">'+
   (r.locked?'Receita clássica do Minecraft; este mundo ainda não tem o item final.':
    (can?'Tudo certo: clique para colocar os ingredientes na grade.':'Você ainda não tem os ingredientes desta receita.'))+
  '</div>';
 document.getElementById('fcRbFill')?.addEventListener('click',()=>{
  const before=fcBookDragFill(r);
  const missing=before.filter(t=>t).length;
  fcCraftDraw();fcCraftDrawSources();drawInvSlotsOnly();
  const st=document.getElementById('fcRbStatus');
  if(st)st.textContent=missing?('Colocado na grade. '+missing+' item(ns) usado(s) da receita.'):'Ingredientes colocados na grade de crafting.';
  fcBookDraw();
 });
 document.getElementById('fcRbMake')?.addEventListener('click',()=>fcCraftMake(false));
 document.getElementById('fcRbMax')?.addEventListener('click',()=>fcCraftMake(true));
}
function fcBookInit(){
 if(fcBookReady)return;fcBookReady=true;
 const open=document.getElementById('fcBookOpen');
 if(!open)return;
 open.addEventListener('click',()=>{
  const panel=document.getElementById('fcRecipeBook');
  if(!panel)return;
  const show=panel.hidden;
  panel.hidden=!show;
  open.classList.toggle('active',show);
  if(show){panel.open=true;fcBookDraw()}
 });
 const s=document.getElementById('fcRecipeBookSearch');
 if(s)s.addEventListener('input',()=>{fcBookQuery=s.value||'';fcBookPick=null;fcBookDraw()});
 fcBookDraw();
}

function fcDrawCreativeCatalog(){
 const panel=document.getElementById('fcCreativeCatalog'),grid=document.getElementById('fcCreativeCatalogGrid');
 if(!panel||!grid)return;
 panel.hidden=!creative;
 if(!creative)return;
 grid.innerHTML='';
 // IDs de blocos colocáveis cadastrados em TYPES; gravetos e ferramentas ficam fora.
 for(let t=1;t<TYPES.length;t++){
  if(t===11||(t>=14&&t<=17)||t===20)continue;
  const item=TYPES[t];if(!item)continue;
  const b=document.createElement('button');b.type='button';b.className='fc-creative-block';
  b.innerHTML='<span class="fc-catalog-icon">'+fcSlotNameHTML(t)+icon(t)+'</span><span>'+item.n+'</span><small>Pegar 120</small>';
  fcWireNameTip(b,()=>t);
  b.title='Adicionar 120 '+item.n+' ao inventário';
  b.addEventListener('click',()=>{
   const added=addToInventory(t,120);
   const status=document.getElementById('fcCreativeCatalogStatus');
   if(status)status.textContent=added===120?'Você pegou 120 '+item.n+'.':(added>0?'Você pegou '+added+' '+item.n+'.':'Inventário cheio.');
   refreshHud();drawInvSlotsOnly();
  });
  grid.appendChild(b);
 }
}

// ===== INVENTÁRIO ESTILO MINECRAFT (substitui o craft antigo) =====
const mcCraftT=Array(9).fill(0),mcCraftN=Array(9).fill(0);
let mcSize=2,mcTab='blocks',mcBook=false,mcMsg='';
function mcHasTable(){return creative||fcCraftCount(12)>0}
function mcReturnGrid(){for(let i=0;i<9;i++){if(mcCraftT[i]&&mcCraftN[i]>0&&!creative)addToInventory(mcCraftT[i],mcCraftN[i]);mcCraftT[i]=0;mcCraftN[i]=0}syncInvTotals()}
function mcCraftReturn(){mcReturnGrid();if(fcHeld.t){if(!creative)addToInventory(fcHeld.t,fcHeld.n);clearFcHeld()}syncInvTotals()}
function mcFind(){
 const s=mcSize;let a=9,b=-1,c0=9,d=-1;
 for(let i=0;i<s*s;i++)if(mcCraftT[i]){const r=Math.floor(i/s),c=i%s;a=Math.min(a,r);b=Math.max(b,r);c0=Math.min(c0,c);d=Math.max(d,c)}
 if(b<0)return null;
 const h=b-a+1,w=d-c0+1,g=[];
 for(let r=0;r<h;r++)for(let c=0;c<w;c++)g.push(mcCraftT[(a+r)*s+c0+c]);
 const eq=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]);
 for(const R of FC_CRAFT_RECIPES){
  if(R.locked||!R.out||R.size>s)continue;
  const W=R.size,sh=R.shape;let ra=9,rb=-1,rc=9,rd=-1;
  for(let i=0;i<sh.length;i++)if(sh[i]){const r=Math.floor(i/W),c=i%W;ra=Math.min(ra,r);rb=Math.max(rb,r);rc=Math.min(rc,c);rd=Math.max(rd,c)}
  const rh=rb-ra+1,rw=rd-rc+1,rs=[];
  for(let r=0;r<rh;r++)for(let c=0;c<rw;c++)rs.push(sh[(ra+r)*W+rc+c]||0);
  if(rh===h&&rw===w&&eq(rs,g))return R;
  if(rh===1&&rw===2&&h===2&&w===1&&eq(rs,g))return R;
 }
 return null;
}
function mcTakeResult(e){
 const R=mcFind();if(!R)return;
 if(fcHeld.t&&(fcHeld.t!==R.out||fcHeld.n+R.qty>MAX_STACK))return;
 for(let i=0;i<9;i++)if(mcCraftT[i]){mcCraftN[i]--;if(mcCraftN[i]<=0){mcCraftT[i]=0;mcCraftN[i]=0}}
 fcHeld={t:R.out,n:(fcHeld.t?fcHeld.n:0)+R.qty};
 mcMsg='';renderFcGhost();if(e)updateFcGhost(e.clientX,e.clientY);drawInv();
}
function mcFill(R){
 const need3=R.size>2;
 if(need3&&!mcHasTable()){mcMsg='Precisa de uma Bancada no inventário para receitas 3×3.';return drawInv()}
 mcReturnGrid();mcSize=need3?3:2;const W=R.size,s=mcSize;let miss=0;
 for(let i=0;i<R.shape.length;i++){const t=R.shape[i];if(!t)continue;const k=Math.floor(i/W)*s+i%W;
  if(creative||fcCraftTake(t,1)){mcCraftT[k]=t;mcCraftN[k]=1}else miss++}
 mcMsg=miss?'Faltam ingredientes para esta receita.':'Ingredientes colocados.';drawInv();
}
const MC_SIL={cap:'M5 17V13C5 6 10 3 16 3s11 3 11 10v4h-4v-5H9v5zM5 18h22v5H5z',che:'M10 3 4 7 2 15l5 2 2-5v17h14V12l2 5 5-2-2-8-6-4-3 4h-4z',leg:'M7 3h18l-1 11-2 15h-7l-1-12-1 12H6L8 14z',boo:'M6 3h8v17l5 4h7v5H4v-7l2-2zM18 3h8v17l2 4v5h-9l-2-6z',shi:'M16 2 28 7v8c0 8-5 12-12 15C9 27 4 23 4 15V7z'};
function mcSlot(t,n,cls){
 const s=document.createElement('div');s.className='mc-slot'+(cls?' '+cls:'');
 if(t&&n>0)s.innerHTML=icon(t)+(n>1?'<u>'+n+'</u>':'');
 return s;
}
function mcBound(kind,idx,t,n,cls){
 const s=mcSlot(t,n,cls+' fc-item-slot'),d={key:kind+'-'+idx,kind:kind,idx:idx};
 s.classList.remove('slot');window.__fcSlotMap.set(d.key,d);fcBindSlot(s,d);fcWireNameTip(s,()=>slotGet(d).t||0);return s;
}
function mcSil(k){const s=document.createElement('div');s.className='mc-slot mc-sil';s.innerHTML='<svg viewBox="0 0 32 32"><path d="'+MC_SIL[k]+'"/></svg>';return s}
function mcRows(root,kind,from,count){for(let i=0;i<count;i++){const k=from+i,t=kind==='hot'?hot[k]:bag[k].t,n=kind==='hot'?hotN[k]:bag[k].n;
 const s=mcBound(kind,k,t,n,kind==='hot'&&k+1===cur?'on':'');
 if(kind==='hot')s.addEventListener('click',()=>{if(!fcDrag&&!fcHeld.t)pick(k+1)});root.appendChild(s)}}
function drawInv(){
 const p=document.getElementById('invp');p.className='mc';
 window.__fcSlotMap=new Map();syncInvTotals();
 if(mcSize===3&&!mcHasTable()){mcReturnGrid();mcSize=2}
 const tab=creative?mcTab:'inv',tabs=(on)=>{
  const T=[['blocks',icon(4),'Blocos de Construção'],['tools',icon(14),'Ferramentas'],['inv','📦','Inventário']];
  return T.map(x=>'<button type="button" class="mc-tab'+(x[0]===on?' on':'')+'" data-tab="'+x[0]+'" title="'+x[2]+'">'+x[1]+'</button>').join('')};
 let body='';
 if(tab==='inv'){
  const rec=mcFind();
  body='<div class="mc-top"><div class="mc-armor" id="mcArmor"></div><div class="mc-player"><canvas id="fcAvatarCanvas"></canvas></div>'+
   '<div class="mc-right"><div class="mc-title">Fabricação</div><div class="mc-craftrow"><div class="mc-cg" id="mcCg" style="grid-template-columns:repeat('+mcSize+',var(--s))"></div><span class="mc-arrow">➜</span><div id="mcRes"></div></div>'+
   '<div class="mc-extra" id="mcExtra"></div></div></div>'+
   '<div id="mcBookP" class="mc-bookp" '+(mcBook?'':'hidden')+'></div><div class="mc-msg">'+mcMsg+'</div><div class="mc-inv" id="mcInv"></div><div class="mc-hot" id="mcHot"></div>';
 }else{
  body='<div class="mc-title">'+(tab==='blocks'?'Blocos de Construção':'Ferramentas')+'</div><div class="mc-cwrap"><div class="mc-cgrid" id="mcCat"></div></div><div class="mc-hot" id="mcHot"></div>';
 }
 p.innerHTML=(creative?'<div class="mc-tabs top">'+tabs(tab==='inv'?'':tab).replace(/<button[^>]*data-tab="inv"[\s\S]*?<\/button>/,'')+'</div>':'')+
  '<div class="mc-box"><button type="button" class="mc-close" id="mcClose" aria-label="Fechar">✕</button>'+body+'</div>'+
  (creative?'<div class="mc-tabs bot">'+tabs(tab==='inv'?'inv':'').replace(/<button[^>]*data-tab="(blocks|tools)"[\s\S]*?<\/button>/g,'')+'</div>':'');
 p.querySelectorAll('.mc-tab').forEach(b=>b.onclick=()=>{mcTab=b.dataset.tab;mcMsg='';drawInv()});
 document.getElementById('mcClose').onclick=toggleInv;
 mcRows(document.getElementById('mcHot'),'hot',0,9);
 if(tab==='inv'){
  const ar=document.getElementById('mcArmor');['cap','che','leg','boo'].forEach(k=>ar.appendChild(mcSil(k)));
  const cg=document.getElementById('mcCg');
  for(let i=0;i<mcSize*mcSize;i++)cg.appendChild(mcBound('craft',i,mcCraftT[i],mcCraftN[i],''));
  const R=mcFind(),res=mcSlot(R?R.out:0,R?R.qty:0,'mc-res'+(R?' valid':''));if(R){res.innerHTML=icon(R.out)+'<u>'+R.qty+'</u>';fcWireNameTip(res,()=>R.out);res.onclick=mcTakeResult}
  document.getElementById('mcRes').replaceWith(res);
  const ex=document.getElementById('mcExtra'),sh=mcSil('shi');ex.appendChild(sh);
  const bk=document.createElement('button');bk.type='button';bk.className='mc-btn mc-book'+(mcBook?' on':'');bk.title='Livro de Receitas';bk.innerHTML='<img alt="Livro de Receitas" src="data:image/webp;base64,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">';
  bk.onclick=()=>{mcBook=!mcBook;drawInv()};ex.appendChild(bk);
  if(mcHasTable()){const z=document.createElement('button');z.type='button';z.className='mc-btn';z.textContent=mcSize===3?'2×2':'3×3';z.onclick=()=>{mcReturnGrid();mcSize=mcSize===3?2:3;drawInv()};ex.appendChild(z)}
  if(mcBook){const bp=document.getElementById('mcBookP');FC_CRAFT_RECIPES.filter(r=>!r.locked&&r.out).forEach(r=>{const b=document.createElement('button');b.type='button';b.className='mc-rec';b.innerHTML=icon(r.out)+'<span>'+r.name+'</span>';b.onclick=()=>mcFill(r);bp.appendChild(b)})}
  mcRows(document.getElementById('mcInv'),'inv',0,27);
 }else{
  const cat=document.getElementById('mcCat'),ids=[];
  for(let t=1;t<TYPES.length;t++){if(!TYPES[t])continue;const tool=(t===11||(t>=14&&t<=17));if((tab==='tools')===tool)ids.push(t)}
  const total=Math.max(45,Math.ceil(ids.length/9)*9);
  for(let k=0;k<total;k++){const t=ids[k]||0,s=mcSlot(t,1,'mc-cat');
   if(t){fcWireNameTip(s,()=>t);s.title=TYPES[t].n;s.onclick=e=>{if(fcHeld.t)clearFcHeld();else fcHeld={t:t,n:MAX_STACK};renderFcGhost();updateFcGhost(e.clientX,e.clientY)}}
   else s.onclick=()=>{if(fcHeld.t)clearFcHeld()};cat.appendChild(s)}
 }
 renderFcGhost();if(tab==='inv')startAvatarPreview();else stopAvatarPreview();
}
function toggleInv(){
 invOpen=!invOpen;document.getElementById('inv').style.display=invOpen?'flex':'none';
 if(invOpen){window.__fcAvIntro=true;playing=false;syncMobileGameControls();if(document.exitPointerLock)document.exitPointerLock();drawInv()}
 else{mcCraftReturn();stopAvatarPreview();playing=true;syncMobileGameControls();keys.KeyW=keys.KeyA=keys.KeyS=keys.KeyD=keys.Space=0;if(!touch)safeRequestPointerLock();}
}
const LN=60,lpA=new Float32Array(LN*3),lcA=new Float32Array(LN*3),lph=new Float32Array(LN),lvy=new Float32Array(LN);
const lg=new THREE.BufferGeometry();lg.setAttribute('position',new THREE.BufferAttribute(lpA,3));lg.setAttribute('color',new THREE.BufferAttribute(lcA,3));
const lpts=new THREE.Points(lg,new THREE.PointsMaterial({size:.2,vertexColors:true}));lpts.frustumCulled=false;scene.add(lpts);
function rsLeaf(i){const n=leafSrc.length/3;if(!n){lpA[i*3+1]=-99;return}let bk=0,bd=1e9;
 for(let a=0;a<6;a++){const k=Math.floor(Math.random()*n)*3,d=Math.hypot(leafSrc[k]-P.x,leafSrc[k+2]-P.z);if(d<bd){bd=d;bk=k}}
 lpA[i*3]=leafSrc[bk]+Math.random();lpA[i*3+1]=leafSrc[bk+1]-.1;lpA[i*3+2]=leafSrc[bk+2]+Math.random();lph[i]=Math.random()*6;lvy[i]=.5+Math.random()*.6;
 const g=Math.random();lcA[i*3]=.3+g*.5;lcA[i*3+1]=.5+g*.25;lcA[i*3+2]=.15}
for(let i=0;i<LN;i++)rsLeaf(i);
function updLeaves(dt){for(let i=0;i<LN;i++){const j=i*3;lph[i]+=dt*2;lpA[j]+=Math.sin(lph[i])*dt*.6;lpA[j+2]+=Math.cos(lph[i]*.8)*dt*.4;lpA[j+1]-=lvy[i]*dt;
 if(lpA[j+1]<0||solid(lpA[j],lpA[j+1],lpA[j+2])||Math.hypot(lpA[j]-P.x,lpA[j+2]-P.z)>25)rsLeaf(i)}lg.attributes.position.needsUpdate=true}
// ===== água (malha) + lama + monstros estilo zumbi =====
// ===== configurações (estilo Minecraft) =====
const S={sens:1,fov:72,dist:1,keep:true,diff:1,gfx:touch?0:1,fps:true,style:1,dayt:true,snd:true,camera:0,dmgfx:true};
try{Object.assign(S,JSON.parse(localStorage.getItem('fc_set')||'{}'))}catch(e){}
// Restore the game's original visual preset (Hytale) after the temporary Normal-default build.
if(!S.v3){S.style=1;S.v3=1}
S.camera=Math.max(0,Math.min(2,Number(S.camera)||0));cm=S.camera;
if(!S.v2){S.dayt=false;S.v2=1;saveS()}
function saveS(){try{localStorage.setItem('fc_set',JSON.stringify(S))}catch(e){}}
function setShadows(on){if(ren.shadowMap.enabled===on&&sun.castShadow===on)return;ren.shadowMap.enabled=on;sun.castShadow=on;faceMats.forEach(a=>{if(a)a.forEach(m=>{m.needsUpdate=true})})}
function applyS(){setShadows(!!S.gfx);
 cam.fov=S.fov;cam.updateProjectionMatrix();
 const fd=[[25,80],[40,230],[70,420]][S.dist-1];if(infiniteWorld){const r=S.dist===1?2:S.dist===2?3:4;scene.fog.near=r*16*.45;scene.fog.far=r*16*1.65}else{scene.fog.near=fd[0];scene.fog.far=fd[1]}wShM.uniforms.uFN.value=scene.fog.near;wShM.uniforms.uFF.value=scene.fog.far;
 ren.setPixelRatio(S.gfx?Math.min(devicePixelRatio||1,isCoarseDevice?1.1:1.5):1);ren.setSize(innerWidth,innerHeight);lpts.visible=!!S.gfx;
 document.getElementById('fps').style.display=S.fps?'block':'none';applyStyle();
 if(S.diff===0){mons.forEach(m=>scene.remove(m.g));mons.length=0}
}
const STY=[
 {bg:0x7fbfee,fog:0xa9d3ee,fn:40,hemi:[0xffffff,0x556644,.75],sun:[0xffffff,.7],f:'',vig:0},
 {bg:0x4eb8ff,fog:0xc2e4ff,fn:55,hemi:[0xfff6e0,0x6f9840,1.05],sun:[0xffe9b0,1.05],f:'saturate(1.45) contrast(1.08) brightness(1.05)',vig:.22},
 {bg:0x7b8a84,fog:0x8d9a93,fn:10,hemi:[0xaebdb4,0x2f3d28,.55],sun:[0xffd29a,.6],f:'saturate(.78) contrast(1.15) brightness(.93) sepia(.15)',vig:.6}];
let grainURL=null;
function applyStyle(){
 const t=STY[S.style]||STY[1],bc=new THREE.Color(t.bg),fc2=new THREE.Color(t.fog);
 // Keep fog planes valid on every graphics distance/world size; invalid near/far can wash the view out white.
 const baseFar=Math.max(24,Number(scene.fog.far)||80);
 const styleNear=S.style===0?Math.min(25,baseFar*.28):S.style===1?Math.min(40,baseFar*.42):Math.min(10,baseFar*.16);
 scene.fog.near=Math.max(1,Math.min(styleNear,baseFar-2));
 if(S.style===2)scene.fog.far=Math.min(baseFar,110);else scene.fog.far=baseFar;
 scene.background=bc;scene.fog.color.copy(fc2);
 hemi.color.setHex(t.hemi[0]);hemi.groundColor.setHex(t.hemi[1]);hemi.intensity=t.hemi[2];sun.color.setHex(t.sun[0]);sun.intensity=t.sun[1];
 sun.position.set(S.style===2?.8:.5,S.style===2?.45:1,.3);
 const u=wShM.uniforms;u.uSky.value.set(bc.r,bc.g,bc.b);u.uFog.value.set(fc2.r,fc2.g,fc2.b);u.uSun.value.set(sun.position.x,sun.position.y,sun.position.z).normalize();u.uFN.value=scene.fog.near;u.uFF.value=scene.fog.far;
 ren.domElement.style.filter=(S.gfx&&t.f)?t.f:'none';
 const v=document.getElementById('vig');v.style.opacity=t.vig?1:0;v.style.background='radial-gradient(ellipse at center,transparent '+(70-t.vig*40)+'%,rgba(0,0,0,'+t.vig+'))';
 const g=document.getElementById('grain');
 if(S.style===2&&S.gfx){if(!grainURL){const c2=document.createElement('canvas');c2.width=c2.height=96;const x=c2.getContext('2d'),im=x.createImageData(96,96);for(let i=0;i<im.data.length;i+=4){const n=Math.random()*255;im.data[i]=im.data[i+1]=im.data[i+2]=n;im.data[i+3]=60}x.putImageData(im,0,0);grainURL=c2.toDataURL()}g.style.backgroundImage='url('+grainURL+')';g.style.opacity=.55}else g.style.opacity=0;
}
let fc=0,ft=0;function fpsT(dt){if(!S.fps)return;fc++;ft+=dt;if(ft>=.5){document.getElementById('fps').textContent=Math.round(fc/ft)+' FPS';fc=0;ft=0}}
const setEl=document.getElementById('set'),setP=document.getElementById('setp');let setWas=false;
function mkRange(label,key,min,max,step,fmt){const w=document.createElement('label');w.className='sr';const sp=document.createElement('span'),i=document.createElement('input');i.type='range';i.min=min;i.max=max;i.step=step;i.value=S[key];sp.textContent=label+': '+fmt(S[key]);i.oninput=()=>{S[key]=+i.value;sp.textContent=label+': '+fmt(S[key]);saveS();applyS()};w.append(sp,i);return w}
function mkBtn(label,key,vals){const b=document.createElement('button');b.className='sb';const t=()=>{b.textContent=label+': '+vals[+S[key]];if(typeof S[key]==='boolean')b.className='sb '+(S[key]?'on':'off')};t();b.onclick=()=>{S[key]=typeof S[key]==='boolean'?!S[key]:(S[key]+1)%vals.length;if(key==='diff'&&S.diff===0)say('Sem monstros');saveS();applyS();t()};return b}
function openSet(){setEl.style.display='flex';setWas=playing;if(playing){playing=false;syncMobileGameControls();if(document.exitPointerLock)document.exitPointerLock()}
 setP.innerHTML='<h3>Configurações</h3>';
 setP.append(mkRange('Sensibilidade','sens',.4,2.5,.05,v=>Math.round(v*100)+'%'),mkRange('Campo de visão','fov',60,100,1,v=>v+'°'),mkRange('Distância de chunks','dist',1,3,1,v=>['Curta','Normal','Longa'][v-1]),mkBtn('Dia e noite (teste 5s)','dayt',['NÃO (15 min)','SIM']),mkBtn('Som','snd',['NÃO','SIM']),mkBtn('Estilo visual','style',['Normal','Hytale','Last of Us']),mkBtn('Gráficos','gfx',['Rápido (celular)','Bonito']),mkBtn('Dificuldade','diff',['Pacífico','Fácil','Normal','Difícil']),mkBtn('Manter inventário','keep',['NÃO','SIM']),mkBtn('Mostrar FPS','fps',['NÃO','SIM']),mkBtn('Efeito de dano','dmgfx',['NÃO','SIM']));
 const modeBtn=document.createElement('button');modeBtn.className='sb '+(creative?'on':'off');
 const refreshModeBtn=()=>{modeBtn.textContent='Modo de jogo: '+(creative?'Criativo':'Sobrevivência')+' (toque para alternar)';modeBtn.className='sb '+(creative?'on':'off')};
 refreshModeBtn();modeBtn.onclick=()=>{setCreative(!creative);refreshModeBtn()};setP.append(modeBtn);
 const cameraBtn=document.createElement('button');cameraBtn.className='sb';
 const refreshCameraBtn=()=>cameraBtn.textContent='Câmera: '+cameraName(cm);
 refreshCameraBtn();cameraBtn.onclick=()=>{setCameraMode((cm+1)%3,true,true);refreshCameraBtn()};setP.append(cameraBtn);
 const layoutBtn=document.createElement('button');layoutBtn.className='sb';layoutBtn.textContent='Editar HUD e Controles';
 layoutBtn.onclick=openLayoutEditor;setP.append(layoutBtn);
 const c=document.createElement('button');c.className='sb';c.textContent='Concluir';c.onclick=closeSet;setP.append(c)}
function closeSet(){setEl.style.display='none';if(setWas){setWas=false;playing=true;syncMobileGameControls();if(!touch)safeRequestPointerLock()}}

// Editor de HUD — movimentação, escala e salvamento independente das teclas/mouse do PC.
let layoutEditing=false,layoutWasMenuVisible=false,layoutAddedTouchClass=false,layoutSelected='dpad';
const layoutElements={
 dpad:['mobileDpad','Direcional'],jump:['mobileJump','Pular'],hotbar:['hud','Barra de itens'],
 hp:['hp','Vida'],hunger:['hunger','Fome'],cross:['cross','Mira'],
 info:['info','Informações'],settings:['bSet','Configurações'],fps:['fps','FPS']
};
const layoutStoreKey='fc_hud_layout_v1';
function getLayoutTargets(){
 return Object.fromEntries(Object.entries(layoutElements).map(([key,[id]])=>[key,document.getElementById(id)]).filter(([,el])=>!!el));
}
function applySavedHudLayout(){
 let saved=null;try{saved=JSON.parse(localStorage.getItem(layoutStoreKey)||'null')}catch(_){}
 if(!saved)return;
 Object.entries(saved).forEach(([key,val])=>{
  const el=getLayoutTargets()[key];if(!el||!val)return;
  el.style.left=(Math.max(0,Math.min(1,Number(val.x)||0))*innerWidth)+'px';
  el.style.top=(Math.max(0,Math.min(1,Number(val.y)||0))*innerHeight)+'px';
  el.style.right='auto';el.style.bottom='auto';el.style.margin='0';
  const scale=Math.max(.55,Math.min(1.8,Number(val.scale)||1));
  el.style.transform='scale('+scale+')';el.style.transformOrigin='top left';
  el.dataset.layoutPrepared='1';el.dataset.layoutScale=String(scale);
 });
}
function prepareLayoutTarget(el){
 if(!el||el.dataset.layoutPrepared)return;
 const r=el.getBoundingClientRect();
 el.style.left=r.left+'px';el.style.top=r.top+'px';el.style.right='auto';el.style.bottom='auto';
 el.style.margin='0';el.style.transform='scale(1)';el.style.transformOrigin='top left';
 el.dataset.layoutPrepared='1';el.dataset.layoutScale='1';
}
function prepareAllLayoutTargets(){Object.values(getLayoutTargets()).forEach(prepareLayoutTarget)}
applySavedHudLayout();
addEventListener('resize',()=>{if(!layoutEditing)applySavedHudLayout()});

const layoutOverlay=document.createElement('div');
layoutOverlay.id='layoutEditor';
layoutOverlay.innerHTML=`<div class="layout-toolbar">
 <b>EDITAR HUD E CONTROLES</b>
 <span>Arraste os elementos na tela e escolha um item para ajustar o tamanho.</span>
 <div class="layout-row"><select id="layoutElementSelect"></select><label>Tamanho <input id="layoutSize" type="range" min="55" max="180" value="100"></label></div>
 <div class="layout-row"><button id="layoutSave">Salvar layout</button><button id="layoutReset">Resetar padrão</button><button id="layoutDone">Concluir</button></div>
 </div>`;
document.body.appendChild(layoutOverlay);
const layoutSelect=document.getElementById('layoutElementSelect'),layoutSize=document.getElementById('layoutSize');
Object.entries(layoutElements).forEach(([key,[id,label]])=>{
 const opt=document.createElement('option');opt.value=key;opt.textContent=label;layoutSelect.appendChild(opt);
});
function layoutTarget(key){const pair=layoutElements[key];return pair?document.getElementById(pair[0]):null}
function selectLayoutTarget(key){
 layoutSelected=key;layoutSelect.value=key;
 const el=layoutTarget(key);if(el)layoutSize.value=Math.round((Number(el.dataset.layoutScale)||1)*100);
}
function updateLayoutScale(value){
 const el=layoutTarget(layoutSelected);if(!el)return;prepareLayoutTarget(el);
 const scale=Math.max(.55,Math.min(1.8,Number(value)/100));
 el.style.transform='scale('+scale+')';el.style.transformOrigin='top left';el.dataset.layoutScale=String(scale);
}
layoutSelect.onchange=()=>selectLayoutTarget(layoutSelect.value);
layoutSize.oninput=()=>updateLayoutScale(layoutSize.value);

Object.entries(getLayoutTargets()).forEach(([key,el])=>{
 el.addEventListener('pointerdown',e=>{
  if(!layoutEditing)return;
  e.preventDefault();e.stopPropagation();prepareLayoutTarget(el);selectLayoutTarget(key);
  const rect=el.getBoundingClientRect(),startX=e.clientX,startY=e.clientY,left=rect.left,top=rect.top;
  try{el.setPointerCapture(e.pointerId)}catch(_){}
  const move=ev=>{
   if(ev.pointerId!==e.pointerId)return;
   const r=el.getBoundingClientRect(),w=r.width,h=r.height;
   el.style.left=Math.max(0,Math.min(innerWidth-w,left+ev.clientX-startX))+'px';
   el.style.top=Math.max(0,Math.min(innerHeight-h,top+ev.clientY-startY))+'px';
  };
  const stop=ev=>{
   if(ev.pointerId!==e.pointerId)return;
   el.removeEventListener('pointermove',move);el.removeEventListener('pointerup',stop);el.removeEventListener('pointercancel',stop);
  };
  el.addEventListener('pointermove',move);el.addEventListener('pointerup',stop);el.addEventListener('pointercancel',stop);
 },true);
});
function saveHudLayout(){
 const saved={};
 Object.entries(getLayoutTargets()).forEach(([key,el])=>{
  const rect=el.getBoundingClientRect(),scale=Number(el.dataset.layoutScale)||1;
  saved[key]={x:rect.left/Math.max(1,innerWidth),y:rect.top/Math.max(1,innerHeight),scale};
 });
 try{localStorage.setItem(layoutStoreKey,JSON.stringify(saved));say('Layout salvo!')}catch(_){say('Não foi possível salvar o layout')}
}
function resetHudLayout(){
 try{localStorage.removeItem(layoutStoreKey)}catch(_){}
 Object.values(getLayoutTargets()).forEach(el=>{
  ['left','top','right','bottom','margin','transform','transformOrigin'].forEach(k=>el.style[k]='');
  delete el.dataset.layoutPrepared;delete el.dataset.layoutScale;
 });
 selectLayoutTarget('dpad');say('Layout padrão restaurado');
}
function openLayoutEditor(){
 if(layoutEditing)return;
 layoutWasMenuVisible=getComputedStyle(menu).display!=='none';
 if(layoutWasMenuVisible)menu.style.display='none';
 setEl.style.display='none';layoutOverlay.style.display='block';
 layoutAddedTouchClass=!document.body.classList.contains('touch');
 document.body.classList.add('layout-editing','touch');
 prepareAllLayoutTargets();selectLayoutTarget('dpad');layoutEditing=true;
}
function closeLayoutEditor(){
 if(!layoutEditing)return;
 layoutEditing=false;layoutOverlay.style.display='none';
 document.body.classList.remove('layout-editing');
 if(layoutAddedTouchClass)document.body.classList.remove('touch');
 layoutAddedTouchClass=false;
 if(layoutWasMenuVisible)menu.style.display='flex';
 setEl.style.display='flex';
}
document.getElementById('layoutSave').onclick=saveHudLayout;
document.getElementById('layoutReset').onclick=resetHudLayout;
document.getElementById('layoutDone').onclick=closeLayoutEditor;

document.getElementById('bSetM').onclick=openSet;document.getElementById('bSet').onclick=openSet;
document.getElementById('bHow').onclick=()=>{document.getElementById('how').style.display='flex'};document.getElementById('howx').onclick=()=>{document.getElementById('how').style.display='none'};
// título desenhado em blocos de pedra (não depende de fonte)
(function(){
 const G={F:['11111','10000','10000','11110','10000','10000','10000'],A:['01110','10001','10001','11111','10001','10001','10001'],K:['10001','10010','10100','11000','10100','10010','10001'],E:['11111','10000','10000','11110','10000','10000','11111'],C:['01111','10000','10000','10000','10000','10000','01111'],R:['11110','10001','10001','11110','10100','10010','10001'],T:['11111','00100','00100','00100','00100','00100','00100']};
 const cells=new Set(),lets=[];let col=0;
 ['FAKE','CRAFT'].forEach((w,wi)=>{for(const ch of w){lets.push([ch,col]);G[ch].forEach((r,y)=>[...r].forEach((v,x)=>{if(v==='1')cells.add((col+x)+','+y)}));col+=7}if(!wi)col+=2});
 const COLS=col-1,cv=document.getElementById('ttlc'),has=(x,y)=>cells.has(x+','+y);
 [...cells].forEach(s=>{const[x,y]=s.split(',').map(Number);cells.add((x+1)+','+y);cells.add(x+','+(y+1))});
 function draw(){
  let sd=7;const rn=()=>(sd=sd*16807%2147483647)/2147483647;
  const dpr=Math.min(window.devicePixelRatio||1,2),c=Math.max(4,Math.floor(Math.min(innerWidth*.9,880)*dpr/(COLS+3))),W=c*(COLS+3),H=c*12;
  cv.width=W;cv.height=H;cv.style.width=W/dpr+'px';cv.style.height=H/dpr+'px';
  const g=cv.getContext('2d'),ox=c,oy=c,list=[...cells].map(s=>s.split(',').map(Number)),P=(x,y,w,h)=>g.fillRect(ox+x,oy+y,w,h);
  g.save();g.shadowColor='rgba(0,0,0,.45)';g.shadowBlur=c*1.1;g.shadowOffsetY=c*.9;g.fillStyle='#000';list.forEach(([x,y])=>P(x*c,y*c,c,c));g.restore();
  const e=Math.round(c*.85),o=Math.max(2,Math.round(c*.13));
  g.fillStyle='#000';for(let d=0;d<=e;d+=2)list.forEach(([x,y])=>P(x*c+d-o,y*c+d-o,c+2*o,c+2*o));
  for(let d=e;d>=1;d--){const t=1-d/e;g.fillStyle='rgb('+(42+48*t|0)+','+(35+42*t|0)+','+(28+36*t|0)+')';list.forEach(([x,y])=>P(x*c+d,y*c+d,c,c))}
  list.forEach(([x,y])=>{const k=.96+rn()*.06;g.fillStyle='rgb('+(192*k|0)+','+(182*k|0)+','+(174*k|0)+')';P(x*c,y*c,c,c);
   g.fillStyle='rgba(255,255,255,.4)';if(!has(x,y-1))P(x*c,y*c,c,c*.16);if(!has(x-1,y))P(x*c,y*c,c*.16,c);
   g.fillStyle='rgba(0,0,0,.28)';if(!has(x,y+1))P(x*c,y*c+c*.84,c,c*.16);if(!has(x+1,y))P(x*c+c*.84,y*c,c*.16,c);
   g.fillStyle='rgba(70,58,48,.28)';for(let i=0;i<3;i++)P(x*c+rn()*c*.8,y*c+rn()*c*.8,c*.12,c*.12);
   if(rn()<.38){g.strokeStyle='rgba(35,26,22,.9)';g.lineWidth=Math.max(1,c*.05);g.beginPath();let px=x*c+rn()*c,py=y*c;g.moveTo(ox+px,oy+py);for(let k=0;k<4;k++){px+=(rn()-.5)*c*.6;py+=c*.4;g.lineTo(ox+px,oy+py)}g.stroke()}});
  lets.forEach(([ch,x0])=>{if(ch==='A'){g.fillStyle='#161616';P((x0+1)*c,c,c,c);P((x0+4)*c,c,c,c);P((x0+2)*c,2*c,2*c,c)}});
  list.forEach(([x,y])=>{if(false){const cx=ox+x*c+c*(.25+rn()*.5),cy=oy+y*c+c*.04;g.fillStyle='#4c9a35';g.strokeStyle='#17391a';g.lineWidth=Math.max(1,c*.06);g.beginPath();g.ellipse(cx,cy,c*(.28+rn()*.2),c*.24,0,Math.PI,0);g.closePath();g.fill();g.stroke();g.fillStyle='#86d357';g.fillRect(cx-c*.08,cy-c*.14,c*.16,c*.07)}});
  list.forEach(([x,y])=>{if(false){let vx=ox+x*c+c*(.2+rn()*.6),vy=oy+y*c+c*.1;const L=(1.5+rn()*2.5)*c;g.strokeStyle='#2c7a2a';g.lineWidth=Math.max(2,c*.13);g.lineCap='round';g.beginPath();g.moveTo(vx,vy);const n=6;for(let k=1;k<=n;k++){vx+=Math.sin(k*1.7)*c*.12;vy+=L/n;g.lineTo(vx,vy)}g.stroke();vx=ox+x*c;g.fillStyle='#69bd44';let lx=0;}});
 }
 draw();addEventListener('resize',draw);
})();
function lockLand(){try{const d=document.documentElement,go=()=>{try{if(screen.orientation&&screen.orientation.lock)screen.orientation.lock('landscape').catch(()=>{})}catch(e){}};if(d.requestFullscreen&&!document.fullscreenElement)d.requestFullscreen().then(go).catch(go);else go()}catch(e){}}
// textura de pedra rachada para o título
(function(){const c=document.createElement('canvas');c.width=c.height=TS;const g=c.getContext('2d'),im=g.createImageData(TS,TS);
 for(let y=0;y<TS;y++)for(let x=0;x<TS;x++){const n=vn(x,y,8,31)*.5+vn(x,y,4,32)*.3+hs(x,y,33)*.2,k=.82+n*.3,i=(y*TS+x)*4;im.data[i]=208*k;im.data[i+1]=198*k;im.data[i+2]=186*k;im.data[i+3]=255}
 g.putImageData(im,0,0);g.strokeStyle='rgba(45,34,28,.85)';g.lineWidth=1;
 for(let n=0;n<3;n++){g.beginPath();let x=Math.random()*TS,y=Math.random()*TS;g.moveTo(x,y);for(let k=0;k<4;k++){x+=(Math.random()-.5)*12;y+=Math.random()*7;g.lineTo(x,y)}g.stroke()}
 document.getElementById('ttl').style.setProperty('--tex','url('+c.toDataURL()+')')})();
// musgo e vinhas no título
(function(){const C=[50,150,250,350,500,600,700,800,900];let o='';const rnd=(()=>{let s=11;return()=>(s=s*16807%2147483647)/2147483647})();
 C.forEach((c,i)=>{
  o+=`<path d="M${c-42} 24q8-26 20-10q8-18 22-4q10-16 22 6l2 8z" fill="#4c9a35" stroke="#17391a" stroke-width="3"/>`;
  o+=`<circle cx="${c-12+rnd()*24}" cy="9" r="6" fill="#86d357"/>`;
  if(i%2===0||i===8){const x=c+(rnd()>.5?32:-32),L=30+rnd()*60;let d=`M${x} 20`,y=20;const pts=[];
   for(let k=0;k<3;k++){y+=L/3;d+=` q${k%2?-10:10} ${L/6} 0 ${L/3}`;pts.push([x,y])}
   o+=`<path d="${d}" fill="none" stroke="#2c7a2a" stroke-width="5" stroke-linecap="round"/>`;
   pts.forEach((p,k)=>{o+=`<ellipse cx="${p[0]+(k%2?-8:8)}" cy="${p[1]}" rx="9" ry="5" fill="#69bd44" stroke="#17391a" stroke-width="2" transform="rotate(${k%2?-30:30} ${p[0]} ${p[1]})"/>`})}
 });
 const vv=document.getElementById('vines');if(vv)vv.innerHTML=o})();
const SPL=['Construa um castelo!','Explore o rio!','Cuidado com os monstros!','Derrube árvores!','Faça um píer!','Voe no modo criativo!','Colete blocos!','Cuidado com a lama!'];
{const sp=document.getElementById('splash');let si=Math.floor(Math.random()*SPL.length);const sh=()=>{sp.textContent=SPL[si++%SPL.length];sp.style.opacity=1;setTimeout(()=>{sp.style.opacity=0},5000)};sh();setInterval(sh,6000)}
applyS();
let mudAmt=0,spawnT=8;
// ===== modo criativo =====
let creative=false,flying=false,lastSp=0,fUp=false,fDn=false,invSave=null;
function setCreative(v){
 if(v===creative)return;creative=v;
 if(v){invSave=inv.slice();for(let t=1;t<TYPES.length;t++)inv[t]=999;mons.forEach(m=>scene.remove(m.g));mons.length=0;document.body.classList.add('fc-creative')}
 else{flying=false;if(invSave)for(let t=1;t<TYPES.length;t++)inv[t]=invSave[t];document.body.classList.remove('fc-creative')}
 hp=20;hunger=20;hungerElapsed=0;hungerDamageTimer=0;showHp();showHunger();refreshHud();if(invOpen)drawInv();
 document.getElementById('mode').textContent=v?'Criativo':'Sobrevivência';
 if(!v)flying=false;
 say(v?'Modo Criativo ativado: toque duplo em Pular para voar':'Modo Sobrevivência ativado');
}
function buildWater3(){
 if(waterMesh){scene.remove(waterMesh);waterMesh.geometry.dispose()}
 const dm=new Float32Array(SIZE*SIZE),dd=(x,z)=>(x<0||z<0||x>=SIZE||z>=SIZE)?0:dm[x+z*SIZE];
 for(let x=0;x<SIZE;x++)for(let z=0;z<SIZE;z++)if(get(x,WL,z)===WAT){let y=WL;while(y>0&&get(x,y,z)===WAT)y--;dm[x+z*SIZE]=WL-y}
 const pos=[],dp=[],fo=[],id=[],Y=WL+.88;let n=0;
 const cc=(cx,cz)=>{let s=0,c=0;for(const[a,b]of[[cx-1,cz-1],[cx,cz-1],[cx-1,cz],[cx,cz]]){const d=dd(a,b);s+=d;if(d>0)c++}dp.push(s/4);fo.push(1-c/4)};
 for(let x=0;x<SIZE;x++)for(let z=0;z<SIZE;z++)if(dd(x,z)>0){pos.push(x,Y,z,x+1,Y,z,x+1,Y,z+1,x,Y,z+1);cc(x,z);cc(x+1,z);cc(x+1,z+1);cc(x,z+1);id.push(n,n+2,n+1,n,n+3,n+2);n+=4}
 const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(pos,3));g.setAttribute('aDepth',new THREE.Float32BufferAttribute(dp,1));g.setAttribute('aFoam',new THREE.Float32BufferAttribute(fo,1));g.setIndex(id);
 waterMesh=new THREE.Mesh(g,wShM);waterMesh.frustumCulled=false;waterMesh.renderOrder=1;scene.add(waterMesh);
}
// ===== dia e noite, sol e lua =====
const cN=new THREE.Color(0x050a18),cNF=new THREE.Color(0x0a1220),cDu=new THREE.Color(0xf08a4a),cML=new THREE.Color(0x8aa0d8),tA=new THREE.Color(),tB=new THREE.Color();
let tod=.2;
function disc(draw,size){const c=document.createElement('canvas');c.width=c.height=128;draw(c.getContext('2d'));const m=new THREE.Mesh(new THREE.PlaneGeometry(size,size),new THREE.MeshBasicMaterial({map:new THREE.CanvasTexture(c),transparent:true,depthWrite:false,fog:false}));scene.add(m);return m}
const sunM=disc(x=>{const g=x.createRadialGradient(64,64,0,64,64,64);g.addColorStop(0,'#fff');g.addColorStop(.3,'#fff6c0');g.addColorStop(.36,'rgba(255,225,110,.55)');g.addColorStop(1,'rgba(255,200,80,0)');x.fillStyle=g;x.fillRect(0,0,128,128)},150);
const moonM=disc(x=>{const g=x.createRadialGradient(64,64,30,64,64,64);g.addColorStop(0,'rgba(200,215,255,.35)');g.addColorStop(1,'rgba(200,215,255,0)');x.fillStyle=g;x.fillRect(0,0,128,128);x.save();x.beginPath();x.arc(64,64,38,0,6.283);x.clip();x.fillStyle='#e9edf5';x.fillRect(0,0,128,128);x.fillStyle='#b4bccd';[[52,52,16,11],[78,60,12,9],[62,82,14,8],[46,72,7,6]].forEach(a=>{x.beginPath();x.ellipse(a[0],a[1],a[2],a[3],.5,0,6.283);x.fill()});x.fillStyle='#cdd3df';[[80,44,4],[70,74,3],[54,40,3],[84,78,4]].forEach(a=>{x.beginPath();x.arc(a[0],a[1],a[2],0,6.283);x.fill()});x.restore()},70);
const stp=[];for(let i=0;i<220;i++){const a=Math.random()*6.283,b=Math.acos(Math.random()*2-1);stp.push(420*Math.sin(b)*Math.cos(a),420*Math.cos(b),420*Math.sin(b)*Math.sin(a))}
const sg=new THREE.BufferGeometry();sg.setAttribute('position',new THREE.Float32BufferAttribute(stp,3));
const stars=new THREE.Points(sg,new THREE.PointsMaterial({size:2.2,sizeAttenuation:false,transparent:true,opacity:0,fog:false,depthWrite:false}));stars.frustumCulled=false;scene.add(stars);
function updSky(dt){
 const t=STY[S.style]||STY[0];if(worldAlwaysDay)tod=.25;else tod=(tod+dt/(S.dayt?5:900))%1;
 const th=tod*6.2832,k=Math.sin(th),day=Math.max(0,Math.min(1,k*2.2+.5)),dusk=Math.max(0,1-Math.abs(k)*5)*.6,sx=Math.cos(th),sz=.25,L=Math.hypot(sx,k,sz),up=k>=0;
 scene.background.copy(cN).lerp(tA.setHex(t.bg),day).lerp(cDu,dusk);
 scene.fog.color.copy(cNF).lerp(tB.setHex(t.fog),day).lerp(cDu,dusk*.7);
 hemi.intensity=t.hemi[2]*(.3+.7*day);
 {const dl=Math.hypot(sx,k,sz)||1,tx=Math.round(P.x/2)*2,ty=Math.round(P.y/2)*2,tz=Math.round(P.z/2)*2;sun.target.position.set(tx,ty,tz);sun.position.set(tx+(up?sx:-sx)/dl*90,ty+Math.max(.12,(up?k:-k)/dl)*90,tz+sz/dl*90);sun.target.updateMatrixWorld()}sun.intensity=Math.max(t.sun[1]*day,.26*(1-day));sun.color.copy(cML).lerp(tA.setHex(t.sun[0]),day);
 sunM.position.set(P.x+sx/L*380,P.y+k/L*380,P.z+sz/L*380);moonM.position.set(P.x-sx/L*380,P.y-k/L*380,P.z-sz/L*380);
 sunM.quaternion.copy(cam.quaternion);moonM.quaternion.copy(cam.quaternion);sunM.visible=k>-.15;moonM.visible=k<.15;
 stars.position.set(P.x,P.y,P.z);stars.rotation.z=th;stars.material.opacity=Math.max(0,1-day*1.8)*.9;
 const u=wShM.uniforms,bg=scene.background,fc=scene.fog.color;u.uSky.value.set(bg.r,bg.g,bg.b);u.uFog.value.set(fc.r,fc.g,fc.b);u.uSun.value.set(up?sx:-sx,Math.max(.15,Math.abs(k)),sz).normalize();
}
// ===== áudio procedural: efeitos originais, leves e sem arquivos externos =====
let ac=null,wGain=null,nbuf=null,wTm=0,wasW=false,stepTimer=0,lastGround=false;
function initAudio(){
 if(!S.snd)return;
 try{
  if(!ac){ac=new(window.AudioContext||window.webkitAudioContext)();
   nbuf=ac.createBuffer(1,Math.floor(ac.sampleRate*.5),ac.sampleRate);const d=nbuf.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1;
   const src=ac.createBufferSource();src.buffer=nbuf;src.loop=true;const filter=ac.createBiquadFilter();filter.type='lowpass';filter.frequency.value=520;
   wGain=ac.createGain();wGain.gain.value=0;src.connect(filter);filter.connect(wGain);wGain.connect(ac.destination);src.start();
  }
  if(ac.state==='suspended')ac.resume();
 }catch(e){ac=null;wGain=null}
}
function audioReady(){if(!S.snd)return false;if(!ac)initAudio();if(ac&&ac.state==='suspended')ac.resume();return !!ac}
function tone(frequency,endFrequency,duration,volume,wave='sine',when=0){
 if(!audioReady())return;const t=ac.currentTime+when,o=ac.createOscillator(),g=ac.createGain();o.type=wave;o.frequency.setValueAtTime(Math.max(30,frequency),t);
 if(endFrequency)o.frequency.exponentialRampToValueAtTime(Math.max(30,endFrequency),t+duration);
 g.gain.setValueAtTime(.0001,t);g.gain.exponentialRampToValueAtTime(Math.max(.0002,volume),t+.012);g.gain.exponentialRampToValueAtTime(.0001,t+duration);
 o.connect(g);g.connect(ac.destination);o.start(t);o.stop(t+duration+.02);
}
function noisePop(duration,volume,filterType,frequency,when=0){
 if(!audioReady()||!nbuf)return;const t=ac.currentTime+when,src=ac.createBufferSource(),f=ac.createBiquadFilter(),g=ac.createGain();src.buffer=nbuf;f.type=filterType||'lowpass';f.frequency.value=frequency||900;
 g.gain.setValueAtTime(Math.max(.0001,volume),t);g.gain.exponentialRampToValueAtTime(.0001,t+duration);src.connect(f);f.connect(g);g.connect(ac.destination);src.start(t,Math.random()*.3,Math.min(duration,.45));src.stop(t+duration+.02);
}
const SND={1:[155,'lowpass'],2:[125,'lowpass'],3:[1150,'bandpass'],4:[210,'lowpass'],5:[2600,'highpass'],6:[720,'bandpass'],7:[520,'lowpass'],8:[1900,'highpass'],9:[1350,'bandpass'],10:[245,'lowpass'],11:[520,'bandpass'],12:[310,'lowpass'],13:[980,'bandpass'],14:[440,'highpass'],15:[620,'highpass'],16:[1150,'bandpass'],17:[1450,'highpass']};
let fcSfxWindow=0,fcSfxCount=0;function fcSfxAllowed(){const now=performance.now();if(now-fcSfxWindow>120){fcSfxWindow=now;fcSfxCount=0}if(fcSfxCount>=4)return false;fcSfxCount++;return true;}
function hitSnd(type,big){if(!fcSfxAllowed())return;const a=SND[type]||[430,'lowpass'];noisePop(big?.24:.075,big?.16:.075,a[1],a[0]);tone(big?115:190,big?58:115,big?.19:.055,big?.09:.045,'triangle',.005)}
function placeSnd(type){if(!fcSfxAllowed())return;const a=SND[type]||[430,'lowpass'];noisePop(.12,.12,a[1],a[0]);tone(230,115,.095,.075,'triangle',.008)}
function pickupSnd(){tone(740,980,.09,.055,'sine');tone(990,1320,.11,.045,'sine',.065)}
function uiSnd(){tone(520,680,.055,.035,'sine')}
function stepSnd(type){if(!fcSfxAllowed())return;const a=SND[type]||[430,'lowpass'];noisePop(.085,.055,a[1],Math.max(180,a[0]*.8));tone(95,65,.07,.025,'triangle',.004)}
function jumpSnd(){tone(190,310,.12,.045,'sine')}
function landSnd(){noisePop(.12,.11,'lowpass',340);tone(105,65,.09,.035,'triangle',.004)}
const WOOD_CHOP_DATA='data:audio/mpeg;base64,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';
const woodChopBase=new Audio(WOOD_CHOP_DATA);let woodChopTimer=0,woodChopPlaying=null;
function playWoodChop(){
 if(!S.snd)return;
 if(woodChopPlaying&&!woodChopPlaying.paused)return;
 const a=woodChopBase.cloneNode();a.volume=.72;woodChopPlaying=a;
 a.addEventListener('ended',()=>{if(woodChopPlaying===a)woodChopPlaying=null},{once:true});
 a.play().catch(()=>{if(woodChopPlaying===a)woodChopPlaying=null});
}
function hitSndOld(type,big){hitSnd(type,big)}
function updAudio(dt){if(!S.snd){if(ac&&wGain)wGain.gain.setTargetAtTime(0,ac.currentTime,.08);return}if(!ac){initAudio();if(!ac)return}if(ac.state==='suspended')return;wTm-=dt;
 if(wTm<=0){wTm=.5;let c=0;for(let dx=-8;dx<=8;dx+=2)for(let dz=-8;dz<=8;dz+=2)if(get(Math.floor(P.x+dx),WL,Math.floor(P.z+dz))===WAT)c++;if(wGain)wGain.gain.setTargetAtTime(Math.min(1,c/20)*.12,ac.currentTime,.4)}
 if(inW&&!wasW){noisePop(.28,.035,'bandpass',850);tone(680,420,.22,.025,'sine')};wasW=inW}
// ===== quebrar aos poucos com rachaduras =====
const HARD={1:.75,2:.7,3:9999,4:3.2,5:.4,6:4.5,7:.55,8:.5,9:9999};const UNBREAKABLE={3:1,9:1};let mining=false,mkey='',mprog=0,mtick=0;
const crackMats=[];for(let s=0;s<10;s++){const c=document.createElement('canvas');c.width=c.height=32;const x=c.getContext('2d');x.strokeStyle='rgba(0,0,0,.6)';x.lineWidth=1;let sd=5;const rr=()=>(sd=sd*16807%2147483647)/2147483647;
 for(let i=0;i<s*3+1;i++){x.beginPath();let px=rr()*32,py=rr()*32;x.moveTo(px,py);for(let k=0;k<4;k++){px+=(rr()-.5)*14;py+=(rr()-.5)*14;x.lineTo(px,py)}x.stroke()}
 const tx=new THREE.CanvasTexture(c);tx.magFilter=THREE.NearestFilter;crackMats.push(new THREE.MeshBasicMaterial({map:tx,transparent:true,depthWrite:false,polygonOffset:true,polygonOffsetFactor:-2}))}
const crack=new THREE.Mesh(new THREE.BoxGeometry(1.01,1.01,1.01),crackMats[0]);crack.visible=false;scene.add(crack);
// Drops: só surgem quando um bloco é efetivamente quebrado.
const blockDrops=[];
function spawnBlockDrop(type,x,y,z){
 if(!type||!TYPES[type]||creative)return;
 const dropMaterials=faceMats[type].map(material=>material.clone());
 const mesh=new THREE.Mesh(new THREE.BoxGeometry(.28,.28,.28),dropMaterials);
 mesh.position.set(x+.5,y+.55,z+.5);mesh.rotation.set(Math.random(),Math.random(),Math.random());scene.add(mesh);
 blockDrops.push({type,mesh,vy:2.4,age:0,phase:Math.random()*6.28});
}
function updateBlockDrops(dt){
 for(let i=blockDrops.length-1;i>=0;i--){
  const d=blockDrops[i],m=d.mesh;d.age+=dt;d.phase+=dt*4;m.rotation.y+=dt*1.8;
  d.vy-=9.8*dt;const ny=m.position.y+d.vy*dt;
  if(ny>.12&&!solid(m.position.x,ny-.12,m.position.z))m.position.y=ny;else{m.position.y=Math.max(.15,Math.floor(m.position.y)+.15);d.vy=0}
  m.position.y+=Math.sin(d.phase)*dt*.035;
  if(!creative&&Math.hypot(P.x-m.position.x,P.z-m.position.z)<1.15&&Math.abs(P.y-m.position.y)<1.8){
   if(addToInventory(d.type,1)>0){
    scene.remove(m);m.geometry.dispose();(Array.isArray(m.material)?m.material:[m.material]).forEach(material=>material.dispose());blockDrops.splice(i,1);refreshHud();if(invOpen)drawInv();continue
   }
  }
  if(d.age>180){scene.remove(m);m.geometry.dispose();(Array.isArray(m.material)?m.material:[m.material]).forEach(material=>material.dispose());blockDrops.splice(i,1)}
 }
}
// Árvores: ao quebrar o tronco da base, a árvore inteira tomba e os troncos
// se soltam, caem com física simples e viram blocos de madeira quebráveis no chão.
const fallingTrees=[],fallingTreeLogs=[];let treeWorldNeedsRebuild=false;
function startTreeFall(bx,by,bz){
 const trunk=[];
 for(let y=by;y<by+14&&get(bx,y,bz)===4;y++)trunk.push({x:bx,y,z:bz});
 if(trunk.length<3)return false;
 const top=trunk[trunk.length-1].y,leaves=[];
 for(let x=bx-3;x<=bx+3;x++)for(let z=bz-3;z<=bz+3;z++)for(let y=top-1;y<=top+4;y++)
  if(get(x,y,z)===5)leaves.push({x,y,z});
 if(leaves.length<3)return false;
 const all=[...trunk,...leaves];
 const group=new THREE.Group(),pivot=new THREE.Vector3(bx+.5,by,bz+.5);
 group.position.copy(pivot);
 const logMeshes=[];
 for(const b of trunk){const m=new THREE.Mesh(geo,faceMats[4]);m.position.set(b.x+.5-pivot.x,b.y+.5-pivot.y,b.z+.5-pivot.z);m.castShadow=true;m.receiveShadow=true;group.add(m);logMeshes.push(m)}
 for(const b of leaves){const m=new THREE.Mesh(geo,faceMats[5]);m.position.set(b.x+.5-pivot.x,b.y+.5-pivot.y,b.z+.5-pivot.z);group.add(m)}
 const dx=bx+.5-P.x,dz=bz+.5-P.z,len=Math.hypot(dx,dz)||1;
 const axis=new THREE.Vector3(dz/len,0,-dx/len).normalize();
 scene.add(group);
 for(const b of all)set(b.x,b.y,b.z,0);
 fallingTrees.push({group,logMeshes,axis,age:0,duration:1.05});
 if(!infiniteWorld)rebuild();
 playWoodChop();
 return true;
}
function treeGroundY(x,z){
 const maxY=infiniteWorld?CHH-1:H-1;
 for(let y=maxY;y>=0;y--){const t=get(x,y,z);if(t&&t!==WAT)return y+1}
 return 1;
}
function updateFallingTrees(dt){
 updateTreeAging(dt);
 for(let i=fallingTrees.length-1;i>=0;i--){
  const t=fallingTrees[i];t.age+=dt;const k=Math.min(1,t.age/t.duration);
  t.group.quaternion.setFromAxisAngle(t.axis,(Math.PI/2)*(k*k*(3-2*k)));
  if(k<1)continue;
  t.group.updateMatrixWorld(true);
  for(const m of t.logMeshes){const pos=new THREE.Vector3();m.getWorldPosition(pos);scene.add(m);m.position.copy(pos);m.quaternion.copy(t.group.quaternion);fallingTreeLogs.push({mesh:m,vy:-.5,age:0})}
  scene.remove(t.group);fallingTrees.splice(i,1);
 }
 for(let i=fallingTreeLogs.length-1;i>=0;i--){
  const d=fallingTreeLogs[i],m=d.mesh;d.age+=dt;d.vy-=19*dt;m.position.y+=d.vy*dt;
  const gx=Math.floor(m.position.x),gz=Math.floor(m.position.z),ground=treeGroundY(gx,gz);
  if(m.position.y<=ground+.5){
   let placed=false;
   for(let r=0;r<=2&&!placed;r++)for(let ox=-r;ox<=r&&!placed;ox++)for(let oz=-r;oz<=r&&!placed;oz++){
    if(Math.max(Math.abs(ox),Math.abs(oz))!==r)continue;
    const x=gx+ox,z=gz+oz,y=treeGroundY(x,z);
    if(y>=0&&y<(infiniteWorld?CHH:H)&&get(x,y,z)===0&&get(x,y+1,z)===0){
     set(x,y,z,4);placed=true;treeWorldNeedsRebuild=true;
    }
   }
   scene.remove(m);fallingTreeLogs.splice(i,1);
   if(!placed)spawnBlockDrop(4,gx,Math.max(1,ground),gz);
  }else if(d.age>5){scene.remove(m);fallingTreeLogs.splice(i,1);spawnBlockDrop(4,gx,Math.max(1,ground),gz)}
 }
 if(treeWorldNeedsRebuild&&!fallingTreeLogs.length){treeWorldNeedsRebuild=false;if(!infiniteWorld)rebuild()}
}
// Envelhecimento natural das árvores próximas: elas apodrecem e acabam tombando sozinhas.
const treeAges=new Map();let treeAgeScanTimer=0;
function scanNearbyTreeBases(){
 const px=Math.floor(P.x),pz=Math.floor(P.z),py=Math.floor(P.y),r=25;
 const y0=Math.max(1,py-20),y1=Math.min(infiniteWorld?CHH:H,py+30);
 for(let x=px-r;x<=px+r;x++)for(let z=pz-r;z<=pz+r;z++){
  if(!infiniteWorld&&(x<1||z<1||x>=SIZE-1||z>=SIZE-1))continue;
  for(let y=y0;y<y1;y++){
   if(get(x,y,z)!==4||get(x,y-1,z)===4)continue;
   let height=0;while(height<14&&get(x,y+height,z)===4)height++;
   if(height<3)continue;
   let leaves=0;for(let ox=-3;ox<=3;ox++)for(let oz=-3;oz<=3;oz++)for(let oy=height-2;oy<=height+4;oy++)if(get(x+ox,y+oy,z+oz)===5)leaves++;
   if(leaves<3)continue;
   const key=x+','+y+','+z;if(!treeAges.has(key))treeAges.set(key,{x,y,z,age:0,rotten:false});
  }
 }
}
function updateTreeAging(dt){
 treeAgeScanTimer-=dt;if(treeAgeScanTimer<=0){treeAgeScanTimer=18;scanNearbyTreeBases()}
 for(const [key,t] of treeAges){
  if(get(t.x,t.y,t.z)!==4){treeAges.delete(key);continue}
  t.age+=dt;
  if(!t.rotten&&t.age>=300){t.rotten=true;say('Uma árvore próxima está ficando podre...')}
  if(t.age>=420){if(startTreeFall(t.x,t.y,t.z))say('Uma árvore velha apodreceu e caiu sozinha!');treeAges.delete(key)}
 }
}
function mineDown(allowAttack=true){if(!playing)return;initAudio();if(allowAttack&&hitMon()){mining=false;mprog=0;mkey='';crack.visible=false;hitT=.42;return}mining=true;mprog=0;mkey='';crack.visible=false}
function mineUp(){mining=false;mprog=0;mkey='';crack.visible=false}
addEventListener('mouseup',e=>{if(e.button===0)mineUp()});

function updMine(dt){
 if(!mining||!playing){mprog=0;mkey='';crack.visible=false;return}
 const t=target();if(!t){mprog=0;mkey='';crack.visible=false;return}
 const[bx,by,bz]=t.hit,key=bx+','+by+','+bz,ty=get(bx,by,bz);
 if(!ty){mprog=0;mkey='';crack.visible=false;return}
 const heldTool=hot[cur-1]||0;
 if(UNBREAKABLE[ty]&&!creative&&!(ty===3&&heldTool===16)){
  crack.visible=false;mprog=0;
  if(!updMine._warned||performance.now()-updMine._warned>2500){updMine._warned=performance.now();say('Precisa de ferramenta para quebrar isso')}
  return;
 }
 if(key!==mkey){mkey=key;mprog=0}
 if(hitT<=0)hitT=.35;
 const toolRate=heldTool===14?1.35:heldTool===16?1.8:1;const hardness=(ty===3&&heldTool===16)?3.2:(ty===34?2.4:(HARD[ty]||1.5));
 mprog+=dt*toolRate/(creative?.08:hardness);
 mtick-=dt;if(mtick<=0){mtick=.28;hitSnd(ty,false)}
 if(ty===4){woodChopTimer-=dt;if(woodChopTimer<=0){woodChopTimer=1.35;playWoodChop()}}else woodChopTimer=0;
 if(creative){crack.visible=false}else{crack.visible=true;crack.position.set(bx+.5,by+.5,bz+.5);crack.material=crackMats[Math.min(9,Math.floor(mprog*10))]}
 if(mprog>=1){const treeFelled=ty===4&&startTreeFall(bx,by,bz);if(!treeFelled){set(bx,by,bz,0);spawnBlockDrop(ty,bx,by,bz)}hitSnd(ty,true);mprog=0;mkey='';crack.visible=false;if(!infiniteWorld&&!treeFelled)rebuild()}
}

function ouch(f0,fc){if(!ac||!S.snd)return;const t=ac.currentTime,o=ac.createOscillator(),f=ac.createBiquadFilter(),g=ac.createGain();o.type='sawtooth';o.frequency.setValueAtTime(f0,t);o.frequency.exponentialRampToValueAtTime(f0*.6,t+.28);f.type='bandpass';f.frequency.value=fc;f.Q.value=2.5;g.gain.setValueAtTime(.0001,t);g.gain.exponentialRampToValueAtTime(.5,t+.04);g.gain.exponentialRampToValueAtTime(.001,t+.3);o.connect(f);f.connect(g);g.connect(ac.destination);o.start(t);o.stop(t+.32)}
function mudU(dt){const sh=inW&&(WL+.88-P.y)<1.6?1:0;mudAmt+=(sh-mudAmt)*Math.min(1,dt*1.2);const u=wShM.uniforms;u.uMud.value=mudAmt;u.uP.value.set(P.x,0,P.z)}
function spawnMon2(){if(creative)return;
 if(mons.length>=[0,3,4,6][S.diff])return;
 for(let n=0;n<25;n++){const a=Math.random()*6.283,r=18+Math.random()*10,x=P.x+Math.cos(a)*r,z=P.z+Math.sin(a)*r;
  if(!infiniteWorld&&(x<2||z<2||x>SIZE-2||z>SIZE-2))continue;const ty=topY(Math.floor(x),Math.floor(z)),bt=get(Math.floor(x),ty-1,Math.floor(z));
  if(ty<=WL+1||bt===WAT||bt===4||bt===5)continue;
  const m=makeMon();Object.assign(m,{x,z,y:ty+.1,vy:0,hp:6,ang:Math.random()*6.28,walk:0,atk:0,cool:1.5,kb:0,kvx:0,kvz:0,hurt:0,pend:false,wt:0,wx:0,wz:0});scene.add(m.g);mons.push(m);return}
}
function updMons2(dt){
 spawnT-=dt;if(spawnT<=0){spawnT=10+Math.random()*8;spawnMon2()}
 for(let i=mons.length-1;i>=0;i--){
  const m=mons[i],dx=P.x-m.x,dz=P.z-m.z,d=Math.hypot(dx,dz)||1,aware=d<24;
  if(d>55||m.y<-10){scene.remove(m.g);mons.splice(i,1);continue}
  m.cool-=dt;m.hurt-=dt;if(m.kb>0)m.kb-=dt;
  const inWat=get(Math.floor(m.x),Math.floor(m.y+.9),Math.floor(m.z))===WAT;
  let vx=m.kvx,vz=m.kvz,tx=0,tz=0;m.kvx*=.9;m.kvz*=.9;
  const chase=aware&&d>1.3&&m.kb<=0;
  if(chase){tx=dx/d;tz=dz/d}
  else if(!aware&&m.kb<=0){m.wt-=dt;if(m.wt<=0){m.wt=2+Math.random()*4;const a=Math.random()*6.28,go=Math.random()<.6;m.wx=go?Math.cos(a):0;m.wz=go?Math.sin(a):0}tx=m.wx*.5;tz=m.wz*.5}
  for(const o of mons)if(o!==m){const ox=m.x-o.x,oz=m.z-o.z,od=Math.hypot(ox,oz);if(od<.9&&od>.01){tx+=ox/od*.6;tz+=oz/od*.6}}
  vx+=tx*2.2;vz+=tz*2.2;
  const face=aware?Math.atan2(dx,dz):(Math.hypot(tx,tz)>.05?Math.atan2(tx,tz):m.ang);
  m.ang+=Math.atan2(Math.sin(face-m.ang),Math.cos(face-m.ang))*Math.min(1,dt*(aware?8:3));
  const nx=m.x+vx*dt,nz=m.z+vz*dt;let blocked=false;
  if(!collides(nx,m.y,m.z))m.x=nx;else blocked=true;
  if(!collides(m.x,m.y,nz))m.z=nz;else blocked=true;
  if(inWat){m.vy+=(m.vy<2.2?18:0)*dt;m.vy*=Math.max(0,1-3*dt)}else m.vy-=FC_GRAVITY*dt;
  const ny=m.y+m.vy*dt;let gr=false;
  if(!collides(m.x,ny,m.z))m.y=ny;else{if(m.vy<0)gr=true;m.vy=0}
  if(blocked&&(gr||inWat)&&Math.hypot(tx,tz)>.1)m.vy=inWat?3.5:fcJumpSpeed();
  if(!infiniteWorld){m.x=Math.max(.6,Math.min(SIZE-.6,m.x));m.z=Math.max(.6,Math.min(SIZE-.6,m.z));}
  if(d<1.9&&Math.abs(P.y-m.y)<1.6&&m.cool<=0&&m.atk<=0){m.atk=.6;m.cool=1.8;m.pend=true}
  if(m.atk>0){m.atk-=dt;if(m.pend&&m.atk<.25){m.pend=false;if(Math.hypot(P.x-m.x,P.z-m.z)<2.3)hurtPlayer(2,dx/d,dz/d)}}
  const mv=Math.hypot(vx,vz)>.3;if(mv)m.walk+=dt*6;const s=mv?Math.sin(m.walk)*.55:0,arm=aware?-1.35:-.3;
  m.g.position.set(m.x,m.y,m.z);m.g.rotation.y=m.ang;
  m.lgL.rotation.x=-s;m.lgR.rotation.x=s;m.arL.rotation.x=arm+s*.1;
  m.arR.rotation.x=m.atk>0?-2.4+(1-m.atk/.6)*2:arm+.25-s*.1;
  m.capeA.rotation.x=Math.abs(s)*.15;m.capeB.rotation.x=Math.abs(s)*.25;m.rig.rotation.x=m.hurt>0?-.35:0;
 }
}
showHp();refreshHud();
const _eye=new THREE.Vector3(),_back=new THREE.Vector3(),_camEuler=new THREE.Euler();
let prev=performance.now(),lastRender=0;
function loop(now){
 requestAnimationFrame(loop);
 if(now-lastRender<(isCoarseDevice?32:14))return;lastRender=now;
 const frameDt=Math.min((now-prev)/1000,.05);prev=now;const dt=playing?frameDt:0;
 if(playing){if(heartMood==='sad'&&performance.now()>heartMoodT)showHp('happy');updateLiveMap(dt);updateChunkStreaming();if(infiniteWorld&&ocean)ocean.position.set(P.x,WL+.78,P.z);updMons2(dt);wMat.map.offset.x+=dt*.03;wMat.map.offset.y+=dt*.012;oT.offset.x+=dt*.015;wShM.uniforms.uT.value+=dt;mudU(dt);updLeaves(dt);updateBlockDrops(dt);updateFallingTrees(dt);fpsT(dt);updSky(dt);updMine(dt);updAudio(dt)}
 if(playing){
  if(!creative){
   hungerElapsed+=dt;
   // Fome estilo Minecraft, um pouco mais rápida: ~5 min quieto, depois drena
   let drain=0;
   if(hungerElapsed>300){
    if(sprinting)drain=dt*0.22;
    else if(Math.hypot(P.vx,P.vz)>1)drain=dt*0.10;
    else drain=dt*0.045;
   }
   if(drain>0){
    const before=Math.floor(hunger/2);hunger=Math.max(0,hunger-drain);
    if(Math.floor(hunger/2)!==before)showHunger();
   }
   // Animação visual quando a fome está baixa
   const hungEl=document.getElementById('hunger');
   if(hungEl){
    if(hunger<=6)hungEl.classList.add('hunger-low');else hungEl.classList.remove('hunger-low');
    if(hunger<=0)hungEl.classList.add('hunger-empty');else hungEl.classList.remove('hunger-empty');
   }
   // Em zero de fome: dano periódico
   if(hunger<=0){hungerDamageTimer+=dt;if(hungerDamageTimer>=3.5){hungerDamageTimer=0;hurtPlayer(1,0,0)}}
   else hungerDamageTimer=0;
  }
  let f=(keys.KeyW||keys.ArrowUp?1:0)-(keys.KeyS||keys.ArrowDown?1:0)-mv.z;
  let s=(keys.KeyD||keys.ArrowRight?1:0)-(keys.KeyA||keys.ArrowLeft?1:0)+mv.x;
  const l=Math.hypot(f,s)||1,sp=(flying?1.7:1)*(inW?(mudAmt>.5?.4:.55):1)*((keys.ShiftLeft||keys.ShiftRight||Math.hypot(mv.x,mv.z)>.95)?8:5);sprinting=sp>5;if(l>1){f/=l;s/=l}
  const sn=Math.sin(P.yaw),cs=Math.cos(P.yaw);
  P.vx=(-sn*f+cs*s)*sp;P.vz=(-cs*f-sn*s)*sp;
  inW=!flying&&get(Math.floor(P.x),Math.floor(P.y+.6),Math.floor(P.z))===WAT;if(flying){P.vy=((keys.Space||fUp)?8:0)-((keys.ShiftLeft||keys.ShiftRight||fDn||keys.ArrowDown)?8:0)}else if(inW){P.vy-=6*dt;P.vy*=Math.max(0,1-2.5*dt);if(keys.Space||fUp)P.vy=Math.min(P.vy+30*dt,3.5)}else P.vy=Math.max(-45,P.vy-26*dt);
  if(keys.Space&&P.ground&&!inW){jumpSnd();P.vy=fcJumpSpeed();P.ground=false}
  let hb=false,nx=P.x+P.vx*dt;if(!collides(nx,P.y,P.z))P.x=nx;else hb=true;
  let nz=P.z+P.vz*dt;if(!collides(P.x,P.y,nz))P.z=nz;else hb=true;if(inW&&hb&&Math.hypot(P.vx,P.vz)>.1)P.vy=Math.max(P.vy,fcJumpSpeed());
  let ny=P.y+P.vy*dt;const vSteps=Math.max(1,Math.ceil(Math.abs(P.vy*dt)/.4));
  P.ground=false;let blocked=false;{const st=P.vy*dt/vSteps;for(let i=0;i<vSteps;i++){if(!collides(P.x,P.y+st,P.z))P.y+=st;else{blocked=true;break}}}if(!blocked){}
  else{
   if(P.vy<0){
    // Dano de queda: quanto mais rápido a descida, mais dano
    const fallSpeed=-P.vy;
    if(!creative&&!inW&&fallSpeed>14){
     const dmg=Math.min(10,Math.floor((fallSpeed-14)/3.2)+1);
     if(dmg>0)hurtPlayer(dmg,0,0);
    }
    P.ground=true;
   }
   P.vy=0
  }
  if(!infiniteWorld){P.x=Math.max(.6,Math.min(SIZE-.6,P.x));P.z=Math.max(.6,Math.min(SIZE-.6,P.z));}if(P.y<-10){hp=0;triggerDeath()}
 }
 const mvg=playing&&Math.hypot(P.vx,P.vz)>.1;
 if(mvg){const df=Math.atan2(Math.sin(Math.atan2(P.vx,P.vz)-ang),Math.cos(Math.atan2(P.vx,P.vz)-ang));ang+=df*Math.min(1,dt*12);walk+=dt*(sprinting?13:9)}
 swing+=((mvg?1:0)-swing)*Math.min(1,dt*10);
 const sw=Math.sin(walk)*.8*swing;
 animate(dt,sw,mvg);
 av.position.set(P.x,P.y,P.z);av.rotation.y=ang;av.visible=cm!==0;
 const eye=_eye.set(P.x,P.y+1.6,P.z);
 const back=_back.set(0,0,1).applyEuler(_camEuler.set(P.pitch,P.yaw,0,"YXZ"));
 let cd=0;const maxd=cm===1?4.5:cm===2?3.5:0;
 const sg=cm===2?-1:1;while(cd<maxd&&!solid(eye.x+sg*back.x*(cd+.2),eye.y+sg*back.y*(cd+.2),eye.z+sg*back.z*(cd+.2)))cd+=.1;
 cam.position.copy(eye).addScaledVector(back,sg*cd);if(cm===2)cam.lookAt(eye.x,eye.y-.3,eye.z);else cam.rotation.set(P.pitch,P.yaw,0,"YXZ");
 if(playing)fcNetTick(frameDt);
 if(playing||menu.style.display==='none')ren.render(scene,cam);
}
requestAnimationFrame(loop);
addEventListener("resize",()=>{cam.aspect=innerWidth/innerHeight;cam.updateProjectionMatrix();ren.setSize(innerWidth,innerHeight);ren.setPixelRatio(Math.min(devicePixelRatio||1,isCoarseDevice?1.1:1.5))});

// ===== Multiplayer por ID: PeerJS/WebRTC, sincronização do mundo e avatares remotos =====
const FC_PROFILE_KEY='fakecraft_player_profile_v1',FC_FRIENDS_KEY='fakecraft_friends_v1';
function fcMakeId(){const a=String(Math.floor(Math.random()*10000)).padStart(4,'0'),chars='ABCDEFGHJKLMNPQRSTUVWXYZ23456789';let b='';for(let i=0;i<2;i++)b+=chars[Math.floor(Math.random()*chars.length)];return 'FC-'+a+'-'+b}
function fcReadProfile(){try{let p=JSON.parse(localStorage.getItem(FC_PROFILE_KEY)||'null');if(!p||!/^FC-\d{4}-[A-Z0-9]{2}$/.test(p.id||'')){p={id:fcMakeId(),nick:'Jogador'};localStorage.setItem(FC_PROFILE_KEY,JSON.stringify(p))}return p}catch(e){return{id:fcMakeId(),nick:'Jogador'}}}
let fcProfile=fcReadProfile();
function fcSaveProfile(){try{localStorage.setItem(FC_PROFILE_KEY,JSON.stringify(fcProfile))}catch(e){fcNotice('Não foi possível salvar seu perfil neste navegador.')}}
function fcNormalizeId(v){return String(v||'').trim().toUpperCase().replace(/\s+/g,'')}
function fcValidId(v){return /^FC-\d{4}-[A-Z0-9]{2}$/.test(fcNormalizeId(v))}
function fcPeerId(v){return 'fc'+fcNormalizeId(v).replace(/[^A-Z0-9]/g,'').toLowerCase()}
function fcNotice(msg){const e=document.getElementById('fcMpNotice');if(e)e.textContent=msg}
function fcRoomNotice(msg){const e=document.getElementById('fcRoomState');if(e)e.textContent=msg}
function fcReadFriends(){try{const a=JSON.parse(localStorage.getItem(FC_FRIENDS_KEY)||'[]');return Array.isArray(a)?a:[]}catch(e){return[]}}
function fcSaveFriends(a){try{localStorage.setItem(FC_FRIENDS_KEY,JSON.stringify(a));return true}catch(e){fcNotice('Não foi possível salvar a lista de amigos.');return false}}
function fcRenderFriends(){const host=document.getElementById('fcFriendsList');if(!host)return;host.innerHTML='';const list=fcReadFriends();if(!list.length){const e=document.createElement('div');e.className='fc-empty';e.textContent='Você ainda não adicionou amigos.';host.appendChild(e);return}list.forEach(f=>{const row=document.createElement('div');row.className='fc-friend';const main=document.createElement('div');main.className='fc-friend-main';const name=document.createElement('div');name.className='fc-friend-name';name.textContent=f.nick||'Amigo';const id=document.createElement('div');id.className='fc-friend-id';id.textContent=f.id;const connected=fcNetConnections.has(fcPeerId(f.id))||fcNetConnections.has(f.id)||Array.from(fcNetConnections.values()).some(c=>c._fcPlayerId===f.id);const status=document.createElement('div');status.className='fc-friend-status'+(connected?' online':'');status.textContent=connected?'Em jogo · conectado':'Offline · não conectado';main.append(name,id,status);const actions=document.createElement('div');actions.className='fc-friend-actions';const play=document.createElement('button');play.textContent='JOGAR';play.onclick=()=>{document.getElementById('fcRoomInput').value=f.id;fcJoinRoom()};const rename=document.createElement('button');rename.textContent='APELIDO';rename.onclick=()=>{const n=prompt('Apelido deste amigo:',f.nick||'');if(n!==null){f.nick=n.trim().slice(0,20)||'Amigo';fcSaveFriends(fcReadFriends().map(q=>q.id===f.id?f:q));fcRenderFriends()}};const del=document.createElement('button');del.textContent='EXCLUIR';del.className='danger';del.onclick=()=>{if(confirm('Excluir '+(f.nick||f.id)+' da sua lista de amigos?')){fcSaveFriends(fcReadFriends().filter(q=>q.id!==f.id));fcRenderFriends()}};actions.append(play,rename,del);row.append(main,actions);host.appendChild(row)})}
function fcRefreshWorldSelect(){const sel=document.getElementById('fcHostWorld');if(!sel)return;const worlds=readWorlds();sel.innerHTML='';if(!worlds.length){const o=document.createElement('option');o.value='';o.textContent='Nenhum mundo salvo — crie um primeiro';sel.appendChild(o);return}worlds.sort((a,b)=>(b.updated||b.created||0)-(a.updated||a.created||0));worlds.forEach(w=>{const o=document.createElement('option');o.value=w.id;o.textContent=w.name||'Mundo sem nome';sel.appendChild(o)});if(activeWorldId&&worlds.some(w=>w.id===activeWorldId))sel.value=activeWorldId}
function fcRenderProfile(){const id=document.getElementById('fcOwnId'),nick=document.getElementById('fcNick');if(id)id.textContent=fcProfile.id;if(nick)nick.value=fcProfile.nick||'Jogador';fcRefreshWorldSelect();fcRenderFriends()}
function fcLoadPeerLibrary(){if(window.Peer)return Promise.resolve(true);if(window.fcPeerLoading)return window.fcPeerLoading;window.fcPeerLoading=new Promise(resolve=>{const urls=['https://unpkg.com/peerjs@1.5.4/dist/peerjs.min.js','https://cdn.jsdelivr.net/npm/peerjs@1.5.4/dist/peerjs.min.js'];let n=0;const next=()=>{if(window.Peer){resolve(true);return}if(n>=urls.length){resolve(false);return}const sc=document.createElement('script');sc.src=urls[n++];sc.onload=()=>resolve(!!window.Peer);sc.onerror=next;document.head.appendChild(sc)};next()});return window.fcPeerLoading}
function fcSetNetState(text){fcRoomNotice(text);fcRenderFriends();let h=document.getElementById('fcNetHud');if(!h){h=document.createElement('button');h.id='fcNetHud';h.type='button';h.addEventListener('click',()=>{const value=fcNetRoomId||fcProfile.id;if(navigator.clipboard?.writeText)navigator.clipboard.writeText(value).then(()=>{h.innerHTML='ID copiado: '+value+'<small>Toque para copiar novamente</small>'}).catch(()=>{});else h.textContent='ID da sala: '+value});document.body.appendChild(h)}if(fcNetReady){h.classList.add('active');h.innerHTML=(fcNetIsHost?'SALA ABERTA · ':'CONECTADO · ')+(fcNetRoomId||fcProfile.id)+'<small>Toque para copiar o ID da sala</small>'}else h.classList.remove('active')}
function fcNetSend(conn,msg){try{if(conn&&conn.open)conn.send(msg)}catch(e){fcSetNetState('Falha ao enviar dados pela conexão.')}}
function fcNetBroadcast(msg,except){for(const [k,c] of fcNetConnections)if(c!==except)fcNetSend(c,msg)}
function fcNetBroadcastBlock(x,y,z,v){const msg={type:'block',x,y,z,v};if(fcNetIsHost)fcNetBroadcast(msg);else if(fcNetPeer&&fcNetPeer.open)fcNetSend(fcNetPeer._fcHostConn,msg)}
function fcCreateRemoteAvatar(id,nick){let old=fcNetRemotePlayers.get(id);if(old)return old;const group=new THREE.Group(),skinM=new THREE.MeshLambertMaterial({color:0xc89a72}),shirt=new THREE.MeshLambertMaterial({color:0x4b83b7}),pantsM=new THREE.MeshLambertMaterial({color:0x303846});function cube(w,h,d,m,x,y,z){const q=new THREE.Mesh(new THREE.BoxGeometry(w,h,d),m);q.position.set(x,y,z);group.add(q)}cube(.58,.7,.3,shirt,0,1.05,0);cube(.42,.42,.42,skinM,0,1.62,0);cube(.18,.65,.18,shirt,-.39,1.06,0);cube(.18,.65,.18,shirt,.39,1.06,0);cube(.22,.72,.22,pantsM,-.16,.36,0);cube(.22,.72,.22,pantsM,.16,.36,0);const cv=document.createElement('canvas');cv.width=512;cv.height=128;const cx=cv.getContext('2d');cx.fillStyle='rgba(0,0,0,.72)';cx.fillRect(8,8,496,112);cx.strokeStyle='#d6c18d';cx.lineWidth=5;cx.strokeRect(8,8,496,112);cx.fillStyle='#fff';cx.font='bold 48px Arial';cx.textAlign='center';cx.textBaseline='middle';cx.fillText(String(nick||'Jogador').slice(0,20),256,64);const tex=new THREE.CanvasTexture(cv),spr=new THREE.Sprite(new THREE.SpriteMaterial({map:tex,transparent:true,depthTest:false}));spr.scale.set(2.2,.55,1);spr.position.y=2.35;group.add(spr);scene.add(group);old={group,last:performance.now(),x:0,y:0,z:0,yaw:0};fcNetRemotePlayers.set(id,old);return old}
function fcUpdateRemote(msg){if(!msg||msg.id===fcProfile.id)return;const r=fcCreateRemoteAvatar(msg.id,msg.nick);r.x=Number(msg.x)||0;r.y=Number(msg.y)||0;r.z=Number(msg.z)||0;r.yaw=Number(msg.yaw)||0;r.last=performance.now();r.group.position.set(r.x,r.y,r.z);r.group.rotation.y=r.yaw}
function fcRemoveRemotes(){for(const r of fcNetRemotePlayers.values()){scene.remove(r.group);r.group.traverse(o=>{if(o.geometry)o.geometry.dispose();if(o.material){if(Array.isArray(o.material))o.material.forEach(m=>m.dispose());else o.material.dispose()}})}fcNetRemotePlayers.clear()}
function fcSnapshot(){saveActiveWorld();return{seed:worldSeed,edits:{...chunkEdits},name:(readWorlds().find(w=>w.id===activeWorldId)||{}).name||'Mundo compartilhado',mode:creative?'creative':'survival',alwaysDay:!!worldAlwaysDay,tod,player:{x:P.x,y:P.y,z:P.z,yaw:P.yaw,pitch:P.pitch},host:{id:fcProfile.id,nick:fcProfile.nick}}}
function fcSendSnapshot(conn){const raw=JSON.stringify(fcSnapshot()),size=10000,total=Math.ceil(raw.length/size),sid=Date.now().toString(36)+Math.random().toString(36).slice(2,6);fcNetSend(conn,{type:'snap-start',sid,total});for(let i=0;i<total;i++)fcNetSend(conn,{type:'snap-part',sid,index:i,data:raw.slice(i*size,(i+1)*size)});fcNetSend(conn,{type:'snap-end',sid})}
function fcApplySnapshot(snap){if(!snap||!Number.isFinite(Number(snap.seed))||!snap.edits||typeof snap.edits!=='object')throw new Error('Dados do mundo inválidos.');fcNetApplying=true;try{const w={id:'fc-mp-'+Date.now().toString(36)+Math.random().toString(36).slice(2,5),name:(snap.name||'Mundo compartilhado')+' (Multiplayer)',mode:snap.mode==='creative'?'creative':'survival',alwaysDay:!!snap.alwaysDay,infinite:true,seed:Number(snap.seed)>>>0,edits:snap.edits,blocks:[],inventory:[],hot:[],hotN:[],bag:[],selected:1,player:null,placed:0,hunger:20,hungerElapsed:0,created:Date.now(),updated:Date.now()};const list=readWorlds();list.push(w);writeWorlds(list);activeWorldId=w.id;worldAlwaysDay=w.alwaysDay;Object.assign(P,{x:Number(snap.player?.x)||0,y:(Number(snap.player?.y)||30)+.1,z:(Number(snap.player?.z)||0)+2,yaw:Number(snap.player?.yaw)||0,pitch:Number(snap.player?.pitch)||0,vx:0,vy:0,vz:0,ground:false});enableInfiniteWorld(w.seed,w.edits,null);restoreSavedInventory(w);creative=false;flying=false;invSave=null;rebuild();pick(1);setCreative(w.mode==='creative');tod=Number.isFinite(Number(snap.tod))?Number(snap.tod):.2;showHunger();}finally{fcNetApplying=false}startWorldSession();fcSetNetState('Conectado ao mundo de '+(snap.host?.nick||'amigo')+'.')}
function fcHandleMessage(conn,msg){if(!msg||typeof msg!=='object')return;if(msg.type==='snap-start'){conn._fcSnap={sid:msg.sid,total:msg.total,parts:[]};return}if(msg.type==='snap-part'&&conn._fcSnap&&conn._fcSnap.sid===msg.sid){conn._fcSnap.parts[msg.index]=msg.data;return}if(msg.type==='snap-end'&&conn._fcSnap&&conn._fcSnap.sid===msg.sid){try{const snap=JSON.parse(conn._fcSnap.parts.join(''));conn._fcSnap=null;fcApplySnapshot(snap);if(!fcNetIsHost){fcNetPeer._fcHostConn=conn;fcNetSend(conn,{type:'hello',id:fcProfile.id,nick:fcProfile.nick})}}catch(e){fcSetNetState('Não foi possível carregar o mundo recebido: '+e.message)}return}if(msg.type==='player'){fcUpdateRemote(msg);if(fcNetIsHost)fcNetBroadcast(msg,conn);return}if(msg.type==='block'){fcNetApplying=true;try{set(msg.x,msg.y,msg.z,msg.v)}finally{fcNetApplying=false}if(fcNetIsHost)fcNetBroadcast(msg,conn);return}if(msg.type==='hello'){conn._fcPlayerId=msg.id;conn._fcNick=msg.nick||'Jogador';if(fcNetIsHost){fcNetSend(conn,{type:'player',id:fcProfile.id,nick:fcProfile.nick,x:P.x,y:P.y,z:P.z,yaw:P.yaw});for(const [id,r] of fcNetRemotePlayers)fcNetSend(conn,{type:'player',id,nick:'Jogador',x:r.x,y:r.y,z:r.z,yaw:r.yaw})}return}if(msg.type==='time'&&!fcNetIsHost){if(Number.isFinite(Number(msg.tod)))tod=Number(msg.tod);if(typeof msg.day==='boolean')worldAlwaysDay=msg.day}}
function fcRegisterConnection(conn){conn.on('open',()=>{fcNetConnections.set(conn.peer,conn);fcRenderFriends();if(fcNetIsHost){fcSendSnapshot(conn);fcNetBroadcast({type:'player',id:fcProfile.id,nick:fcProfile.nick,x:P.x,y:P.y,z:P.z,yaw:P.yaw},conn);fcSetNetState('Sala ativa. Compartilhe seu ID: '+fcProfile.id)}else{fcNetPeer._fcHostConn=conn;fcSetNetState('Conectado ao servidor da sala. Recebendo o mundo...')}});conn.on('data',msg=>fcHandleMessage(conn,msg));conn.on('close',()=>{fcNetConnections.delete(conn.peer);fcSetNetState('Um jogador saiu da sala.');});conn.on('error',e=>fcSetNetState('Erro na conexão: '+(e?.type||e?.message||'desconhecido')))}
async function fcNetStartHost(){if(fcNetReady&&fcNetIsHost){fcSetNetState('Sua sala já está aberta. ID da sala: '+fcProfile.id);return}if(!activeWorldId){fcRoomNotice('Escolha um mundo salvo para hospedar.');return}fcRoomNotice('Conectando ao serviço de salas...');const ok=await fcLoadPeerLibrary();if(!ok){fcRoomNotice('Não foi possível carregar PeerJS. Verifique a internet e tente novamente.');return}if(fcNetPeer){try{fcNetPeer.destroy()}catch(e){}}fcNetConnections.clear();fcRemoveRemotes();fcNetIsHost=true;fcNetReady=false;fcNetRoomId=fcProfile.id;try{const peer=new Peer(fcPeerId(fcProfile.id),{debug:1});fcNetPeer=peer;peer.on('open',()=>{fcNetReady=true;fcSetNetState('Sala criada! ID da sala: '+fcProfile.id+'. Deixe este navegador aberto.');startWorldSession()});peer.on('connection',conn=>fcRegisterConnection(conn));peer.on('error',e=>{fcNetReady=false;fcSetNetState('Não foi possível criar a sala: '+(e?.type==='unavailable-id'?'seu ID já está em uso':(e?.type||e?.message||'erro de rede')))});peer.on('disconnected',()=>fcSetNetState('Conexão com o serviço de salas perdida.'))}catch(e){fcSetNetState('Falha ao iniciar sala: '+e.message)}}
async function fcJoinRoom(){const room=fcNormalizeId(document.getElementById('fcRoomInput')?.value);if(!fcValidId(room)){fcRoomNotice('Digite um ID válido no formato FC-8492-XK.');return}if(room===fcProfile.id){fcRoomNotice('Você não pode entrar na própria sala.');return}fcRoomNotice('Procurando sala '+room+'...');const ok=await fcLoadPeerLibrary();if(!ok){fcRoomNotice('Não foi possível carregar PeerJS. Verifique sua internet.');return}if(fcNetPeer){try{fcNetPeer.destroy()}catch(e){}}fcNetConnections.clear();fcRemoveRemotes();fcNetIsHost=false;fcNetReady=false;try{const peer=new Peer(undefined,{debug:1});fcNetPeer=peer;peer.on('open',()=>{const conn=peer.connect(fcPeerId(room),{reliable:true});fcRegisterConnection(conn);conn.on('open',()=>{fcNetReady=true;fcNetRoomId=room;fcNetSend(conn,{type:'hello',id:fcProfile.id,nick:fcProfile.nick})})});peer.on('error',e=>{fcNetReady=false;fcSetNetState('Não foi possível entrar: '+(e?.type==='peer-unavailable'?'sala não encontrada ou anfitrião desconectado':(e?.type||e?.message||'erro de rede')))});}catch(e){fcSetNetState('Falha ao entrar na sala: '+e.message)}}
function fcNetTick(dt){if(!fcNetReady)return;const now=performance.now();if(now-fcNetLastSend>100){fcNetLastSend=now;const msg={type:'player',id:fcProfile.id,nick:fcProfile.nick,x:P.x,y:P.y,z:P.z,yaw:P.yaw,pitch:P.pitch};if(fcNetIsHost)fcNetBroadcast(msg);else if(fcNetPeer?._fcHostConn)fcNetSend(fcNetPeer._fcHostConn,msg);if(fcNetIsHost&&Math.floor(now/1000)!==fcNetTick._sec){fcNetTick._sec=Math.floor(now/1000);fcNetBroadcast({type:'time',tod,day:worldAlwaysDay})}}for(const [id,r] of fcNetRemotePlayers){if(now-r.last>12000){scene.remove(r.group);fcNetRemotePlayers.delete(id)}}}
function fcOpenFriendsFromPause(){const ps=document.getElementById('pauseScreen');if(ps)ps.style.display='none';menu.style.display='none';document.getElementById('worldScreen').style.display='block';showWorldTab('friends');fcRenderProfile()}
document.getElementById('pauseFriends')?.addEventListener('click',fcOpenFriendsFromPause);
document.getElementById('fcNick')?.addEventListener('change',e=>{fcProfile.nick=String(e.target.value||'Jogador').trim().slice(0,20)||'Jogador';fcSaveProfile();fcNotice('Apelido salvo.')});
document.getElementById('fcCopyId')?.addEventListener('click',()=>{const done=()=>fcNotice('ID copiado: '+fcProfile.id);if(navigator.clipboard?.writeText)navigator.clipboard.writeText(fcProfile.id).then(done).catch(()=>{fcNotice('Não foi possível copiar automaticamente. ID: '+fcProfile.id)});else fcNotice('ID: '+fcProfile.id+' (selecione e copie)')});
document.getElementById('fcAddFriend')?.addEventListener('click',()=>{const id=fcNormalizeId(document.getElementById('fcFriendInput').value);if(!id){fcNotice('Digite o ID do seu amigo.');return}if(!fcValidId(id)){fcNotice('ID inválido. Use o formato FC-8492-XK.');return}if(id===fcProfile.id){fcNotice('Esse é o seu próprio ID.');return}const list=fcReadFriends();if(list.some(f=>f.id===id)){fcNotice('Esse amigo já está na sua lista.');return}list.push({id,nick:'Amigo'});if(fcSaveFriends(list)){document.getElementById('fcFriendInput').value='';fcNotice('Amigo adicionado!');fcRenderFriends()}});
document.getElementById('fcCreateRoom')?.addEventListener('click',()=>{const selected=document.getElementById('fcHostWorld').value;if(!selected){fcRoomNotice('Crie ou selecione um mundo primeiro na aba MUNDOS.');return}if(activeWorldId===selected&&(playing||paused)){fcNetStartHost();return}fcRoomNotice('Carregando o mundo escolhido...');loadSavedWorld(selected);setTimeout(()=>fcNetStartHost(),500)});
document.getElementById('fcJoinRoom')?.addEventListener('click',fcJoinRoom);
document.getElementById('fcRoomInput')?.addEventListener('keydown',e=>{if(e.key==='Enter')fcJoinRoom()});
document.getElementById('wmTabFriends')?.addEventListener('click',fcRenderProfile);


// ===== FAKE_CRAFT_MATERIALS_V1: materiais, forno, barro e arbustos =====
(function(){
 const addType=(id,n,c)=>{TYPES[id]={n,c:[c]};};
 const tex=(fn)=>mkTex(fn);
 const roughStone=tex((x,y)=>{
  const u=x/TS,v=y/TS,noise=nf(x,y,301),vein=Math.pow(Math.max(0,Math.sin((u*2.4+v*1.7+nf(x,y,302)*.12)*Math.PI*2)),18);
  const crack=Math.pow(Math.max(0,Math.sin((u*5.3-v*3.1+nf(x,y,303)*.08)*Math.PI*2)),28);
  const k=.78+noise*.36-vein*.18-crack*.13;
  return [Math.max(0,Math.min(255,137*k+vein*20)),Math.max(0,Math.min(255,135*k+vein*15)),Math.max(0,Math.min(255,124*k+vein*7))];
 });
 const cobble=tex((x,y)=>{
  const cell=19,ix=Math.floor(x/cell),iy=Math.floor(y/cell);let best=99,seed=0;
  for(let oy=-1;oy<=1;oy++)for(let ox=-1;ox<=1;ox++){const ax=ix+ox,ay=iy+oy,cx=(ax+.5+(hs(ax,ay,310)-.5)*.42)*cell,cy=(ay+.5+(hs(ax,ay,311)-.5)*.42)*cell,d=Math.hypot(x-cx,y-cy);if(d<best){best=d;seed=hs(ax,ay,312)}}
  const mortar=best>cell*.39,k=.7+nf(x,y,313)*.38+(seed-.5)*.16;
  return mortar?[68,65,59]:[Math.min(255,137*k),Math.min(255,134*k),Math.min(255,123*k)];
 });
 const brick=tex((x,y)=>{
  const row=Math.floor(y/32),shift=row%2?16:0,bx=(x+shift)%64,edge=(y%32<3||bx<3)?-48:0;
  const crack=hs(Math.floor(x/9),Math.floor(y/11),320)>.975? -42:0;
  const grain=nf(x,y,321)*.28,k=.83+grain;
  return [166*k+edge+crack,91*k+edge+crack,67*k+edge+crack];
 });
 const mud=tex((x,y)=>{const k=.72+nf(x,y,330)*.48,cr=Math.sin(x*.14+nf(x,y,331)*2)*Math.sin(y*.13+nf(x,y,332)*2);return[91*k+cr*13,65*k+cr*9,43*k+cr*5]});
 const clay=tex((x,y)=>{const k=.8+nf(x,y,340)*.36,cr=Math.sin(x*.11+y*.08+nf(x,y,341)*2);return[164*k+cr*8,111*k+cr*6,75*k+cr*4]});
 const glass=tex((x,y)=>{const edge=(x<5||y<5||x>122||y>122)?1:0,streak=Math.pow(Math.max(0,Math.sin((x+y*.25)*.13)),18);return[190+edge*38+streak*38,218+edge*30+streak*35,226+edge*25+streak*28]});
 const frosted=tex((x,y)=>{const k=nf(x,y,350)*22;return[190+k,207+k,210+k]});
 const coal=tex((x,y)=>{const k=.45+nf(x,y,360)*.65;return[36*k,37*k,39*k]});
 const furnace=tex((x,y)=>{const band=(y>72&&y<112&&x>28&&x<100)?1:0,glow=band*(.5+Math.sin(x*.22+y*.13)*.18);const k=.65+nf(x,y,370)*.38;return[83*k+glow*150,79*k+glow*62,72*k+glow*12]});
 const bush=(base,fruit)=>tex((x,y)=>{const leaf=nf(x,y,base),berry=Math.sin(x*.27+nf(x,y,base+1)*2)*Math.sin(y*.25+nf(x,y,base+2)*2)>.48;return berry?[fruit[0],fruit[1],fruit[2],255]:[28+leaf*38,86+leaf*76,25+leaf*32,leaf<.22?0:255]});
 addType(18,"Lama",0x66503a);addType(19,"Barro molhado",0xa46f4b);
 TYPES[20]=null;
 addType(21,"Vidro",0xb9dce5);addType(22,"Vidro fosco",0xc5d2d2);
 addType(23,"Carvão",0x292a2c);addType(24,"Fornalha a carvão",0x55514a);
 addType(25,"Vidro quente",0xff9a42);addType(26,"Arbusto Uvinha",0x397b39);
 addType(27,"Arbusto Limol",0x477d35);addType(28,"Arbusto Azulim",0x397b43);
 addType(29,"Uvinha",0x633c91);addType(30,"Limol",0xe4c82f);addType(31,"Azulim",0x344d9d);
 addType(32,"Tijolo cru",0xb17b5a);addType(33,"Barro seco",0xa66f4d);
 addType(34,"Minério de carvão",0x333333);
 faceMats[3]=R(fcMat(roughStone));faceMats[13]=R(fcMat(cobble));faceMats[6]=R(fcMat(brick));
 faceMats[18]=R(fcMat(mud));faceMats[19]=R(fcMat(clay));faceMats[21]=R(new THREE.MeshPhysicalMaterial({map:glass,transparent:true,opacity:.76,roughness:.14,metalness:0,depthWrite:false,side:THREE.DoubleSide}));
 faceMats[22]=R(new THREE.MeshPhysicalMaterial({map:frosted,transparent:true,opacity:.88,roughness:.38,depthWrite:false,side:THREE.DoubleSide}));
 faceMats[23]=R(fcMat(coal));faceMats[24]=R(fcMat(furnace));faceMats[25]=R(fcMat(glass));
 faceMats[26]=R(new THREE.MeshLambertMaterial({map:bush(380,[104,45,146]),transparent:true,alphaTest:.38}));
 faceMats[27]=R(new THREE.MeshLambertMaterial({map:bush(390,[231,190,34]),transparent:true,alphaTest:.38}));
 faceMats[28]=R(new THREE.MeshLambertMaterial({map:bush(400,[48,75,170]),transparent:true,alphaTest:.38}));
 faceMats[29]=faceMats[26];faceMats[30]=faceMats[27];faceMats[31]=faceMats[28];
 faceMats[32]=R(fcMat(brick));faceMats[33]=R(fcMat(clay));faceMats[34]=R(fcMat(coal));
 // Texturas fotográficas reais enviadas pelo usuário: atlas com 15 recortes.
 const photoBushMats={
  26:new THREE.MeshStandardMaterial({transparent:true,alphaTest:.08,side:THREE.DoubleSide,depthWrite:false,roughness:1}),
  27:new THREE.MeshStandardMaterial({transparent:true,alphaTest:.08,side:THREE.DoubleSide,depthWrite:false,roughness:1}),
  28:new THREE.MeshStandardMaterial({transparent:true,alphaTest:.08,side:THREE.DoubleSide,depthWrite:false,roughness:1})
 };
 const photoAtlasLoader=new THREE.TextureLoader();
 photoAtlasLoader.load('assets/textures/fakecraft-photo-atlas.webp',atlas=>{
  atlas.encoding=THREE.sRGBEncoding;atlas.magFilter=THREE.LinearFilter;atlas.minFilter=THREE.LinearMipmapLinearFilter;atlas.generateMipmaps=true;atlas.anisotropy=Math.min(8,ren.capabilities.getMaxAnisotropy());
  const tile=n=>{const t=atlas.clone();t.wrapS=t.wrapT=THREE.ClampToEdgeWrapping;t.repeat.set(.25,.25);t.offset.set((n%4)*.25,1-(Math.floor(n/4)+1)*.25);t.needsUpdate=true;return t};
  const mat=(n,opts={})=>new THREE.MeshStandardMaterial({map:tile(n),roughness:opts.roughness??.96,metalness:0,color:0xffffff});
  const block=(id,side,top)=>{const a=mat(side),b=mat(top);faceMats[id]=[a,a,b,b,a,a]};
  block(3,0,1);block(13,2,3);block(6,4,5);block(18,6,6);block(19,7,7);block(32,4,5);block(33,7,7);
  const clearGlass=new THREE.MeshPhysicalMaterial({map:tile(8),color:0xe8f7f8,transparent:true,opacity:1,roughness:.12,metalness:.02,depthWrite:false,side:THREE.DoubleSide});
  const frostGlass=new THREE.MeshPhysicalMaterial({map:tile(9),color:0xe5eeee,transparent:true,opacity:1,roughness:.42,metalness:0,depthWrite:false,side:THREE.DoubleSide});
  faceMats[21]=[clearGlass,clearGlass,clearGlass,clearGlass,clearGlass,clearGlass];faceMats[22]=[frostGlass,frostGlass,frostGlass,frostGlass,frostGlass,frostGlass];
  photoBushMats[26].map=tile(11);photoBushMats[27].map=tile(14);photoBushMats[28].map=tile(12);
  photoBushMats[26].needsUpdate=photoBushMats[27].needsUpdate=photoBushMats[28].needsUpdate=true;
  faceMats[26]=[photoBushMats[26],photoBushMats[26],photoBushMats[26],photoBushMats[26],photoBushMats[26],photoBushMats[26]];
  faceMats[27]=[photoBushMats[27],photoBushMats[27],photoBushMats[27],photoBushMats[27],photoBushMats[27],photoBushMats[27]];
  faceMats[28]=[photoBushMats[28],photoBushMats[28],photoBushMats[28],photoBushMats[28],photoBushMats[28],photoBushMats[28]];
  // Atualiza também as malhas que já foram construídas antes do carregamento assíncrono das fotos.
  for(const k in meshes){const id=Number(k);if(meshes[k]&&faceMats[id])meshes[k].material=faceMats[id]}
  const photoChunkMaterials=faceMats.slice(1).flat();
  for(const mesh of chunkMeshes.values())mesh.material=photoChunkMaterials;

 },undefined,err=>console.warn('Fake Craft: não foi possível carregar o atlas fotográfico',err));

 const oldIcon=icon;
 // Os novos itens usam as mesmas texturas 3D nos ícones e na hotbar.
 const recipe=(name,size,shape,out,qty,need)=>FC_CRAFT_RECIPES.push({name,size,shape,out,qty,need});
 recipe("Bloco de barro",2,[18,18,18,18],19,1,{18:4});
 recipe("Tijolo cru",3,[18,18,0,19,19,0,0,0,0],32,1,{18:2,19:2});
 recipe("Vidro",3,[25,25,25,25,0,25,0,0,0],21,6,{25:6});
 recipe("Vidro fosco",3,[21,21,21,0,21,0,0,0,0],22,6,{21:5});
 recipe("Fornalha a carvão",3,[13,13,13,13,0,13,13,13,13],24,1,{13:8});
 // Carvão é um combustível/ingrediente obtido de minério escuro no subsolo.
 const coalSnd=SND[23]||[180,"lowpass"];SND[23]=coalSnd;SND[24]=[90,"lowpass"];
 // Camadas extras: veios de carvão, arbustos frutíferos e lama nas margens úmidas.
 const originalMakeChunkData=makeChunkData;
 // A geração é enriquecida no próprio array do chunk para continuar determinística.
 const plantSeed=(x,z,s)=>hash2(x,z,worldSeed+s);
 const plantPatch=(cx,cz)=>{
  const data=ensureChunk(cx,cz);
  for(let lx=2;lx<CH-2;lx++)for(let lz=2;lz<CH-2;lz++){
   const gx=cx*CH+lx,gz=cz*CH+lz,h=terrainHeight(gx,gz),surface=data[chunkIndex(lx,h, lz)];
   if(h>WL+2&&surface===1&&plantSeed(gx,gz,7701)<.0032&&data[chunkIndex(lx,h+1,lz)]===0){
    const roll=plantSeed(gx,gz,7702),id=roll<.34?26:roll<.67?27:28;
    data[chunkIndex(lx,h+1,lz)]=id;
   }
   if(h<=WL+2&&h>WL-3&&surface===7)data[chunkIndex(lx,h,lz)]=18;
   // Veios pequenos de carvão abaixo da camada superficial.
   for(let y=2;y<Math.min(h-3,WL+2);y++)if(data[chunkIndex(lx,y,lz)]===3&&plantSeed(gx+y*13,gz,7703)<.00055){data[chunkIndex(lx,y,lz)]=34;break}
  }
 };
 const originalEnsureChunk=ensureChunk;
 const originalEnableInfiniteWorld=enableInfiniteWorld;
 enableInfiniteWorld=function(...args){patchedChunks.clear();return originalEnableInfiniteWorld(...args)};
 // Só aplica o complemento uma vez por chunk; evita recursão na criação do próprio chunk.
 const patchedChunks=new Set();
 ensureChunk=function(cx,cz){const d=originalEnsureChunk(cx,cz),k=ck(cx,cz);if(!patchedChunks.has(k)){patchedChunks.add(k);plantPatch(cx,cz);chunkData.set(k,d)}return d};
 // Arbustos 3D: tronco, galhos, folhas, frutos e flores; os blocos antigos viram suporte no solo.
 const plantVisuals=new Map(),bushLeafGeo=new THREE.IcosahedronGeometry(.23,1),bushFruitGeo=new THREE.SphereGeometry(.075,9,7),bushFlowerGeo=new THREE.SphereGeometry(.045,7,6);
 const bushTrunkMat=new THREE.MeshStandardMaterial({color:0x67452a,roughness:1}),bushLeafMats=[new THREE.MeshStandardMaterial({color:0x285c2d,roughness:1}),new THREE.MeshStandardMaterial({color:0x397b39,roughness:1}),new THREE.MeshStandardMaterial({color:0x4d8d43,roughness:1})],bushFlowerMat=new THREE.MeshStandardMaterial({color:0xffe8a1}),bushFlowerCore=new THREE.MeshStandardMaterial({color:0xf0a52b});
 const bushFruitMats={26:new THREE.MeshStandardMaterial({color:0x71359c,roughness:.35}),27:new THREE.MeshStandardMaterial({color:0xe8c52d,roughness:.35}),28:new THREE.MeshStandardMaterial({color:0x3156aa,roughness:.35})};
 const bushRod=(parent,a,b,r,mat)=>{const A=new THREE.Vector3(...a),B=new THREE.Vector3(...b),d=B.clone().sub(A),m=new THREE.Mesh(new THREE.CylinderGeometry(r*.65,r,d.length(),6),mat);m.position.copy(A.add(B).multiplyScalar(.5));m.quaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),d.normalize());parent.add(m);return m};
 function makeBushVisual(x,y,z,type){
  const root=new THREE.Group(),sway=new THREE.Group();root.position.set(x+.5,y,z+.5);root.add(sway);
  bushRod(root,[0,.04,0],[0,.48,0],.065,bushTrunkMat);
  bushRod(root,[0,.28,0],[-.25,.56,.05],.035,bushTrunkMat);bushRod(root,[0,.32,0],[.22,.63,-.08],.032,bushTrunkMat);bushRod(root,[0,.35,0],[.02,.72,.18],.03,bushTrunkMat);
  const clusters=[[-.25,.58,.05],[-.05,.72,.12],[.22,.65,-.08],[.05,.88,-.02],[-.28,.82,-.04],[.27,.86,.1],[0,.58,-.2]];
  clusters.forEach((p,i)=>{const leaf=new THREE.Mesh(new THREE.PlaneGeometry(.88,.82),photoBushMats[type]||bushLeafMats[i%3]);leaf.position.set(...p);leaf.scale.set(1.05,.95,1);leaf.rotation.y=(i%2)*Math.PI/2;sway.add(leaf);if(i%2===0){const cross=new THREE.Mesh(new THREE.PlaneGeometry(.78,.76),photoBushMats[type]||bushLeafMats[(i+1)%3]);cross.position.set(p[0],p[1],p[2]);cross.rotation.y=Math.PI/2;sway.add(cross)}});
  const fruits=type===26?[[-.28,.45,.12],[-.16,.51,.19],[.22,.52,-.12],[.28,.62,-.04],[.02,.67,.2]]:type===27?[[-.25,.52,.1],[-.14,.62,.18],[.2,.52,-.1],[.28,.7,.02],[0,.82,.12]]:[[-.25,.55,.1],[-.12,.64,.17],[.2,.54,-.1],[.28,.7,.02],[0,.82,.12]];
  fruits.forEach(p=>{const f=new THREE.Mesh(bushFruitGeo,bushFruitMats[type]);f.position.set(...p);sway.add(f)});
  for(let i=0;i<3;i++){const f=new THREE.Group();f.position.set((i-1)*.18,.82,(i%2)*.13-.06);for(let j=0;j<4;j++){const petal=new THREE.Mesh(bushFlowerGeo,bushFlowerMat);petal.position.set(Math.cos(j*Math.PI/2)*.055,0,Math.sin(j*Math.PI/2)*.055);petal.scale.set(1,.55,1);f.add(petal)}const center=new THREE.Mesh(bushFlowerGeo,bushFlowerCore);center.scale.set(.55,.55,.55);f.add(center);sway.add(f)}
  root.userData.sway=sway;root.userData.phase=(x*13+z*7)%6.28;scene.add(root);return root;
 }
 function syncBushVisuals(){
  if(!playing)return;const px=Math.floor(P.x),pz=Math.floor(P.z),py=Math.floor(P.y),r=14,y0=Math.max(1,py-9),y1=Math.min(H-1,py+8);
  for(let x=px-r;x<=px+r;x++)for(let z=pz-r;z<=pz+r;z++)for(let y=y0;y<=y1;y++){const t=get(x,y,z);if(t===26||t===27||t===28){const k=x+","+y+","+z;if(!plantVisuals.has(k))plantVisuals.set(k,makeBushVisual(x,y,z,t))}}
  for(const [k,g] of plantVisuals){const [x,y,z]=k.split(",").map(Number);const loaded=!infiniteWorld||chunkData.has(ck(floorChunk(x),floorChunk(z)));const current=loaded?get(x,y,z):0;if(Math.abs(x-px)>r+3||Math.abs(z-pz)>r+3||current<26||current>28){scene.remove(g);g.traverse(o=>{if(o.geometry&&o.geometry!==bushLeafGeo&&o.geometry!==bushFruitGeo&&o.geometry!==bushFlowerGeo)o.geometry.dispose()});plantVisuals.delete(k)}}
 }
 setInterval(syncBushVisuals,1100);
 // Mantém o método público de textura do mapa apontando para as texturas novas.
 const originalMapTexture=fcMapTextureImage;
 window.__fcMaterials={stone:roughStone,cobble,brick,mud,clay,glass,frosted};
 // Sistema de forno simples: pressione F perto de uma fornalha colocada.
 let furnacePanel=null,furnaceBusy=false,furnaceTime=0,furnaceProduct=25,furnaceJobLabel="Vidro quente",wetClay=new Map(),scan=0;
 function showFurnace(){
  if(furnacePanel)return;
  furnacePanel=document.createElement("div");furnacePanel.id="fcFurnacePanel";
  furnacePanel.style.cssText="position:fixed;z-index:10020;left:50%;top:50%;transform:translate(-50%,-50%);width:min(390px,92vw);padding:18px;background:linear-gradient(145deg,#302b27,#171513);color:#fff;border:3px solid #8f765b;border-radius:12px;box-shadow:0 12px 50px #000b;font:14px Arial";
  furnacePanel.innerHTML='<h2 style="margin:0 0 10px">🔥 Fornalha a carvão</h2><p>Use 1 carvão como combustível para cada material.</p><div style="display:flex;gap:8px;align-items:center;flex-wrap:wrap;margin:12px 0"><span>🏖️ Areia</span><b id="fcFurnSand">'+fcCraftCount(7)+'</b><span>🪨 Carvão</span><b id="fcFurnCoal">'+fcCraftCount(23)+'</b></div><div style="display:grid;grid-template-columns:1fr;gap:7px"><button id="fcFurnStart" style="padding:10px;background:#c87936;color:white;border:0;border-radius:6px">Derreter areia → vidro quente</button><button id="fcFurnBrick" style="padding:10px;background:#98543b;color:white;border:0;border-radius:6px">Queimar tijolo cru → tijolo</button><button id="fcFurnClay" style="padding:10px;background:#9b765c;color:white;border:0;border-radius:6px">Secar barro molhado → barro seco</button></div><p id="fcFurnStatus" style="min-height:20px">A fornalha está apagada. Escolha o material.</p><button id="fcFurnClose" style="padding:8px 14px">Fechar</button>';
  document.body.appendChild(furnacePanel);
  furnacePanel.querySelector("#fcFurnClose").onclick=closeFurnace;
  const begin=(input,output,seconds,label)=>{
   if(furnaceBusy)return;
   if(fcCraftCount(input)<1||fcCraftCount(23)<1){furnacePanel.querySelector("#fcFurnStatus").textContent="Faltam o material ou 1 carvão.";say("Precisa de 1 material e 1 carvão.");return}
   if(!fcCraftTake(input,1)||!fcCraftTake(23,1)){furnacePanel.querySelector("#fcFurnStatus").textContent="Não foi possível retirar os itens.";return}
   furnaceProduct=output;furnaceJobLabel=label;furnaceBusy=true;furnaceTime=seconds;
   furnacePanel.querySelector("#fcFurnStatus").textContent="🔥 "+label+"... aguarde "+seconds+" segundos.";
   for(const id of ["#fcFurnStart","#fcFurnBrick","#fcFurnClay"])furnacePanel.querySelector(id).disabled=true;
   furnacePanel.querySelector("#fcFurnSand").textContent=fcCraftCount(7);furnacePanel.querySelector("#fcFurnCoal").textContent=fcCraftCount(23);refreshHud();if(invOpen)drawInv();
  };
  furnacePanel.querySelector("#fcFurnStart").onclick=()=>begin(7,25,4,"Derretendo areia");
  furnacePanel.querySelector("#fcFurnBrick").onclick=()=>begin(32,6,5,"Queimando tijolo cru");
  furnacePanel.querySelector("#fcFurnClay").onclick=()=>begin(19,33,3,"Secando barro molhado");
 }
 function closeFurnace(){if(furnaceBusy){say("A fornalha continua trabalhando.");return}furnacePanel?.remove();furnacePanel=null}
 function nearFurnace(){
  const dx=Math.sin(P.yaw),dz=-Math.cos(P.yaw);
  for(let d=.7;d<3.3;d+=.25){const x=Math.floor(P.x+dx*d),z=Math.floor(P.z+dz*d),y=Math.floor(P.y);
   for(let oy=-1;oy<=1;oy++)if(get(x,y+oy,z)===24)return true;
  }return false;
 }
 addEventListener("keydown",e=>{if(e.code==="KeyF"&&!e.repeat&&playing&&!paused&&!invOpen&&nearFurnace()){e.preventDefault();showFurnace()}});
 function tick(dt){
  if(furnaceBusy){furnaceTime-=dt;drawFurnaceFrame(true,performance.now()*.012);if(furnaceTime<=0){furnaceBusy=false;drawFurnaceFrame(false,0);addToInventory(furnaceProduct,1);if(furnacePanel){furnacePanel.querySelector("#fcFurnStatus").textContent=furnaceJobLabel+" concluído! Item adicionado ao inventário.";for(const id of ["#fcFurnStart","#fcFurnBrick","#fcFurnClay"])furnacePanel.querySelector(id).disabled=false;furnacePanel.querySelector("#fcFurnSand").textContent=fcCraftCount(7);furnacePanel.querySelector("#fcFurnCoal").textContent=fcCraftCount(23)}refreshHud();if(invOpen)drawInv();say(furnaceJobLabel+" concluído!")} }
  const plantNow=performance.now()*.001;for(const g of plantVisuals.values()){const sw=g.userData.sway;sw.rotation.z=Math.sin(plantNow*1.7+g.userData.phase)*.045;sw.rotation.x=Math.cos(plantNow*1.3+g.userData.phase)*.025;}scan-=dt;if(scan<=0){scan=.45;const px=Math.floor(P.x),pz=Math.floor(P.z),py=Math.floor(P.y),r=12;
   for(let x=px-r;x<=px+r;x++)for(let z=pz-r;z<=pz+r;z++)for(let y=Math.max(0,py-8);y<Math.min(H,py+8);y++){
    if(get(x,y,z)!==19)continue;const k=x+","+y+","+z;if(!wetClay.has(k))wetClay.set(k,performance.now());
    if(performance.now()-wetClay.get(k)>=5000){set(x,y,z,33);wetClay.delete(k)}
   }
   for(const k of wetClay.keys()){const a=k.split(",").map(Number);if(Math.hypot(a[0]-px,a[2]-pz)>18)wetClay.delete(k)}
  }
 }
 const fireCanvas=furnace.image,fireCtx=fireCanvas&&fireCanvas.getContext?fireCanvas.getContext("2d"):null;
 function drawFurnaceFrame(active,phase){
  if(!fireCtx)return;
  const c=fireCtx;c.clearRect(0,0,128,128);c.fillStyle="#514b43";c.fillRect(0,0,128,128);
  for(let y=0;y<128;y+=22){const off=(Math.floor(y/22)%2)*11;for(let x=-off;x<128;x+=22){c.fillStyle=(Math.floor(x/22+y/22)%3===0)?"#82796c":"#6d665c";c.fillRect(x+1,y+1,20,20);c.fillStyle="#a69a86";c.fillRect(x+3,y+3,14,2)}}
  c.fillStyle="#29241f";c.fillRect(23,55,82,62);c.fillStyle="#171412";c.fillRect(29,61,70,49);
  c.fillStyle="#3b3027";c.fillRect(34,99,60,9);
  for(let i=0;i<7;i++){c.fillStyle=i%2?"#3e3a35":"#211f1c";c.beginPath();c.arc(39+i*8,101+(i%3)*2,4,0,Math.PI*2);c.fill()}
  if(active){const f=Math.sin(phase)*4;c.fillStyle="#e34b13";c.beginPath();c.moveTo(37,99);c.quadraticCurveTo(29,78,47+f,66);c.quadraticCurveTo(48,84,59,75);c.quadraticCurveTo(67,58,73-f,66);c.quadraticCurveTo(89,82,91,99);c.fill();c.fillStyle="#ffb52e";c.beginPath();c.moveTo(49,99);c.quadraticCurveTo(43,84,59+f,76);c.quadraticCurveTo(67,89,77,99);c.fill();c.fillStyle="#fff0a0";c.fillRect(59,91,5,5)}
  else{c.fillStyle="#d85b20";c.globalAlpha=.7;c.fillRect(45,99,8,3);c.fillRect(72,100,7,2);c.globalAlpha=1}
  c.strokeStyle="#b5a58b";c.lineWidth=4;c.strokeRect(23,55,82,62);c.strokeStyle="#312b25";c.lineWidth=2;c.strokeRect(28,60,72,52);
  furnace.needsUpdate=true;
 }
 drawFurnaceFrame(false,0);
 const oldUpdateLiveMap=updateLiveMap;
 const loopScript=document.querySelector('script[src="js/game.js"]');
 // Exportação de diagnóstico para testes sem alterar a API do restante do jogo.
 window.__fcMaterialSystems={version:1,nearFurnace,openFurnace:showFurnace,closeFurnace,tick};
 const loopMarker="updateLiveMap(dt);updateChunkStreaming();";
 // O loop é alterado uma vez para avançar o forno e secar barro no tempo.
 if(typeof window.__fcInjectMaterialTick==="undefined"){
  window.__fcInjectMaterialTick=true;
  const source=document.currentScript;
 }
 // O tick é chamado por um intervalo leve, apenas enquanto a partida está ativa.
 setInterval(()=>{if(playing&&!paused)tick(.1)},100);
})();

})();
