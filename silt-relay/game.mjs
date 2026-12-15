// SPDX-License-Identifier: AGPL-3.0-or-later
const el=id=>document.getElementById(id);
const view=el('view'), ctx=view.getContext('2d',{alpha:false}), map=el('map'), mx=map.getContext('2d'), keys=new Set();
const fov=Math.PI/2.7, objects=[
 {x:2.5,y:2.5,name:'NORTH INTAKE',id:1},
 {x:6.5,y:8.5,name:'PUMP ROOM',id:2},
 {x:14.5,y:10.5,name:'TIDE GAUGE',id:3},
 {x:15.5,y:2.5,name:'SERVICE LIFT',id:4},
];
let core,cells=[], angle=-Math.PI/2, last=0, phase='title', tuning=0, tuneStart=0, needle=.5, message='', messageUntil=0, showMap=true, enabled=false, audio, clock='', shownHint='', shownMask=-1, lastFrame=0;
const reduce=matchMedia('(prefers-reduced-motion: reduce)').matches;
const keep=(n,a,b)=>Math.max(a,Math.min(n,b));
const format=s=>String(Math.floor(s/60)).padStart(2,'0')+':'+String(Math.floor(s%60)).padStart(2,'0');
function noise(x,y){let h=Math.imul(x+79,797381969)^Math.imul(y+117,13384949);h=Math.imul(h^(h>>>13),1597334677);return (h>>>0)/4294967295;}
const wall=(x,y)=>cells[y]?.[x]===35 || cells[y]?.[x]===undefined;
function ray(px,py,dir){
 const vx=Math.cos(dir),vy=Math.sin(dir);let x=Math.floor(px),y=Math.floor(py),hit=0,side=0;
 const sx=vx<0?-1:1,sy=vy<0?-1:1;
 const dx=Math.abs(1/vx),dy=Math.abs(1/vy);
 let a=(vx<0?px-x:x+1-px)*dx,b=(vy<0?py-y:y+1-py)*dy;
 for(let i=0;i<55;i++){
  if(a<b){hit=a;a+=dx;x+=sx;side=0;}else{hit=b;b+=dy;y+=sy;side=1;}
  if(wall(x,y))break;
 }
 const u=side?px+vx*hit:py+vy*hit;
 return {x,y,hit,side,u:u-Math.floor(u)};
}
function resize(){
 const r=view.getBoundingClientRect(), dpr=Math.min(devicePixelRatio||1,1.75);
 const w=Math.min(1560,Math.round(r.width*dpr)),h=Math.max(1,Math.round(w*r.height/r.width));
 if(w>0&&(view.width!==w||view.height!==h)){view.width=w;view.height=h;}
}
new ResizeObserver(resize).observe(view);
function sound(notes, dur=.2){
 if(!enabled)return;
 try{
 audio??=new AudioContext();audio.resume().catch(()=>{});
 notes.forEach((hz,i)=>{const o=audio.createOscillator(),g=audio.createGain();const t=audio.currentTime+i*.09;o.type=i?'sine':'triangle';o.frequency.value=hz;g.gain.setValueAtTime(.0001,t);g.gain.exponentialRampToValueAtTime(.055,t+.022);g.gain.exponentialRampToValueAtTime(.0001,t+dur);o.connect(g).connect(audio.destination);o.start(t);o.stop(t+dur+.02);});
 }catch{}
}
function draw(t){
 const px=core.camera_x(),py=core.camera_y(),camera=phase==='title'?-2.39:angle;const w=view.width,h=view.height, horizon=h*.47, focal=w/(2*Math.tan(fov/2)), step=w>1000?3:2;
 if(!cells.length)return;
 const sky=ctx.createLinearGradient(0,0,0,horizon);
 sky.addColorStop(0,'#0b1317');sky.addColorStop(1,'#274142');ctx.fillStyle=sky;ctx.fillRect(0,0,w,horizon);
 const water=ctx.createLinearGradient(0,horizon,0,h);
 water.addColorStop(0,'#3a5550');water.addColorStop(.25,'#182f31');water.addColorStop(1,'#080e12');ctx.fillStyle=water;ctx.fillRect(0,horizon,w,h);
 for(let n=0;n<40;n++){const f=n/40,y=horizon+f*f*(h-horizon);ctx.fillStyle=n%5?'rgba(103,141,127,.041)':'rgba(128,184,168,.10)';ctx.fillRect(0,y,w,1+f*1.4);}
 const depths=[];
 for(let x=0;x<w;x+=step){
   const shift=Math.atan((x-w/2)/focal),o=ray(px,py,camera+shift);const z=Math.max(.045,o.hit*Math.cos(shift));depths.push(z);
   const high=Math.min(h*3,focal/z),top=horizon-high*.57;
   const light=Math.min(1,.23+1.65/(z*z+.8));
   const trim=o.u<.029||o.u>.977,grit=(noise(Math.floor(o.u*39)+o.x,o.y)-.5)*.10;
   const v=keep((light+grit)*(o.side?.75:1)*(trim?.53:1),0,1);
   const ribs=Math.max(.02, .10*Math.pow(Math.sin(o.u*Math.PI),2)), baseR=38+70*v,baseG=56+82*v,baseB=55+74*v;
   ctx.fillStyle='rgb('+[baseR,baseG,baseB].map(Math.floor).join(',')+')';ctx.fillRect(x,top,step+1,high);
   ctx.fillStyle='rgba(6,15,19,.56)';ctx.fillRect(x,top+high*.12,step+1,Math.max(1,high*.048));ctx.fillRect(x,top+high*.79,step+1,Math.max(1,high*.09));
   ctx.fillStyle='rgba(203,221,199,'+ribs+')';ctx.fillRect(x,top+high*.17,step+1,Math.max(1,high*.015));
   ctx.fillStyle='rgba(1,10,16,.37)';ctx.fillRect(x,top+high*.96,step+1,high*.045);
   if((o.x*3+o.y)%7===0 && o.u>.18&&o.u<.82){
    ctx.fillStyle='rgba(235,179,98,'+Math.max(.07,v*.68)+')';ctx.fillRect(x,top+high*.26,step+1,Math.max(2,high*.026));
   }
 }
 const mask=core.relays();
 const sprites=objects.map(o=>{const dx=o.x-px,dy=o.y-py;return {...o,z:dx*Math.cos(camera)+dy*Math.sin(camera),l:-dx*Math.sin(camera)+dy*Math.cos(camera)};}).filter(o=>o.z>.10).sort((a,b)=>b.z-a.z);
 for(const o of sprites){
  const cx=w/2+focal*o.l/o.z, scale=Math.min(h*1.6,focal/o.z), sy=horizon+scale*.09;
  if(cx<-scale||cx>w+scale||o.z>(depths[Math.floor(keep(cx,0,w-1)/step)]??0)+.12)continue;
  const size=scale*(o.id===4?.30:.20), active=o.id===4?mask===7:(mask&(1<<(o.id-1)))!==0, pulse=reduce?0:.06*Math.sin(t*.003+o.id);
  const glow=ctx.createRadialGradient(cx,sy-size*.18,0,cx,sy-size*.18,size*1.64);
  glow.addColorStop(0,active?'rgba(132,227,177,.5)':'rgba(255,183,83,'+(.49+pulse)+')');glow.addColorStop(1,'transparent');
  ctx.fillStyle=glow;ctx.fillRect(cx-size*1.7,sy-size*1.9,size*3.4,size*3.4);
  const ripple=sy+size*.90;
  for(let k=0;k<6;k++){
   const f=k/5, shift=(reduce?0:Math.sin(t*.0017+k*1.27))*size*.08;
   ctx.fillStyle=active?'rgba(134,226,176,'+(.13-f*.10)+')':'rgba(247,174,99,'+(.15-f*.12)+')';
   ctx.fillRect(cx-size*(.30+f*.60)+shift,ripple+size*f*.40,size*(.60+f*1.2),Math.max(1,size*.018));
  }
  ctx.fillStyle=o.id===4?'#263e3b':'#122725';ctx.fillRect(cx-size*.58,sy-size*.56,size*1.16,size*1.35);
  ctx.strokeStyle=active?'#75ad92':'#8d7851';ctx.lineWidth=Math.max(1,size*.025);ctx.strokeRect(cx-size*.58,sy-size*.56,size*1.16,size*1.35);
  ctx.fillStyle=active?'#9cf2b3':'#ffd08a';ctx.fillRect(cx-size*.39,sy-size*.28,size*.78,Math.max(1.5,size*.095));
  ctx.fillStyle='#6d837b';for(let j=0;j<3;j++)ctx.fillRect(cx-size*.36+j*size*.28,sy+size*.38,size*.16,Math.max(.8,size*.035));
  if(size>24){ctx.fillStyle='#e2e9cf';ctx.font=Math.max(7,Math.floor(size*.135))+'px monospace';ctx.textAlign='center';ctx.fillText(o.name,cx,sy-size*.68);}
 }
 const fade=ctx.createRadialGradient(w*.53,h*.45,h*.07,w*.5,h*.52,w*.63);
 fade.addColorStop(0,'rgba(2,7,9,0)');fade.addColorStop(.72,'rgba(1,5,7,.23)');fade.addColorStop(1,'rgba(1,5,7,.88)');
 ctx.fillStyle=fade;ctx.fillRect(0,0,w,h);
}
function drawMap(){
 if(!showMap||phase==='title'||phase==='won')return;
 mx.clearRect(0,0,170,150);
 for(let y=0;y<15;y++)for(let x=0;x<17;x++)if(wall(x,y)){mx.fillStyle='#4d6e63';mx.fillRect(x*10+1,y*10+1,9,9);}
 for(const o of objects){mx.fillStyle=o.id===4?(core.relays()===7?'#9cf2b3':'#a6afad'):core.relays()&(1<<(o.id-1))?'#9cf2b3':'#ffcb78';mx.fillRect(o.x*10-2,o.y*10-2,5,5);}
 mx.fillStyle='#f5f0de';mx.beginPath();mx.arc(core.camera_x()*10,core.camera_y()*10,3,0,Math.PI*2);mx.fill();
 mx.strokeStyle='#f5f0de';mx.beginPath();mx.moveTo(core.camera_x()*10,core.camera_y()*10);mx.lineTo(core.camera_x()*10+Math.cos(angle)*8,core.camera_y()*10+Math.sin(angle)*8);mx.stroke();
}
function toast(text){message=text;messageUntil=performance.now()+2100;}
const use=()=>{
 if(phase==='play'){
  const near=core.vicinity();if(!near){toast('Move closer to an amber relay.');return;}
  if(near===4){
   if(core.interact(4,1)!==2){toast('The lift needs all three relays.');return;}
   phase='won';el('hud').hidden=true;el('touch').hidden=true;el('finish').hidden=false;
   const time=core.elapsed();let suffix='';
   try{const old=Number(localStorage.getItem('silt-best'));if(!old||time<old){localStorage.setItem('silt-best',String(time));suffix=' · New best';}}catch{}
   el('result').textContent='All three relays restored · '+format(time)+suffix;el('again').focus();sound([220,330,440,550],.55);return;
  }
  if(core.relays()&(1<<(near-1))){toast('This relay is already online.');return;}
  tuning=near;tuneStart=performance.now();needle=0;el('needle').classList.remove('ok');el('needle').style.left='0%';phase='tune';el('tune').hidden=false;sound([270]);
 }else if(phase==='tune'){
  const easy=el('steady').checked, ok=Math.abs(needle-.5)<(easy?.13:.065);
  if(core.interact(tuning,ok?1:0)===1){phase='play';el('tune').hidden=true;toast(core.relays()===7?'All relays online. Find the service lift.':objects[tuning-1].name+' online.');sound([330,495,660],.4);}
  else{toast('Missed. Try the next pass.');sound([135],.17);}
 }
};
function toggleMap(){showMap=!showMap;el('map-toggle').setAttribute('aria-pressed',String(showMap));map.hidden=!showMap;}
function start(){
 if(!core)return;core.reset();angle=-Math.PI/2;phase='play';shownMask=-1;message='';messageUntil=0;keys.clear();
 el('finish').hidden=true;el('start').hidden=true;el('tune').hidden=true;el('hud').hidden=false;el('touch').hidden=!matchMedia('(any-pointer: coarse)').matches;
 view.focus({preventScroll:true});sound([165,220],.4);
}
window.addEventListener('blur',()=>keys.clear());
document.addEventListener('keydown',e=>{
 const k=e.key.toLowerCase();
 if((phase==='play'||phase==='tune')&& !['BUTTON','INPUT'].includes(e.target.tagName)){
  if(['w','a','s','d','arrowleft','arrowright','arrowup','arrowdown','e','m','escape'].includes(k))e.preventDefault();
  keys.add(k);
  if(!e.repeat&&k==='e')use();if(!e.repeat&&k==='m')toggleMap();
  if(!e.repeat&&k==='escape'&&phase==='tune'){phase='play';el('tune').hidden=true;}
 }
});
document.addEventListener('keyup',e=>keys.delete(e.key.toLowerCase()));
let drag=null;
view.addEventListener('pointerdown',e=>{if(phase!=='play')return;drag=e.clientX;view.setPointerCapture(e.pointerId);});
view.addEventListener('pointermove',e=>{if(drag===null||phase!=='play')return;angle+=(e.clientX-drag)*.009;drag=e.clientX;});
for(const ev of ['pointerup','pointercancel','lostpointercapture'])view.addEventListener(ev,()=>{drag=null;});
document.querySelectorAll('[data-hold]').forEach(b=>{
 b.addEventListener('pointerdown',e=>{e.preventDefault();b.setPointerCapture(e.pointerId);keys.add(b.dataset.hold);});
 for(const ev of ['pointerup','pointercancel','lostpointercapture'])b.addEventListener(ev,()=>keys.delete(b.dataset.hold));
});
el('enter').addEventListener('click',start);el('again').addEventListener('click',start);el('use').addEventListener('click',use);el('map-toggle').addEventListener('click',toggleMap);
el('sound').addEventListener('click',()=>{enabled=!enabled;el('sound').setAttribute('aria-pressed',String(enabled));el('sound').textContent=enabled?'Sound on':'Sound off';if(enabled)sound([180,240]);});
function frame(now){
 requestAnimationFrame(frame);
 if(now-lastFrame<1000/45)return;lastFrame=now;
 const dt=keep((now-(last||now))/1000,0,.05);last=now;
 if(phase==='play'||phase==='tune'){
  if(phase==='play'){
   angle+=((keys.has('arrowright')?1:0)-(keys.has('arrowleft')?1:0))*dt*2.05;
   let f=Number(keys.has('w')||keys.has('arrowup'))-Number(keys.has('s')||keys.has('arrowdown'));
   let l=Number(keys.has('d'))-Number(keys.has('a'));const len=Math.hypot(f,l)||1;f/=len;l/=len;
   core.step(f*Math.cos(angle)-l*Math.sin(angle),f*Math.sin(angle)+l*Math.cos(angle),dt);
  }else{
   core.step(0,0,dt);
   const speed=el('steady').checked?2400:1510;
   needle=.5+.49*Math.sin((now-tuneStart)/speed*Math.PI*2-Math.PI/2);
   el('needle').style.left=(needle*100).toFixed(2)+'%';
   el('tune').querySelector('.track').classList.toggle('easy',el('steady').checked);
   el('needle').classList.toggle('ok',Math.abs(needle-.5)<(el('steady').checked?.13:.065));
  }
  const time=format(core.elapsed());if(time!==clock){el('clock').textContent=time;clock=time;}
  const mask=core.relays();
  if(mask!==shownMask){
   const lights=el('relay-lights');lights.querySelectorAll('i').forEach((i,n)=>i.classList.toggle('on',Boolean(mask&(1<<n))));
   lights.setAttribute('aria-label',[1,2,4].filter(i=>mask&i).length+' of 3 relays restored');shownMask=mask;
  }
  const near=core.vicinity(), hint=now<messageUntil?message:phase==='tune'?'Press E or Use to confirm.':near===4?'E / Use · Call the lift':near&&!(mask&(1<<(near-1)))?'E / Use · Tune '+objects[near-1].name:mask===7?'Find the service lift.':'Find an amber relay.';
  if(shownHint!==hint){el('hint').textContent=hint;shownHint=hint;}
 }
 draw(now);drawMap();
}
try{
 const response=await fetch(new URL('relay.wasm',import.meta.url));if(!response.ok)throw Error('Cannot load game state');
 const {instance}=await WebAssembly.instantiate(await response.arrayBuffer());core=instance.exports;
 cells=Array.from({length:15},(_,y)=>Array.from({length:17},(_,x)=>core.tile(x,y)));
 el('load').textContent='Keyboard, drag to look, or touch controls.';el('enter').disabled=false;
 resize();requestAnimationFrame(frame);
}catch(e){el('load').textContent='The station could not load. Try refreshing.';console.error(e);}
