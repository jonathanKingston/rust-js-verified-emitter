const by=id=>document.getElementById(id);
const c=by('city'),ctx=c.getContext('2d'), W=20,H=14,N=W*H,S=40;
const palettes=['#35584d','#704357','#465a72','#76526e'];
let focus=6*W+5, active=false, running=false, timer, drag=null, last=-1, waiting=0;
const open=new Uint8Array(N);
const adj=(i,d)=>d===0?(i>=W?i-W:N):d===1?(i%W<W-1?i+1:N):d===2?(i<N-W?i+W:N):(i%W?i-1:N);
function controls(){
 const period=Number(by('cycle').value), percent=Number(by('green').value);
 by('flow-label').value=by('flow').value+'%';by('cycle-label').value=period+' ticks';by('green-label').value=percent+'%';
 return [period,Math.round(period*percent/100),Number(by('flow').value)];
}
try {
const res=await fetch('./traffic.wasm');if(!res.ok)throw Error('Wasm unavailable');
const bytes=await res.arrayBuffer();by('size').textContent=bytes.byteLength.toLocaleString()+' bytes raw';
const {instance:{exports:k}}=await WebAssembly.instantiate(bytes);
const road=new Uint8Array(k.memory.buffer,k.roads(),N), car=new Uint8Array(k.memory.buffer,k.cars(),N);
const signal=new Uint8Array(k.memory.buffer,k.signals(),N), age=new Uint16Array(k.memory.buffer,k.waits(),N);
const block=(x,y)=>y*W+x;
function mask(){
 for(let i=0;i<N;i++){
  let bits=0;
  if(open[i]){
   const east=(Math.floor(i/W)%4)<3, south=(i%W)%4<2;
   for(const d of [east?1:3,south?2:0]){
    const j=adj(i,d);
    // A boundary road may exit only in its permitted direction.
    if(j===N||open[j])bits|=1<<d;
   }
  }
  road[i]=bits;
 }
}
function initial(){
 open.fill(0);signal.fill(0);k.reset();waiting=0;
 for(const y of [3,6,10])for(let x=0;x<W;x++)open[block(x,y)]=1;
 for(const x of [5,10,15])for(let y=0;y<H;y++)open[block(x,y)]=1;
 for(const [x,y] of [[5,3],[10,3],[10,6],[15,6],[5,10],[15,10]])signal[block(x,y)]=1+((x+y)%2);
 mask(); render(); announce();
}
function announce(){by('cell').textContent=active?`Column ${focus%W+1}, row ${Math.floor(focus/W)+1}: ${open[focus]?'road':'block'}${signal[focus]?', signal '+signal[focus]:''}.`:''}
function rounded(x,y,w,h,r){
 ctx.beginPath();ctx.roundRect(x,y,w,h,r);ctx.fill();
}
function render(){
 const [p,g]=controls(), tick=k.clock();
 ctx.fillStyle='#dfd5bf';ctx.fillRect(0,0,c.width,c.height);
 for(let i=0;i<N;i++){
  const x=i%W*S,y=Math.floor(i/W)*S;
  if(!open[i]){
   ctx.fillStyle=['#d0bc98','#cbc0a4','#d8c8a6','#b8c4a4'][(i*13+Math.floor(i/W))%4];
   rounded(x+4,y+4,32,32,2);
   ctx.fillStyle='#e9dec5';ctx.fillRect(x+8+(i%3)*2,y+9,16,3);
   continue;
  }
  ctx.fillStyle='#f7efdf';ctx.fillRect(x+10,y+10,20,20);
  if(open[adj(i,0)]||road[i]&1)ctx.fillRect(x+10,y,20,11);
  if(open[adj(i,1)]||road[i]&2)ctx.fillRect(x+29,y+10,11,20);
  if(open[adj(i,2)]||road[i]&4)ctx.fillRect(x+10,y+29,20,11);
  if(open[adj(i,3)]||road[i]&8)ctx.fillRect(x,y+10,11,20);
  ctx.fillStyle='#b6a78e';
  if(road[i]&2||road[i]&8){ctx.beginPath();ctx.moveTo(x+20+(road[i]&2?6:-6),y+23);ctx.lineTo(x+20,y+20);ctx.lineTo(x+20,y+26);ctx.fill();}
  if(road[i]&1||road[i]&4){ctx.beginPath();ctx.moveTo(x+22,y+20+(road[i]&4?6:-6));ctx.lineTo(x+19,y+20);ctx.lineTo(x+25,y+20);ctx.fill();}
  if(signal[i]){
   const ew=(tick+(signal[i]===2?Math.floor(p/2):0))%p<Math.max(1,Math.min(p-1,g));
   ctx.fillStyle='#347555';if(ew)ctx.fillRect(x+8,y+7,24,3);else ctx.fillRect(x+7,y+8,3,24);
  }
  if(car[i]){
   const ew=car[i]%2===0;
   ctx.fillStyle=age[i]?'#a5602e':palettes[(i+car[i])%4];
   if(ew)rounded(x+12,y+16,16,8,3);else rounded(x+16,y+12,8,16,3);
  }
 }
 if(active){ctx.strokeStyle='#643c53';ctx.lineWidth=3;ctx.strokeRect(focus%W*S+2,Math.floor(focus/W)*S+2,S-4,S-4);}
 by('tick').value=tick;by('count').value=car.reduce((sum,x)=>sum+Number(!!x),0);by('waiting').value=waiting;by('exits').value=k.crossed();
}
function tick(){waiting=k.step(...controls());render();}
function stop(){running=false;clearInterval(timer);by('play').textContent='Play';}
function update(i,tool){
 if(tool==='road')open[i]=1;
 else if(tool==='erase'){open[i]=0;signal[i]=0;car[i]=0;age[i]=0;}
 else if(open[i])signal[i]=(signal[i]+1)%3;
 mask();focus=i;active=true;render();announce();
}
function cell(e){
 const r=c.getBoundingClientRect();
 return block(Math.min(W-1,Math.max(0,Math.floor((e.clientX-r.left)*W/r.width))),
              Math.min(H-1,Math.max(0,Math.floor((e.clientY-r.top)*H/r.height))));
}
c.addEventListener('pointerdown',e=>{
 if(e.button!==0)return;
 c.setPointerCapture(e.pointerId);
 const tool=by('tool').value;drag=tool==='signal'?null:tool;last=cell(e);update(last,tool);
});
c.addEventListener('pointermove',e=>{if(drag!==null&&cell(e)!==last){last=cell(e);update(last,drag);}});
for(const event of ['pointerup','pointercancel','lostpointercapture'])c.addEventListener(event,()=>{drag=null;});
c.addEventListener('focus',()=>{active=true;render();announce();});
c.addEventListener('blur',()=>{active=false;render();announce();});
c.addEventListener('keydown',e=>{
 const moves={ArrowUp:0,ArrowRight:1,ArrowDown:2,ArrowLeft:3};
 if(e.key==='Enter'||e.key===' '){e.preventDefault();update(focus,by('tool').value);}
 else if(Object.hasOwn(moves,e.key)){e.preventDefault();const next=adj(focus,moves[e.key]);if(next<N){focus=next;render();announce();}}
});
for(const id of ['flow','cycle','green'])by(id).addEventListener('input',render);
by('step').onclick=()=>{stop();tick();};
by('reset').onclick=()=>{stop();initial();};
by('play').onclick=()=>{if(running){stop();return;}running=true;by('play').textContent='Pause';tick();timer=setInterval(tick,220);};
initial();for(const id of ['play','step','reset'])by(id).disabled=false;by('status').textContent='';
}catch(error){by('status').textContent='Could not start the simulation.';throw error;}
