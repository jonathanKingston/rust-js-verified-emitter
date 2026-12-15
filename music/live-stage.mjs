// Canvas is a visual monitor, never part of the rendered audio graph.
const colors=['#a8e6bc','#efb8db','#ffcb81','#9ec7fa','#eee191','#c7b7fa','#f3a595','#92e0dc'];
const reduce=matchMedia('(prefers-reduced-motion: reduce)');
export function createLiveStage(canvas){
 const ctx=canvas.getContext('2d');
 let tracks=[],nodes=[],sec=0, running=false,raf;
 const paint=()=>{
  if(!ctx)return;
  const rect=canvas.getBoundingClientRect(),dpr=Math.min(2,devicePixelRatio||1);
  const w=rect.width,h=rect.height;if(!w||!h)return;
  if(canvas.width!==Math.round(w*dpr)||canvas.height!==Math.round(h*dpr)){canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);}
  ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,w,h);
  const cx=w*.5,cy=h*.50,R=Math.min(h*.34,w*.31),motion=running&&!reduce.matches;
  // Fine calibrated grid and radial reference rings.
  ctx.strokeStyle='#32443e';ctx.lineWidth=1;
  for(let i=0;i<5;i++){ctx.beginPath();ctx.arc(cx,cy,R*(.26+i*.21),0,Math.PI*2);ctx.stroke();}
  ctx.beginPath();ctx.moveTo(18,cy);ctx.lineTo(w-18,cy);ctx.moveTo(cx,16);ctx.lineTo(cx,h-16);ctx.stroke();
  let live=0;
  tracks.slice(0,16).forEach((track,i)=>{
   const item=nodes.find(n=>n.t===track),data=item?.bands,N=128;
   if(running&&item){item.analyser.getByteFrequencyData(data);live=Math.max(live,...data);}
   const color=colors[i%colors.length],base=R*(.34+.55*i/Math.max(1,tracks.length-1));
   ctx.strokeStyle=color;ctx.lineWidth=tracks.length>8?1:1.8;ctx.globalAlpha=track.quiet?.18:.9;
   ctx.beginPath();
   for(let k=0;k<=N;k++){
    const ang=k/N*Math.PI*2-Math.PI/2+(motion?sec*.12:0);
    const freq=Math.min(124,Math.floor(2**((k%N)/N*7)-1));
    const energy=motion&&data?(data[freq]/255):0;
    const engraved=1.3*Math.sin(k/N*Math.PI*16+i)+.8*Math.sin(k/N*Math.PI*32-i);
    const radius=base+engraved+R*.28*energy;
    const x=cx+Math.cos(ang)*radius,y=cy+Math.sin(ang)*radius;
    if(k===0)ctx.moveTo(x,y);else ctx.lineTo(x,y);
   }
   ctx.closePath();ctx.stroke();
   const bar=Math.min(w*.20,120),active=running&&data?Math.max(...data)/255:0,x=i%2===0?20:w-bar-20,y=24+Math.floor(i/2)*15;
   if(y<h/3){ctx.fillStyle=color;ctx.globalAlpha=.28;ctx.fillRect(x,y,bar,2);ctx.globalAlpha=.9;ctx.fillRect(x,y,bar*active,3);}
  });
  ctx.globalAlpha=1;
  canvas.dataset.signal=String(live);
 };
 const draw=()=>{cancelAnimationFrame(raf);raf=requestAnimationFrame(paint);};
 new ResizeObserver(draw).observe(canvas);
 reduce.addEventListener('change',draw);
 return {
  setTracks(value){tracks=value;draw();},
  update(value,time,on){nodes=value;sec=time;running=on;draw();},
  color(i){return colors[i%colors.length];}
 };
}
