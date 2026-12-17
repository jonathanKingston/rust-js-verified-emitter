const fs=require('node:fs'),http=require('node:http'),a=require('node:assert/strict');
const {chromium}=require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const original=fs.readFileSync('index.html','utf8');
const emitted=fs.readFileSync('emitted-index.html','utf8');
const server=http.createServer((req,res)=>{try{
  const url=new URL(req.url,'http://localhost');
  if(url.pathname==='/island/'||url.pathname==='/wasm/'){res.setHeader('Content-Type','text/html');res.end(url.pathname==='/island/'?emitted:original);return;}
  const file=url.pathname.split('/').at(-1);
  res.setHeader('Content-Type',{svg:'image/svg+xml',css:'text/css',mjs:'text/javascript',wasm:'application/wasm'}[file.split('.').at(-1)]||'text/plain');
  res.end(fs.readFileSync(file));
}catch{res.writeHead(404).end()}});
(async()=>{await new Promise(r=>server.listen(0,'127.0.0.1',r));const browser=await chromium.launch();
try{
  const base='http://127.0.0.1:'+server.address().port;
  async function open(path,width) {
    const p=await browser.newPage({viewport:{width,height:900},hasTouch:width<500}), errors=[], requests=[];
    p.on('request',r=>requests.push(r.url()));p.on('pageerror',e=>errors.push(e.message));p.on('response',r=>{if(r.status()>=400)errors.push(r.url());});
    await p.route('**/*',r=>{if(new URL(r.request().url()).origin!==base){errors.push(r.request().url());return r.abort();}return r.continue();});
    await p.goto(base+path);
    await p.locator('svg polyline').first().waitFor({timeout:10000});
    return {p,errors,requests};
  }
  async function snapshot(p){
    return await p.evaluate(()=>[[...document.querySelector('#map').children].map(g=>g.innerHTML),document.querySelector('#status').textContent]);
  }
  for(const width of [390,1280]){
    const js=await open('/island/',width), wasm=await open('/wasm/',width);
    const both=[js.p,wasm.p];
    const compare=async what=>{
      const actual=await snapshot(js.p),baseline=await snapshot(wasm.p);
      for(let i=0;i<3;i++) {
        if (actual[0][i]!==baseline[0][i]){
          const j=[...actual[0][i]].findIndex((x,k)=>x!==baseline[0][i][k]);
          throw Error(what+': layer '+i+' at '+j+': '+actual[0][i].slice(j-20,j+120)+' != '+baseline[0][i].slice(j-20,j+120));
        }
      }
      a.equal(actual[1],baseline[1],what);
    };
    await compare('initial');
    for(const p of both){
      await p.locator('#show').check();
      await p.locator('#strategy').selectOption('0');
      await p.locator('#marker').selectOption('start');
      await p.locator('#map').focus();
      await p.keyboard.press('ArrowRight');await p.keyboard.press('Enter');
    }
    await compare('edited start, keyboard and controls');
    for(const p of both){
      await p.locator('#marker').selectOption('end');
      const box=await p.locator('#map').boundingBox();
      const point=[box.x+box.width*19.5/32,box.y+box.height*10.5/20];
      if(width<500) await p.touchscreen.tap(...point); else await p.mouse.click(...point);
    }
    await compare('edited end, pointer and touch');
    for(let i=1;i<=16;i++){
      for(const p of both)await p.locator('#next').click();
      await compare('island '+(i%16));
    }
    a(!js.requests.some(r=>r.endsWith('.wasm')));a(wasm.requests.some(r=>r.endsWith('/route.wasm')));a.deepEqual(js.errors,[]);a.deepEqual(wasm.errors,[]);
    await js.p.getByRole('link',{name:'Open the original direct Wasm demo'}).click();
    await js.p.locator('svg polyline').first().waitFor();
    a.equal(new URL(js.p.url()).pathname,'/wasm/');
    a(js.requests.some(r=>r.endsWith('/route.wasm')));
    console.log(width,'all 16 actual terrains, pointer/touch + keyboard markers, strategy, explored and status match exactly; emitted default fetched no Wasm');
    for(const p of both)await p.close();
  }
}finally{await browser.close();server.close();}})().catch(e=>{console.error(e);server.close();process.exitCode=1});
