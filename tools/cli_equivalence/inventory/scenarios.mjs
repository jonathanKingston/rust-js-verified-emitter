// Exercise both compiler outputs from the immutable inventory without
// changing the inclusion rule or relying on the candidate for expectations.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {artifacts,Contracts,load,moduleAt,save} from '../../cli_parity/checks.mjs';
import {calls,observe} from '../module_link/vectors.mjs';

const [dir,scalar]=process.argv.slice(2).map(x=>resolve(x));
const report=load(join(dir,'report.json'));
const dest=join(dir,'scenarios');
mkdirSync(dest);
const types=new Contracts(dest);
const max=0xffffffff,min=-0x80000000;
const px={x:6,y:7},high={x:max,y:3};
const text=[[''],['日本語\u0000🙂'],['e\u0301']];
const isolated={
  mixed:[[-1,max,-1.5],[-1,1,0],[min,max,NaN]],
  max:[[NaN,3],[1,NaN],[0,-0],[-0,0],[-Infinity,Infinity]],
  truncate:[[NaN],[Infinity],[-Infinity],[-1.25],[-0],[3.9],[min-1],[max]],
  shifted:[[max,31],[1,0],[1,32],[4,max]],opt_plus:[[0],[max-3],[max-2]],
  sneg:[[0],[min],[-4],[1]],mod_signed:[[min,-1],[-6,3],[8,0],[-23,7],[23,-7]],
  checked_signed:calls.x,a:[[px]],sum:[[px],[high]],
  conditional:[[px,true],[px,false]],borrowed:[[px]],change:[[px,max]],
  swap:[[px]],create:[[0,max]],nested:[[{a:px,b:px}],[{a:px,b:high}]],
  fresh:[[px]],identity:[[px]],owned:[[px,2]],add_one:[[px],[high]],
  classify:[[{ $tag:'One',_0:max }],[{ $tag:'Two',left:2,right:7 }],
    [{ $tag:'Two',left:max,right:1 }],[{ $tag:'Neither' }]],
  either:[[0,true],[max,false]],pair:[[max,true],[0,false]],
  result:[[{ok:max}],[{err:false}]],optional:[[null],[{value:max}]],
  double:[[null],[{value:12}],[{value:max}]],
  byte_at:[[new Uint8Array([0,255]),1],[new Uint8Array(0),0],[new Uint8Array(1),max]],
  fixed:[[0],[3],[4],[max]],bucket:[[0],[max]],first:[[[4,5]],[[]]],
  push:[[[],max],[[1,2],4]],push_ref:[[[],1],[[0],max]],empty:text,own:text,copy:text,
};
const outcomes={};
for(const [cohort,expected,vectors] of [['isolated',45,isolated],['extra',42,calls]]) {
  const rows=Object.entries(report.cases).filter(([id,row])=>id.startsWith(cohort+'/')&&row.reference.js);
  assert.equal(rows.length,expected,cohort);
  let comparisons=0;
  for(const [id,row] of rows) {
    const [,slug,mode]=id.split('/');
    const root=join(dir,cohort+'-'+slug);
    copyFileSync(scalar,join(root,'scalar.mjs'));
    const apis=[],surfaces=[];
    let name;
    for(const [side,art] of [['oracle',row.reference],['candidate',row.candidate]]) {
      const file=join(root,mode+'-'+side+'.mjs');
      assert.deepEqual(artifacts(file).map(x=>x.sha256),[art.js,art.ts]);
      const m=await moduleAt(file);
      name??=Object.keys(m)[0];
      surfaces.push(await types.surface(file,[name]));
      apis.push(m[name]);
    }
    types.compare(...surfaces,{[name]:name});
    assert.ok(Object.hasOwn(vectors,name),name);
    for(const args of vectors[name]) {
      const expected=observe(apis[0],args);
      if(expected.failure) assert.deepEqual(expected.failure,['Error','Rust panic']);
      assert.deepEqual(observe(apis[1],args),expected,id+' '+comparisons);
      comparisons++;
    }
  }
  assert.equal(comparisons,cohort==='isolated'?130:112);
  outcomes[cohort]={commands:rows.length,comparisons};
}
types.check();
save(join(dest,'results.json'),outcomes);
console.log('Isolated LLBC runtime and TS',outcomes);
