import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {read,root,run,save,success} from '../../cli_parity/checks.mjs';
import {requireLeanRejection} from '../../lean_rejection.mjs';

const out=resolve(process.argv[2]);
const model=read(join(root,'proof/ClosedSections.lean'));
const check=name=>run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true',
  '--root='+out,join(out,name+'.lean')]);
save(join(out,'Checked.lean'),model);
const positive=success(check('Checked'),'closed module model');
assert.doesNotMatch(positive,/sorryAx/);
save(join(out,'Checked.log'),positive);
for(const [name,from,to,theorem,goal] of [
  ['Overlap','start + width + j','start + width + j - 1','isolated','omega could not prove'],
  ['StaleRead','=> return read t','=> let _ := t; return read s','nested_state','unsolved goals'],
  ['Rollback','f.map fun run => run s','f.map fun run => ((run s).1, s)','failed_state','unsolved goals'],
]){
  assert.equal(model.split(from).length,2);
  save(join(out,name+'.lean'),model.replace(from,to));
  const result=check(name);
  const log=save(join(out,name+'.log'),result.stdout+result.stderr);
  const text=requireLeanRejection(result,name);
  const errors=[...text.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
  assert.equal(errors.length,1,log);
  assert(errors[0][2].includes(goal),log);
  if(name==='StaleRead') assert(text.includes('⊢ g s = g t'),log);
  if(name==='Rollback') assert(text.includes('⊢ s = t'),log);
  const before=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
  assert.equal([...before.matchAll(/^theorem (\w+)/gm)].at(-1)[1],theorem,log);
  console.log(name,'rejected at',theorem);
}
