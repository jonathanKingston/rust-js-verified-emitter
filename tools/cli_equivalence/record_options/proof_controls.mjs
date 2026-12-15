import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {read,root,run,save,success} from '../../cli_parity/checks.mjs';
import {requireLeanRejection} from '../../lean_rejection.mjs';

const out=resolve(process.argv[2]);
const model=read(join(root,'proof/OptionalRecordBoundary.lean'));
const check=name=>run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true',
  '--root='+out,join(out,name+'.lean')]);
save(join(out,'Checked.lean'),model);
const positive=success(check('Checked'),'optional record model');
assert.doesNotMatch(positive,/sorryAx/);
save(join(out,'Checked.log'),positive);
for(const [name,from,to,theorem,reason,goal] of [
  ['Stale','=> field row last','=> let _ := last; field row next',
    'bound_field','unsolved goals','⊢ field r next = field r last'],
  ['Reused','=> (next + 2, some (next, next + 1, row))','=> (next + 2, some (next, next, row))',
    'fresh_pair','Application type mismatch','wrap next (some row) = (next + 2, some (next, next + 1, row))'],
]){
  assert.equal(model.split(from).length,2);
  save(join(out,name+'.lean'),model.replace(from,to));
  const result=check(name);
  const log=save(join(out,name+'.log'),result.stdout+result.stderr);
  const text=requireLeanRejection(result,name);
  const errors=[...text.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
  assert.equal(errors.length,1,log);
  assert(errors[0][2].startsWith(reason) && text.includes(goal),log);
  const before=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
  assert.equal([...before.matchAll(/^theorem (\w+)/gm)].at(-1)[1],theorem,log);
  console.log(name,'rejected at',theorem);
}
