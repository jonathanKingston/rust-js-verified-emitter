import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {read,root,run,save,success} from '../../cli_parity/checks.mjs';
import {requireLeanRejection} from '../../lean_rejection.mjs';

const out=resolve(process.argv[2]);
const model=read(join(root,'proof/LiveRecordVectors.lean'));
const check=name=>run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true',
  '--root='+out,join(out,name+'.lean')]);
save(join(out,'Checked.lean'),model);
const positive=success(check('Checked'),'live vector projection model');
assert.doesNotMatch(positive,/sorryAx/);
save(join(out,'Checked.log'),positive);
for(const [name,from,to,theorem,reason,goal] of [
  ['ReadAbsent','else (.ok fallback, s)','else let _ := fallback; access s',
    'absent_skips','unsolved goals','⊢ access s = (Except.ok a, s)'],
  ['FieldStale','then read v i u else','then read v i t else',
    'fresh_array','unsolved goals','⊢ read v i t = read v i u'],
  ['FieldRollback','else (.error bounds, u)','else (.error bounds, t)',
    'changed_length','unsolved goals','⊢ t = u'],
  ['RemoveRollback','=> (.error fault, u)','=> let _ := u; (.error fault, t)',
    'remove_failure','unsolved goals','⊢ t = u'],
  ['RemoveStale','=> (.ok item, u)','=> let _ := u; (.ok item, t)',
    'exact_removed','unsolved goals','⊢ t = u'],
  ['Stale','=> field r u','=> let _ := u; field r t',
    'captured','unsolved goals','⊢ field r t = field r u'],
  ['Rollback','(next + 1, push next (build a slots) s)',
    '(next + 1, (push next (build a slots) s).1, s)',
    'throw_after_store','unsolved goals','⊢ s = t'],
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
