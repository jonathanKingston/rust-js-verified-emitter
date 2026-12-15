// Challenge continuation, bounds checks and fresh allocation.
// Each must reach its specific theorem with a normal Lean exit status of 1.
import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {read,root,run,save} from '../../cli_parity/checks.mjs';
import {requireLeanRejection} from '../../lean_rejection.mjs';

assert.equal(process.argv.length,3);
const out=resolve(process.argv[2]);
const model=read(join(root,'proof/ScalarOptionReads.lean'));
for(const [name,from,to,theorem,reason,goal] of [
  ['Sentinel','| some bits => bits','| some bits => let _ := bits; fallback',
    'all_bit_patterns','Tactic `rfl` failed','floatOr fallback (some bits)'],
  ['Stale','let (last, vs) := run read rest next','let (last, vs) := let _ := next; run read rest s',
    'two_matches','Tactic `rfl` failed','(5, Except.ok [4, 5])'],
  ['Unchecked','if valid v then .ok v else .error bad','if valid v then .ok v else let _ := bad; .ok v',
    'late_invalid','unsolved goals','⊢ (run (guarded get valid bad) rest next).fst = next'],
  ['Reused','(next, slot + 1, .ok (slot, w))','(next, slot, .ok (slot, w))',
    'fresh_constructor','Application type mismatch','slot < slot'],
]) {
  assert.equal(model.split(from).length,2);
  const file=save(join(out,name+'.lean'),model.replace(from,to));
  const result=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,file]);
  const log=save(join(out,name+'.log'),result.stdout+result.stderr);
  const text=requireLeanRejection(result,name);
  const errors=[...text.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
  assert.equal(errors.length,1,log);
  assert(errors[0][2].startsWith(reason) && text.includes(goal),log);
  const before=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
  assert.equal([...before.matchAll(/^theorem (\w+)/gm)].at(-1)[1],theorem,log);
  console.log(name,'rejected at',theorem);
}
