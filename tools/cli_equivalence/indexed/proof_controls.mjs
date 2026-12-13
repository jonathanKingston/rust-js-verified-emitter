import assert from 'node:assert/strict';
import {join} from 'node:path';
import {read,run,save} from '../../cli_parity/checks.mjs';
import {requireLeanRejection} from '../../lean_rejection.mjs';

const out = process.argv[2];
const model = read('proof/IndexedForward.lean');
const source = 'step r k literal next';
assert.equal(model.split(source).length,2);
for (const [name,to,goal] of [
  ['Flip','step r k (!literal) next','worker receiver key (!mode) next'],
  ['Stale','let _ := next; step r k literal s','worker receiver key mode initial'],
]) {
  const file = save(join(out,name+'.lean'),model.replace(source,to));
  const result = run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,file]);
  const log = save(join(out,name+'.log'),result.stdout+result.stderr);
  const text = requireLeanRejection(result,name);
  const errors = [...text.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
  assert.equal(errors.length,1,log);
  assert.equal(errors[0][2],'unsolved goals',log);
  assert(text.includes('⊢ '+goal+' = worker receiver key mode next'),log);
  const before = model.split('\n').slice(0,Number(errors[0][1])).join('\n');
  assert.equal([...before.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'forwarded',log);
  console.log(name,'rejected at forwarded');
}
