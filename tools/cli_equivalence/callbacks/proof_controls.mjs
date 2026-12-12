// Keep the theorems fixed and challenge the two effect schedules separately.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {read,run,save} from '../../cli_parity/checks.mjs';
import {requireLeanRejection} from '../../lean_rejection.mjs';

assert.equal(process.argv.length,3);
const out=resolve(process.argv[2]);
const dir=join(out,'proof-controls');
mkdirSync(dir);
const model=read(new URL('./CallbackOrder.lean',import.meta.url));
for (const [name,from,to,theorem] of [
  ['PreStore',"afterStore a s'","afterStore a s",'late_throw'],
  ['Reversed','(acc ++ [h])','(h :: acc)','append_preserves_order'],
]) {
  assert.equal(model.split(from).length,2);
  const file=save(join(dir,name+'.lean'),model.replace(from,to));
  const result=run('lean',['-j1','-DElab.async=false','--root='+dir,file],{LEAN_PATH:join(out,'runtime')});
  const log=save(join(dir,name+'.log'),result.stdout+result.stderr);
  const text=requireLeanRejection(result,name);
  const errors=[...text.matchAll(/\.lean:(\d+):\d+: error: unsolved goals/g)];
  assert.equal(errors.length,1,log);
  assert(text.includes(name==='PreStore'?'⊢ (match read s with':'⊢ handle :: (acc ++'),log);
  const line=Number(errors[0][1]);
  const before=model.split('\n').slice(0,line).join('\n');
  assert.equal([...before.matchAll(/^theorem (\w+)/gm)].at(-1)[1],theorem,log);
  console.log(name,'rejected at',theorem);
}
