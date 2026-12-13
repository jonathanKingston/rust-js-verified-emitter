// Check that overwriting the first arithmetic error cannot prove the
// first-failure rule, even if the index computation also fails.
import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {read,root,run,save} from './cli_parity/checks.mjs';
import {requireLeanRejection} from './lean_rejection.mjs';

const stage=resolve(process.argv[2]);
const model=read(join(root,'proof/LlbcFixedArray.lean'));
const rule='| .error cause :: _ => .error cause';
assert.equal(model.split(rule).length,2);
const changed=model.replace(rule,'| .error _ :: _ => .error .overflow');
const path=save(join(stage,'WrongCause.lean'),changed);
const proc=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+stage,path]);
const text=requireLeanRejection(proc,'first array element failure');
save(join(stage,'WrongCause.log'),text);
const errors=[...text.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1,text);
assert(errors[0][2].startsWith('Tactic `rfl` failed'),text);
const before=changed.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...before.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'first_element_failure',text);
assert(text.includes('⊢ construct')&&text.includes('Except.error cause'),text);
console.log('Wrong arithmetic error rejected at first_element_failure');
