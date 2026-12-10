// Test-harness preconditions only; this is not compiler or proof semantics.
import assert from 'node:assert/strict';
import {existsSync,readFileSync,writeFileSync} from 'node:fs';
export function replaceUnique(original, pattern, replacement, label) {
  assert(typeof pattern==='string'&&pattern.length>0,label+': empty mutation pattern');
  assert.equal(original.split(pattern).length-1,1,label+': mutation pattern missing or ambiguous');
  const changed=original.replace(pattern,replacement);
  assert.notEqual(changed,original,label+': mutation text did not change');
  return changed;
}
export function writeChanged(path, original, changed, label, write=writeFileSync) {
  assert.deepEqual(readFileSync(path),Buffer.from(original),label+': stale mutation input');
  assert.notEqual(changed,original,label+': mutation text did not change');
  write(path,changed);
  assert.deepEqual(readFileSync(path),Buffer.from(changed),label+': mutation bytes not written');
  assert.notDeepEqual(readFileSync(path),Buffer.from(original),label+': mutation bytes unchanged');
}
export function requireAbsent(paths,label) {
  for(const path of paths)assert.equal(existsSync(path),false,label+': unexpected artifact '+path);
}
