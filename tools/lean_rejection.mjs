// A failed process is useful negative-proof evidence only when Lean actually
// reports a checking error, rather than exhausting resources or being stopped.
import assert from 'node:assert/strict';
export function requireLeanRejection(result, label='Lean certificate') {
  assert.equal(result.error,undefined,`${label}: process failed to start`);
  assert.equal(result.signal,null,`${label}: process was terminated by a signal`);
  assert(Number.isInteger(result.status)&&result.status!==0,`${label}: expected a failed Lean check`);
  const diagnostic=(result.stdout??'')+(result.stderr??'');
  assert.match(diagnostic,/error:/,`${label}: no Lean checking error`);
  assert.doesNotMatch(diagnostic,/maximum (?:number of heartbeats|recursion depth|memory)|out of memory|stack overflow|interrupted|deterministic timeout|\(deterministic\)\s+timeout|memory limit|excessive memory/i,`${label}: resource exhaustion is not proof rejection`);
  return diagnostic;
}
