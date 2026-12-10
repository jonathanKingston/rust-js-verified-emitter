// Harness evidence only: reference fuel exhaustion is distinct from a Rust trap.
import assert from 'node:assert/strict';
import {requireLeanRejection} from './lean_rejection.mjs';
import {requireAbsent} from './record_rejection_checks.mjs';
export function requireReferenceStepLimit(result) {
  const expected='scalar unit check: reference execution: StepLimit\n';
  requireLeanRejection(result,'Bounded Core reference execution',expected.trim());
  assert.equal(result.stderr,expected);
}
export function requireLoopRefusal(result,label,diagnostic,outputs) {
  requireLeanRejection(result,label,diagnostic);
  assert.equal(result.stderr,diagnostic+'\n',label+': unexpected diagnostic');
  requireAbsent(outputs,label);
}
