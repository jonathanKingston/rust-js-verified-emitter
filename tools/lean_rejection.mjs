// Backported from PR44 (f613c31b5f5c7b116d7bc648f018a2f0bbd62f15),
// tightened for the first27+32 batch: exact exit1 and shared Python consumers.
// A failed process is evidence only when it reports the intended rejection,
// rather than failing to start, being stopped, or exhausting resources.
import assert from 'node:assert/strict';
const fatal = new RegExp([
  'maximum\\s+(?:number of heartbeats|recursion depth|memory)',
  'heartbeats?[^\\n]*(?:exhaust|limit|has been reached)',
  'out[\\s-]+of[\\s-]+memory',
  'memory\\s+(?:allocation|limit)|(?:failed|unable) to allocate|allocation\\s+(?:failed|failure|error)|bad_alloc',
  'stack\\s+(?:overflow|exhaust)|overflowed (?:its|the) stack|excessively deep recursion|recursion limit|excessive\\s+memory|resource temporarily unavailable',
  'interrupted|(?:deterministic|\\(deterministic\\))\\s+timeout|timed out|timeout exceeded|time limit exceeded',
  '\\b(?:killed|segmentation fault|bus error|illegal instruction|aborted)\\b',
  'panicked at|internal\\s+(?:compiler|lean)\\s+error',
  'failed to (?:start|spawn|execute|load|initialize|open)|cannot (?:execute|load|open)|unable to (?:load|open)',
  'permission denied|no such file or directory|unknown (?:module prefix|package)|object file[^\\n]*(?:does not exist|not found)',
  'incompatible[^\\n]*(?:olean|version)|invalid (?:header|object file)|fatal error|uncaught exception',
].join('|'), 'i');
export function requireLeanRejection(result, label = 'Lean certificate', diagnostic) {
  assert(result && typeof result === 'object', `${label}: missing process result`);
  assert.equal(result.error, undefined, `${label}: process failed to start`);
  assert.equal(result.signal, null, `${label}: process was terminated by a signal`);
  assert.equal(result.status, 1, `${label}: expected normal checking/refusal exit1`);
  assert.equal(typeof result.stdout, 'string', `${label}: stdout must be captured text`);
  assert.equal(typeof result.stderr, 'string', `${label}: stderr must be captured text`);
  assert.doesNotMatch(result.stdout + '\n' + result.stderr, fatal,
    `${label}: process/resource failure is not semantic rejection`);
  if (diagnostic === undefined) {
    assert.match(result.stdout + result.stderr, /error:/, `${label}: no Lean checking error`);
  } else {
    assert(typeof diagnostic === 'string' && diagnostic.length > 0, `${label}: invalid expected diagnostic`);
    assert(result.stderr.includes(diagnostic), `${label}: expected refusal diagnostic missing from stderr`);
  }
  return result.stdout + result.stderr;
}
