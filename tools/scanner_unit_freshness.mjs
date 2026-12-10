// Acceptance evidence only: fresh attempts, immutable input bindings, report-last publication.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
export const publishedNames = ['scanner.mjs', 'scanner.d.mts', 'expected.json', 'scanner-cases.mjs', 'scanner-types.mts', 'legacy-scalar.mjs', 'legacy.mjs', 'scalar.mjs', 'scalar-add.mjs'];
export const hashFile = file => createHash('sha256').update(fs.readFileSync(file)).digest('hex');
// Legacy emitters use one of these two fixed generated imports. Bind what the
// module actually consumes; readable output can select scalar-add.mjs.
export function legacyRuntime(legacy) {
  const matches = [...fs.readFileSync(legacy, 'utf8').matchAll(/\bfrom\s*(['"])(\.\/scalar(?:-add)?\.mjs)\1/g)];
  assert.equal(matches.length, 1, 'one known legacy scalar runtime import required');
  return path.join(path.dirname(legacy), matches[0][2]);
}
export function bindInputs(files) {
  const names = files.map(file => path.resolve(file));
  assert.equal(new Set(names).size, names.length, 'duplicate scanner input');
  return Object.fromEntries(names.map(file => [file, hashFile(file)]));
}
export function requireInputs(bindings) {
  for (const [file, digest] of Object.entries(bindings)) assert.equal(hashFile(file), digest, 'scanner input changed: ' + file);
}
export function beginAttempt(output, requestId) {
  assert(typeof requestId === 'string' && /^[a-f0-9]{32}$/.test(requestId), 'fresh caller request ID required');
  fs.mkdirSync(output, {recursive:true});
  const attempt = fs.mkdtempSync(path.join(output, 'run-'));
  fs.writeFileSync(path.join(attempt, 'report.json'), JSON.stringify({complete:false, requestId}) + '\n');
  return attempt;
}
export function publishScanner(output, attempt, report) {
  requireInputs(report.bindings);
  const bytes = Object.fromEntries(publishedNames.map(name => {
    const file = path.join(attempt, name);
    assert(fs.lstatSync(file).isFile(), 'missing fresh scanner output: ' + name);
    const data = fs.readFileSync(file); assert(data.length > 0, 'empty scanner output');
    return [name, data];
  }));
  const publishedFiles = Object.fromEntries(publishedNames.map(name => [name, hashFile(path.join(attempt, name))]));
  const accepted = {...report, complete:true, attempt:path.resolve(attempt), publishedFiles};
  // Attempt evidence survives both failed validation and partial canonical I/O.
  fs.writeFileSync(path.join(attempt, 'report.json'), JSON.stringify(accepted, null, 2) + '\n');
  for (const [name, data] of Object.entries(bytes)) fs.writeFileSync(path.join(output, name), data);
  fs.writeFileSync(path.join(output, 'report.json'), JSON.stringify(accepted, null, 2) + '\n');
  return accepted;
}
