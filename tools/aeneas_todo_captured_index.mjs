// Recheck the captured index against the retained linked TodoMVC extraction.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 8, 'usage: node tools/aeneas_todo_captured_index.mjs LEAN LEAN_PATH_FILE ORIGINAL LINKED LLBC ON_EVENT_DRIVER');
const [lean, importsFile, original, linked, llbc, onEventDriver] = process.argv.slice(2).map(path => resolve(path));
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const source = path => fileURLToPath(new URL(path, import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-captured-index-'));
console.log(out);

const originalSource = join(original, 'TodoDom.lean');
const originalReceipt = join(original, 'accepted.json');
const linkedSource = join(linked, 'TodoDomLinked.lean');
const linkedObject = join(linked, 'TodoDomLinked.olean');
const targetFile = join(linked, 'source-target.json');
const accepted = json(originalReceipt);
const target = json(targetFile);
assert.equal(accepted.complete, true);
assert.equal(sha(originalSource), accepted.generated);
assert.equal(target.module_name, 'TodoDomLinked');
assert.equal(target.pointer_bytes, 8);
assert.equal(sha(linkedSource), target.lean_sha256);
assert.equal(statSync(linkedSource).size, target.lean_bytes);
assert.equal(sha(llbc), target.llbc_sha256);
function setAllSection(path) {
  const content = read(path);
  const begin = content.indexOf('/-- [todomvc::todo::set_all]: loop body');
  const end = content.indexOf('/-- [todomvc::todo::clear_completed]: loop body');
  assert(begin >= 0 && end > begin);
  return content.slice(begin, end);
}
assert.equal(setAllSection(linkedSource), setAllSection(originalSource));

const retained = [lean, importsFile, originalSource, originalReceipt, linkedSource, linkedObject, llbc,
  targetFile, onEventDriver, source(import.meta.url)];
const imports = [out, linked, ...read(importsFile).trim().split(delimiter).filter(Boolean)];
const exporter = imports.map(path => join(path, 'ExportAeneasScalar.olean')).find(existsSync);
assert(exporter, 'missing retained exporter object');
retained.push(exporter);
const env = { ...process.env, LEAN_PATH: imports.join(delimiter) };
const checks = [];
const report = { complete: false, checks, scope: 'Exact linked set-all source and conditional live order; current exporter refusal' };
function record() {
  report.inputs = retained.map(path => ({ path, sha256: sha(path) }));
  writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
}
function check(name, text, compile = false) {
  const filename = name + '.lean';
  writeFileSync(join(out, filename), text);
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
  if (compile) args.push('-o', name + '.olean');
  const result = spawnSync(lean, [...args, filename], { cwd: out, env, encoding: 'utf8', timeout: 30000 });
  writeFileSync(join(out, name + '.stdout'), result.stdout ?? '');
  writeFileSync(join(out, name + '.stderr'), result.stderr ?? '');
  checks.push({ name, status: result.status, signal: result.signal, error: result.error?.message });
  record();
  return result;
}
const files = Object.entries({ AeneasVectorWriteback: '../proof/AeneasVectorWriteback.lean',
  AeneasCapturedIndex: '../proof/AeneasCapturedIndex.lean',
  AeneasTodoCapturedIndex: './fixtures/AeneasTodoCapturedIndex.lean' });
for (const [name, file] of files) {
  const path = source(file);
  retained.push(path);
  const text = read(path);
  const result = check(name, text, true);
  if (name === 'AeneasVectorWriteback') requireProcessSuccess(result, name);
  else {
    const ledger = name === 'AeneasCapturedIndex' ? 'eliminate_closure' : 'source_set_all_first_order';
    const checked = requireLeanSuccess(result, name, `'${name}.${ledger}' depends on axioms`);
    for (const [, claim] of text.matchAll(/^#print axioms (\w+)$/gm)) assert(checked.includes(`'${name}.${claim}'`));
  }
}
requireKernelFalseClaim(check('ReversedStoreOrder', [
  'import AeneasCapturedIndex', 'open AeneasCapturedIndex',
  'example : liveBeforeNext (fun (state : Bool) => (.ok (), !state))',
  '    (fun _ => (Except.error 17 : Except Nat Unit)) false = (.error 17, false) := by rfl', '',
].join('\n')), 'reordered overflow and live store');

const driver = read(onEventDriver);
const hostFile = /"--host-declarations", "([^"/]+)"/.exec(driver)?.[1];
assert(hostFile, 'expected the existing on_event diagnostic driver to bind approved hosts');
const table = join(resolve(onEventDriver, '..'), hostFile);
retained.push(table);
writeFileSync(join(out, hostFile), read(table));
const diagnostic = 'unsupported functional type: TodoMvcModel.todo.Task → Aeneas.Std.alloc.vec.Vec TodoMvcModel.todo.Task';
const artifactPaths = /"TodoDomLinked", "TodoMvcModel.on_event", "([^"/]+)", "([^"/]+)"/.exec(driver);
assert(artifactPaths, 'expected output and certificate in scratch directory');
function refuse(name, input, artifact, certificate) {
  const result = check(name, input);
  const output = requireLeanRejection(result, name);
  assert.equal(output.trimEnd(), `${name}.lean:4:0: error: ${diagnostic}`);
  assert(!existsSync(join(out, artifact)) && !existsSync(join(out, certificate)));
}
refuse('OnEvent', driver, artifactPaths[1], artifactPaths[2]);
const scoped = driver.replace('TodoMvcModel.on_event', 'TodoMvcModel.todo.set_all')
  .replace(', "--host-wire-records"', '')
  .replace(`, "--host-declarations", "${hostFile}"`, '')
  .replaceAll('"' + artifactPaths[1] + '"', '"set-all.json"')
  .replace('"' + artifactPaths[2] + '"', '"set-all-certificate.lean"');
refuse('SetAll', scoped, 'set-all.json', 'set-all-certificate.lean');
report.complete = true;
record();
console.log('Checked first-order captured-index proof and refused unrestricted source closures.');
