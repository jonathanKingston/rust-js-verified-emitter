// Focused, conditional source/effect proof for the retained TodoMVC unmount.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireKernelFalseClaim, requireLeanSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 6,
  'usage: node tools/aeneas_todo_unmount.mjs LEAN LEAN_PATH_FILE CHECKED_TODODOM APPROVED_BINDINGS');
const [lean, importsFile, checked, bindingsFile] = process.argv.slice(2).map(path => resolve(path));
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const source = fileURLToPath(new URL('./fixtures/AeneasTodoUnmount.lean', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-unmount-'));
const target = join(checked, 'TodoDom.olean');
const retainedLean = join(checked, 'TodoDom.lean');
const receipt = json(join(checked, 'accepted.json'));
assert.equal(receipt.complete, true);
assert.equal(sha(target), receipt.objects.TodoDom);
assert.equal(sha(retainedLean), receipt.generated);

function requireUnlisten(bindings) {
  assert.deepEqual(bindings.imports.dom_unlisten, ['./dom-checked.mjs', 'dom_unlisten']);
  assert.deepEqual(bindings.host_signatures.dom_unlisten, [['u32'], 'unit']);
}

const bindings = json(bindingsFile);
requireUnlisten(bindings);
const alternate = structuredClone(bindings);
alternate.imports.dom_unlisten = alternate.imports.dom_remove;
assert.throws(() => requireUnlisten(alternate), { code: 'ERR_ASSERTION' });
const malformed = structuredClone(bindings);
malformed.host_signatures.dom_unlisten = [['u32'], 'u32'];
assert.throws(() => requireUnlisten(malformed), { code: 'ERR_ASSERTION' });

const parts = [out, checked, ...read(importsFile).trim().split(delimiter).filter(Boolean)];
const env = { ...process.env, LEAN_PATH: parts.join(delimiter) };
const inputs = { target, retainedLean, bindingsFile, source, lean };
for (const module of ['BrowserBoundary', 'CoreHostCall']) {
  const imported = parts.map(path => join(path, module + '.olean')).find(existsSync);
  assert(imported, 'missing retained ' + module + ' object');
  inputs[module] = imported;
}
const record = {
  complete: false,
  inputs: Object.fromEntries(Object.entries(inputs).map(([key, path]) => [key, { path, sha256: sha(path) }])),
  bindingRefusals: ['same-signature element removal', 'nonunit result'],
  checks: [],
};
function add(name, text, compile = false) {
  const path = join(out, name + '.lean');
  writeFileSync(path, text);
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
  if (compile) args.push('-o', join(out, name + '.olean'));
  args.push(path);
  const r = spawnSync(lean, args, { cwd: out, env, timeout: 30000, encoding: 'utf8' });
  writeFileSync(join(out, name + '.stdout'), r.stdout ?? '');
  writeFileSync(join(out, name + '.stderr'), r.stderr ?? '');
  record.checks.push({ name, args, status: r.status, signal: r.signal, error: r.error?.message });
  writeFileSync(join(out, 'report.json'), JSON.stringify(record, null, 2) + '\n');
  return r;
}
const proof = requireLeanSuccess(add('AeneasTodoUnmount', read(source), true),
  'pinned source and ordered unmount', 'Checked original Vec::remove and dom_unlisten opacity');
for (const claim of [
  'unlisten_binding', 'unlisten_is_not_element_remove', 'listener_forwards_exact_handle',
  'first_shift_exact', 'empty_has_no_shift', 'empty_source_step', 'source_step_reads_unlisten_after_shift',
  'source_remove_failure_skips_host', 'source_loop_uses_body', 'source_wrapper_repackages_result',
  'ordered_step_links_source',
  'raw_getter_failure_keeps_shift', 'invalid_late_handle_refuses_before_host',
  'malformed_return_refuses_after_host',
]) {
  assert(proof.includes("'AeneasTodoUnmount." + claim + "'"), 'missing axiom output for ' + claim);
}
const prelude = 'import AeneasTodoUnmount\nopen AeneasTodoUnmount BrowserBoundary\n';
const falseClaims = {
  SwappedHost: 'example : unlisten.name = "dom_remove" := by rfl',
  RolledBack: [
    'example : externalStep (σ := Nat) (ε := Nat) (fun n => n - 1)',
    '    (fun n => (.ok (.nat 17), n)) (fun n _ => (.error 19, n)) 2 = (.error 19, 2) := by rfl',
  ].join('\n'),
  WrongUnit: [
    'example : externalStep (σ := Nat) (ε := Nat) (fun n => n - 1)',
    '    (fun n => (.ok (.nat 17), n)) (fun n _ => (.ok (.nat 0), n)) 2 = (.ok (some ()), 1) := by rfl',
  ].join('\n'),
};
for (const [name, claim] of Object.entries(falseClaims)) {
  requireKernelFalseClaim(add(name, prelude + claim + '\n'), name);
}
record.complete = true;
writeFileSync(join(out, 'report.json'), JSON.stringify(record, null, 2) + '\n');
console.log('Checked source unmount, ordered host premises, and three false claims.');
console.log(out);
