// Write the source-target header that RunAeneasScalar --source-target64 checks:
// the LLBC and Lean module it exports from, and the pointer width of this Lean.
// usage: node tools/source_target_header.mjs MODULE_NAME LLBC LEAN_SOURCE OUT.json
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';

const [moduleName, llbc, leanSource, out, ...extra] = process.argv.slice(2);
assert(moduleName && llbc && leanSource && out && extra.length === 0,
  'usage: source_target_header.mjs MODULE_NAME LLBC LEAN_SOURCE OUT.json');
const sha = (bytes) => createHash('sha256').update(bytes).digest('hex');
const llbcBytes = fs.readFileSync(llbc), leanBytes = fs.readFileSync(leanSource);
const extraction = JSON.parse(llbcBytes), targets = extraction.translated.target_information;
assert.equal(extraction.has_errors, false);
assert.equal(targets.length, 1);
assert.equal(targets[0].value.target_pointer_size, 8);
const folder = fs.mkdtempSync(path.join(os.tmpdir(), 'width-'));
const widthSource = path.join(folder, 'Width.lean');
fs.writeFileSync(widthSource, 'def main : IO Unit := IO.println System.Platform.numBits\n');
const width = spawnSync('lean', ['-DwarningAsError=true', '--run', widthSource], {encoding: 'utf8'});
assert.equal(width.status, 0, width.stderr);
fs.writeFileSync(out, JSON.stringify({
  version: 1, module_name: moduleName, target_key: targets[0].key, pointer_bytes: 8,
  lean_pointer_bits: Number(width.stdout.trim()), llbc_sha256: sha(llbcBytes), llbc_bytes: llbcBytes.length,
  lean_sha256: sha(leanBytes), lean_bytes: leanBytes.length,
}));
