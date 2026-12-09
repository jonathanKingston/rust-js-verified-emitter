import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import test from 'node:test';
const root = fileURLToPath(new URL('..', import.meta.url));

test('complete source gate refuses a missing wasm32 target before builds', () => {
  const temporary = fs.mkdtempSync(path.join(os.tmpdir(), 'llbc-unsigned-target-refusal-'));
  try {
    fs.writeFileSync(path.join(temporary, 'rustup'), '#!/bin/sh\nprintf "aarch64-apple-darwin\\n"\n', {mode: 0o755});
    fs.writeFileSync(path.join(temporary, 'cargo'), '#!/bin/sh\ntouch "$CARGO_WAS_CALLED"\nexit 99\n', {mode: 0o755});
    const marker = path.join(temporary, 'cargo-was-called');
    const result = spawnSync(process.execPath, [path.join(root, 'tools/verify_llbc_unsigned.mjs'),
      '/unused-bundle', '--require-wasm32', '--output-dir', path.join(temporary, 'artifacts')], {
      encoding: 'utf8', env: {...process.env, PATH: temporary + path.delimiter + process.env.PATH, CARGO_WAS_CALLED: marker},
    });
    assert.notEqual(result.status, 0);
    assert.match(result.stderr, /requires installed pinned wasm32-unknown-unknown/);
    assert.equal(fs.existsSync(marker), false);
    assert.deepEqual(fs.readdirSync(path.join(temporary, 'artifacts')), []);
  } finally { fs.rmSync(temporary, {recursive: true, force: true}); }
});

test('CI pin parsing retains every component and includes configured targets', () => {
  const setup = fs.readFileSync(path.join(root, 'tools/setup_ci.sh'), 'utf8');
  const startMarker = 'python3 - "$app/rust-toolchain.toml" <<\'PY\'\n';
  const start = setup.indexOf(startMarker);
  assert.ok(start >= 0);
  const begin = start + startMarker.length;
  const end = setup.indexOf('\nPY\n', begin);
  assert.ok(end > begin);
  const parser = setup.slice(begin, end);
  // Execute only the existing embedded parser, with installation mocked out.
  const program = `import json, subprocess, sys\nsubprocess.run = lambda command, check: print(json.dumps(command))\nsys.argv = ["-", ${JSON.stringify(path.join(root, 'rust-toolchain.toml'))}]\nexec(${JSON.stringify(parser)})`;
  const parsed = spawnSync('python3', ['-c', program], {encoding: 'utf8'});
  assert.equal(parsed.status, 0, parsed.stderr);
  const command = JSON.parse(parsed.stdout);
  assert.deepEqual(command.slice(0, 3), ['rustup', 'toolchain', 'install']);
  const optionValues = option => command.flatMap((item, index) => item === option ? [command[index + 1]] : []);
  assert.deepEqual(optionValues('--profile'), ['minimal']);
  assert.deepEqual(optionValues('--component'), ['rustc-dev', 'rust-src', 'llvm-tools', 'clippy', 'rustfmt']);
  assert.deepEqual(optionValues('--target'), ['wasm32-unknown-unknown']);
});
