import assert from 'node:assert/strict';
import {cpSync,mkdirSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {root,save} from './checks.mjs';
import {checkPackage} from './package.mjs';

test('locked browser counter dependency has the reviewed exact closure', async t => {
  const dir = mkdtempSync(join(tmpdir(),'counter-package-'));
  t.after(() => rmSync(dir,{recursive:true,force:true}));
  for (const part of ['browser','node_modules/d3-format']) {
    cpSync(join(root,part),join(dir,part),{recursive:true});
  }
  mkdirSync(join(dir,'dist'));
  // Minimal generated-module stand-ins: exercise real HTML and JS browser glue,
  // import-map target, installed d3 ESM, and exact bundle closure before extraction.
  save(join(dir,'dist/counter.mjs'),
    'export function update_mut(n, increment) { return increment ? Math.min(10,n+1) : Math.max(0,n-1); }');
  save(join(dir,'dist/host.mjs'),
    'import {formatCount,setElementText} from "../browser/host.mjs"; export function render(n) { setElementText("count",formatCount(n)); }');
  const receipt = await checkPackage(dir);
  assert.match(receipt.bundle,/^[0-9a-f]{64}$/);
});
