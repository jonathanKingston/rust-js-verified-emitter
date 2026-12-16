import assert from 'node:assert/strict';
import {mkdirSync, mkdtempSync, rmSync, symlinkSync, unlinkSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {functionalFixture} from './aeneas_functional_fixture.mjs';

test('refusal checks both actual destinations for relative and absolute stems', t => {
  const out = mkdtempSync(join(tmpdir(), 'aeneas-refusal-'));
  t.after(() => rmSync(out, {recursive:true, force:true}));
  mkdirSync(join(out, 'backends/lean/.lake/packages'), {recursive:true});
  const fixture = functionalFixture({root:out, stage:out, bundle:out, out});
  for (const [marker, suffixes] of [
    ['uncaught exception: ', ['.json','.lean']],
    ['scalar unit refused: ', ['.mjs','.d.mts']],
  ]) {
    const result = {status:1, signal:null, stdout:'', stderr:marker + 'unsupported shape\n'};
    for (const bad of ['', '../attempt', join(out, 'nested', 'attempt')]) {
      assert.throws(() => fixture.refused(result, 'unsupported shape', marker, bad, suffixes), {name:'AssertionError'});
    }
    assert.throws(() => fixture.refused(result, 'unsupported shape', marker, 'attempt', suffixes.slice(0, 1)),
      {name:'AssertionError'});
    for (const stem of [join(out, 'attempt'), 'attempt']) {
      const check = () => fixture.refused(result, 'unsupported shape', marker, stem, suffixes);
      check();
      for (const suffix of suffixes) {
        const path = join(out, 'attempt' + suffix);
        writeFileSync(path, '', {flag:'wx'});
        assert.throws(check, {name:'AssertionError', message:path});
        unlinkSync(path);
        symlinkSync('missing-output', path);
        assert.throws(check, {name:'AssertionError', message:path});
        unlinkSync(path);
        check();
      }
      assert.throws(() => fixture.refused({...result, signal:'SIGTERM'},
        'unsupported shape', marker, stem, suffixes), /terminated by a signal/);
    }
  }
});
