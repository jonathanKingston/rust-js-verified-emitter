// Tie the focused callback assertions to the exact joined package.
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {load} from '../../cli_parity/checks.mjs';

const [main,focused]=process.argv.slice(2).map(dir=>load(join(dir,'report.json')));
assert.equal(main.reference,focused.reference);
assert.equal(main.legacy,focused.legacy);
assert.equal(main.package.sha256,focused.package);
for(const compact of [false,true]) {
  const row=main.cases['host_callbacks-'+compact];
  const check=focused.programs['host_callbacks-host-'+compact];
  assert.equal(row.authority,focused.policy);
  for(const side of ['reference','shared']) {
    assert.deepEqual(row[side].artifacts,check[side]);
  }
  assert.deepEqual(row.shared.artifacts,check.direct);
}
console.log('Both joined callback pairs match the independent replay and direct compilation');
