import {execFileSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
const rows = execFileSync(process.argv[2], {encoding:'utf8'}).trim().split('\n');
let observations = 0;
for (const path of process.argv.slice(3)) {
  const module = await import(pathToFileURL(path));
  for (const row of rows) {
    const [name, input, expected] = row.split('|');
    if (!(name in module)) {
      assert.ok(['explicit_trap','assert_unit'].includes(name)); // Documented LLBC formatting gap.
      assert.ok(path.endsWith('/llbc.mjs'));
      continue;
    }
    const args = input === '' ? [] : input.split(',').map(v => v === 'true' ? true : v === 'false' ? false : Number(v));
    if (expected === 'panic') {
      assert.throws(() => module[name](...args), e => e.constructor === Error && e.message === 'Rust panic', row);
    } else if (expected === 'unit') {
      assert.equal(module[name](...args), undefined, row);
    } else {
      const value = module[name](...args);
      assert.equal(typeof value, expected === 'true' || expected === 'false' ? 'boolean' : 'number', row);
      assert.equal(String(value), expected, row);
    }
    observations++;
  }
}
console.log(`${observations} sequencing native/JavaScript observations passed.`);
