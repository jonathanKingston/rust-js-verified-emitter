import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const { inputs, expected, profiles } = JSON.parse(readFileSync(process.argv[2], 'utf8'));
for (const { name: profile, file, exports } of profiles) {
  const emitted = await import(pathToFileURL(file));
  assert.deepEqual(Object.keys(emitted).sort(), exports.toSorted(), `${profile} exports`);
  for (const name of exports) {
    for (const [index, args] of inputs.entries()) {
      const context = `${profile} ${name}(${args.join(', ')})`;
      const wanted = expected[name][index];
      if (wanted === 'panic') {
        assert.throws(
          () => emitted[name](...args),
          error => error instanceof Error && error.name === 'Error' && error.message === 'Rust panic',
          context,
        );
      } else {
        const value = wanted === 'true' || wanted === 'false' ? wanted === 'true' : Number(wanted);
        assert.equal(emitted[name](...args), value, context);
      }
    }
  }
}
