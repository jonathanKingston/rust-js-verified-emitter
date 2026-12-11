import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {checkArrays} from './core_array_checks.mjs';
for (const lane of ['u8', 'u32', 'usize32', 'usize64']) {
  const module = await import(pathToFileURL(resolve(`target/browser-fixtures/core-arrays-${lane}.mjs`)));
  checkArrays(module, lane);
}
console.log('Handbuilt Core immutable arrays passed all four scalar lanes in Node.');
