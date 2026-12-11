import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {checkStorage} from './core_storage_checks.mjs';
for (const lane of ['u8', 'u32', 'usize32', 'usize64']) {
  const module = await import(pathToFileURL(resolve(`target/browser-fixtures/core-storage-${lane}.mjs`)));
  checkStorage(module, lane);
}
console.log('Handbuilt Core private storage passed all four scalar lanes in Node.');
