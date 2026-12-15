// Run from examples/crypto after building the LLBC modules. The reference
// is test-only. Download once with --fetch, then use the local copy.
import assert from 'node:assert/strict';
import { createHash, createHmac } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { gzipSync, brotliCompressSync } from 'node:zlib';
import { buildSync } from 'esbuild';
import { chromium } from 'playwright';

const commit = '92c0404bf76b41ae4761d261467e965e9e9454e5';
const base = 'https://raw.githubusercontent.com/duckduckgo/content-scope-scripts/' + commit + '/injected/';
for (const [file, hash] of Object.entries({
  'src/crypto.js': 'a4d3b1af1b5bcb416039104af62f420286a6fec4fed35105e1f3a85e9a4fea55',
  'lib/sjcl.js': '3f8cf10399566e02a788c92b3c4a741a90b19ceffd92cf074190abeef8caafc3',
})) {
  const path = 'out/css/' + file;
  if (process.argv.includes('--fetch')) {
    const res = await fetch(base + file);
    assert(res.ok, String(res.status));
    const bytes = Buffer.from(await res.arrayBuffer());
    assert.equal(createHash('sha256').update(bytes).digest('hex'), hash);
    mkdirSync(path.split('/').slice(0, -1).join('/'), { recursive: true });
    writeFileSync(path, bytes);
  }
  assert.equal(createHash('sha256').update(readFileSync(path)).digest('hex'), hash);
}

const cases = [];
for (const [a,b] of [['',''], ['test','example.org'], ['雪','🦆'], ['\ud83e','\udd86'],
    ...[63,64,65,131].map(n => ['x'.repeat(n-1), 'y'])]) {
  for (const x of ['', 'abc', '1', 'ü🙂\0', 'e\u0301', 'é', ...[55,56,63,64,65].map(n => 'm'.repeat(n)),
      0, -0, 1, -42, 0.000001, -2.5, 3.5, 2**32-1, 2**39, -(2**39), 2**40, -(2**41),
      31 * 2**40, 32 * 2**40, 33 * 2**40, Number.MAX_SAFE_INTEGER, Number.MIN_SAFE_INTEGER]) {
    const expected = typeof x === 'string' ? createHmac('sha256', a+b).update(x).digest('hex') : null;
    cases.push([a,b,x,expected]);
  }
}
for (let i = 1; i <= 256; ++i) cases.push(['test','example.org', ((i * 2654435761) | 0) / 8192, null]);

function bundle(file) {
  const bytes = buildSync({ entryPoints: [file], format: 'esm', target: 'es2022', bundle: true,
    minify: true, write: false, legalComments: 'none' }).outputFiles[0].contents;
  console.log(file, 'minified / gzip / brotli', bytes.length, gzipSync(bytes, {level: 9}).length,
    brotliCompressSync(bytes).length);
  return 'data:text/javascript;base64,' + Buffer.from(bytes).toString('base64');
}
const input = { cases, reference: bundle('out/css/src/crypto.js'), vetch: bundle('adapters/content-scope.mjs') };

async function check({ cases, reference, vetch }) {
  const { getDataKeySync: original } = await import(reference);
  const { getDataKeySync: compiled } = await import(vetch);
  for (const [a,b,x,expected] of cases) {
    const actual = compiled(a,b,x);
    if (actual !== original(a,b,x) || (expected && expected !== actual) || !/^[0-9a-f]{64}$/.test(actual))
      throw Error('Mismatch at ' + JSON.stringify([a,b,x]));
  }
  for (const fn of [compiled, original]) {
    for (const args of [['\ud800','',''], ['','','\udc00']]) {
      try { fn(...args); throw Error('Expected malformed UTF-16 rejection'); }
      catch (err) { if (!(err instanceof URIError)) throw err; }
    }
  }
  for (const x of [NaN, Infinity, -Infinity, 2**53]) {
    try { compiled('','',x); throw Error('Expected checksum range rejection'); }
    catch (err) { if (!(err instanceof RangeError)) throw err; }
  }
  const times = [];
  let sink = 0;
  for (const x of ['test', 12345, 0.03125]) {
    const row = { x, original: [], compiled: [] };
    const order = Object.entries({ original, compiled });
    for (let trial = 0; trial < 8; ++trial) {
      for (const [name, fn] of order) {
        const start = performance.now();
        for (let i = 0; i < 500; ++i) sink ^= fn('test','example.org',x).charCodeAt(i % 64);
        if (trial) row[name].push((performance.now() - start) * 2);
      }
      order.reverse();
    }
    times.push(row);
  }
  globalThis.dataKeySink = sink;
  return { checked: cases.length, times };
}
// Sweep the partial-word length transitions in the unbundled modules too.
const { getDataKeySync: raw } = await import('./adapters/content-scope.mjs');
const { getDataKeySync: oracle } = await import(input.reference);
for (let i = -2000; i <= 2000; ++i) {
  const x = i * 2**40 + 0.125;
  assert.equal(raw('fixture', 'example.org', x), oracle('fixture', 'example.org', x), String(i));
}
console.log('4001 numeric padding cases passed');
const node = await check(input);
const browser = await chromium.launch();
try {
  const page = await browser.newPage({ serviceWorkers: 'block' });
  await page.route('**/*', route => route.abort());
  const chrome = await page.evaluate(check, input);
  const results = { commit, nodeVersion: process.version, chromiumVersion: browser.version(), node, chrome };
  writeFileSync('out/content-scope-results.json', JSON.stringify(results, null, 2) + '\n');
  const median = a => [...a].sort((a,b) => a-b)[3];
  for (const [name, result] of Object.entries({ node, chrome })) {
    console.log(name, result.checked, 'matches, median µs per call (original, compiled)');
    for (const row of result.times) console.log(row.x, median(row.original), median(row.compiled));
  }
} finally {
  await browser.close();
}
