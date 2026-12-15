// This file runs unchanged in Node and Chromium.
const unhex = s => s === undefined ? undefined :
  Uint8Array.from({ length: s.length / 2 }, (_, i) => parseInt(s.slice(2*i, 2*i+2), 16));
const hex = b => Array.from(b, x => x.toString(16).padStart(2, '0')).join('');
const decode = row => ({ ...row, msg: unhex(row.message), k: unhex(row.key) });

async function web(msg, key) {
  const subtle = globalThis.crypto.subtle;
  if (key === undefined) return new Uint8Array(await subtle.digest('SHA-256', msg));
  const h = await subtle.importKey('raw', key, { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']);
  return new Uint8Array(await subtle.sign('HMAC', h, msg));
}

function check(name, result, row) {
  if (!(result instanceof Uint8Array) || hex(result) !== row.expected)
    throw Error(name + ' failed for ' + row.msg.length + ' bytes and key length ' + row.k?.length);
}

async function time(name, fn, {msg, k, iterations}) {
  const async = name === 'webcrypto';
  const n = async ? Math.max(100, Math.min(1000, iterations)) : iterations;
  let sink = 0;
  const samples = [];
  for (let trial = 0; trial < 8; trial++) {
    const start = performance.now();
    for (let i = 0; i < n; i++) {
      const result = async ? await fn(msg, k) : fn(msg, k);
      sink ^= result[i % 32];
    }
    if (trial) samples.push((performance.now() - start) * 1000 / n);
  }
  globalThis.benchmarkSink = sink;
  return { iterations: n, samples };
}

export async function suite({ cases, workloads, binaries, bench }) {
  const fixtures = cases.map(decode);
  for (const row of fixtures) row.before = row.msg.slice();
  const operations = workloads.map(decode);
  const results = {};
  async function run(name, original, minified) {
    let checked = 0;
    let emptyKeyRejections = 0;
    const supported = row => name !== 'direct' || row.k === undefined;
    for (const row of fixtures) {
      if (!supported(row)) continue;
      if (name === 'webcrypto') {
        if (row.k?.length === 0) {
          try {
            await original(row.msg, row.k);
          } catch (error) {
            if (error.name !== 'DataError') throw error;
            emptyKeyRejections++;
            continue;
          }
          throw Error('Web Crypto unexpectedly imported an empty key');
        }
        check(name, await original(row.msg, row.k), row);
      } else {
        check(name, original(row.msg, row.k), row);
        check(name + '.min', minified(row.msg, row.k), row);
      }
      if (row.msg.some((b, i) => b !== row.before[i])) throw Error('input changed');
      if (row.k && hex(row.k) !== row.key) throw Error('key changed');
      checked++;
    }
    const times = [];
    if (bench) for (const row of operations) times.push(supported(row) ? await time(name, original, row) : null);
    results[name] = { checked, emptyKeyRejections, times };
  }

  const { WebAssembly, fetch } = globalThis;
  try {
    globalThis.WebAssembly = undefined;
    globalThis.fetch = undefined;
    for (const name of ['sjcl', 'vetch', 'direct', 'binaryen']) {
      const original = await import('./adapters/' + name + '.mjs');
      const min = await import('./out/' + name + '.min.mjs');
      await run(name, original.default, min.default);
    }
  } finally {
    Object.assign(globalThis, { WebAssembly, fetch });
  }
  const { default: instantiate } = await import('./adapters/wasm.mjs');
  for (const [name, encoded] of Object.entries(binaries)) {
    const bytes = Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
    const min = await import('./out/' + name + '.min.mjs');
    await run(name, instantiate(bytes), min.default(bytes));
  }
  await run('webcrypto', web);
  return results;
}
