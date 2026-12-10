// Test corpus shared by Node and browser; the Rust workload is unchanged.
const encoder = new TextEncoder();
export function scannerCases() {
  const cases = [];
  function add(bytes, phase = 0, headings = 0) {
    cases.push({phase, headings, chunks: [Array.from(bytes)]});
    cases.push({phase, headings, chunks: Array.from(bytes, b => [b])});
    for (let split = 0; split <= bytes.length; split++) {
      cases.push({phase, headings, chunks: [Array.from(bytes.slice(0, split)), Array.from(bytes.slice(split))]});
    }
  }
  for (const text of ['', '# Heading\nbody\n# Next\n', '# \n## other\n # indented\n#no space\n#', '# Hé🦀\r\n# Next\n', '\0# mid-line\n# end']) add(encoder.encode(text));
  add(encoder.encode(' heading\n'), 1, 32);
  add(encoder.encode('# third'), 2, 2);
  add(encoder.encode('# overflow'), 0, 0xffffffff);
  add(encoder.encode('body\n#'), 0, 0xffffffff);
  for (let byte = 0; byte < 256; byte++) {
    for (const phase of [0, 1, 2, 0xffffffff]) add(Uint8Array.of(byte), phase, 0);
  }
  return cases;
}
export function observeScanner(scan, input) {
  let {phase, headings} = input;
  try {
    for (const chunk of input.chunks) ({phase, headings} = scan(Uint8Array.from(chunk), phase, headings));
    return `${phase} ${headings}`;
  } catch (error) {
    if (error.constructor !== Error || error.message !== 'Rust panic') throw error;
    return 'panic';
  }
}
export function checkScannerBoundary(scan, assert) {
  const bytes = Uint8Array.of(99, 35, 32, 99).subarray(1, 3);
  assert.deepEqual(scan(bytes, 0, 0), {phase: 2, headings: 1});
  assert.deepEqual(Array.from(bytes), [35, 32]);
  for (const value of [[], [35,32], new ArrayBuffer(0), new DataView(new ArrayBuffer(0)), new Uint8ClampedArray(), '', undefined]) {
    assert.throws(() => scan(value, 0, 0), e => e.constructor === TypeError && e.message === 'Expected a Rust byte slice');
  }
  let coercions = 0;
  const hostile = {[Symbol.toPrimitive]() {coercions++; throw Error('coercion');}};
  assert.throws(() => scan(hostile, hostile, hostile), e => e.constructor === TypeError && e.message === 'Expected a Rust byte slice');
  for (const value of [-1, 0.5, NaN, Infinity, 4294967296, 0n, '0', hostile]) {
    assert.throws(() => scan(new Uint8Array(), value, 0), e => e.constructor === RangeError && e.message === 'Expected a Rust u32');
    assert.throws(() => scan(new Uint8Array(), 0, value), e => e.constructor === RangeError && e.message === 'Expected a Rust u32');
  }
  assert.equal(coercions, 0);
  // Preserve the current ordinary-property policy, including its exotic edge.
  const prototypeOnly = Object.create(Uint8Array.prototype, {length: {value: 0}});
  assert.deepEqual(scan(prototypeOnly, 1, 2), {phase: 1, headings: 2});
  assert.throws(() => scan(new Proxy(new Uint8Array(), {}), 0, 0), TypeError);
  const zero = scan(new Uint8Array(), -0, -0);
  assert.equal(zero.phase, -0);
  assert.equal(zero.headings, -0);
  assert.throws(() => scan(Uint8Array.of(35, 32), 0, 0xffffffff), e => e.constructor === Error && e.message === 'Rust panic');
  assert.deepEqual(scan(Uint8Array.of(35, 32), 0, 0), {phase: 2, headings: 1});
}

// Ordinary-property compatibility controls, including the two changing-length
// regressions observed separately from the stable native-Rust history corpus.
// These do not establish all-exotic/native-JS representation preservation.
export function checkScannerChangingLength(scan, legacy, assert) {
  function observe(implementation, sequence, behavior) {
    let reads=0, conversions=0;
    const view=Uint8Array.of(35,32), marker=Error('length getter');
    Object.defineProperty(view,'length',{get(){
      const n=sequence[Math.min(reads++,sequence.length-1)];
      if(behavior==='throw'&&reads===3)throw marker;
      if(behavior==='mutate'&&reads===3)view[1]=10;
      if(behavior==='object'&&reads===2)return {valueOf(){conversions++;return n;}};
      return n;
    }});
    try{return {result:implementation(view,0,0),reads,conversions};}
    catch(error){return {error:{name:error.constructor.name,message:error.message},reads,conversions};}
  }
  const controls=[[[2,2,0],'number'],[[2,2,2,0],'number'],[[2,2,0],'object'],[[2,'2',0],'number'],
    [[2,NaN],'number'],[[2,-1],'number'],[[2,2,2,0],'throw'],[[2,2,2,0],'mutate']];
  for(const [sequence,behavior] of controls)assert.deepEqual(observe(scan,sequence,behavior),observe(legacy,sequence,behavior));
  assert.deepEqual(observe(scan,[2,2,0],'number'),{result:{phase:1,headings:0},reads:3,conversions:0});
  assert.deepEqual(observe(scan,[2,2,2,0],'number'),{result:{phase:2,headings:1},reads:4,conversions:0});
  return controls.length;
}
