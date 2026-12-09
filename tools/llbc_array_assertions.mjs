// Pure assertion/oracle adapter for freshly extracted modules. Handwritten test
// infrastructure, distinct from compiler output and retained schema-only data.
export const arrayFunctions = {
  byte_at: ['usize','u8'], word_at: ['usize','u32'], size_at: ['usize','usize'],
  four_at: ['usize'], singleton_at: ['usize'], empty_at: ['usize'],
  cast_index: ['u32'], unused_read: ['usize'],
  before_checked: ['usize','u32'], after_checked: ['usize','u32'],
};
export function arrayCases(bits) {
  const max = (1n << BigInt(bits)) - 1n;
  const indices = [0n,1n,2n,3n,4n,4294967295n];
  if (bits === 64) indices.push(4294967296n,9007199254740991n,9007199254740992n,9007199254740993n,max);
  const rows = [];
  for (const [name,kinds] of Object.entries(arrayFunctions)) {
    const candidates = kinds[0] === 'u32' ? indices.filter(n => n <= 4294967295n) : indices;
    for (const index of candidates) {
      const tails = kinds.length === 1 ? [[]] : name === 'byte_at' ? [[0n],[255n]] :
        name === 'size_at' ? [[0n],[max]] : [[0n],[4294967295n]];
      for (const tail of tails) {
        let values = [7n,11n];
        if (name === 'byte_at' || name === 'word_at' || name === 'size_at') values = [tail[0], name === 'byte_at' ? 251n : name === 'word_at' ? 4294967295n : max];
        if (name === 'four_at') values = [7n,11n,19n,23n];
        if (name === 'singleton_at') values = [17n];
        if (name === 'empty_at') values = [];
        if (name === 'cast_index') values = [29n,31n];
        let expected = index >= BigInt(values.length) ? 'panic' : String(values[Number(index)]);
        if (name === 'unused_read' && expected !== 'panic') expected = '41';
        if (name === 'before_checked' && expected !== 'panic') {
          const value = BigInt(expected) + tail[0]; expected = value > 4294967295n ? 'panic' : String(value);
        }
        if (name === 'after_checked') {
          const sum = tail[0] + 1n;
          expected = sum > 4294967295n || expected === 'panic' || sum + BigInt(expected) > 4294967295n ? 'panic' : String(sum + BigInt(expected));
        }
        rows.push({name,kinds,args:[index,...tail].map(String),expected});
      }
    }
  }
  return rows;
}
export function checkLlbcArrays(m,bits) {
  const check = (ok,label) => { if (!ok) throw Error(label); };
  const panic = f => { let e; try { f(); } catch (error) { e=error; } check(e?.constructor === Error && e.message === 'Rust panic','source bounds panic'); };
  check(Object.keys(m).sort().join(',') === Object.keys(arrayFunctions).sort().join(','),'declared scalar exports only');
  check(m.four_at(0) === 7 && m.four_at(3) === 23 && m.singleton_at(0) === 17,'literal lengths and endpoints');
  check(Object.is(m.byte_at(-0,-0),-0) && Object.is(m.word_at(-0,-0),-0) && Object.is(m.size_at(-0,-0),-0),'source element SameValue zero');
  panic(() => m.unused_read(2)); panic(() => m.empty_at(0));
  if (bits === 64) {
    check(m.size_at(0n,1n) === 1 && m.size_at(1n,0) === 18446744073709551615n,'canonical usize elements and indices');
    const RealNumber = Number; let conversions=0;
    globalThis.Number = new Proxy(RealNumber,{apply(target,self,args){conversions++;return Reflect.apply(target,self,args)}});
    try { for (const index of [9007199254740993n,18446744073709551615n]) panic(() => m.size_at(index,0)); check(conversions===0,'full-width bounds before conversion'); }
    finally { globalThis.Number=RealNumber; }
  }
  let touches=0; const hostile = {[Symbol.toPrimitive](){touches++;return 0}};
  for (const value of [hostile,'constructor',Symbol(),NaN,Infinity,-1,0.5]) {
    let e; try { m.four_at(value); } catch (error) { e=error; }
    check(e?.constructor===RangeError,'public scalar admission');
  }
  check(touches===0,'no coercion');
}
