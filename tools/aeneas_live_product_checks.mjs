// Shared browser and Node checks. Keep the guard and the later live reads
// distinct. A Rust value is stable, while a JS accessor can change or throw.
export function checkLiveProducts(legacy, candidate) {
  const ensure = (test, msg) => { if (!test) throw Error(msg); };
  let histories = 0, cuts = 0, invalid = 0;
  for (const [name, guard, field, initial, later] of [
    ['both', 'a', 'b', false, true],
    ['value', 'enabled', 'count', 1, 0xffffffff],
  ]) {
    const reads = name === 'both' ? 1 : 3;
    const invoke = (api, take, at, end) => {
      const trace = [], failure = {};
      let g = 0, f = 0;
      const mark = key => {
        trace.push(key);
        if (trace.length === at) throw failure;
      };
      const object = new Proxy({[guard]: true, [field]: initial}, {
        getOwnPropertyDescriptor(target, key) {
          mark('own:' + key);
          return Reflect.getOwnPropertyDescriptor(target, key);
        },
        get(target, key, receiver) {
          ensure(receiver === object, 'changed getter receiver');
          mark(key);
          return key === guard ? (g++ === 0 ? !take : take) : (++f <= reads ? initial : end);
        }
      });
      try {
        return {trace, result: api[name](object)};
      } catch (e) {
        if (e === failure) return {trace, stopped: true};
        if (e instanceof TypeError && e.message === 'Invalid Rust value') return {trace, refused: true};
        throw e;
      }
    };
    for (const take of [true, false]) {
      const trace = ['own:' + guard, guard, 'own:' + field, ...Array(reads).fill(field), guard];
      if (take) trace.push(field);
      for (let at = 0; at <= trace.length; at++) {
        const expected = at ? {trace: trace.slice(0, at), stopped: true}
          : {trace, result: take ? later : (name === 'both' ? false : 0)};
        for (const api of [legacy, candidate]) {
          const actual = invoke(api, take, at, later);
          ensure(JSON.stringify(actual) === JSON.stringify(expected), name + ' history at ' + at);
        }
        if (at) cuts++; else histories++;
      }
    }
    for (const value of [null, 3, [], {}, Object.create({[guard]: true, [field]: initial}),
                         {[guard]: 1, [field]: initial}, {[guard]: true, [field]: {}}]) {
      for (const api of [legacy, candidate]) {
        let error;
        try { api[name](value); } catch (e) { error = e; }
        ensure(error instanceof TypeError && error.message === 'Invalid Rust value', name + ' guard');
      }
      invalid++;
    }
    // A deliberately non-Rust value on a later getter is a stricter refusal.
    ensure(invoke(legacy, true, 0, null).result === null, 'changed legacy malformed control');
    ensure(invoke(candidate, true, 0, null).refused, 'late malformed value escaped');
  }
  return {histories, cuts, invalid};
}
