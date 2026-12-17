// One public match, both directly and behind a shared borrow. Use the same
// observations in Node and Chromium, including every throwing prefix.
const words = [0, 1, 2, 37, 0x7fffffff, 0x80000000, 0xffffffff];
const inputs = words.map(a => [0,a,0]).concat(words.flatMap(a => words.map(b => [1,a,b])), [[2,0,0]]);
function expect(actual, expected) {
  if (!Object.is(actual, expected)) throw Error('payload read ' + String(actual) + ' / ' + String(expected));
}
function call(fn, input, token) {
  try { return fn(input); } catch (e) {
    if (token && token === e) return 'stopped';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return 'invalid';
    throw e;
  }
}

function fixture(name, tags, left, right) {
  const pick = name === 'classify';
  const fields = [['_0'], [left, right], []];
  const make = (kind,a,b) => ({$tag:tags[kind],...kind === 0 ? {_0:a} : kind === 1 ? {[left]:a,[right]:b} : {}});
  function history(fn, first, second, cut) {
    const log = [], token = {};
    const trace = ['?$tag','$tag',...fields[first].flatMap(k => ['?'+k,k,k,k]),
      '*','?$tag',...fields[first].map(k => '?'+k),'$tag',...fields[second]];
    function mark(k) {
      log.push(k);
      if (log.length === cut) throw token;
    }
    let matched = false, tagsRead = 0;
    const value = new Proxy(make(first,1,2), {
      ownKeys(t) {
        mark('*');
        return Reflect.ownKeys(t);
      },
      getOwnPropertyDescriptor(t,k) {
        mark('?' + k);
        return Reflect.getOwnPropertyDescriptor(t,k);
      },
      get(t,k,r) {
        expect(r,value);
        mark(k);
        if (k === '$tag' && ++tagsRead === 2) {
          // After validation the same object can expose a new variant.
          for (const old of fields[first]) delete t[old];
          Object.assign(t, make(second,8,9));
          matched = true;
        }
        if (matched && k === left) t[right] = 13;
        return t[k];
      },
    });
    expect(call(fn,value,token), cut ? 'stopped' : [pick ? 8 : 16,21,0][second]);
    expect(log.join(),trace.slice(0,cut || trace.length).join());
    return trace.length;
  }
  function check(api, native) {
    expect(Object.keys(api).join(),name);
    const fn = api[name];
    const results = inputs.map(row => call(fn,make(...row)));
    expect(results.join('\n'),native.trimEnd());
    expect(fn(make(0,-0,0)),-0);
    expect(fn(make(1,-0,-0)),-0);
    const bad = [null,{},[],Object.create(make(0,2,3)),{$tag:'other'},{$tag:tags[0]},
      {...make(2,0,0),extra:0},{$tag:tags[1],[left]:1}];
    for (const x of [-1,2**32,1.5,NaN,Infinity,'0',false,0n,null,undefined,{},[]])
      bad.push(make(0,x,0),make(1,x,1),make(1,2,x));
    for (const x of bad) expect(call(fn,x),'invalid');
    let histories = 0, cuts = 0;
    for (const i of fields.keys()) for (const j of fields.keys()) {
      const n = history(fn,i,j,0);
      histories++;
      for (let k = 1; k <= n; k++) {
        history(fn,i,j,k);
        cuts++;
      }
    }
    return {valid: results.length, panics: results.filter(v => v === 'panic').length,
      signedZero: 2, invalid: bad.length, histories, cuts};
  }
  // These changes violate the input contract after validation. Preserve the
  // stricter shared refusal and record the old unchecked behavior separately.
  function lateInvalid(api, legacy) {
    for (const [kind,wrong,expected] of [[0,null,pick ? 3 : 6],[0,'bad',pick ? 'bad' : 'badbad'],[1,-1,-2]]) {
      let count = 0;
      const input = new Proxy(make(kind,3,4), {
        get(t,k) {
          if (k === '$tag') return ++count === 2 && wrong === null ? 'unknown' : t[k];
          return count === 2 && wrong !== null ? wrong : t[k];
        }
      });
      expect(call(api[name],input),legacy ? expected : 'invalid');
      expect(count,2);
    }
  }
  return {names:[name],inputs,check,lateInvalid,
    expected:{valid:57,panics:pick ? 12 : 14,signedZero:2,invalid:44,histories:9,cuts:99}};
}

export const borrowed = fixture('perimeter',['Circle','Rect','Empty'],'w','h');
export const direct = fixture('classify',['One','Two','Neither'],'left','right');
