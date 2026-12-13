// Shared between Chromium and Node. Validation runs even on the unused arm.
export function checkTextValues(choices, linked) {
  const check = value => { if (!value) throw new Error('incorrect text projection'); };
  check(choices.choose('🍂', '\0', false) === '\0');
  check(choices.first(true, 'a\u0301', 'é') === 'a\u0301');
  check(choices.swap('x', true, '雪') === '雪');
  check(choices.repeat('\ufeff', '', false) === '\ufeff');
  check(linked.trimmed('\u0085\ufeff\u3000') === '\ufeff');
  check(linked.trimmed_empty('  \u0085') && !linked.see(' ') && linked.see(''));
  let invalid = 0;
  const bad = (f, args, diagnostic = 'Invalid Rust value') => {
    try { f(...args); } catch (error) {
      if (!(error instanceof TypeError) || error.message !== diagnostic) throw error;
      invalid++;
      return;
    }
    throw new Error('invalid text boundary accepted');
  };
  for (const x of [null,undefined,{},[],1,false,'\ud800','\udc00','a\ud800z',new String('x'),
      new Proxy({},{get(){ throw new Error('unexpected coercion'); }})]) {
    for (const fn of Object.values(linked)) bad(fn, [x]);
    for (const s of [true,false]) {
      for (const [a,b] of [[x,'ok'],['ok',x]]) {
        bad(choices.choose,[a,b,s]);
        bad(choices.repeat,[a,b,s]);
        bad(choices.swap,[a,s,b]);
        bad(choices.first,[s,a,b]);
      }
    }
  }
  bad(choices.first,[0,null,''], 'Expected a Rust bool');
  bad(choices.swap,['',0,null], 'Expected a Rust bool');
  bad(choices.choose,['',null,0]);
  // Both input guards must reach the original string method in order.
  // Restore it even on the injected failure.
  const original = String.prototype.isWellFormed;
  for (const stop of [1,2,3]) {
    const seen = [], marker = new Error('text guard');
    let thrown;
    try {
      String.prototype.isWellFormed = function () {
        seen.push(this);
        if (seen.length === stop) throw marker;
        return original.call(this);
      };
      check(choices.repeat('first','unused',false) === 'first');
    } catch (error) { thrown = error; }
    finally { String.prototype.isWellFormed = original; }
    check(thrown === (stop < 3 ? marker : undefined));
    check(seen.join(',') === (stop === 1 ? 'first' : 'first,unused'));
  }
  return invalid;
}
