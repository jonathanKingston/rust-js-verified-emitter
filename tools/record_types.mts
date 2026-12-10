import * as m from '../target/browser-fixtures/records.mjs';
const r=m.snapshot(7,true);
const count:number=r.before.count;
const changed:number=r.after.count;
const enabled:boolean=r.alias.enabled;
const observed:number=r.observed;
const empty:{}=m.empty();
void count;void changed;void enabled;void observed;void empty;
// @ts-expect-error record count remains numeric
const wrong:string=r.after.count;
// @ts-expect-error record Boolean fields stay Boolean
const alsoWrong:number=r.alias.enabled;
// @ts-expect-error scalar public inputs remain checked Numbers
m.snapshot(r,true);
// @ts-expect-error private update helpers are absent
m.advance(r.before);
// @ts-expect-error empty record has no arbitrary members
m.empty().missing;
