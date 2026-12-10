import * as a from '../target/browser-fixtures/llbc-records.mjs';
import * as b from '../target/browser-fixtures/llbc-rewrite.mjs';
const r=b.rewrite(7,true,false);const count:number=r.before.count;const enabled:boolean=r.alias.enabled;const observed:number=r.observed;void count;void enabled;void observed;
const compatible:ReturnType<typeof a.snapshot>=r;void compatible;
// @ts-expect-error field result stays numeric
const invalid:string=r.before.count;
// @ts-expect-error bool selector stays Boolean
b.rewrite(7,true,1);
// @ts-expect-error private helper stays private
a.advance(r.before);
// @ts-expect-error no arbitrary empty-record field
a.empty().missing;

import * as keywords from '../target/browser-fixtures/llbc-keywords.mjs';
const k=keywords.keywords(1,true);const numeric:number=k.type;const flag:boolean=k.default;void numeric;void flag;
// @ts-expect-error reserved-name numeric field stays typed
const badKeyword:string=k.type;
