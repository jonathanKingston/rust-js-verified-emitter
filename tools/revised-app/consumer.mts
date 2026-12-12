import * as shared from "./shared.mjs";
import * as production from "./production.mjs";

const forward: typeof production = shared;
const reverse: typeof shared = production;
const first: void = forward.unmount(reverse.mount());
const second: void = reverse.unmount(forward.mount());
// @ts-expect-error named callbacks are private
shared.on_event(shared.mount(), 1, 1);
// @ts-expect-error the state is required
shared.unmount();
// @ts-expect-error callback handles have a nominal record layout
shared.unmount({ ...shared.mount(), listeners: [1] });
// @ts-expect-error the filter is a closed Rust enum
shared.unmount({ ...shared.mount(), model: { ...shared.mount().model, filter: 3 } });
// @ts-expect-error optional editing is a wrapper
shared.unmount({ ...shared.mount(), editing: 1 });
void [first, second];
