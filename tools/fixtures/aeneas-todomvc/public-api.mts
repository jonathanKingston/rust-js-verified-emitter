import { mount, on_event, unmount } from "./candidate.mjs";
import type * as llbc from "./llbc.mjs";
import type * as legacy from "./legacy.mjs";

type Equivalent<A, B> = [A] extends [B] ? ([B] extends [A] ? true : false) : false;
type Check<T extends true> = T;
export type PublicApi = [Check<Equivalent<typeof import("./candidate.mjs"), typeof llbc>>,
                         Check<Equivalent<typeof import("./candidate.mjs"), typeof legacy>>];

export function exercise(): void {
    const app = mount();
    app.model.tasks.push({ id: 1, done: false, title: "mutable task" });
    app.model.filter = 2;
    app.editing = { value: 1 };
    app.listeners.push({ raw: 1 });
    on_event(app, 2, 0);
    unmount(app);
}

// @ts-expect-error unmount requires the complete App
unmount({listeners: []});
// @ts-expect-error the action argument is numeric
on_event(mount(), "2", 0);
// @ts-expect-error the filter only has the three original values
mount().model.filter = 3;
