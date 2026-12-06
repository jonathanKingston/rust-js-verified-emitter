import { update, update_mut } from "../dist/counter.mjs";
import { render } from "../dist/host.mjs";

const next: number = update(4, true);
const mutated: number = update_mut(4, true);
const show: (count: number) => void = render;

// @ts-expect-error Rust expects an integer-shaped number, not a string.
update("4", true);
// @ts-expect-error The action must be a boolean.
update(4, 1);
