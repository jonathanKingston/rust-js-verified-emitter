import { update, update_mut } from "../dist/counter.mjs";
import { render } from "../dist/host.mjs";
import { scan } from "../dist/scanner.mjs";

const next: number = update(4, true);
const mutated: number = update_mut(4, true);
const show: (count: number) => void = render;
const state: { phase: number; headings: number } = scan(Uint8Array.of(35, 32), 0, 0);

// @ts-expect-error Rust expects an integer-shaped number, not a string.
update("4", true);
// @ts-expect-error The action must be a boolean.
update(4, 1);
// @ts-expect-error The scanner borrows a Uint8Array, not a JavaScript array.
scan([35, 32], 0, 0);
