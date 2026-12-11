// Test-only hook observing the identity returned by the real checked boundary.
import {dom_read_json as checked} from './dom-checked.mjs';

export function dom_read_json(key) {
    const wire = checked(key);
    globalThis.afterCheckedWire?.(wire);
    return wire;
}
