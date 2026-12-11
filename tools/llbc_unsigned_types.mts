import * as host from '../target/llbc-unsigned-source/host.mjs';
import * as wasm32 from '../target/llbc-unsigned-source/wasm32.mjs';
const hostSize: number | bigint = host.size(18446744073709551615n);
const target32Size: number = wasm32.size(4294967295);
const byte: number = host.byte(255);
const narrow: number = host.narrow_word(hostSize);
const field: number | bigint = host.snapshot(hostSize, byte).size;
const target32Field: number = wasm32.snapshot(target32Size, byte).size;
const flag: boolean = host.ge_size(hostSize, narrow);
void [hostSize, target32Size, byte, narrow, field, target32Field, flag];
// @ts-expect-error u8 parameters require Number primitives.
host.byte(1n);
// @ts-expect-error usize32 parameters require Number primitives.
wasm32.size(1n);
// @ts-expect-error string coercion is outside the boundary.
host.size('1');
