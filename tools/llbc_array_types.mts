// Actual generated scalar declarations; no public array/reference interface.
import * as host64 from '../target/llbc-array-source/host.mjs';
import * as target32 from '../target/llbc-array-source/wasm32.mjs';
const byte:number=host64.byte_at(0n,7);
const word:number=host64.word_at(0,7);
const full:number|bigint=host64.size_at(0n,18446744073709551615n);
const small:number=target32.size_at(0,4294967295);
void byte;void word;void full;void small;
// @ts-expect-error Genuine32 uses only Number indices.
target32.word_at(0n,7);
// @ts-expect-error Byte elements use Numbers.
host64.byte_at(0,7n);
// @ts-expect-error Arrays do not form the public input ABI.
host64.word_at([7,11],7);
// @ts-expect-error No standard index helper/reference export.
host64.index(0);
