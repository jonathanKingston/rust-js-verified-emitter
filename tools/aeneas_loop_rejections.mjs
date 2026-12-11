// Only these source-bound adapter mutations may use their captured goal
// failures. This does not broaden the shared kernel false-claim matcher.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {requireLeanRejection} from './lean_rejection.mjs';
const receipt=JSON.parse(readFileSync(new URL('./fixtures/pr46-47-loop-adapter-refusals.json',import.meta.url)));
const byteVariant=JSON.parse(readFileSync(new URL('./fixtures/pr64-loop-result-adapter-refusals.json',import.meta.url)));
const current=JSON.parse(readFileSync(new URL('./fixtures/scanner-loop-result-adapter-refusals.json',import.meta.url)));
const vectorCurrent=JSON.parse(readFileSync(new URL('./fixtures/vector-loop-result-adapter-refusals.json',import.meta.url)));
const enumCurrent=JSON.parse(readFileSync(new URL('./fixtures/enum-loop-result-adapter-refusals.json',import.meta.url)));
const textCurrent=JSON.parse(readFileSync(new URL('./fixtures/text-loop-result-adapter-refusals.json',import.meta.url)));
const appendCurrent=JSON.parse(readFileSync(new URL('./fixtures/append-loop-result-adapter-refusals.json',import.meta.url)));
const optionalU32=JSON.parse(readFileSync(new URL('./fixtures/optional-u32-loop-result-adapter-refusals.json',import.meta.url)));
const actionResult=JSON.parse(readFileSync(new URL('./fixtures/action-result-loop-result-adapter-refusals.json',import.meta.url)));
const optionCurrent=JSON.parse(readFileSync(new URL('./fixtures/option-loop-result-adapter-refusals.json',import.meta.url)));
const hash=text=>createHash('sha256').update(text).digest('hex');
export function requireLoopAdapterRejection(result,kind,file,mutatedSource) {
 assert(Object.hasOwn(receipt.cases,kind),'unknown loop adapter mutation');
 const candidates=[receipt,byteVariant,current,vectorCurrent,enumCurrent,textCurrent,appendCurrent,optionalU32,optionCurrent,actionResult].flatMap(capture=>Object.hasOwn(capture.cases,kind)?[capture.cases[kind]]:[]);
 const captured=candidates.find(row=>row.mutatedSource===mutatedSource);
 assert(captured,'loop adapter source differs from every exact captured case');
 const input=captured.inputHashes.find(input=>input.path===captured.argv.at(-1));
 assert(input,'missing loop adapter source identity');assert.equal(hash(mutatedSource),input.sha256,'loop adapter source hash mismatch');
 requireLeanRejection(result,'Loop adapter '+kind);
 const originalFile=captured.argv.at(-1);
 assert.equal(result.stdout,captured.rawStreams.stdout.replaceAll(originalFile,file),'wrong case-specific loop adapter diagnostic');
 assert.equal(result.stderr,captured.rawStreams.stderr,'unexpected loop adapter stderr');
}
