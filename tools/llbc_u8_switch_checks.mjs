import fs from 'node:fs';import {pathToFileURL} from 'node:url';
import {cases,bridgeCases,checkRows,checkBoundary} from './llbc_u8_switch_assertions.mjs';
const [file,mode,wasm]=process.argv.slice(2);if(!['source','bridge'].includes(mode))throw Error('expected source/bridge control');
const module=await import(pathToFileURL(file));const control=wasm?(await WebAssembly.instantiate(fs.readFileSync(wasm),{})).instance.exports:null;const rows=mode==='source'?cases():bridgeCases();checkRows(module,rows,control);if(mode==='source')checkBoundary(module);
console.log('U8 SWITCH '+mode.toUpperCase()+' COMPLETE '+rows.length);
