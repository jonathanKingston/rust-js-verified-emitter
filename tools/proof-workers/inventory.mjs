// Read-only source census. This is not a dynamic coverage measurement.
import {readdirSync, readFileSync, writeFileSync, existsSync} from 'node:fs';
import {join, relative, resolve} from 'node:path';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
function walk(directory) { return readdirSync(directory, {withFileTypes:true}).flatMap(entry => entry.isDirectory() ? walk(join(directory,entry.name)) : [join(directory,entry.name)]); }
const root = resolve(fileURLToPath(new URL('../..', import.meta.url)));
const describe = path => { const text=readFileSync(path,'utf8'); return {path:relative(root,path),sha256:createHash('sha256').update(text).digest('hex'),bytes:Buffer.byteLength(text),text}; };
const modules=walk(join(root,'proof')).filter(path=>path.endsWith('.lean')).map(describe).map(({text,...data})=>({...data,imports:[...text.matchAll(/^(?:(?:public|private|meta) )*import (?:all )?([^\n]+)/gm)].map(m=>m[1].trim())}));
const drivers=readdirSync(join(root,'tools')).filter(name=>/\.(mjs|py|sh)$/.test(name)).map(name=>describe(join(root,'tools',name))).filter(file=>/\blean\b|requireLeanRejection|Lean.*(?:check|proof)|proof.*Lean/i.test(file.text)).map(({text,...data})=>({...data,sites:text.split('\n').flatMap((line,index)=>/\blean\b|requireLeanRejection/.test(line)?[{line:index+1,text:line.trim()}]:[])}));
const pins=['rust-toolchain.toml','lean-toolchain','Cargo.lock','package-lock.json','emitter/Cargo.lock','crates/core-ir/Cargo.lock','crates/backend-js/Cargo.lock','crates/js-tooling/Cargo.lock','browser-rust/Cargo.lock'].map(path=>join(root,path)).filter(existsSync).map(describe).map(({text,...data})=>data);
const sourceHead=execFileSync('git',['rev-parse','HEAD'],{cwd:root,encoding:'utf8'}).trim();
const data={formatVersion:1,kind:'source-census-not-observed-check-counts',baseline:sourceHead,measuredBaseline:'850a3d3eb9681aa7de832ca892950929e0070bf0',sourceHead,modules,drivers,pins,limitations:['Import names and invocation sites are syntactic inventory; dynamically generated certificates and mutation counts require runtime stable-ID ledger.','No proof compilation or performance measurement performed.']};
writeFileSync(join(root,'tools/proof-workers/inventory.json'),JSON.stringify(data,null,2)+'\n');
console.log(`Inventoried ${modules.length} proof sources and ${drivers.length} proof-related tool sources.`);
