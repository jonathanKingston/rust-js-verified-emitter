// Assemble only the public CLI section of the production distribution.
// Both real browser pages must resolve within this new directory.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {buildSync} from 'esbuild';
import {copyFileSync,mkdirSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {hash,load,moduleAt} from '../cli_parity/checks.mjs';

const args=process.argv.slice(2).map(p=>resolve(p));
assert.equal(args.length,2,'expected AUDIT NEW_SITE');
const [audit,site]=args;
const {packages,cases}=load(join(audit,'report.json'));
mkdirSync(site);
const files={};
function copy(from,key,digest) {
  assert(!Object.hasOwn(files,key));
  const dest=join(site,key);
  assert.equal(dest,site+'/'+key);
  assert(dest.startsWith(site+'/'));
  mkdirSync(dirname(dest),{recursive:true});
  copyFileSync(join(audit,from,key),dest);
  files[key]=hash(dest);
  assert.equal(files[key],digest);
}
for (const [name,digest] of Object.entries(packages.production.shared)) {
  copy('production/after','dist/'+name,digest);
}
for (const [name,digest] of Object.entries(packages.counter.files)) {
  if (name.startsWith('dist/')) assert.equal(files[name],digest);
  else copy('counter/site',name,digest);
}
for (const [name,digest] of Object.entries(packages.revised.page)) {
  if (name.startsWith('dist/')) assert.equal(files[name],digest);
  else copy('revised/site',name,digest);
}
for (const [label,entry] of Object.entries({
  counter:'counter',core:'counter-core',host:'host','scanner-host':'scanner',todo:'todo',revised:'todo-dom',
})) {
  const api=await moduleAt(join(site,'dist',entry+'.mjs'));
  assert.deepEqual(Object.keys(api),cases[label].exports,entry);
}
// esbuild includes source paths in the bytes. build.sh bundles the Todo
// application from inside dist and the browser entry from the site root.
for (const [base,entryPoints,banner,expected] of [
  ['', ['browser/main.mjs'],{},packages.counter.bundle],
  ['dist',['todo-entry.mjs'],{js:'// Generated from Rust LLBC and Lean browser bindings.'},files['dist/todo-app.mjs']],
]) {
  const out=buildSync({absWorkingDir:join(site,base),entryPoints,banner,bundle:true,platform:'browser',
    target:'es2024',format:'esm',metafile:true,write:false});
  for (const dep of Object.keys(out.metafile.inputs)) assert(Object.hasOwn(files,join(base,dep)),dep);
  assert.equal(out.outputFiles.length,1);
  const bytes=out.outputFiles[0].contents;
  assert.equal(createHash('sha256').update(bytes).digest('hex'),expected);
}
console.log('Verified',Object.keys(files).length,'staged files under',site);
