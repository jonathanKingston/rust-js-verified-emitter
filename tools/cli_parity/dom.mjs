// Exercise the actual checked DOM tables and entry modules from build.sh.
// Browser behavior and callback proofs stay in the existing application gates.
import assert from 'node:assert/strict';
import {buildSync} from 'esbuild';
import {copyFileSync, mkdirSync, readdirSync} from 'node:fs';
import {join} from 'node:path';
import {hash, load, matchPair, read, root, run, save, success} from './checks.mjs';

function bundle(dir, assets) {
  const options = {absWorkingDir:dir,entryPoints:['todo-entry.mjs'],bundle:true,format:'esm',target:'es2024',
    banner:{js:'// Generated from Rust LLBC and Lean browser bindings.'},metafile:true,write:false};
  const build = buildSync(options);
  assert.deepEqual(Object.keys(build.metafile.inputs).sort(),[...assets,'todo-dom.mjs'].sort());
  assert.equal(build.outputFiles.length,1);
  assert.deepEqual(build.outputFiles[0].contents,buildSync(options).outputFiles[0].contents);
  save(join(dir,'todo-app.mjs'),build.outputFiles[0].text);
  const expected = [...assets,'todo-dom.mjs','todo-dom.d.mts','todo-app.mjs'].sort();
  assert.deepEqual(readdirSync(dir).sort(),expected);
  return Object.fromEntries(expected.map(name=>[name,hash(join(dir,name))]));
}

export async function checkDom({inputs,bin,path,old,direct,bridge,compare,unknown,storage}) {
  const generator = join(bin,'webidl-dom-bindgen');
  const idl = path('idl');
  success(run(generator,[join(root,'node_modules/@webref/idl'),idl]),'production Web IDL generator');
  assert.equal(hash(join(idl,'webidl.rs')),hash(join(root,'browser-rust/js-dom/src/webidl.rs')));
  assert.equal(hash(join(idl,'core-dom-hosts.json')),hash(join(root,'emitter/CORE-DOM-HOSTS.json')));
  const revision = read(join(inputs,'original/source-revision')).trim();
  assert.equal(revision,read(join(root,'tools/fixtures/original-todo-revision')).trim());
  const result = {revision,generator:hash(generator)};
  for (const name of ['revised','original']) {
    const revised = name==='revised';
    const names = revised ? ['mount','unmount'] : ['mount','on_event','unmount'];
    const source = join(inputs,name,'todo-dom.llbc');
    const policy = join(inputs,name,'dom-bindings.json');
    const table = load(policy);
    assert.deepEqual(table.export_only,names);
    assert.equal(table.callback_state,revised?'mount':undefined);
    assert.deepEqual(Object.keys(table.imports).sort(),Object.keys(table.host_signatures).sort());
    for (const [symbol,link] of Object.entries(table.imports)) assert.deepEqual(link,['./dom-checked.mjs',symbol]);
    const receipt = {source:hash(source),bindings:hash(policy)};
    const flags = ['--host-bindings',policy,'--wire-views'];
    direct(name+'-no-external',source,names,{flags,reason:storage});
    flags.push('--external-views');
    bridge(name,source,policy,revised?unknown('callback_state',1,17):unknown('host_signatures',1,85));
    const repeat = direct(name+'-repeat',source,names,{flags});
    const files = [];
    for (const backend of ['legacy','direct']) {
      const dir = path(name+'/'+backend+'/dist');
      mkdirSync(dir,{recursive:true});
      const assets = ['dom-checked.mjs','todo-entry.mjs'];
      for (const file of assets) copyFileSync(join(inputs,name,'dist',file),join(dir,file));
      if (revised) {
        assets.push('dom-idl.mjs');
        copyFileSync(join(idl,'dom-idl.mjs'),join(dir,'dom-idl.mjs'));
      }
      const output = join(dir,'todo-dom.mjs');
      if (backend==='legacy') {
        assets.push('scalar.mjs');
        copyFileSync(join(inputs,'scalar.mjs'),join(dir,'scalar.mjs'));
        old(name,source,policy,null,output);
      } else {
        direct(name,source,names,{flags,output});
        matchPair(output,repeat);
      }
      receipt[backend] = bundle(dir,assets);
      files.push(output);
    }
    await compare(...files,names);
    assert.equal(hash(source),receipt.source);
    assert.equal(hash(policy),receipt.bindings);
    result[name] = receipt;
  }
  return result;
}
