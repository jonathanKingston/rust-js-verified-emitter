import assert from 'node:assert/strict';
import {buildSync} from 'esbuild';
import {cpSync, mkdirSync, readdirSync} from 'node:fs';
import {join} from 'node:path';
import {hash, load, moduleAt, read, root, save} from './checks.mjs';

const d3Entry = 'dist/d3-format.mjs';
const d3Input = 'node_modules/d3-format/' + d3Entry;

export async function checkPackage(dir) {
  // Only the browser inputs of verify_shared_counter.py are copied into the
  // site. Keep every oracle and the diagnostic bundle outside the site.
  const site = join(dir,'site');
  mkdirSync(site);
  const files = {};
  for (const part of ['browser','dist','node_modules/d3-format']) {
    cpSync(join(dir,part),join(site,part),{recursive:true});
    const originals = part==='dist' ? dir : root;
    for (const name of readdirSync(join(site,part),{recursive:true,withFileTypes:true})) {
      if (name.isDirectory()) continue;
      assert(name.isFile());
      const key = join(name.parentPath,name.name).slice(site.length+1);
      files[key]=hash(join(site,key));
      assert.equal(files[key],hash(join(originals,key)),key);
    }
  }
  const npm = load(join(site,'node_modules/d3-format/package.json'));
  assert.equal(npm.version,load(join(root,'package-lock.json')).packages['node_modules/d3-format'].version);
  assert.equal(npm.exports['.'].default,'./'+d3Entry);
  for (const page of ['index.html','test.html']) {
    const map = read(join(site,'browser',page)).match(/<script type="importmap">([\s\S]*?)<\/script>/);
    assert.deepEqual(JSON.parse(map[1]).imports,{'d3-format':'../'+d3Input});
  }
  const options = {absWorkingDir:site,entryPoints:['browser/main.mjs'],bundle:true,format:'esm',
    platform:'browser',target:'es2024',metafile:true,write:false};
  const {outputFiles,metafile} = buildSync(options);
  const inputs = Object.keys(metafile.inputs);
  assert.deepEqual(inputs.sort(),
    ['browser/host.mjs','browser/main.mjs','dist/counter.mjs','dist/host.mjs',d3Input]);
  for (const file of inputs) assert(Object.hasOwn(files,file),file);
  assert.equal(outputFiles.length,1);
  assert.deepEqual(outputFiles[0].contents,buildSync(options).outputFiles[0].contents);
  const bundle = join(dir,'bundle.mjs');
  save(bundle,outputFiles[0].text);
  for (const entry of [join(site,'browser/main.mjs'),bundle]) {
    const clicks = {};
    const writes = [];
    const token = {};
    let fail = false;
    globalThis.document = {
      getElementById(id) {
        if (id==='count') return {set textContent(value) { if (fail) throw token; writes.push(value); }};
        return {addEventListener(event,fn) { assert.equal(event,'click'); clicks[id]=fn; }};
      },
    };
    try {
      await moduleAt(entry);
      assert.deepEqual(writes,['0']);
      clicks.decrement();
      for (let i=0; i<11; i++) clicks.increment();
      assert.deepEqual(writes,['0','0','1','2','3','4','5','6','7','8','9','10','10']);
      fail = true;
      assert.throws(clicks.decrement,e=>e===token);
      fail = false;
      clicks.decrement();
      assert.equal(writes.at(-1),'8'); // The first decrement committed before render threw.
    } finally {
      delete globalThis.document;
    }
  }
  return {files,bundle:hash(bundle)};
}
