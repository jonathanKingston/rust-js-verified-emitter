// Generate both frontends from the freshly built counter controls. Names are
// manifest data; the compiler must construct every JS export through Oxc.
import {execFileSync, spawnSync} from 'node:child_process';
import {mkdirSync, writeFileSync, copyFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {requireLeanRejection} from './lean_rejection.mjs';
import {requireAbsent} from './record_rejection_checks.mjs';
import {names, checkExports} from './export_name_checks.mjs';
const [stage, root] = process.argv.slice(2);
const output = join(root, 'target/browser-fixtures/export-names');
mkdirSync(output, {recursive: true});
const emitter = join(root, 'target/emitter/debug/scalar-unit-emit');
const reference = (await import(pathToFileURL(join(stage, 'dist/counter.mjs')))).update;
const types = [];
for (const [frontend, input, selected] of [
  ['llbc', join(stage, 'counter.llbc'), 'update_count'],
  ['aeneas', join(stage, 'dist/counter-aeneas.json'), 'CounterModel.update_count'],
]) {
  const manifest = {roots: [selected], exports: names.map(name => ({name, function: 0})), boundary: 'checked_rust_scalars'};
  const config = join(output, `${frontend}.json`);
  writeFileSync(config, JSON.stringify(manifest));
  const module = join(output, `${frontend}.mjs`);
  execFileSync(emitter, [frontend, input, config, module]);
  checkExports(await import(pathToFileURL(module)), reference);
  types.push(`import * as ${frontend} from './${frontend}.mjs';`,
    `import ${frontend}Default from './${frontend}.mjs';`,
    `const ${frontend}Result: number = ${frontend}Default(1, true); void ${frontend}Result;`);
  for (const name of names) {
    types.push(`{ const result: number = ${frontend}[${JSON.stringify(name)}](1, true); void result;`,
      '// @ts-expect-error Boolean parameter is required.',
      `${frontend}[${JSON.stringify(name)}](1, 0); }`);
  }
  types.push('// @ts-expect-error Private declaration alias must not leak.', `${frontend}.$Export2(1, true);`);
  for (const name of ['', 'x;evil()', 'x\n', 'a-b', '1x', '"default"', 'x\\u0061', 'λ']) {
    writeFileSync(config, JSON.stringify({...manifest, exports: [{name, function: 0}]}));
    const refused = join(output, 'refused.mjs');
    const outputs=[refused,join(output,'refused.d.mts')];
    requireAbsent(outputs,frontend+' invalid export before');
    const result = spawnSync(emitter, [frontend, input, config, refused], {encoding: 'utf8'});
    requireLeanRejection(result,frontend+' invalid export '+JSON.stringify(name),name===''?'EmptyExport':'InvalidName');
    requireAbsent(outputs,frontend+' invalid export after');
  }
}
writeFileSync(join(output, 'types.mts'), types.join('\n'));
execFileSync('node', [join(root, 'node_modules/typescript/bin/tsc'), '--noEmit', '--strict', '--module', 'NodeNext', join(output, 'types.mts')], {stdio: 'inherit'});
copyFileSync(join(stage, 'dist/counter.mjs'), join(output, 'reference.mjs'));
copyFileSync(join(stage, 'dist/scalar.mjs'), join(output, 'scalar.mjs'));
console.log(`Both shared frontends passed ${names.length} export aliases, signed-zero/boundary parity, invalid-name refusals and TypeScript checks.`);
