// Preparation only: materialize an isolated source snapshot and exact-command
// adapters. This module never runs Lean/Cargo/Charon/the gate.
import {readFileSync,writeFileSync,mkdirSync,existsSync,copyFileSync,readdirSync,symlinkSync,chmodSync,statSync} from 'node:fs';
import {join,resolve,dirname,relative} from 'node:path';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {measuredRevision,sourceSpec,buildSpec} from './source-specs.mjs';
export const baseline=measuredRevision;
const sha=data=>createHash('sha256').update(data).digest('hex');
const here=dirname(fileURLToPath(import.meta.url));
const shell=value=>"'"+String(value).replaceAll("'","'\\''")+"'";
function once(text,from,to){if(text.split(from).length!==2)throw Error('Expected unique adapter anchor: '+from);return text.replace(from,to);}
function files(directory){return readdirSync(directory,{withFileTypes:true}).flatMap(e=>e.isDirectory()?files(join(directory,e.name)):[join(directory,e.name)]);}
export function splitBuild(original){
 const spec=buildSpec(sha(original));
 const marker='(\n    cd "$aeneas/backends/lean"\n    lake env bash -c \'\n';
 if(original.split(marker).length!==2)throw Error('Missing unique lake block');
 const [prefix,rest]=original.split(marker),ending="    ' _ \"$staged\" \"$app\" \"$aeneas\"\n)\n";
 if(rest.split(ending).length!==2)throw Error('Missing unique lake terminator');
 let [body,footer]=rest.split(ending);
 const suites=[];
 for(const [id,exe,file,bundle]of spec.suites){
  const line=`        ${exe} "$2/tools/${file}" "$1" "$2"${bundle?' "$3"':''}\n`;
  body=once(body,line,'');suites.push({id,exe,file,bundle,line});
 }
 const artifacts=prefix.match(/^artifacts=\([\s\S]*?^    dom-checked\.mjs todo-entry\.mjs todo-app\.mjs\)\n/m)?.[0];
 if(!artifacts)throw Error('Artifact declaration changed');
 // Every original line belongs to exactly one serial phase or suite. Preserve
 // all original shell command bytes except four explicitly recorded path/lifetime anchors.
 let prepared=once(prefix,'app=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)','app="$PROOF_SOURCE_ROOT"');
 prepared=once(prepared,'staged=$(mktemp -d)','staged="$PROOF_STAGE_ROOT"\nmkdir -p "$staged"');
 prepared=once(prepared,"trap 'rm -rf -- \"$staged\"' EXIT",'# Run-owned stage is retained for evidence.');
 return {prepared,body,footer,artifacts,suites,originalHash:sha(original)};
}
export function prepare(config){
 const source=resolve(config.source),run=resolve(config.directory);
 if(existsSync(run))throw Error('Fresh run directory required');
 const revision=execFileSync('git',['rev-parse','HEAD'],{cwd:source,encoding:'utf8'}).trim();
 const spec=sourceSpec(revision);
 const untracked=execFileSync('git',['ls-files','--others','--exclude-standard','-z'],{cwd:source}).toString().split('\0').filter(Boolean);
 if(untracked.some(path=>!path.startsWith('tools/proof-workers/')))throw Error('Unreviewed untracked source outside tooling');
 const diff=execFileSync('git',['diff','--binary','HEAD'],{cwd:source});
 if(diff.length)throw Error('Tracked source changes require a separately reviewed baseline');
 const build=readFileSync(join(source,'tools/build.sh'),'utf8');
 const pinnedBuild=execFileSync('git',['show',`${revision}:tools/build.sh`],{cwd:source});
 if(sha(build)!==sha(pinnedBuild)||sha(build)!==spec.buildHash)throw Error('Exact build source hash mismatch');
 const parts=splitBuild(build),snapshot=join(run,'source'),stage=join(run,'stage'),adapters=join(run,'adapters');
 for(const name of ['bundle','realLean','realLake','nodeModules','preparedImportManifest'])if(!config[name])throw Error('Required configuration: '+name);
 for(const path of [snapshot,stage,adapters,join(run,'shim')])mkdirSync(path,{recursive:true});
 const tracked=execFileSync('git',['ls-files','-z'],{cwd:source}).toString().split('\0').filter(Boolean);
 const sourceHashes=[],toolingHashes=[];
 for(const file of tracked){const input=join(source,file),output=join(snapshot,file);mkdirSync(dirname(output),{recursive:true});copyFileSync(input,output);sourceHashes.push({path:file,sha256:sha(readFileSync(input)),bytes:statSync(input).size});}
 for(const input of files(here).sort()){const output=join(snapshot,'tools/proof-workers',relative(here,input));mkdirSync(dirname(output),{recursive:true});copyFileSync(input,output);toolingHashes.push({path:relative(here,input),sha256:sha(readFileSync(input))});}
 symlinkSync(resolve(config.nodeModules),join(snapshot,'node_modules'),'dir');
 const adapterHashes={};
 const emit=(name,text)=>{const path=join(adapters,name);writeFileSync(path,text);if(name.endsWith('.sh'))chmodSync(path,0o755);adapterHashes[name]=sha(text);return path;};
 const envHeader='#!/usr/bin/env bash\nset -euo pipefail\n';
 const prepareFile=emit('prepare.sh',parts.prepared);
 const commonFile=emit('common.sh',envHeader+parts.body);
 const capture='\n'+shell(process.execPath)+' '+shell(join(snapshot,'tools/proof-workers/artifacts.mjs'))+'\n';
 const publishFile=emit('publish.sh',envHeader+'app="$PROOF_SOURCE_ROOT"\nstaged="$PROOF_STAGE_ROOT"\n'+parts.artifacts+parts.footer+capture+'\nprintf complete > "$PROOF_SOURCE_ROOT/target/proof-pool-build-complete"\n');
 const originalFile=emit('original-build.sh',once(once(once(once(build,'app=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)','app="$PROOF_SOURCE_ROOT"'),'staged=$(mktemp -d)','staged="$PROOF_STAGE_ROOT"\nmkdir -p "$staged"'),"trap 'rm -rf -- \"$staged\"' EXIT",'# Run-owned stage retained.'),'lake env bash -c', '"$PROOF_WITH_ENV" bash -c')+capture);
 // Enter Lake first; then put the shim back in front, preserving its import env.
 const wrapper=emit('with-env.sh',envHeader+'cd "$PROOF_BUNDLE/backends/lean"\nexec "$PROOF_REAL_LAKE" env bash -c \'set -euo pipefail\nexport PROOF_REAL_LEAN="$PROOF_CONFIG_REAL_LEAN"\nexport PATH="$PROOF_SHIM:$PATH"\nexec "$@"\' _ "$@"\n');
 const direct=emit('outside-lake.sh',envHeader+'export PROOF_REAL_LEAN="$PROOF_CONFIG_REAL_LEAN"\nexport PATH="$PROOF_SHIM:$PATH"\ncd "$PROOF_SOURCE_ROOT"\nexec "$@"\n');
 const shim=join(run,'shim/lean');
 writeFileSync(shim,envHeader+'exec '+shell(process.execPath)+' '+shell(join(snapshot,'tools/proof-workers/lean-launcher.mjs'))+' "$@"\n');chmodSync(shim,0o755);
 const importBytes=readFileSync(resolve(config.preparedImportManifest)),importManifest=JSON.parse(importBytes);
 if(importManifest.kind!=='prepared-tool-and-import-identities'||!importManifest.files?.length)throw Error('Prepared tool/import manifest required');
 writeFileSync(join(run,'prepared-imports.json'),importBytes);
 const baseEnv={PROOF_SOURCE_ROOT:snapshot,PROOF_SOURCE_REVISION:revision,PROOF_STAGE_ROOT:stage,PROOF_BUNDLE:resolve(config.bundle),PROOF_CONFIG_REAL_LEAN:resolve(config.realLean),PROOF_REAL_LAKE:resolve(config.realLake),PROOF_WITH_ENV:wrapper,PROOF_BUILD_ARTIFACT_MANIFEST:join(run,'build-artifacts.json'),PROOF_SHIM:join(run,'shim'),PROOF_IDENTITY_DIRECTORY:join(run,'identities'),PROOF_IMPORT_ROOTS:JSON.stringify(importManifest.importRoots),PROOF_RUN_PREFIXES:JSON.stringify([[snapshot,'%SOURCE%'],[stage,'%STAGE%'],[run,'%RUN%']]),PROOF_TRACKED_SOURCE_HASH:sha(JSON.stringify(sourceHashes)),PROOF_PREPARED_IMPORT_IDENTITY:sha(importBytes)};
 const tasks=[];
 const task=(id,command,deps,locks)=>{const tmp=join(run,'tmp',id);mkdirSync(tmp,{recursive:true});tasks.push({id,argv:['bash',(id==='prepare'||id==='original_build')?direct:wrapper,...command],cwd:snapshot,deps,locks,env:{...baseEnv,TMPDIR:tmp,PROOF_TASK_TMP:tmp}});};
 if(config.mode==='original-serial')task('original_build',['bash',originalFile,resolve(config.bundle)],[],['source-publication']);
 else {
  task('prepare',['bash',prepareFile,resolve(config.bundle)],[],['build-stage']);
  task('common',['bash',commonFile,stage,snapshot,resolve(config.bundle)],['prepare'],['common-models']);
  for(const suite of parts.suites){const adapter=emit(suite.id+'.sh',envHeader+'export LEAN_PATH="$PROOF_STAGE_ROOT${LEAN_PATH:+:$LEAN_PATH}"\nexec '+suite.exe+' "$PROOF_SOURCE_ROOT/tools/'+suite.file+'" "$PROOF_STAGE_ROOT" "$PROOF_SOURCE_ROOT"'+(suite.bundle?' "$PROOF_BUNDLE"':'')+'\n');task(suite.id,['bash',adapter],suite.id==='loop_export'?['common','loop_state']:['common'],[suite.id]);}
  task('publish',['bash',publishFile],parts.suites.map(s=>s.id),['source-publication']);
 }
 if(config.downstream){
  if(config.mode==='original-serial')throw Error('Downstream candidate is for pooled build only');
  if(!config.chrome)throw Error('Chrome path required for downstream checks');
  const original=readFileSync(join(source,'tools/verify.py'),'utf8');
  const line='    run(["bash", "tools/build.sh", args.aeneas_dir.resolve()])';
  const adapted=once(original,line,'    assert (ROOT / "target/proof-pool-build-complete").read_text() == "complete", "Pooled build incomplete"');
  const path=join(snapshot,'tools/proof_worker_verify_remainder.py');writeFileSync(path,adapted);adapterHashes['verify-remainder.py']=sha(adapted);
  task('downstream',['python3',path,'--aeneas-dir',resolve(config.bundle),'--chrome',resolve(config.chrome),...(config.chromeNoSandbox?['--chrome-no-sandbox']:[])],['publish'],['all-downstream']);
 }
 const manifest={version:1,kind:config.mode==='original-serial'?'original-serial-build-candidate':'complete-pooled-build-candidate',proofReadyPreparation:true,executed:false,authoritativeFullGate:false,defaultWorkers:1,baseline:revision,buildHash:parts.originalHash,trackedDiffHash:sha(diff),gitTreeHash:execFileSync('git',['rev-parse','HEAD^{tree}'],{cwd:source,encoding:'utf8'}).trim(),sourceTreeHash:sha(JSON.stringify(sourceHashes)),sourceHashes,toolingHashes,shimHash:sha(readFileSync(shim)),adapterHashes,env:{},tasks,requiredSuiteFamilies:parts.suites.map(s=>s.id),expectedNamespaceCounts:spec.expectedNamespaces,independentReferenceRequired:true,preparedImportIdentity:baseEnv.PROOF_PREPARED_IMPORT_IDENTITY,preparedImportFiles:importManifest.files};
 writeFileSync(join(run,'manifest.json'),JSON.stringify(manifest,null,2)+'\n');
 return manifest;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){const config=JSON.parse(readFileSync(process.argv[2],'utf8'));const result=prepare(config);console.log(JSON.stringify({manifest:join(resolve(config.directory),'manifest.json'),tasks:result.tasks.length,executed:false}));}
