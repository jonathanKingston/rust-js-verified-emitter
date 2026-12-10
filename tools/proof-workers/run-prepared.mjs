// Explicit execution entrypoint. Preparation never imports/runs this module.
// No real run is authorized merely because a manifest exists.
import {readFileSync,writeFileSync,existsSync,statSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {runPool} from './pool.mjs';
import {sourceSpec} from './source-specs.mjs';
import {performance} from 'node:perf_hooks';
const sha=data=>createHash('sha256').update(data).digest('hex');
export function verifyPrepared(manifest,directory){
 sourceSpec(manifest.baseline,manifest.buildHash??null);
 if(!manifest.proofReadyPreparation||manifest.executed)throw Error('Unrecognized/consumed prepared manifest');
 if(!manifest.preparedImportIdentity||manifest.preparedImportIdentity==='UNDECLARED')throw Error('Prepared dependency identity required');
 if(sha(readFileSync(join(directory,'prepared-imports.json')))!==manifest.preparedImportIdentity)throw Error('Prepared identity manifest changed');
 for(const input of manifest.preparedImportFiles){const bytes=readFileSync(input.path);if(sha(bytes)!==input.sha256||bytes.length!==input.bytes)throw Error('Prepared tool/import changed: '+input.path);}
 for(const input of manifest.sourceHashes){const path=join(directory,'source',input.path);if(sha(readFileSync(path))!==input.sha256)throw Error('Source identity changed: '+input.path);}
 for(const input of manifest.toolingHashes)if(sha(readFileSync(join(directory,'source/tools/proof-workers',input.path)))!==input.sha256)throw Error('Tooling changed: '+input.path);
 if(sha(readFileSync(join(directory,'shim/lean')))!==manifest.shimHash)throw Error('Checked shim changed');
 for(const [file,expected]of Object.entries(manifest.adapterHashes)){const path=file==='verify-remainder.py'?join(directory,'source/tools/proof_worker_verify_remainder.py'):join(directory,'adapters',file);if(sha(readFileSync(path))!==expected)throw Error('Adapter identity changed: '+file);if(file.endsWith('.sh')&&(statSync(path).mode&0o111)===0)throw Error('Adapter is not executable: '+file);}
 for(const task of manifest.tasks)for(const name of ['PROOF_CONFIG_REAL_LEAN','PROOF_REAL_LAKE','PROOF_BUNDLE'])if(!existsSync(task.env[name]))throw Error('Missing prepared tool: '+name);
}
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){
 const [manifestPath,workers='1']=process.argv.slice(2),directory=resolve(manifestPath,'..');
 const manifest=JSON.parse(readFileSync(manifestPath,'utf8'));const before=performance.now();verifyPrepared(manifest,directory);const preflightMs=performance.now()-before;
 const result=await runPool(manifest,{workers:Number(workers),directory:join(directory,'execution'),collectHost:process.platform==='darwin'});
 const prefixes=JSON.parse(manifest.tasks[0].env.PROOF_RUN_PREFIXES);
 const buildArtifacts=existsSync(join(directory,'build-artifacts.json'))?JSON.parse(readFileSync(join(directory,'build-artifacts.json'),'utf8')):[];
 const report={manifest,result,preflightMs,buildArtifacts,sourceRoot:join(directory,'source'),prefixes,executed:true,authoritativeFullGate:false};
 writeFileSync(join(directory,'report.json'),JSON.stringify(report,null,2));
 process.exitCode=result.valid?0:1;
}
