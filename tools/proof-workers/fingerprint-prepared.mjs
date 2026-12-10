// Read-only preparation identity capture. It does not install/build/run tools.
import {readFileSync,writeFileSync,readdirSync,statSync} from 'node:fs';
import {resolve,join} from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
const sha=data=>createHash('sha256').update(data).digest('hex');
function walk(path){return statSync(path).isDirectory()?readdirSync(path).flatMap(name=>walk(join(path,name))):[path];}
export function fingerprint(config){
 const paths=new Set(config.toolFiles.map(path=>resolve(path)));
 if(process.platform==='darwin')paths.add('/usr/bin/time');
 for(const root of config.importRoots)for(const path of walk(resolve(root)))if(/\.(?:olean|ilean|dylib|so)$/.test(path))paths.add(path);
 const files=[...paths].sort().map(path=>{const bytes=readFileSync(path);return{path,sha256:sha(bytes),bytes:bytes.length};});
 if(!files.length)throw Error('No prepared dependency/tool identities');
 return{version:1,kind:'prepared-tool-and-import-identities',facts:config.facts??{},importRoots:config.importRoots.map(path=>resolve(path)),toolFiles:config.toolFiles.map(path=>resolve(path)),files};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){const result=fingerprint(JSON.parse(readFileSync(process.argv[2],'utf8')));writeFileSync(process.argv[3],JSON.stringify(result,null,2)+'\n');console.log(JSON.stringify({files:result.files.length,executed:false}));}
