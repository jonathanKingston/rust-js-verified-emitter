// Exercise proof construction against literal strings, not a native evaluator.
import {spawnSync} from 'node:child_process';
import {writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {requireKernelFalseClaim,requireLeanSuccess} from './lean_rejection.mjs';
const [stage,root]=process.argv.slice(2);
const directory=join(stage,'encoding-tests');mkdirSync(directory,{recursive:true});
const source=join(directory,'Encoding.lean'),bytes=join(directory,'bytes.txt');
const a='a'.repeat(500),b='b'.repeat(500),special='😀λ\u0000\n"\\';
const literal=JSON.stringify;
const header='import AeneasEncoding\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n';
// The large literal concatenation previously consumed gigabytes during rfl.
const theorem=`theorem exact : (${literal(a)} ++ ${literal(b)}) = include_str "bytes.txt" := by\n  byte_string_finish\n#print axioms exact\n`;
writeFileSync(bytes,a+b);writeFileSync(source,header+theorem);
const args=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true',source];
{const checked=spawnSync('lean',args,{cwd:root,env:process.env,encoding:'utf8'});requireLeanSuccess(checked,'Exact-byte positive',"'exact' depends on axioms:");process.stdout.write(checked.stdout);process.stderr.write(checked.stderr);}
for(const corrupted of [a+b+' ',a+b.slice(0,-1)+'c']){
 writeFileSync(bytes,corrupted);
 requireKernelFalseClaim(spawnSync('lean',args,{cwd:root,env:process.env,encoding:'utf8'}),'Changed exact bytes');
}
writeFileSync(bytes,special);
writeFileSync(source,header+`theorem exact : (${literal(special.slice(0,2))} ++ ${literal(special.slice(2))}) = include_str "bytes.txt" := by\n  byte_string_finish\n#print axioms exact\n`);
{const checked=spawnSync('lean',args,{cwd:root,env:process.env,encoding:'utf8'});requireLeanSuccess(checked,'Exact-byte positive',"'exact' depends on axioms:");process.stdout.write(checked.stdout);process.stderr.write(checked.stderr);}
console.log('Exact-byte proof tests passed: large concatenation, Unicode/escaping/NUL and byte/whitespace rejection.');
