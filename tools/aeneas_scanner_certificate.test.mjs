import test from 'node:test';import assert from 'node:assert/strict';
import {wrongScannerDecoder,wrongScannerHeader,requireScannerSourceForgery} from './aeneas_scanner_certificate.mjs';
const row='do return encodeRecord0 (← _root_.Actual.scan p0 p1 p2)';
const cert='namespace AeneasCallsArtifact\nnoncomputable def calls :=\n  | "Actual.scan", [] => '+row+'\ntheorem callee_eq0 : True := by trivial\n';
test('typed decoder mutation changes only one selected source application',()=>{
 const changed=wrongScannerDecoder(cert,'Actual');assert(changed.certificate.includes('scan p0 (⟨0, by decide⟩ : U32) p2'));assert(!changed.prefix.includes('theorem callee_eq0'));assert(changed.prefix.endsWith('AENEAS SCANNER TYPED DECODER PREFIX COMPLETE"\n'));
 for(const bad of [cert.replace(row,'foreign'),cert.replace(row,row+' '+row),cert.replace('callee_eq0','other')])assert.throws(()=>wrongScannerDecoder(bad,'Actual'));
 assert.throws(()=>wrongScannerDecoder(cert,'Other'));assert.throws(()=>wrongScannerDecoder(cert,'Actual;evil'));
});
test('header mutation requires exact source header and real encoding witnesses',()=>{
 const json=JSON.stringify({source_target:{pointer_bytes:8,lean_pointer_bits:64,target_key:'actual'}});
 assert.throws(()=>wrongScannerHeader('',json),/constructors missing/);
 assert.throws(()=>wrongScannerHeader('(⟨1,"Scanner","actual",8,64, (⟨1,"Scanner","actual",8,64,',json),/No encoding witnesses/);
});

test('header mutation updates both constructors and byte witness, leaving siblings exact',()=>{
 const header={version:1,module_name:'Scanner',target_key:'actual',pointer_bytes:8,lean_pointer_bits:64};
 const json=JSON.stringify({source_target:header,other:'protected'});
 const term='(⟨1,"Scanner","actual",8,64,';
 const chars=[...JSON.stringify(header)].map(c=>'Char.ofNat '+c.codePointAt(0)).join(',');
 const source=term+'\nprotected sibling\n(String.ofList ['+chars+'])\n'+term;
 const changed=wrongScannerHeader(source,json);assert.equal(JSON.parse(changed.json).source_target.pointer_bytes,4);assert(changed.certificate.includes('protected sibling'));assert.equal(changed.certificate.split('(⟨1,"Scanner","actual",4,64,').length,3);
 for(const malformed of [source+term,source.replace(term,'missing')])assert.throws(()=>wrongScannerHeader(malformed,json));
});

test('scanner change failure is confined to one proof region and excludes operational failures',()=>{
 const file='/absolute/Artifact.lean',source='theorem source_eq1 : False := by\n  first\n  change False\n#print axioms source_eq1\n';
 const good={status:1,signal:null,stdout:file+":3:2: error: 'change' tactic failed, pattern\n  old\nis not definitionally equal to target\n  new\n",stderr:''};
 requireScannerSourceForgery(good,source,file);
 for(const override of[{status:0},{status:2},{status:124},{signal:'SIGABRT'},{error:new Error('spawn')},{stderr:'out-of-memory'},{stdout:good.stdout+'failed to allocate'},{stdout:good.stdout+'\n/other.lean:1:1: error: syntax error'},{stdout:good.stdout.replace(':3:2:',':1:2:')},{stdout:good.stdout.replace(file,'/other.lean')},{stdout:good.stdout.replace("'change' tactic failed, pattern",'unexpected syntax')},{stdout:good.stdout.replace('is not definitionally equal to target','unknown constant')}])assert.throws(()=>requireScannerSourceForgery({...good,...override},source,file));
 for(const fatal of['out-of-memory','panicked at native Lean','uncaught exception','internal compiler error','maximum recursion depth'])for(const stream of['stdout','stderr'])assert.throws(()=>requireScannerSourceForgery({...good,[stream]:good[stream]+'\n'+fatal},source,file));
 assert.throws(()=>requireScannerSourceForgery(good,source+source,file));
});
