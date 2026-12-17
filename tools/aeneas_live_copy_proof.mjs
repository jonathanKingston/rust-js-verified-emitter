import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join} from 'node:path';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {hash,load,read,root,save} from './cli_parity/checks.mjs';

export function snapshotTemplate(roles) {
  const {module,namespace,version,number,model,row,saved,output,items,key,done,text,next}=roles;
  for (const name of [module,namespace,roles.root,model,row,saved,output,items,key,done,text,next,version]) {
    assert(typeof name==='string' && /^[A-Za-z][A-Za-z0-9_]*$/.test(name),'expected a simple copy identifier');
  }
  assert(Number.isSafeInteger(number) && number>=0 && number<=0xffffffff);
  const q=n=>namespace+'.'+n;
  const names={Module:module,Namespace:namespace,Root:q(roles.root),Model:q(model),Row:q(row),
    Saved:q(saved),Output:q(output),Items:items,Key:key,Done:done,Text:text,Next:next,Version:q(version),Number:number};
  return read(join(root,'proof/AeneasLiveSnapshot.lean.in')).replace(/@([A-Za-z]+)@/g,(_,part)=>{
    assert(Object.hasOwn(names,part));
    return names[part];
  });
}

function claims(result,prefix,expected) {
  const lines=result.split('\n').filter(line=>line.includes(' depends on axioms: '));
  const names=lines.map(line=>{
    const [,name,axioms]=line.match(/^'(\w+\.\w+)' depends on axioms: \[([^\]]+)\]$/)??[];
    assert(name?.startsWith(prefix+'.'),line);
    assert(axioms.split(', ').every(a=>['propext','Quot.sound','Classical.choice'].includes(a)));
    return name.split('.')[1];
  });
  assert.deepEqual(names,expected);
}

export function certifySnapshot(f,file,roles) {
  const {module}=roles;
  const kernel=(name,path,args=[])=>f.invoke(name,'lean',[...f.kernel,...args,path]);
  const compile=(name,path,marker)=>requireLeanSuccess(
    kernel(name,path,['-o',file(name+'.olean')]),name,marker);
  for (const name of ['AeneasVectorRemoveBinding','AeneasDrainWitness','AeneasDrainLayout','AeneasLiveCopy']) {
    const path=file(name+'.lean');
    copyFileSync(join(root,'proof',name+'.lean'),path);
    if (name==='AeneasLiveCopy') claims(compile(name,path,"'AeneasLiveCopy.copy_text'"),name,['copy_text']);
    else f.run(name,'lean',[...f.kernel,'-o',file(name+'.olean'),path]);
  }
  const pristine=read(file('Pristine.lean'));
  const linked=bindBorrowedText(pristine,{ownedView:true});
  assert.equal((pristine.match(/^axiom /gm)??[]).length,2);
  assert.doesNotMatch(linked,/^axiom /m);
  copyFileSync(file('Pristine.llbc'),file(module+'.llbc'));
  const source=save(file(module+'.lean'),linked);
  f.run(module,'lean',[...f.kernel,'-o',file(module+'.olean'),source]);
  const bound=target64(f,file,module);
  const proof=snapshotTemplate(roles);
  const receipt=compile('SnapshotProof',save(file('SnapshotProof.lean'),proof),"'SnapshotArtifact.before_index'");
  claims(receipt,'SnapshotArtifact',['source_step','source_loop','source_version','source_eq','full_width','before_index']);
  const reader=save(file('ReadSnapshot.lean'),'import SnapshotProof\n\ndef main : IO Unit := IO.print SnapshotArtifact.document\n');
  const bytes=f.run('read','lean',[...f.kernel,'--run',reader]);
  assert.equal(bytes,f.run('read-repeat','lean',[...f.kernel,'--run',reader]));
  const output=save(file('unit.json'),bytes);
  const exact='import SnapshotProof\n\ntheorem snapshot_matches : SnapshotArtifact.document = include_str "unit.json" := by rfl\n\n#print axioms snapshot_matches\n';
  compile('Bytes',save(file('Bytes.lean'),exact),"'snapshot_matches' does not depend on any axioms");
  assert.equal(hash(file('Pristine.llbc')),bound.header.llbc_sha256);
  assert.equal(hash(source),bound.header.lean_sha256);
  assert.deepEqual(load(output).source_target,bound.header);
  assert.equal(read(output),bytes);
  return {...bound,output,proof,exact,kernel};
}
