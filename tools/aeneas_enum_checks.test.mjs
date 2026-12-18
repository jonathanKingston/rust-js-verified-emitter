import assert from'node:assert/strict';import{test}from'node:test';
import{requireEnumCompletion,requireEnumRefusal}from'./aeneas_enum_checks.mjs';
// Synthetic accounting fixtures; these strings are not kernel proof evidence.
const doc={enums:[{name:'Source.Filter',discriminants:[1,9,42]}],functions:[{}]};
const names=['enum_observe0_0','enum_observe0_1','enum_observe0_2','callee_eq0','source_eq0'];
const cert=names.map(n=>'theorem '+n+' : True := by trivial\n#print axioms '+n+'\n').join('')+'theorem json_matches : True := by trivial\n#print axioms AeneasCallsArtifact.json_matches\n';
const stdout=names.map(n=>"'AeneasCallsArtifact."+n+"' depends on axioms: [propext]\n").join('')+"'AeneasCallsArtifact.json_matches' depends on axioms: [propext]\n";
const result={status:0,signal:null,stdout,stderr:''};
test('enum whole completion derives all expected facts from explicit tag layouts',()=>{requireEnumCompletion(result,cert,doc);});
test('missing extra duplicate and moved observation evidence fails closed',()=>{
 for(const changed of [cert.replace('theorem enum_observe0_1 : True := by trivial\n#print axioms enum_observe0_1\n',''),cert+'theorem enum_observe1_0 : True := by trivial\n#print axioms enum_observe1_0\n',cert.replace('#print axioms enum_observe0_0\n','set_option maxRecDepth 999\n#print axioms enum_observe0_0\n')])assert.throws(()=>requireEnumCompletion(result,changed,doc));
 for(const changed of [stdout.replace("'AeneasCallsArtifact.enum_observe0_1' depends on axioms: [propext]\n",''),stdout+"'AeneasCallsArtifact.enum_observe0_0' depends on axioms: [propext]\n"])assert.throws(()=>requireEnumCompletion({...result,stdout:changed},cert,doc));
});
test('tag corruption process errors quiet0 resource failures and sorry never count',()=>{
 for(const tags of [[],[1,1],[1,-1],[4294967296],[0.5]])assert.throws(()=>requireEnumCompletion(result,cert,{...doc,enums:[{name:'Source.Filter',discriminants:tags}]}));
 for(const patch of [{status:1},{signal:'SIGABRT'},{error:new Error('spawn')},{stdout:''},{stderr:'memory_exception: excessive memory'},{stdout:stdout+'sorryAx'}])assert.throws(()=>requireEnumCompletion({...result,...patch},cert,doc));
});
test('byte-only mode retains every constructor observation while excluding source claims explicitly',()=>{
 const source='theorem source_eq0 : True := by trivial\n#print axioms source_eq0\n',line="'AeneasCallsArtifact.source_eq0' depends on axioms: [propext]\n";
 requireEnumCompletion({...result,stdout:stdout.replace(line,'')},cert.replace(source,''),doc,'bytes','callee-only');
 assert.throws(()=>requireEnumCompletion({...result,stdout:stdout.replace(line,'')},cert.replace(source,''),doc));
});

import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {requireAeneasExporterRejection,requireLeanRejection} from './lean_rejection.mjs';
const priorCapture=fs.readFileSync(new URL('./fixtures/aeneas-enum-refusals-private-decoders.json',import.meta.url));
const captured=JSON.parse(priorCapture);
const signed=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-fields-enum-replay.json',import.meta.url)));
test('actual enum admission captures bind their exact fixture and exporter',()=>{
 const hash=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex');
 assert.equal(signed.previousSha256,'d45cd0ceaac7765a87e6daaac09ba694f240bb69ca7f7a19ec8cb57ea8075a76');
 assert.equal(createHash('sha256').update(priorCapture).digest('hex'),signed.previousSha256);
 const single=JSON.parse(fs.readFileSync(new URL('./fixtures/single-proof-enum-replay.json',import.meta.url)));
 assert.equal(single.previousSha256,'7b9a1b647d8a896c67dfeffdc1240ed73a8be618590f7d96cab787411ab85723');
 assert.equal(hash(new URL('./fixtures/signed-fields-enum-replay.json',import.meta.url)),single.previousSha256);
 // Two independently checked exporter revisions share the text-value fixture.
 // Keep the exact predecessor for live indexing and retain main's enum capture.
 const text=JSON.parse(fs.readFileSync(new URL('./fixtures/pre-enum-match-text-values-enum-replay.json',import.meta.url)));
 const fieldlessPath=new URL('./fixtures/fieldless-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(fieldlessPath),'b7bd20ccc8bfccc2a990110564cb790ad6091ff1df42c2c9949096cef9b5bf28');
 const fieldless=JSON.parse(fs.readFileSync(fieldlessPath));
 assert.deepEqual(fieldless,{...text,exporterSha256:'625b1bde1318f0113a48bf6b654bd1d4b696d3e60c420c42577dc3d43632350f'});
 assert.equal(text.previousSha256,'024e0f6f4488a3104e02feb40b05020c7c56eedf92c0cda97e73c0ad7f9bbac7');
 assert.equal(hash(new URL('./fixtures/single-proof-enum-replay.json',import.meta.url)),text.previousSha256);
 const live=JSON.parse(fs.readFileSync(new URL('./fixtures/live-index-enum-replay.json',import.meta.url)));
 assert.equal(live.previousSha256,'58acfdabe87e6435063fdbc1e235390a92d86c90f49c1d55fc7bef9744405136');
 assert.equal(hash(new URL('./fixtures/pre-enum-match-text-values-enum-replay.json',import.meta.url)),live.previousSha256);
 const literal=JSON.parse(fs.readFileSync(new URL('./fixtures/literal-index-enum-replay.json',import.meta.url)));
 assert.equal(literal.previousSha256,'d18ff6231bad7b9852a44bbbc351bf727cf56b25d2f9897580bd9a33a31f017e');
 assert.equal(hash(new URL('./fixtures/live-index-enum-replay.json',import.meta.url)),literal.previousSha256);
 const updates=JSON.parse(fs.readFileSync(new URL('./fixtures/update-vector-enum-replay.json',import.meta.url)));
 assert.equal(updates.previousSha256,'dd498c62815abd9d4c580359ae25d50c11f4f66881400211b9e588e845480964');
 assert.equal(hash(new URL('./fixtures/literal-index-enum-replay.json',import.meta.url)),updates.previousSha256);
 const fixed=JSON.parse(fs.readFileSync(new URL('./fixtures/fixed-array-enum-replay.json',import.meta.url)));
 assert.equal(fixed.previousSha256,'1899f5efee31de13d80394f29fa45017fdf9c4cf748cc4e4c28b5ec040b23c01');
 assert.equal(hash(new URL('./fixtures/update-vector-enum-replay.json',import.meta.url)),fixed.previousSha256);
 const vectors=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-vector-enum-replay.json',import.meta.url)));
 assert.equal(vectors.previousSha256,'d73c633ba38af53b1e0aedab6ec981dd1f9c2505834deb6a978cf03e5c7235d7');
 assert.equal(hash(new URL('./fixtures/fixed-array-enum-replay.json',import.meta.url)),vectors.previousSha256);
 const casts=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-cast-enum-replay.json',import.meta.url)));
 assert.equal(casts.previousSha256,'fcd03657f50cba734dfa96f8a22d5eb9eb2a5972a5cc6b35ccecbce874891637');
 assert.equal(hash(new URL('./fixtures/signed-vector-enum-replay.json',import.meta.url)),casts.previousSha256);
 const choices=JSON.parse(fs.readFileSync(new URL('./fixtures/option-values-enum-replay.json',import.meta.url)));
 assert.equal(choices.previousSha256,'8e8f36c89386477cbd29469a7375ae98cf5d2d8eedfb3ebeb1ef0097533eac9c');
 assert.equal(hash(new URL('./fixtures/signed-cast-enum-replay.json',import.meta.url)),choices.previousSha256);
 const stores=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-store-enum-replay.json',import.meta.url)));
 assert.equal(stores.previousSha256,'56fc902bfb7c3db6c6b9e940b21d7156171650640fc0503e6ef62af4fdfb06ef');
 assert.equal(hash(new URL('./fixtures/option-values-enum-replay.json',import.meta.url)),stores.previousSha256);
 const textStore=JSON.parse(fs.readFileSync(new URL('./fixtures/text-store-enum-replay.json',import.meta.url)));
 assert.equal(textStore.previousSha256,'561fbbcdee54f39ecaf3e699a729bfa8a8f186d9d9703270d650ade3bd809cbd');
 assert.equal(hash(new URL('./fixtures/signed-store-enum-replay.json',import.meta.url)),textStore.previousSha256);
 const livePairs=JSON.parse(fs.readFileSync(new URL('./fixtures/live-pair-enum-replay.json',import.meta.url)));
 assert.equal(livePairs.previousSha256,'acb51a43f6b97258b25bf12fe9d1038bbcf595d4fa3bf98ca9c843e96d70c9a6');
 assert.equal(hash(new URL('./fixtures/text-store-enum-replay.json',import.meta.url)),livePairs.previousSha256);
 const newFieldsProof=JSON.parse(fs.readFileSync(new URL('./fixtures/option-field-enum-replay.json',import.meta.url)));
 assert.equal(newFieldsProof.previousSha256,'63ee74004bd575ca1b4396ebdd4fa428ef671358eb8e0e2d92d82e6417e7573a');
 assert.equal(hash(new URL('./fixtures/live-pair-enum-replay.json',import.meta.url)),newFieldsProof.previousSha256);
 const optionalVectorProof=JSON.parse(fs.readFileSync(new URL('./fixtures/optional-vector-enum-replay.json',import.meta.url)));
 assert.equal(optionalVectorProof.previousSha256,'853358719f956a0795745dcd372e77beeaf3e38db77dcb0f34d447998df9a18b');
 assert.equal(hash(new URL('./fixtures/option-field-enum-replay.json',import.meta.url)),optionalVectorProof.previousSha256);
 const resultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/option-results-enum-replay.json',import.meta.url)));
 assert.equal(resultProof.previousSha256,'a63807b13610a17f23470ac78a55c0432c61f92a7ad927317f993eca60f20ffa');
 assert.equal(hash(new URL('./fixtures/optional-vector-enum-replay.json',import.meta.url)),resultProof.previousSha256);
 const inputProof=JSON.parse(fs.readFileSync(new URL('./fixtures/result-inputs-enum-replay.json',import.meta.url)));
 assert.equal(inputProof.previousSha256,'5c69cd9720e785aa8fb92f264d4e8aca7450415f20788bf3ad03eb3e3ee90911');
 assert.equal(hash(new URL('./fixtures/option-results-enum-replay.json',import.meta.url)),inputProof.previousSha256);
 const signedResultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-results-enum-replay.json',import.meta.url)));
 assert.equal(signedResultProof.previousSha256,'ca5429c779ce954e769f1e87ca62e366a9e4dbcba484923f6069418e2a199a33');
 assert.equal(hash(new URL('./fixtures/result-inputs-enum-replay.json',import.meta.url)),signedResultProof.previousSha256);
 const recordResultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/result-records-enum-replay.json',import.meta.url)));
 assert.equal(recordResultProof.previousSha256,'9166d2a010bfdd1f7aead32236a77d11274a0c947e51a5715b573de2b5cf842b');
 assert.equal(hash(new URL('./fixtures/signed-results-enum-replay.json',import.meta.url)),recordResultProof.previousSha256);
 const textResultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/text-results-enum-replay.json',import.meta.url)));
 assert.equal(textResultProof.previousSha256,'8ec1a09d06e5eb72e767d71ea128122abbd079eb7a661f2b166c9339a99284a5');
 assert.equal(hash(new URL('./fixtures/result-records-enum-replay.json',import.meta.url)),textResultProof.previousSha256);
 const realReadsProof=JSON.parse(fs.readFileSync(new URL('./fixtures/f64-reads-enum-replay.json',import.meta.url)));
 assert.equal(realReadsProof.previousSha256,'fcb13e9035dd5919c2317876bd0881b280964371ce58962311e8d72df1fb626c');
 assert.equal(hash(new URL('./fixtures/text-results-enum-replay.json',import.meta.url)),realReadsProof.previousSha256);
 const frontRemovalProof=JSON.parse(fs.readFileSync(new URL('./fixtures/front-removal-enum-replay.json',import.meta.url)));
 assert.equal(frontRemovalProof.previousSha256,'7e609a8116cd754606067fd1b3690c1e35dedfe75474b18ce0a544084b5d2a91');
 assert.equal(hash(new URL('./fixtures/f64-reads-enum-replay.json',import.meta.url)),frontRemovalProof.previousSha256);
 const mainCapture=new URL('./fixtures/comparison-main-enum-replay.json',import.meta.url);
 assert.equal(hash(mainCapture),'58779c6f7acf64c1cc48b41ae8e016dcd1e86c505875632858fa6cc4e462713f');
 assert.deepEqual(JSON.parse(fs.readFileSync(mainCapture)),{...fieldless,exporterSha256:'db3c0c06089fa0e2113bfdde9f6520e3c12ca8fe4b241ae97541030b86d0ca46'});
 const constItemsCapture=new URL('./fixtures/const-items-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(constItemsCapture),'b248aecf19edb0c020569fd19c29c6a368713fc690c1941de3f7029dded074a4');
 assert.deepEqual(JSON.parse(fs.readFileSync(constItemsCapture)),{...fieldless,exporterSha256:'27cd8fa27f5dc2aefafefa25738731822617c9a8618549525da4e930e8f27557'});
 const genericCapture=new URL('./fixtures/pre-word-ops-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(genericCapture),'3acf96b838674c14ae8c13d43656c406f3dad6bec48b42f126e78203bdb88e81');
 assert.deepEqual(JSON.parse(fs.readFileSync(genericCapture)),{...fieldless,exporterSha256:'698f6f337346b50106acf5333c278c48d5ebf3182bbeff19a036cb0960267274'});
 const prior=new URL('./fixtures/combined-match-enum-replay.json',import.meta.url);
 const combined=JSON.parse(fs.readFileSync(prior));
 const shared=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-value-enum-replay.json',import.meta.url)));
 assert.equal(shared.previousSha256,'b6725d09313640f5eccafc4481e64184badf43147f0b1085be9b5d42057b3f93');
 assert.equal(hash(prior),shared.previousSha256);
 assert.equal(shared.generatedSourceSha256,combined.generatedSourceSha256);
 assert.deepEqual(shared.cases,combined.cases);
 assert.equal(combined.previousSha256,'d765dd864a9802ad86df73da95e469fe02cf3914a8d9b866e8fa1ccbe06cb027');
 assert.equal(hash(new URL('./fixtures/front-removal-enum-replay.json',import.meta.url)),combined.previousSha256);
 const constProof=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-const-enum-replay.json',import.meta.url)));
 assert.equal(constProof.previousSha256,'5ae4043f492455b209b06cbaa17aa812fbe833110f3d69650324ea6cf83bcd41');
 assert.equal(hash(new URL('./fixtures/combined-value-enum-replay.json',import.meta.url)),constProof.previousSha256);
 assert.equal(constProof.generatedSourceSha256,shared.generatedSourceSha256);
 assert.deepEqual(constProof.cases,shared.cases);
 const genericsProof=JSON.parse(fs.readFileSync(new URL('./fixtures/combined-generics-enum-replay.json',import.meta.url)));
 assert.equal(genericsProof.previousSha256,'72a128ef9bb1dc760d784aff49d6cb42c60b6ca61a297144e96aba8d72d36355');
 assert.equal(hash(new URL('./fixtures/combined-const-enum-replay.json',import.meta.url)),genericsProof.previousSha256);
 assert.equal(genericsProof.generatedSourceSha256,constProof.generatedSourceSha256);
 assert.deepEqual(genericsProof.cases,constProof.cases);
 const linkedProof=JSON.parse(fs.readFileSync(new URL('./fixtures/linked-vector-check-enum-replay.json',import.meta.url)));
 assert.equal(linkedProof.previousSha256,'43e43ed9b91264287da0ab1708a3c433ff1bd8a5251a86099f73b419ca0f2fc3');
 assert.equal(hash(new URL('./fixtures/combined-generics-enum-replay.json',import.meta.url)),linkedProof.previousSha256);
 assert.equal(linkedProof.generatedSourceSha256,genericsProof.generatedSourceSha256);
 assert.deepEqual(linkedProof.cases,genericsProof.cases);
 const bitwise=new URL('./fixtures/pre-wrapping-shift-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(bitwise),'3da3392d4d3bd37e7d5548509c58f932ee5fb5d0a3e2ab33d65fb4492dd70532');
 assert.deepEqual(JSON.parse(fs.readFileSync(bitwise)),{...fieldless,exporterSha256:'1133e91144fad24831b4790f6014d39d9d2bf1da914d757ef89d1c7350e920fc'});
 const words=JSON.parse(fs.readFileSync(new URL('./fixtures/word-ops-enum-replay.json',import.meta.url)));
 assert.equal(words.previousSha256,'5c731207a41a6f2a8a00c6b83fe4ab71261bb915fc1d4d7f05a44f33ac1853d7');
 assert.equal(hash(new URL('./fixtures/linked-vector-check-enum-replay.json',import.meta.url)),words.previousSha256);
 assert.equal(words.mainSha256,hash(bitwise));
 for(const parent of [linkedProof,JSON.parse(fs.readFileSync(bitwise))]){
  assert.equal(words.generatedSourceSha256,parent.generatedSourceSha256);
  assert.deepEqual(words.cases,parent.cases);
 }
 const shifts=JSON.parse(fs.readFileSync(new URL('./fixtures/wrapping-shift-enum-replay.json',import.meta.url)));
 const upstream=new URL('./fixtures/pre-try-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(upstream),'3f28bc6533f5698d93d07435cd1ad29274a1ed3319bcd77f2b5d131e0acb1f63');
 assert.deepEqual(JSON.parse(fs.readFileSync(upstream)),{...fieldless,exporterSha256:'d77fe7e914c74de3cf579ed2ca6316205d36f64ba7821467488729fa026fa793'});
 assert.equal(shifts.previousSha256,'04ef488a3f0436e1257afc6a7a8b239b590935b82df90f8bc331b06ddd272c7d');
 assert.equal(shifts.previousSha256,hash(new URL('./fixtures/word-ops-enum-replay.json',import.meta.url)));
 assert.equal(shifts.mainSha256,hash(upstream));
 for(const parent of [words,JSON.parse(fs.readFileSync(upstream))]){
  assert.equal(shifts.generatedSourceSha256,parent.generatedSourceSha256);
  assert.deepEqual(shifts.cases,parent.cases);
 }
 const residual=JSON.parse(fs.readFileSync(new URL('./fixtures/try-enum-replay.json',import.meta.url)));
 const current=new URL('./fixtures/pre-closure-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(current),'189d4c58fcce44cae3acd5b5dfa77a7d094f16f2bde40e973a7e5f06c61e554c');
 assert.deepEqual(JSON.parse(fs.readFileSync(current)),{...fieldless,exporterSha256:'7b8db5283e08687367cc4f4e1712cf023106a98fec7188ad3fe60ecf6a9781a8'});
 assert.equal(residual.previousSha256,'ff7ba7f2bfa6478a2dea00a4d66a9c270e78663313e21ebc2530e174056f8941');
 assert.equal(residual.previousSha256,hash(new URL('./fixtures/wrapping-shift-enum-replay.json',import.meta.url)));
 assert.equal(residual.mainSha256,hash(current));
 for(const parent of [shifts,JSON.parse(fs.readFileSync(current))]){
  assert.equal(residual.generatedSourceSha256,parent.generatedSourceSha256);
  assert.deepEqual(residual.cases,parent.cases);
 }
 const closureMainCapture=new URL('./fixtures/pre-multiply-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(closureMainCapture),'4d0fe5c4eb024ee5f62817c3a2f1a59d8ed530a2cdfd702130c9e56184b036c1');
 assert.deepEqual(JSON.parse(fs.readFileSync(closureMainCapture)),{...fieldless,exporterSha256:'17d7b7d83770d58ec3db85581afdfa099d4bf220ca468612db6c36006ab6a663'});
 const closure=JSON.parse(fs.readFileSync(new URL('./fixtures/closure-enum-replay.json',import.meta.url)));
 const closureParent=hash(new URL('./fixtures/try-enum-replay.json',import.meta.url));
 assert.equal(closureParent,'21cb363d07090503fb0467e0086ea3b2e53b2f878ad4dae7f66a565fa780069f');
 assert.deepEqual(closure,{
  ...residual,previousSha256:closureParent,mainSha256:hash(closureMainCapture),
  sourceBase:'4985eb23da7145830085f36c7fdb1a01bd59f743',otherParent:'ac84f0c6b338c248d9238416ecee176f923c77f1',
  exporterSha256:'0473462685b26196b37fd4ccb32a7b941494d70f3dd7be0053663d897b8f698f',
 });
 const multiplyMain=new URL('./fixtures/pre-order-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(multiplyMain),'6fd26bb7edb75037f4ae7c7459bc17156cd1d485e84e3da15f0a119893885926');
 assert.deepEqual(JSON.parse(fs.readFileSync(multiplyMain)),{...fieldless,exporterSha256:'ec15671f183f1d2c93db3bef1afc2c5e1cbeef636e82a6dfb3b2573af6ed4bc2'});
 const multiply=JSON.parse(fs.readFileSync(new URL('./fixtures/multiply-enum-replay.json',import.meta.url)));
 const previous=hash(new URL('./fixtures/closure-enum-replay.json',import.meta.url));
 assert.equal(previous,'d8747cdd73029ec9d662fd6296c21a1ee7180dfd514ca74200d1d185fb43e8f1');
 assert.deepEqual(multiply,{
  ...closure,previousSha256:previous,mainSha256:hash(multiplyMain),
  sourceBase:'9239ecb373a812b6333620977f58fcb2718a5dec',otherParent:'aed1371deb1b9799813df190363d8522496191b3',
  exporterSha256:'004c149cee0cc1939ffad34eb5328177b3bd61ca8c00f85fb9d1f5e719bb45b7',
 });
 const orderMain=new URL('./fixtures/pre-generic-structs-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(orderMain),'f8c38b8141e143cdbb74e3feee5a992d226570cc0e75f5fcabd8e4584e424d75');
 assert.deepEqual(JSON.parse(fs.readFileSync(orderMain)),{...fieldless,exporterSha256:'a8938dece461bdb25c20f4d7381f2c5f9718af4b92486919666327b4a32b3194'});
 const order=JSON.parse(fs.readFileSync(new URL('./fixtures/order-enum-replay.json',import.meta.url)));
 const orderParent=hash(new URL('./fixtures/multiply-enum-replay.json',import.meta.url));
 assert.equal(orderParent,'bd8ab91029778808ea5c02af7224e26f0acba6e32e6e648c25e32adc9f0daa53');
 assert.deepEqual(order,{
  ...multiply,previousSha256:orderParent,mainSha256:hash(orderMain),
  sourceBase:'cc4622d90356ceca01908b9b780ef4211ff0a372',otherParent:'5b516d2330316da9bcf0a1b4ab20077c15c8c01b',
  exporterSha256:'82f551ddd2aa00a3d98a286db686125c7e4c857d6673531ef82db9d0009e6420',
 });
 const main=new URL('./fixtures/pre-byte-arithmetic-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(main),'cc486689dbaef127e9d50a14ca63d10d63d4e7964731877efe3bf04ef8c79ea6');
 assert.deepEqual(JSON.parse(fs.readFileSync(main)),{...fieldless,exporterSha256:'1c9d3b54c048f49be9737a8b18e9dd0d01a9c6f13141805558aaaa6fbbdf46a2'});
 const generics=JSON.parse(fs.readFileSync(new URL('./fixtures/generic-structs-enum-replay.json',import.meta.url)));
 const parentOrder=hash(new URL('./fixtures/order-enum-replay.json',import.meta.url));
 assert.equal(parentOrder,'3d7c086b62752773963a903f85ac324a0e0e1a89315177995f9375d0ec7645e1');
 assert.deepEqual(generics,{
  ...order,previousSha256:parentOrder,mainSha256:hash(main),
  sourceBase:'85d816d55e0ae931e25cfbbd05489bedd825b8d7',otherParent:'a7fcab7bed7e5dd8e3774ae2967677c66668f553',
  exporterSha256:'39d8734d944958d9ed99f98bf970665c76aa053e2854bd3b4e0c9bf8feefcbc8',
 });
 const byteMain=new URL('./fixtures/pre-payload-checker-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(byteMain),'213d14f405b5846e56638c0417ae8827987b5f9bf3900efe15a845ca42872027');
 assert.deepEqual(JSON.parse(fs.readFileSync(byteMain)),{...fieldless,exporterSha256:'a7fa9279d7f0c39243af1235ee1ebad573c4f668e9d69aa7546021a531988e5f'});
 const byteMath=JSON.parse(fs.readFileSync(new URL('./fixtures/byte-arithmetic-enum-replay.json',import.meta.url)));
 const genericParent=hash(new URL('./fixtures/generic-structs-enum-replay.json',import.meta.url));
 assert.equal(genericParent,'40688740ff48fd9108ffe67c671e01848a12ff822cb038354ce26c9811db1ab8');
 assert.deepEqual(byteMath,{
  ...generics,previousSha256:genericParent,mainSha256:hash(byteMain),
  sourceBase:'39f44b5aa57e201e03b1b2e3222466713976b7fa',otherParent:'b66d31bd237c4afdee042a20332caf13fbef8ab3',
  exporterSha256:'a259d81e1d8efe860a2396243e8fa78620d8e379e5361e88b6c4068f19441568',
 });
 const payloadMain=new URL('./fixtures/pre-discriminant-checker-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(payloadMain),'06cf81a458a497cf48bd52d7cdfbb28dc798410cc692b21abd8e20c898249908');
 assert.deepEqual(JSON.parse(fs.readFileSync(payloadMain)),{
  ...fieldless,exporterSha256:'c34c4cb2798f3fb60e4540ef23e0cefcb617587dde8c8771b763985ed0a7cb9a',
 });
 const bytesParent=hash(new URL('./fixtures/byte-arithmetic-enum-replay.json',import.meta.url));
 assert.equal(bytesParent,'a261b49aa798b067dbacf9bcd2ec86c885478461abbb63fd76fa9e37b4fa701f');
 const payloadChecker=JSON.parse(fs.readFileSync(new URL('./fixtures/payload-checker-enum-replay.json',import.meta.url)));
 assert.deepEqual(payloadChecker,{
  ...byteMath,previousSha256:bytesParent,mainSha256:hash(payloadMain),
  sourceBase:'1cbc1de01b7ff2644ae337212466b8c390722489',otherParent:'01dd7a90e9eab587d4e8a3e72460a88e1d15ad80',
  exporterSha256:'3d5816f5b8929836e775c45a628ceab3ef9005ff564c6bbcb436fc5c32dc811d',
 });
 const discriminantMain=new URL('./fixtures/pre-byte-product-text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(discriminantMain),'877d79a414fd9117d84eb45b267c0fdd7ea1280c11ed06080df0b0c3a1f49255');
 assert.deepEqual(JSON.parse(fs.readFileSync(discriminantMain)),{
  ...fieldless,exporterSha256:'2b93fe56b03b981745328beea276e41827fbe19671aa0920f62a9c44e7531b20',
 });
 const payloadParent=hash(new URL('./fixtures/payload-checker-enum-replay.json',import.meta.url));
 assert.equal(payloadParent,'29210bb046fc720af9c86a196a1b5daa35ad821f1553f02a7cb68de39157438e');
 const extended=JSON.parse(fs.readFileSync(new URL('./fixtures/discriminant-checker-enum-replay.json',import.meta.url)));
 assert.deepEqual(extended,{
  ...payloadChecker,previousSha256:payloadParent,mainSha256:hash(discriminantMain),
  sourceBase:'d13da20f0cf85b9848e03781adca0436c0c67e9e',otherParent:'97c38ff617a0d930fd348026a594f1938a33b67b',
  exporterSha256:'b999394e47f24ea6a182017e07129225de6af35ace146b6a9641269d5403f013',
 });
 const byteProductMain=new URL('./fixtures/text-values-enum-replay.json',import.meta.url);
 assert.equal(hash(byteProductMain),'bc3d5290d36ba156735c6e0778cb6d869e840676b343b93d5cba1c272ab80c0b');
 assert.deepEqual(JSON.parse(fs.readFileSync(byteProductMain)),{
  ...fieldless,exporterSha256:'93336e8da5470a30231ece3e90d6f037752ae47d12dfc6cd42bff9dad6fe7e13',
 });
 const discriminantParent=hash(new URL('./fixtures/discriminant-checker-enum-replay.json',import.meta.url));
 assert.equal(discriminantParent,'50292b00c3aed81808bb325bc8a4c945be2bc9550581a6468862866abec686b6');
 const product=JSON.parse(fs.readFileSync(new URL('./fixtures/byte-product-enum-replay.json',import.meta.url)));
 assert.deepEqual(product,{
  ...extended,previousSha256:discriminantParent,mainSha256:hash(byteProductMain),
  sourceBase:'df77b3af3723d3133bf255f2ff50844850e9e143',otherParent:'0e886361e780122010a54afd86ccd5945f869ce6',
  exporterSha256:'6903c4f31306d8d5bc3851b14a9aba17df5d9b1ada6e687ad9025a812f73580b',
 });
 // u64 values changed the exporter again; the refusals are unchanged.
 const productParent=hash(new URL('./fixtures/byte-product-enum-replay.json',import.meta.url));
 assert.equal(productParent,'8802334547757946f781ccdfd06e383446c92d617ecd259f780883cc39f7b8ca');
 const {mainSha256:_,...productRest}=product;
 assert.deepEqual(JSON.parse(fs.readFileSync(new URL('./fixtures/u64-values-enum-replay.json',import.meta.url))),{
  ...productRest,previousSha256:productParent,
  sourceBase:'e4ca6973a44097746fdaac639ce47666c92a7c04',otherParent:'bc8a56a228c9278ca945cd0474cccab04e0d51a9',
  exporterSha256:hash(new URL('../proof/ExportAeneasScalar.lean',import.meta.url)),
 });
 assert.equal(combined.generatedSourceSha256,frontRemovalProof.generatedSourceSha256);
 assert.deepEqual(combined.cases,frontRemovalProof.cases);
 assert.equal(frontRemovalProof.generatedSourceSha256,realReadsProof.generatedSourceSha256);
 assert.deepEqual(frontRemovalProof.cases,realReadsProof.cases);
 assert.equal(realReadsProof.generatedSourceSha256,textResultProof.generatedSourceSha256);
 assert.deepEqual(realReadsProof.cases,textResultProof.cases);
 assert.equal(textResultProof.generatedSourceSha256,recordResultProof.generatedSourceSha256);
 assert.deepEqual(textResultProof.cases,recordResultProof.cases);
 assert.equal(recordResultProof.generatedSourceSha256,signedResultProof.generatedSourceSha256);
 assert.deepEqual(recordResultProof.cases,signedResultProof.cases);
 assert.equal(signedResultProof.generatedSourceSha256,inputProof.generatedSourceSha256);
 assert.deepEqual(signedResultProof.cases,inputProof.cases);
 assert.equal(inputProof.generatedSourceSha256,resultProof.generatedSourceSha256);
 assert.deepEqual(inputProof.cases,resultProof.cases);
 assert.equal(resultProof.generatedSourceSha256,optionalVectorProof.generatedSourceSha256);
 assert.deepEqual(resultProof.cases,optionalVectorProof.cases);
 assert.equal(optionalVectorProof.generatedSourceSha256,newFieldsProof.generatedSourceSha256);
 assert.deepEqual(optionalVectorProof.cases,newFieldsProof.cases);
 assert.equal(newFieldsProof.generatedSourceSha256,livePairs.generatedSourceSha256);
 assert.deepEqual(newFieldsProof.cases,livePairs.cases);
 assert.equal(livePairs.generatedSourceSha256,textStore.generatedSourceSha256);
 assert.deepEqual(livePairs.cases,textStore.cases);
 assert.equal(textStore.generatedSourceSha256,stores.generatedSourceSha256);
 assert.deepEqual(textStore.cases,stores.cases);
 assert.equal(stores.generatedSourceSha256,choices.generatedSourceSha256);
 assert.deepEqual(stores.cases,choices.cases);
 assert.equal(choices.generatedSourceSha256,casts.generatedSourceSha256);
 assert.deepEqual(choices.cases,casts.cases);
 assert.equal(casts.generatedSourceSha256,vectors.generatedSourceSha256);
 assert.deepEqual(casts.cases,vectors.cases);
 assert.equal(vectors.generatedSourceSha256,fixed.generatedSourceSha256);
 assert.deepEqual(vectors.cases,fixed.cases);
 assert.equal(fixed.generatedSourceSha256,updates.generatedSourceSha256);
 assert.deepEqual(fixed.cases,updates.cases);
 assert.equal(updates.generatedSourceSha256,literal.generatedSourceSha256);
 assert.deepEqual(updates.cases,literal.cases);
 assert.equal(literal.generatedSourceSha256,live.generatedSourceSha256);
 assert.deepEqual(literal.cases,live.cases);
 assert.equal(live.generatedSourceSha256,text.generatedSourceSha256);
 assert.deepEqual(live.cases,text.cases);
 assert.equal(text.generatedSourceSha256,single.generatedSourceSha256);
 assert.deepEqual(text.cases,single.cases);
 assert.equal(single.generatedSourceSha256,signed.generatedSourceSha256);
 assert.deepEqual(single.cases,signed.cases);
 assert.equal(signed.generatedSourceSha256,captured.loadedReplay.generatedSourceSha256);
 assert.deepEqual(signed.cases,captured.loadedReplay.cases);
 assert.equal(hash(new URL('./fixtures/aeneas-enum-constructor.rs',import.meta.url)),captured.fixtureSha256);
 const original=JSON.parse(fs.readFileSync(new URL('./fixtures/aeneas-enum-refusals.json',import.meta.url)));
 assert.equal(captured.loadedReplay.generatedSourceSha256,original.generatedSourceSha256);
 assert.deepEqual(Object.keys(captured.loadedReplay.cases),Object.keys(captured.cases));
 for(const [label,row]of Object.entries(captured.cases)){
  requireAeneasExporterRejection(row,label,row.reason);
  const loaded=captured.loadedReplay.cases[label];
  const diagnostic=requireLeanRejection(loaded,label);
  assert.equal(loaded.stderr,'');
  assert.equal(diagnostic,loaded.driver+':4:0: error: '+row.stderr.replace(/^uncaught exception: /,''));
 }
});
test('enum refusal class excludes other diagnostics, process faults and unknown policies',()=>{
 for(const [label,row]of Object.entries(captured.cases)){
  for(const patch of[{status:0},{status:2},{status:137},{signal:'SIGABRT'},{error:new Error('spawn')},{stderr:'uncaught exception: other failure\n'},{stderr:row.stderr+'error: proof failed\n'},{stdout:'sorryAx'},{stdout:'memory_exception'},{stdout:'internal Lean error'},{stderr:row.stderr+'maximum recursion depth reached\n'}])assert.throws(()=>requireAeneasExporterRejection({...row,...patch},label,row.reason));
  for(const reason of[{kind:'functional-enum',reason:'unknown'},{...row.reason,extra:1}])assert.throws(()=>requireAeneasExporterRejection(row,label,reason));
 }
});

import os from 'node:os';
import path from 'node:path';
test('enum operational refusals require fresh paired outputs before and after',()=>{
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'enum-refusal-'));try{
  const files=[dir+'/unit.json',dir+'/Artifact.lean'],row=captured.cases.record_parameter;
  requireEnumRefusal('record_parameter','parameters',files,()=>row);
  fs.writeFileSync(files[0],'stale');assert.throws(()=>requireEnumRefusal('record_parameter','parameters',files,()=>row));fs.unlinkSync(files[0]);
  assert.throws(()=>requireEnumRefusal('record_parameter','parameters',files,()=>{fs.writeFileSync(files[1],'unexpected');return row;}));
 }finally{fs.rmSync(dir,{recursive:true,force:true});}
});
