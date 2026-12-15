// Focused byte and loop replay on the shipped LLBC package. Supply the
// independent Aeneas program from the full scanner gate as the second input.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, readFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {checkForgedSemantics, checkMutations} from '../compact_scanner_controls.mjs';
import {requireLeanSuccess} from '../lean_rejection.mjs';
import {hash, load, root, run, save, success} from '../cli_parity/checks.mjs';

const args = process.argv.slice(2).map(p=>resolve(p));
assert.equal(args.length,3,'expected AUDIT AENEAS.mjs NEW_PROOF');
const [audit,aeneas,out] = args;
mkdirSync(out);
const local = name=>join(out,name);
const source = name=>join(root,'proof',name+'.lean');
const originals = {llbc:join(audit,'scanner/dist/scanner.mjs'),aeneas};
const report = {programs:{},mutations:{},ledger:[]};
const packaged = load(join(audit,'report.json')).packages.scanner;
for (const [route,file] of Object.entries(originals)) {
  const dest = local('scanner-'+route+'.mjs');
  copyFileSync(file,dest);
  report.programs[route]=hash(dest);
  assert.equal(hash(file),report.programs[route]);
}
assert.equal(report.programs.llbc,packaged.profiles['scanner-host'].sha256);
assert.equal(report.programs.llbc,packaged.profiles['scanner-wasm32'].sha256);
const lean = (label,...args)=>{
  const result = run('lean',['-j1','-M8192','-DElab.async=false','-DwarningAsError=true',...args],
    {LEAN_PATH:out,LEAN_NUM_THREADS:'1'});
  save(local(label+'.stdout'),result.stdout??'');
  save(local(label+'.stderr'),result.stderr??'');
  return result;
};
function compile(name,claims=[]) {
  console.log(name);
  const includes = name==='CompactScannerBytes'||name==='CompactScannerForgery';
  const file = includes?local(name+'.lean'):source(name);
  if (includes) copyFileSync(source(name),file);
  const result = lean(name,...(includes?['-s65536']:[]),'--root='+dirname(file),'-o',local(name+'.olean'),file);
  success(result,name);
  for (const claim of claims) {
    const prefix="'"+claim+"' ";
    requireLeanSuccess(result,name,prefix);
    const lines=result.stdout.split('\n').filter(line=>line.startsWith(prefix));
    assert.equal(lines.length,1);
    assert.match(lines[0].slice(prefix.length),/^(depends on axioms:|does not depend on any axioms)/);
    report.ledger.push(lines[0]);
  }
}

for (const name of ['JsLoops','ScannerJs','ScannerSpec','JsCarriedLoop','CompactScanner','CompactScannerText']) compile(name);
const preflight = (r,kind,paths)=>lean('preflight-'+r+'-'+kind,'--run',source('ValidateCompactScannerMain'),r,...paths);
for (const r of Object.keys(originals)) {
  const file=local('scanner-'+r+'.mjs');
  requireLeanSuccess(preflight(r,'positive',[file]),r,r+' matched '+file);
}
compile('CompactScannerLoop',['CompactScanner.iteration','CompactScanner.finish','CompactScanner.implements_spec']);
compile('CompactScannerBytes',['bytes_match','unrecognized','scan_implements_spec','scan_overflow_iff','scan_bounded_exact']
  .map(c=>'CompactScannerArtifact.'+c));
for (const [r,path] of Object.entries(originals)) {
  report.mutations[r]=checkMutations(r,readFileSync(path),local,lean,preflight);
  assert.equal(hash(path),report.programs[r]);
}
compile('CompactScannerForgery',['CompactScannerForgery.coherent','CompactScannerForgery.counterexample']);
checkForgedSemantics(local,lean);
save(local('report.json'),report);
console.log(report.programs,report.ledger);
