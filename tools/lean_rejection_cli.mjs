// Thin JSON-stdin bridge for existing Python harnesses. All classification stays
// in lean_rejection.mjs; malformed requests fail closed without starting Lean.
import assert from 'node:assert/strict';
import {requireLeanRejection,requireAeneasExporterRejection,requireKernelFalseClaim} from './lean_rejection.mjs';
let input = '';
for await (const chunk of process.stdin) input += chunk;
const request = JSON.parse(input);
let diagnostic;
switch(request.mode??'default'){
 case 'default': diagnostic=requireLeanRejection(request.result,request.label,request.diagnostic??undefined);break;
 case 'aeneas-exporter-admission': assert(request.diagnostic==null);diagnostic=requireAeneasExporterRejection(request.result,request.label,request.reason);break;
 case 'kernel-false-claim': assert(request.diagnostic==null);diagnostic=requireKernelFalseClaim(request.result,request.label);break;
 default: assert.fail('Unknown rejection classification mode');
}
process.stdout.write(JSON.stringify(diagnostic));
