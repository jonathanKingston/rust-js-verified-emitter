// Thin JSON-stdin bridge for existing Python harnesses. All classification stays
// in lean_rejection.mjs; malformed requests fail closed without starting Lean.
import {requireLeanRejection} from './lean_rejection.mjs';
let input = '';
for await (const chunk of process.stdin) input += chunk;
const request = JSON.parse(input);
const diagnostic = requireLeanRejection(request.result, request.label, request.diagnostic ?? undefined);
process.stdout.write(JSON.stringify(diagnostic));
