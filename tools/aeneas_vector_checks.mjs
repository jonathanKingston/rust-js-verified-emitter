// Operational admission controls for the isolated typed-empty-vector stage.
import assert from 'node:assert/strict';
import {existsSync} from 'node:fs';
import {requireAeneasExporterRejection} from './lean_rejection.mjs';
export const vectorRefusals=Object.freeze({
 vector_parameter:{kind:'functional-vector',reason:'parameters'},
 nested_vector:{kind:'functional-vector',reason:'element'},
 unit_vector:{kind:'functional-vector',reason:'element'},
 pointer_vector:{kind:'erased-nominal',declaration:'Aeneas.Std.Usize'},
 product_vector:{kind:'public-product-signature'},
 text_comparison:{kind:'source-no-unfolding'},
 synthetic_comparison:{kind:'functional-vector',reason:'operations'},
});
export function requireVectorRefusal(name,files,invoke){
 assert(Object.hasOwn(vectorRefusals,name),'Unknown vector fixture refusal');
 assert.equal(files.length,2,'JSON and certificate paths required');
 for(const file of files)assert(!existsSync(file),'Refusal output existed before invocation');
 const result=invoke();
 requireAeneasExporterRejection(result,name,vectorRefusals[name]);
 for(const file of files)assert(!existsSync(file),'Refused exporter wrote an output');
 return result;
}
