// Explicit pinned source specifications; additions require source-spec review.
// A revision and exact original build
// hash must both match; this does not admit arbitrary updated main branches.
export const measuredRevision='850a3d3eb9681aa7de832ca892950929e0070bf0';
export const unsignedRevision='547b1b9384b70e769ebfe3c2b4043f7696a3184d';
const commonSuites=[['encoding','node','aeneas_encoding.mjs',false],['loop_state','node','aeneas_loop_state.mjs',true],['loop_export','node','aeneas_loop_export.mjs',false],['scalar_units','python3','verify_compilation_unit.py',true],['export_names','node','export_names.mjs',false],['records','node','aeneas_records.mjs',true],['empty_records','node','empty_records.mjs',true],['llbc_loops','node','llbc_loops.mjs',true]];
const expectedNamespaces={build:47,'verify_compilation_unit.py':51,'empty_records.mjs':19,'test_core_counter_validation.py':18,'aeneas_loop_export.mjs/exporter_reuse.mjs':11,'test_aeneas_counter_validation.py':18,'test_validation.py':19,'verify_compilation_unit.py/exporter_reuse.mjs':11,'aeneas_records.mjs':9,'aeneas_loop_export.mjs':15,'aeneas_encoding.mjs':4,'aeneas_loop_state.mjs':7,'verify_compilation_unit.py/closed_call_certificate.mjs':2};
const freeze=value=>{if(value&&typeof value==='object'){for(const child of Object.values(value))freeze(child);Object.freeze(value);}return value;};
export const sourceSpecs=freeze({
 [measuredRevision]:Object.freeze({revision:measuredRevision,buildHash:'6f738986e3bf9a7f723d046910e9a5e8a2ac6931fdc0628c4080c2672430fbeb',suites:commonSuites,expectedLeanInvocations:231,expectedNamespaces}),
 [unsignedRevision]:Object.freeze({revision:unsignedRevision,buildHash:'835d5279463f8a270d053e476ffdb163858ba24b9596daf51b0d4a262bc468b1',suites:[...commonSuites.slice(0,6),['unsigned','node','aeneas_unsigned.mjs',true],...commonSuites.slice(6)],expectedLeanInvocations:242,expectedNamespaces:{...expectedNamespaces,build:49,'aeneas_unsigned.mjs':9}}),
});
export function sourceSpec(revision,buildHash){const spec=Object.hasOwn(sourceSpecs,revision)?sourceSpecs[revision]:null;if(!spec||(buildHash!==undefined&&spec.buildHash!==buildHash))throw Error('Unreviewed source revision/build specification');return spec;}
export function buildSpec(buildHash){const spec=Object.values(sourceSpecs).find(spec=>spec.buildHash===buildHash);if(!spec)throw Error('Unreviewed exact build bytes');return spec;}
