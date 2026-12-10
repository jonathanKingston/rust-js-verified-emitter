# Historical exporter-reuse source snapshots

These are raw historical comparison inputs, never compiler imports or proof
modules. ExportAeneasScalar and RunAeneasScalar were copied byte-exactly from
`git show a5680a26813ea3585d47927a60734980c14076f4:<path>`. The exporter is
byte-identical to the850 baseline named by the retained receipt. The guard is
the exact prepared55 guard patch output (patch SHA
c23e301a7428aca14e16b58367935c32f01eadd61db4dd43755e1daf13b8900e).

`pr55-reuse-refusals.json` is unchanged historical evidence. Its legacy
`currentExporterHash` and `fresh55` labels refer to those captured revisions,
not the exporter in this integration. Hash checks use these frozen snapshots;
current fresh source/driver/model/process bindings must be recorded separately
when a bounded execution is authorized. No fresh proof or timing is claimed by
these lightweight receipt tests.
