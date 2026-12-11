import assert from 'node:assert/strict';

// Compare executed Core observation prefixes to the checked source-to-Core
// locations. The caller must freshly regenerate the matched paths and the
// interpreter receipt. This does not enroll a public Aeneas root.
export function checkMountLiveObservationJoin(source, match, live) {
  assert.equal(match.source, source.sourceLlbc);
  assert.equal(live.sourceSha256, match.source);
  assert.equal(live.leanSha256, match.lean);
  assert.equal(live.hostBindingsSha256, match.bindings);
  const step = match.paths.find(path => path.continues);
  const exit = match.paths.find(path => path.choices.join(',') === 'false,false,false');
  assert(step && exit);
  const sourceSites = [
    { llbcSite: source.caller.readSite, phase: 'read', coreBlock: 0, coreValue: 1 },
  ];
  for (const site of [...step.sites, ...exit.sites.slice(2)]) {
    const { llbcSite, coreBlock, coreValue, wireEffect } = site;
    const phases = {
      field: ['field'], length: ['guard_length'], index: ['lookup_length', 'element'],
    }[wireEffect?.kind] ?? [];
    // The validator separately uses the freshly replayed Core borrow match
    // with typed effects. A receipt with erased effects loses its locations.
    for (const phase of phases) sourceSites.push({ llbcSite, coreBlock, coreValue, phase });
  }
  const returned = live.returned.observations;
  assert.deepEqual(live.returned.stop, {kind: 'return'});
  assert.equal(returned.length, sourceSites.length, 'compiled output lost an original observation');
  const readerFunction = returned[0].core.function;
  const restoreFunction = returned[1].core.function;
  assert.notEqual(readerFunction, restoreFunction);
  returned.forEach(({llbcSite, phase, core, event}, i) => {
    assert.deepEqual({llbcSite, phase, coreBlock: core.block, coreValue: core.value}, sourceSites[i],
      'compiled effect location differs from the source-matched Core schedule');
    assert.equal(core.function, i === 0 ? readerFunction : restoreFunction);
    assert(Object.hasOwn(event.outcome, 'ok'), 'successful trace contains a failed observation');
  });
  assert.equal(live.hostFailures.length, returned.length);
  for (const [index, attempt] of live.hostFailures.entries()) {
    const {observations, stop} = attempt;
    assert.equal(observations.length, index + 1, 'host exception did not stop the checked prefix');
    assert.deepEqual(observations.slice(0, -1), returned.slice(0, index));
    const failed = observations[index];
    const {llbcSite, phase, core, event} = returned[index];
    assert.equal(typeof failed.event.outcome.error, 'string');
    assert.deepEqual(failed, {llbcSite, phase, core, event: {
      request: event.request, outcome: {error: failed.event.outcome.error},
    }}, 'failed observation differs from the source-matched Core location or request');
    assert.deepEqual(stop, {kind: 'host_failure', llbcSite, phase, core, cause: failed.event.outcome.error});
  }
  const lookupLength = returned.findIndex(event => event.phase === 'lookup_length');
  assert(lookupLength > 0 && returned[lookupLength + 1].phase === 'element');
  assert.equal(live.bounds.observations.length, lookupLength + 1);
  assert.deepEqual(live.bounds.observations.slice(0, -1), returned.slice(0, lookupLength));
  const {llbcSite, phase, core, event} = returned[lookupLength];
  assert.deepEqual(live.bounds.observations.at(-1), {llbcSite, phase, core, event: {
    request: event.request, outcome: {ok: '0'},
  }});
  assert.deepEqual(live.bounds.stop, {kind: 'bounds', llbcSite, phase, core});
}
