import * as aeneas from '../dist/counter-aeneas.mjs';
import * as llbc from '../dist/counter-unit-llbc.mjs';
for (const m of [aeneas, llbc]) {
  const value: number = m.update(3, true);
  const next: number = m.update_mut(value, false);
  void next;
  // @ts-expect-error Boolean argument is required.
  m.update(3, 1);
  // @ts-expect-error Scalar input is a Number.
  m.update(1n, true);
}
