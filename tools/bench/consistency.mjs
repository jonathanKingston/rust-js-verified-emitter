// Compare every sample, including warm-up. A scanner may be deterministic
// within a page and still disagree with the other backend or a fresh tab.
export function scannerConsistency() {
  let reference;
  return (name, count) => {
    if (!Number.isSafeInteger(count) || count < 0) {
      throw Error(`Invalid scanner heading count for ${name}: ${count}`);
    }
    reference ??= { name, count };
    if (count !== reference.count) {
      throw Error(`Scanner heading mismatch: ${reference.name}=${reference.count}, ${name}=${count}`);
    }
  };
}
