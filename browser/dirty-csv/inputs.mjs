// Synthetic records. No external data.
export const sample =
  [
    "lot,origin,weight_kg,tasting_notes",
    'A01,Perú,18,"Cocoa, fig"',
    'A02,Kenya,24,"Bright ""berry"" finish"',
    "A03,Rwanda,32",
    'A04,Colombia,20,"Orange\nblossom"',
    "A05,Guatemala,16,Honey,plum",
    'A06,Ethiopia,15,Jas"mine',
    "A07,Brasil,42,Hazelnut",
    'A08,中華民國,21,"Stone fruit"',
    'A09,Burundi,25,"Tea"leaf',
    "A10,Panamá,12,Citrus",
  ].join("\r\n") + "\r\n";

// Fixed timed input. Includes width errors, identical results on every route.
export function workload() {
  return (
    "id,city,note\r\n" +
    Array.from({ length: 256 }, (_, i) =>
      [i + ',Zürich,"café, ""☕"""\r\n', i + ',東京,"a\r\nb"\r\n', i + ",Lima\r\n"].join(""),
    ).join("")
  );
}
