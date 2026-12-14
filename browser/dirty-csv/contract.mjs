// Every route receives original bytes and returns all cells and issues.
// Only rendering truncates the preview.
export function normalize(bytes, size = 4096) {
  if (!Number.isInteger(size) || size < 1 || size > 4096) throw RangeError("Invalid chunk size");
  const decoder = new TextDecoder("utf-8", { fatal: true });
  let text = "";
  for (let i = 0; i < bytes.length; i += size) {
    text += decoder.decode(bytes.subarray(i, i + size), { stream: true });
  }
  text += decoder.decode();
  return text.replaceAll("\r\n", "\n");
}

export function report(rows, issues) {
  const width = rows[0]?.length ?? 0;
  rows.forEach((row, i) => {
    if (row.length !== width)
      issues.push({ row: i + 1, code: "Width", actual: row.length, expected: width });
  });
  issues.sort((a, b) => a.row - b.row);
  return { rows, issues };
}
