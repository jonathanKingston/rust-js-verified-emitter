"""Build a sorted, length-prefixed UTF-8 table. All lookup runs in Rust."""
import html.entities
import sys
import unicodedata
from pathlib import Path

rows = sorted(
    (name[:-1].encode(), value.encode())
    for name, value in html.entities.html5.items()
    if name.endswith(";")
)
assert len(rows) == 2125
data = bytearray()
offsets = bytearray()
for name, value in rows:
    offsets.extend(len(data).to_bytes(2, "little"))
    data.extend(bytes([len(name), len(value)]) + name + value)

# Unicode categories around delimiters and full case folds for labels.
assert unicodedata.unidata_version == "15.0.0"
categories = bytearray()
folds = bytearray()
last = None
for code in range(128, 0x110000):
    char = chr(code)
    group = unicodedata.category(char)
    kind = 32 if group == "Zs" else 33 if group[0] in "PS" else 97
    if kind != last:
        categories.extend(code.to_bytes(3, "little") + bytes([kind]))
        last = kind
    if char.casefold() != char:
        value = char.casefold().encode()
        assert len(value) <= 12
        folds.extend(code.to_bytes(3, "little") + bytes([len(value)]) + value.ljust(12, b"\0"))
header = (len(categories) // 4).to_bytes(2, "little") + (len(folds) // 16).to_bytes(2, "little")
assert len(offsets + data) == 28720
table = offsets + data + header + categories + folds
assert len(table) <= 97152
Path(sys.argv[1]).write_bytes(table)
