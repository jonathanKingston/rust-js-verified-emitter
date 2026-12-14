"""Narrow, trusted structured LLBC -> lab extension of #328's register machine.
Only called after llbc-emit-js accepts the same translation unit. No optimizer.
r0..4 result, r5..13 arguments, r14..15 constant temps, r16..255 frame.
"""
import json
import struct
import sys
from pathlib import Path

ir = json.loads(Path(sys.argv[1]).read_text())["translated"]
functions = ir["fun_decls"]
program = bytearray(b"CM01")
labels = {}
fixups = {}
pool = {}


def name(f):
    return f["item_meta"]["name"][-1]["Ident"][0]


def emit(*bytes_):
    program.extend(bytes_)


def address(label):
    fixups[len(program)] = label
    emit(0, 0)


def constant(d, n):
    if not isinstance(n, bytes) and n < 16:
        emit(32 + n, d)
    else:
        emit(31, d)
        key = ("constant", n)
        pool[key] = struct.pack("<I", n) if isinstance(n, int) else struct.pack("<H", len(n)) + n
        address(key)


def number(value):
    k = value["Untagged"]["kind"]
    if "Bool" in k:
        return int(k["Bool"])
    ty, v = k["Integer"]["Unsigned"]
    assert ty == "U32"
    return int(v)


def width(p):
    ty = p["ty"]["Untagged"]
    if "Adt" in ty and ty["Adt"]["builtin"] is None:
        kind = ir["type_decls"][ty["Adt"]["id"]]["kind"]
        return 1 if kind == "Opaque" else len(kind["Struct"])
    return 1


def place(p):
    kind = p["kind"]
    if "Local" in kind:
        return slots[kind["Local"]]
    base, path = kind["Projection"]
    return place(base) + (0 if path == "Deref" else path["Field"][1])


def operand(arg, temp=14):
    if "Const" in arg:
        constant(temp, number(arg["Const"]))
        return temp
    return place(arg["Move"] if "Move" in arg else arg["Copy"][0])


def move(d, s, count=1):
    for offset in range(count):
        emit(4, d + offset, s + offset)


def assign(p, rhs):
    d = place(p)
    (kind, x), = rhs.items()
    if kind == "Use":
        if "Const" in x[0]:
            constant(d, number(x[0]["Const"]))
        else:
            move(d, operand(x[0]), width(p))
    elif kind == "Ref":
        ref = x["place"]
        if "Global" in ref["kind"]:
            g = ir["global_decls"][ref["kind"]["Global"]["id"]]
            constant(d, g["value"]["Untagged"]["kind"]["Str"].encode())
        else:
            move(d, place(ref))
    elif kind == "Aggregate":
        assert len(x[1]) in (0, width(p))
        for i, arg in enumerate(x[1]):
            move(d+i, operand(arg))
    elif kind == "UnaryOp":
        assert x[0] == "Not"
        emit(11, d, operand(x[1]))
    else:
        assert kind == "BinaryOp"
        op, a, b = x
        if isinstance(op, dict):
            op, = op.keys()
        codes = dict(Add=6, Eq=7, Ne=8, Lt=9, Gt=10, Le=10, Ge=9,
                     Sub=22, Rem=23, Mul=24, Div=30)
        emit(codes[op], d, operand(a), operand(b, 15))
        if op in ("Le", "Ge"):
            emit(11, d, d)


def call(v):
    fn = v["call"]
    key = fn["func"]["Regular"]["kind"]["Fun"]
    f = functions[key]
    d = place(v["dest"])
    args = fn["args"]
    if not f["item_meta"]["is_local"] or f["item_meta"]["is_extern"]:
        # Core formatting only occurs in the diverging panic path.
        if name(f) == "from_str":
            emit(1)
            return
        op = dict(load_word=27, store_word=28, literal=29)[name(f)]
        emit(op, d, operand(args[0]), operand(args[1], 15) if len(args) > 1 else 0)
        return
    assert len(args) <= 9
    for i, arg in enumerate(args):
        move(i+5, operand(arg))
    emit(3)
    address(key)
    move(d, 0, width(v["dest"]))


def block(body, loops):
    for stmt in body["statements"]:
        kind = stmt["kind"]
        if kind == "Return":
            move(0, slots[0], result)
            emit(0)
            continue
        (k, v), = kind.items()
        if k in ("StorageLive", "StorageDead", "Borrowck", "PlaceMention"):
            continue
        if k == "Assign":
            assign(*v)
        elif k == "Call":
            call(v)
        elif k == "Panic":
            emit(1)
        elif k == "Switch":
            data = v["data"]
            x = operand(data["scrutinee"]["Value"])
            arms = [object() for _ in v["branches"]]
            end = object()
            for key, index in data["branches"]:
                constant(15, number(key))
                emit(12, x, 15)
                address(arms[index])
            emit(2)
            address(arms[data["fallback"]])
            for label, arm in zip(arms, v["branches"]):
                labels[label] = len(program)
                block(arm, loops)
                emit(2)
                address(end)
            labels[end] = len(program)
        elif k == "Loop":
            start, end = object(), object()
            labels[start] = len(program)
            block(v, [(start, end)] + loops)
            emit(2)
            address(start)
            labels[end] = len(program)
        elif k in ("Continue", "Break"):
            emit(2)
            address(loops[v][k == "Break"])
        else:
            raise ValueError(k)


address(next(f["def_id"] for f in functions if f and name(f) == "render"))
for f in functions:
    if not f or not f["item_meta"]["is_local"] or f["item_meta"]["is_extern"]:
        continue
    body = f["body"]["Structured"]
    labels[f["def_id"]] = len(program)
    variables = body["locals"]["locals"]
    result = width(variables[0])
    slots = []
    pos = 16
    for var in variables:
        slots.append(pos)
        pos += width(var)
    assert pos <= 256 and result <= 5, (name(f), pos)
    for i in range(body["locals"]["arg_count"]):
        assert width(variables[i+1]) == 1
        move(slots[i+1], i+5)
    block(body["body"], [])
    emit(1)
# Pool offsets reference bytes directly for strings. Integers reference LE data.
for key, data in pool.items():
    labels[key] = len(program)
    if isinstance(key[1], bytes):
        program.extend(struct.pack("<I", len(program)+4))
    program.extend(data)
assert len(program) <= 65536
for pos, label in fixups.items():
    struct.pack_into("<H", program, pos, labels[label])
Path(sys.argv[2]).write_bytes(program)
