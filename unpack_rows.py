"""The stored form of the data files of the small maps; used by unpack.py.

A data file such as N4e0X0.bin is a list of long natural numbers. They contain the numbers of the rows that
exclude the small maps, in fields of 3 to 40 bits (LeanCode/Lines/ForbidG*.lean and ForbidPat.lean describe them).
In the archives such a file is stored as a member N4e0X0.bin.rows with the same numbers in another arrangement,
which needs about half of the space:

1. The bytes of the fields of the same kind form one column each (`Row`, `patterns`, `common`).
2. The bound of a triangle is the value of its linear form at one point of a table of 17 * 153 points. The number
   of this point is stored in place of the bound (`bounds`).
3. The two triangles at an edge have nearly opposite multipliers there. Only the difference to the value that
   follows from the other triangle is stored (`edges`).

`decode` restores the file. unpack.py compares the result with the SHA-256 of the manifest, so an error of this
program cannot pass unnoticed, and the Lean kernel checks every row in any case.
"""
import struct
from collections import Counter

POINTS = tuple((i, j, 16 - i - j) for i in range(17) for j in range(17 - i))
TABLE = 17 * 17 * 8 * 4  # bytes of the table of step 2: 17 levels, 17 places, 4 functions, lower and upper bounds
LITERAL = 65535          # in place of the number of a point: the bound itself is stored
MULTIPLIERS = 73         # the first column of step 3


def file_of(numbers):
    """The data file with these numbers, given as bytes: their number, their lengths, and the bytes."""
    return b"".join([struct.pack("<I", len(numbers))] + [struct.pack("<Q", len(v)) for v in numbers] + numbers)


def natural(x):
    return x.to_bytes((x.bit_length() + 7) // 8, "little")


class Columns:
    def __init__(self, data=None):
        self.parts, self.at, pos = {}, Counter(), 1
        if data is not None:
            for _ in range(data[0]):
                key, size = struct.unpack_from("<BI", data, pos)
                self.parts[key] = data[pos + 5:pos + 5 + size]
                pos += 5 + size
            if pos != len(data):
                raise ValueError("wrong length of the columns")

    def number(self, key, width):
        """The next number of `width` bytes; byte i is in the column key + i."""
        value = 0
        for i in range(key, key + width):
            value |= self.parts[i][self.at[i]] << (8 * (i - key))
            self.at[i] += 1
        return value

    def rewind(self):
        if any(self.at[k] != len(v) for k, v in self.parts.items()):
            raise ValueError("numbers left over")
        self.at.clear()


class Word:
    """A natural number that is put together from fields, the lowest one first."""
    def __init__(self, columns):
        self.columns, self.value, self.size = columns, 0, 0

    def field(self, key, bits):
        v = self.columns.number(key, (bits + 7) // 8)
        self.value |= v << self.size
        self.size += bits
        return v


def patterns(columns, count):
    """The small maps, 1024 bits each: the triangles and the degrees."""
    out = []
    for _ in range(count):
        w = Word(columns)
        triangles, degrees = w.field(0, 8), w.field(1, 8)
        w.field(2, 8)
        for _ in range(3 * triangles):
            w.field(3, 6)
        for _ in range(degrees):
            w.field(4, 6)
            w.field(5, 4)
        out.append(w.value.to_bytes(128, "little"))
    return b"".join(out).rstrip(b"\0")


def common(columns, count, degrees):
    """The numbers that several rows of a block share: price of the edges and prices of the stars."""
    w = Word(columns)
    for _ in range(count):
        for key, bits in ((6, 16), (8, 14), (10, 14), (12, 14)):
            w.field(key, bits)
        for _ in range(degrees):
            w.field(14, 16)
            w.field(16, 40)
    return w.value


def row(columns, kind):
    """One row: triangles with their bounds and multipliers, vertices, edges, paths and stars."""
    w = Word(columns)
    _, triangles, vertices, edges, paths, stars = [w.field(k, 8) for k in range(21, 27)]
    for _ in range(triangles):
        w.field(27, 40)
        for key in {"F": (), "G": (32,), "H": (32, 36)}[kind]:
            for _ in range(3):
                w.field(key, 14)
                w.field(key + 2, 14)
    for _ in range(vertices):
        w.field(40, 16)
    for _ in range(edges):
        for key, bits in ((42, 12), (44, 14), (46, 14), (48, 14), (50, 15), (52, 15)):
            w.field(key, bits)
    for _ in range(paths):
        for key, bits in ((54, 16), (56, 4), (57, 36)):
            w.field(key, bits)
    for _ in range(stars):
        w.field(62, 16)
        w.field(64, 8)
    return w.value


def numbers(kind, degrees, counts, columns):
    """The numbers of a data file. Kind I: a list of small maps with their places in the rows; else blocks of rows."""
    out = []
    if kind == "I":
        out.append(patterns(columns, counts[0]))
        out += [natural(columns.number(65, 4)) for _ in range(counts[0])]
    else:
        for count in counts:
            shared = columns.number(69, 1)
            out += [natural(shared), patterns(columns, count), natural(common(columns, shared, degrees))]
            out += [natural(row(columns, kind)) for _ in range(count)]
    columns.rewind()
    return out


def forms(kind, degrees, counts, values):
    """The coefficients of the linear form of each triangle, four for each corner."""
    at, size = 0, 58 + 56 * degrees
    for count in counts:
        maps, shared = values[at + 1], int.from_bytes(values[at + 2], "little")
        at += 3
        for i in range(count):
            corners = int.from_bytes(maps[128 * i:128 * i + 128], "little") >> 24
            w = int.from_bytes(values[at], "little")
            at += 1
            if not w:
                continue
            triangles, vertices, edges = (w >> 8) & 255, (w >> 16) & 255, (w >> 24) & 255
            price = shared >> (size * (w & 255))
            n0, q0 = (price >> 30) & 16383, (price >> 44) & 16383
            w >>= 48
            step = {"F": 40, "G": 124, "H": 208}[kind]
            rest = w >> (step * triangles)
            charge = [((rest >> (16 * j)) & 65535) - 32768 for j in range(vertices)]
            side = {}
            if kind == "F":
                rest >>= 16 * vertices
                for _ in range(edges):
                    e, h, n, q = rest & 4095, (rest >> 12) & 16383, (rest >> 26) & 16383, (rest >> 40) & 16383
                    side[e] = h, n, q, ((rest >> 54) & 32767) - 16384
                    side[e ^ 65] = h, n, q, ((rest >> 69) & 32767) - 16384
                    rest >>= 84
            for _ in range(triangles):
                corner = [(corners >> (6 * j)) & 63 for j in range(3)]
                corners >>= 18
                z, form = w >> 40, []
                for j, a in enumerate(corner):
                    b = corner[(j + 1) % 3]
                    if kind == "F":
                        h, n, q, x = side[64 * a + b if a // 2 < b // 2 else 64 * (b ^ 1) + (a ^ 1)]
                    else:
                        x, h = ((z >> (28 * j)) & 16383) - 8192, (z >> (28 * j + 14)) & 16383
                        n, q = ((z >> (84 + 28 * j)) & 16383, (z >> (98 + 28 * j)) & 16383) if kind == "H" else (n0, q0)
                    form += [charge[a // 2] + charge[b // 2] + h, n, q, x]
                yield form
                w >>= step


def edges(kind, counts, columns):
    """Step 3: the multipliers of the triangles from the stored differences."""
    parts, axes = columns.parts, 4 if kind == "H" else 2
    out = {32 + k: bytearray() for k in range(2 * axes)}

    def get(key, i):
        return parts[key][i] + (parts[key + 1][i] << 8)
    at, block, corner, line = [0, 0, 0], 0, 0, 0
    for number, count in enumerate(counts):
        for _ in range(count):
            triangles, filled = parts[0][line], parts[22][line]
            vertex = [v // 2 for v in parts[3][corner:corner + 3 * triangles]]
            corner += 3 * triangles
            price = block + parts[21][line]
            line += 1
            if not filled:
                continue
            if triangles != filled:
                raise ValueError("a row with another number of triangles")
            outside = [8192 - get(6, price)] + [get(8 + 2 * a, price) for a in range(axes - 1)]
            pairs = [tuple(sorted((vertex[i + a], vertex[i + b]))) for i in range(0, 3 * triangles, 3) for a, b in ((0, 1), (1, 2), (2, 0))]
            times, seen = Counter(pairs), {}
            for pair in pairs:
                group = 0 if times[pair] == 1 else 2 if pair in seen else 1
                expected = [2 * outside[0] - seen[pair][0]] + seen[pair][1:] if group == 2 else outside
                values = []
                for a, e in enumerate(expected):
                    v = get(MULTIPLIERS + 8 * group + 2 * a, at[group])
                    v = (e + ((v >> 1) ^ -(v & 1))) & 16383
                    out[32 + 2 * a].append(v & 255)
                    out[33 + 2 * a].append(v >> 8)
                    values.append(v)
                if group == 1:
                    seen[pair] = values
                at[group] += 1
        block += parts[69][number]
    for key in range(MULTIPLIERS, MULTIPLIERS + 24):
        parts.pop(key, None)
    parts.update({k: bytes(v) for k, v in out.items()})


def bounds(table, kind, degrees, counts, columns):
    """Step 2: the bounds of the triangles from the numbers of the points."""
    low, high, literal = [columns.parts.pop(k) for k in (70, 71, 72)]
    for k in range(27, 32):
        columns.parts[k] = bytes(len(low))
    at, out = 0, bytearray()
    for i, form in enumerate(forms(kind, degrees, counts, numbers(kind, degrees, counts, columns))):
        point = low[i] + 256 * high[i]
        if point == LITERAL:
            out += literal[at:at + 5]
            at += 5
            continue
        level, place = divmod(point, len(POINTS))
        value = sum(x * table[8 * (17 * level + POINTS[place][t // 4]) + 2 * (t % 4) + (x >= 0)] for t, x in enumerate(form))
        out += (value + (1 << 34)).to_bytes(5, "little")
    if at != len(literal) or len(out) != 5 * len(low):
        raise ValueError("wrong number of bounds")
    for k in range(5):
        columns.parts[27 + k] = bytes(out[k::5])


def decode(data):
    """The original file."""
    steps, table = [], None
    if data[:4] == b"E17\1":
        steps.append("edges")
        data = data[4:]
    if data[:4] == b"W17\1":
        steps.append("bounds")
        table = struct.unpack_from("<%di" % (TABLE // 4), data, 4)
        data = data[4 + TABLE:]
    if data[:4] != b"R17\1":
        raise ValueError("unknown form of a data file")
    kind, degrees, blocks = struct.unpack_from("<BBI", data, 4)
    counts, kind = struct.unpack_from("<%dI" % blocks, data, 10), chr(kind)
    columns = Columns(data[10 + 4 * blocks:])
    if "edges" in steps and kind != "F":
        edges(kind, counts, columns)
    if "bounds" in steps:
        bounds(table, kind, degrees, counts, columns)
    return file_of(numbers(kind, degrees, counts, columns))
