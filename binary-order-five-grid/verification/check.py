"""Independently enumerate closed walks and verify each linear witness."""

from collections import Counter
from itertools import product
from pathlib import Path


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def cycles(path="00000", used=frozenset({"00000"})):
    if len(used) == 32:
        if path[-4:] == "0000":
            yield path[:32]
        return
    for c in "01":
        edge = path[-4:] + c
        if edge not in used:
            yield from cycles(path + c, used | {edge})


def mask_of(cycle):
    ring = cycle + cycle[:5]
    require(len({ring[i:i + 5] for i in range(32)}) == 32, cycle)
    bits = {}
    for i in range(32):
        v = int(ring[i + 1:i + 5], 2)
        f = int(ring[i] != ring[i + 5])
        require(bits.setdefault(v, f) == f, cycle)
    require(len(bits) == 16, cycle)
    return format(sum(x * 2**v for v, x in bits.items()), "04X")


def load_rows():
    data = Path(__file__).with_name("witnesses.tsv").read_text(encoding="ascii")
    header, *lines = data.splitlines()
    require(header == "mask\tcut\tword\tstarts", header)
    rows = {}
    for line in lines:
        key, cut, word, starts = line.split("\t")
        require(key not in rows, line)
        rows[key] = (int(cut), word, list(map(int, starts.split(","))))
    return rows


def unfolding(cycle, cut):
    rotated = cycle[cut:] + cycle[:cut]
    return rotated + rotated[:4]


def check():
    rows = load_rows()
    histogram = Counter()
    marks = {4, 9, 14, 19, 24, 29, 34}
    words4 = {"".join(w) for w in product("01", repeat=4)}
    for cycle in cycles():
        key = mask_of(cycle)
        require(key in rows, ("missing or reused key", key, cycle))
        cut, word, starts = rows.pop(key)
        require(0 <= cut < 32 and len(word) in (3, 4), key)
        t = unfolding(cycle, cut)
        actual = [i for i in range(37 - len(word)) if t.startswith(word, i)]
        require(actual and actual == starts, (key, actual, starts))
        for i in actual:
            require(marks.isdisjoint(range(i, i + len(word))), (key, i))
        # Recount the four-letter words missed at some cut by direct slicing.
        always_hit = words4.copy()
        for s in range(32):
            t = unfolding(cycle, s)
            always_hit &= {t[i:i + 4] for p in marks
                           for i in range(p - 3, min(p, 32) + 1)}
        bad = len(words4 - always_hit)
        require((bad == 0) == (len(word) == 3), key)
        histogram[bad] += 1
    require(not rows, ("unmatched rows", len(rows)))
    require(sum(histogram.values()) == 2048, histogram)
    print("Verified", sum(histogram.values()), "rotation classes and witnesses")
    print("bad four-letter words per cycle", sorted(histogram.items()))


if __name__ == "__main__":
    check()
