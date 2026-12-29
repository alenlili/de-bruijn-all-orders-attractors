"""Independent finite check of the input words in the order-six proof.

Run with --pairs to print a witness for every length-4 or length-5 word
using the entire local alphabet. Only tours.txt and Python are needed.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path

ROOTS = {2: "00000", 3: "00001", 4: "00012", 5: "00123"}
CROSS = {"00001": (1, 27), "00011": (2, 46),
         "00111": (3, 37), "01111": (4, 12)}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def full_words(s, k):
    alphabet = "012345"[:s]
    return {"".join(x) for x in product(alphabet, repeat=k) if len(set(x)) == s}


def distance(i, j):
    return min((j - i) % 6, (i - j) % 6)


def check(s, w):
    """Return the local witness pairs, using no information about q."""
    steps = range(len(w) - 5)
    require(w[:5] == w[-5:] == ROOTS[s], f"B{s} endpoints")
    if s < 5:
        require(w[1:6] == ROOTS[s + 1], f"B{s} step 1")
    if s == 2:
        require(w[5:10] == "11111", "B2 step 5")
    edges = Counter(w[t:t+6] for t in steps)
    require(edges == Counter(full_words(s, 6)), f"B{s} wrong edge multiset")
    if s == 5:
        vertices = {w[t:t+5] for t in steps}
        require(full_words(5, 5) <= vertices, "missing permutation")
        # Explicitly check all 120 short circuits used for a 6-symbol set.
        extra = Counter()
        for p in permutations("01234"):
            v = "".join(p)
            ring = v + "5" + v
            extra.update(ring[i:i+6] for i in range(6))
        require(extra == Counter(full_words(6, 6)), "six distinct symbols")

    pairs = {}
    for k in (4, 5):
        occurrences = defaultdict(list)
        for t in steps:
            occurrences[w[t:t+k]].append(t)
        for u in sorted(full_words(s, k)):
            loc = occurrences[u]
            if s == 2 and u in CROSS:
                i, j = CROSS[u]
                require(loc == [i, j] and i < 5 <= j and distance(i, j) == 2,
                        f"exception {u}: {loc}")
            else:
                # In B2 take both witnesses after the insertion at step 5.
                options = [t for t in loc if s != 2 or t >= 5]
                ij = max(combinations(options, 2), key=lambda ab: distance(*ab), default=None)
                require(ij is not None and distance(*ij) >= 6 - k, f"B{s} {u}: {loc}")
                i, j = ij
            pairs[u] = (i, j)
    return len(edges), pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path,
                        default=Path(__file__).with_name("tours.txt"))
    parser.add_argument("--pairs", action="store_true")
    args = parser.parse_args()
    blocks = args.file.read_text(encoding="ascii").strip().split("\n\n")
    require(len(blocks) == 4, "expected four blocks")
    total = 0
    for s, block in enumerate(blocks, 2):
        n, pairs = check(s, "".join(block.split()))
        total += len(pairs)
        counts = Counter((len(u), distance(*ab)) for u, ab in pairs.items())
        cols = [counts[k, d] for k in (4, 5) for d in (1, 2, 3)]
        print(f"B{s}  steps={n:4}  root={ROOTS[s]}  "
              f"length4={cols[:3]}  length5={cols[3:]}")
        if args.pairs:
            for u, (i, j) in pairs.items():
                print(f"  {s} {u} {i} {j} {(j-i)%6} {distance(i,j)}")
    print(f"OK  {total} pairs, 120 six-step circuits, 720 six-distinct edges")


if __name__ == "__main__":
    main()
