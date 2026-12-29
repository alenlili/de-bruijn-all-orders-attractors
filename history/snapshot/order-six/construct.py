"""Stream an order-six de Bruijn unfolding with a minimum attractor.

python construct.py 3 -o q3.txt
python construct.py 7 | python verify.py -
Each * marks the preceding integer symbol. Positions start at zero.
"""
import argparse
from itertools import chain, islice
from pathlib import Path
import sys


def load_words():
    data = Path(__file__).with_name("tours.txt").read_text(encoding="ascii")
    words = {s: tuple(map(int, "".join(part.split())))
             for s, part in enumerate(data.strip().split("\n\n"), 2)}
    if [len(w) - 5 for w in words.values()] != [62, 540, 1560, 1800]:
        raise ValueError("bad template lengths, check tours.txt with check_tours.py")
    return words


def hooks(word):
    """Map the first visit to each permutation vertex to its five indices."""
    first = {}
    for t in range(len(word) - 5):
        v = word[t:t+5]
        if len(set(v)) == 5:
            first.setdefault(v, t)
    return {t: v for v, t in first.items()}


WORDS = load_words()
HOOKS = hooks(WORDS[5])


def block(a, q):
    """Emit the first symbol of each traversed edge, starting and ending at one vertex."""
    s = len(a)
    w = WORDS[s]
    for t in range(len(w) - 5):
        if s < 5 and t == 1:
            # Vertex 00001, 00012 or 00123 in local notation.
            for c in range(a[-1] + 1, q):
                yield from block(a + (c,), q)
        if s == 2 and a[0] == 0 and t == 5:
            # The sole visit to bbbbb in the outer binary tour.
            b = a[1]
            yield b                         # edge bbbbbb
            for c in range(b + 1, q):
                yield from block((b, c), q)
        if s == 5 and t in HOOKS:
            vertex = tuple(a[j] for j in HOOKS[t])
            for d in range(a[-1] + 1, q):
                yield from vertex           # the circuit is vertex + d + vertex
                yield d
        yield a[w[t]]


def cycle(q):
    if type(q) is not int or q < 3:
        raise ValueError("sigma must be an integer >= 3")
    yield 0                                 # cut immediately before 000000
    for b in range(1, q):
        yield from block((0, b), q)


def unfolded(q):
    stream = cycle(q)
    prefix = tuple(islice(stream, 5))
    yield from chain(prefix, stream, prefix)


def lines(q):
    """Produce one certificate line at a time, without storing the cycle."""
    if type(q) is not int or q < 3:
        raise ValueError("sigma must be an integer >= 3")
    yield f"sigma {q}\n"
    row = []
    n = 0
    for n, x in enumerate(unfolded(q), 1):
        row.append(str(x))
        if n % 6 == 0:
            yield " ".join(row) + "*\n"
            row.clear()
    if row:
        yield " ".join(row) + "\n"
    if n != q**6 + 5:
        raise RuntimeError("wrong unfolded length")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sigma", type=int)
    parser.add_argument("-o", "--output", type=Path)
    args = parser.parse_args()
    if args.sigma < 3:
        parser.error("sigma must be at least 3")
    if args.output is None:
        sys.stdout.writelines(lines(args.sigma))
    else:
        with args.output.open("w", encoding="ascii", newline="\n") as out:
            out.writelines(lines(args.sigma))


if __name__ == "__main__":
    main()
