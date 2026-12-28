"""Construct a minimum 4-attractor on an order-four de Bruijn unfolding.

Positions and cut indices are zero-based. Only the standard library is used.
Example: python construct.py 5 --cut 29 -o q5.json
"""

import argparse
import json
from collections.abc import Iterator
from pathlib import Path

# Each template includes the repeated terminal vertex. A step emits the
# FIRST symbol of its edge. The last three symbols are not emitted twice.
P = "00010011010111000"
Q = "001201210021102011202102210122010212001"


def triple_tour(a: int, b: int, c: int, q: int) -> Iterator[int]:
    """Tour on support {a,b,c}, including cycles whose largest symbol is d>c."""
    word = tuple((a, b, c)[int(t)] for t in Q)
    visited = set()
    for i in range(36):
        vertex = word[i:i + 3]
        if len(set(vertex)) == 3 and vertex not in visited:
            visited.add(vertex)
            # Exactly one rotation of each four-distinct word has d last.
            for d in range(c + 1, q):
                yield from vertex
                yield d
        yield word[i]


def pair_tour(a: int, b: int, q: int) -> Iterator[int]:
    """Tour rooted at aaa. Only the outer tours P(0,b) own child pairs."""
    for i in range(14):
        if i == 1:  # aab
            for c in range(b + 1, q):
                yield from triple_tour(a, b, c, q)
        if i == 11 and a == 0:  # bbb
            yield b  # self-loop bbbb
            for d in range(b + 1, q):
                yield from pair_tour(b, d, q)
        yield (a, b)[int(P[i])]


def base_cycle(q: int) -> list[int]:
    """Return the rooted cycle, starting with the edge 0000."""
    if type(q) is not int or q < 2:
        raise ValueError("sigma must be an integer >= 2")
    cycle = [0]  # self-loop 0000
    for b in range(1, q):
        cycle.extend(pair_tour(0, b, q))
    if len(cycle) != q**4:
        raise RuntimeError("wrong tour length")
    return cycle


def certificate(q: int, cut: int = 0) -> dict:
    cycle = base_cycle(q)
    if type(cut) is not int or not 0 <= cut < len(cycle):
        raise ValueError(f"cut must lie in [0, {len(cycle)})")
    return {"sigma": q, "cut": cut, "base_cycle": cycle,
            "marks": list(range(3, len(cycle) + 3, 4))}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sigma", type=int)
    parser.add_argument("--cut", type=int, default=0)
    parser.add_argument("-o", "--output", type=Path)
    args = parser.parse_args()
    try:
        data = certificate(args.sigma, args.cut)
    except ValueError as exc:
        parser.error(str(exc))
    text = json.dumps(data, separators=(",", ":")) + "\n"
    if args.output is None:
        print(text, end="")
    else:
        args.output.write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
