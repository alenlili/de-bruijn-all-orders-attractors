"""Stream an optimal de Bruijn certificate. Positions and cuts are zero based."""
import argparse
from collections.abc import Iterable, Iterator
from itertools import chain, islice
from pathlib import Path
import sys
from typing import TextIO

import rotations
import support


def validate(q: int, k: int, method: str, cut: int) -> None:
    if any(type(a) is not int for a in (q, k, cut)) or min(q, k) < 1:
        raise ValueError('positive integer q, k and an integer cut required')
    if method not in ('rotation', 'support'):
        raise ValueError('unknown construction')
    if method == 'support' and (k not in (4, 6) or q < (2 if k == 4 else 3)):
        raise ValueError('support construction requires k=4 with q >= 2 or k=6 with q >= 3')
    if cut and (method != 'support' or k != 4):
        raise ValueError('free cuts are proved only for the order-four support cycle')
    if not 0 <= cut < q**k:
        raise ValueError('cut must lie in [0,q**k)')


def cycle(q: int, k: int, *, method: str = 'rotation', cut: int = 0) -> Iterator[int]:
    validate(q, k, method, cut)
    stream = (rotations if method == 'rotation' else support).cycle(q, k)
    # Stream the root cut. At another cut, buffer only the skipped prefix.
    prefix = tuple(islice(stream, cut)) if cut else ()
    yield from stream
    yield from prefix


def unfold(symbols: Iterable[int], k: int) -> Iterator[int]:
    stream = iter(symbols)
    prefix = tuple(islice(stream, k-1))
    yield from chain(prefix, stream)
    for i in range(k-1):  # One-letter alphabets can require several turns.
        yield prefix[i % len(prefix)]


def write(q: int, k: int, f: TextIO, *, method: str = 'rotation', cut: int = 0) -> None:
    validate(q, k, method, cut)
    print(q, k, file=f)
    row = []
    size = 0
    for size, x in enumerate(unfold(cycle(q, k, method=method, cut=cut), k), 1):
        row.append(str(x) + ('*' if size % k == 0 else ''))
        if len(row) == 24:
            print(*row, file=f)
            row.clear()
    if row:
        print(*row, file=f)
    if size != q**k + k - 1:
        raise RuntimeError('wrong unfolded length')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('q', type=int)
    p.add_argument('k', type=int)
    p.add_argument('--method', choices=['rotation', 'support'], default='rotation')
    p.add_argument('--cut', type=int, default=0, help='left shift of the order-four support cycle')
    p.add_argument('-o', '--output', type=Path)
    a = p.parse_args()
    try:
        validate(a.q, a.k, a.method, a.cut)
        if a.output:
            with a.output.open('w', encoding='ascii', newline='\n') as f:
                write(a.q, a.k, f, method=a.method, cut=a.cut)
        else:
            write(a.q, a.k, sys.stdout, method=a.method, cut=a.cut)
    except (ValueError, OSError) as e:
        p.error(str(e))


if __name__ == '__main__':
    main()
