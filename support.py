"""One support tree for the two fixed orders, following the lemma in §8."""
from collections.abc import Iterator
from pathlib import Path

DATA = Path(__file__).resolve().parent / 'data'
# Template file, step at the nonzero loop, original edge counts by support size.
SPEC = {4: ('four.txt', 11, (14, 36)), 6: ('tours.txt', 5, (62, 540, 1560, 1800))}


def cycle(q: int, k: int) -> Iterator[int]:
    """Emit one turn starting at the zero loop, without storing the cycle."""
    if k not in SPEC or q < (2 if k == 4 else 3):
        raise ValueError('support construction requires k=4 with q >= 2 or k=6 with q >= 3')
    filename, loop, lengths = SPEC[k]
    parts = (DATA / filename).read_text(encoding='ascii').strip().split('\n\n')
    words = {r: tuple(map(int, ''.join(v.split()))) for r, v in enumerate(parts, 2)}
    if tuple(len(w) - k + 1 for w in words.values()) != lengths:
        raise ValueError('wrong support template lengths')

    # A full permutation determines a unique insertion slot, its first visit.
    first = {}
    top = words[k-1]
    for t in range(lengths[-1]):
        v = top[t:t+k-1]
        if len(set(v)) == k-1:
            first.setdefault(v, t)
    hooks = {t: v for v, t in first.items()}

    def block(a: tuple[int, ...]) -> Iterator[int]:
        r = len(a)
        for t in range(lengths[r-2]):
            if r < k-1 and t == 1:
                for c in range(a[-1]+1, q):
                    yield from block(a + (c,))
            if r == 2 and a[0] == 0 and t == loop:
                yield a[1]
                for c in range(a[1]+1, q):
                    yield from block((a[1], c))
            if r == k-1 and t in hooks:
                vertex = tuple(a[i] for i in hooks[t])
                for d in range(a[-1]+1, q):
                    yield from vertex
                    yield d
            yield a[words[r][t]]

    yield 0
    for b in range(1, q):
        yield from block((0, b))
