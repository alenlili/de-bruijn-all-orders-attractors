"""Audit the quantifiers with literal intervals, independent of both Python engines."""
from itertools import product
from pathlib import Path
from collections import Counter

DATA = Path(__file__).resolve().parents[1] / 'data'


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def linear(cycle, s, k):
    return ''.join(cycle[(s+i) % len(cycle)] for i in range(len(cycle)+k-1))


def covered(t, k, marks):
    return {t[i:i+j] for i in range(len(t)) for j in range(1, min(k, len(t)-i)+1)
            if not marks.isdisjoint(range(i, i+j))}


def missing(t, q, k, marks):
    alphabet = '012'[:q]
    wanted = {''.join(a) for j in range(1, k+1) for a in product(alphabet, repeat=j)}
    actual = [t[i:i+k] for i in range(len(t)-k+1)]
    require(len(t) == q**k+k-1 and t[-(k-1):] == t[:k-1], 'length or tail')
    require(Counter(actual) == Counter(u for u in wanted if len(u) == k), 'edge multiset')
    require(len(marks) == len(t)//k and all(0 <= m < len(t) for m in marks), 'marks')
    return wanted - covered(t, k, marks)


def sharp_sets(starts, k, budget, first=0, prefix=()):
    """Enumerate sharp sets within budget by branching at the first uncovered start."""
    if first >= starts:
        yield prefix
    elif budget*k >= starts-first:
        # In a cardinality minimum there are no redundant marks. The next
        # useful mark must lie in this window, and covers through its own start.
        for p in range(first, first+k):
            yield from sharp_sets(starts, k, budget-1, p+1, prefix+(p,))


def ternary(verbose):
    grid = set(range(2, 29, 3))
    require(list(sharp_sets(27, 3, 9)) == [tuple(sorted(grid))], 'rigidity')
    for label, c in [('Lyndon', '000100201101202102211121222'),
                     ('obstruction', '000222021221012010011121102')]:
        stats = Counter()
        for s in range(27):
            t = linear(c, s, 3)
            want = ({'10'} if s % 3 == 0 else set()) if label == 'Lyndon' else (
                {'01'}, {'21'}, {'20'})[s % 3]
            lost = missing(t, 3, 3, grid)
            require(lost == want, label, s, lost)
            stats.update(lost)
            # Also check all longer factors explicitly in the 29-letter text.
            m = grid.copy()
            if lost:
                u, = lost
                locations = [i for i in range(28) if t[i:i+2] == u]
                require(locations and all(i % 3 == 0 for i in locations), s, locations)
                m.add(locations[0])
                if verbose:
                    print(label, 'cut', s, 'misses', u, 'at', locations, 'add', locations[0])
            require(len(m) == 9+bool(lost) and covered(t, 29, m) == covered(t, 29, set(range(29))),
                    label, s, 'full coverage')
        print(f'{label}: 27 cuts, missed pairs {dict(stats)}, all minima checked')


def four():
    for s in range(16):
        t = linear('0000100110101111', s, 4)
        require(not missing(t, 2, 4, {3, 7, 11, 15}), 'binary order four', s)
    print('Binary order 4: 16 cuts OK')


def six():
    tokens = (DATA / 'six-cut29.txt').read_text(encoding='ascii').split()
    require(tokens[:2] == ['3', '6'], 'header')
    t = ''.join(tok.removesuffix('*') for tok in tokens[2:])
    repaired = {i for i, tok in enumerate(tokens[2:]) if tok.endswith('*')}
    grid = set(range(5, 734, 6))
    require(missing(t, 3, 6, grid) == {'22021'}, 'failed grid')
    require([i for i in range(730) if t.startswith('22021', i)] == [162, 282, 726], 'starts')
    require(repaired == {p-1 for p in grid} and not missing(t, 3, 6, repaired), 'repair')
    print('Ternary order 6, cut 29: grid misses 22021, shifted grid hits all with 122 marks')


if __name__ == '__main__':
    import sys
    ternary('--details' in sys.argv)
    four()
    six()
