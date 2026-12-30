"""Finite part of the zero-gap criterion. Python 3.10+, standard library.

Enumerate ordered pairs up to a simultaneous renaming of the alphabet.
No alphabet-size cutoff or input data are used.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations


def canonical_words(length):
    """Rename each new symbol by the next unused integer, starting at zero."""
    if length == 0:
        yield ()
        return
    for w in canonical_words(length - 1):
        for a in range(max(w, default=-1) + 2):
            yield w + (a,)


def canon(x, y):
    rank = {a: i for i, a in enumerate(dict.fromkeys(x + y))}
    return (tuple(rank[a] for a in x), tuple(rank[a] for a in y))


def counts(w, length):
    return Counter(w[i:i + length] for i in range(len(w) - length + 1))


@cache
def gamma(w):
    # Each row is the union of all intervals bearing a particular word.
    rows = {}
    for i in range(len(w)):
        for j in range(i + 1, len(w) + 1):
            u = w[i:j]
            rows.setdefault(u, set()).update(range(i, j))
    for size in range(1, len(w) + 1):
        for marks in combinations(range(len(w)), size):
            if all(not row.isdisjoint(marks) for row in rows.values()):
                return size
    raise AssertionError("The full set must be feasible.")


def first_level():
    return {canon(x, y) for x in canonical_words(3)
            for y in permutations(x) if x != y}


def extend(pairs, k):
    """Extend level k-1. The old alphabet is 0,...,m-1 in both words."""
    result = set()
    for x, y in pairs:
        m = len(set(x))
        assert set(x) == set(y) == set(range(m))
        for a in range(m + 1):
            # If a is new, b may be the same new letter or one more new letter.
            for b in range(m + 1 + int(a == m)):
                u, v = (a,) + x + (b,), (a,) + y + (b,)
                if all(counts(u, j) == counts(v, j) for j in range(1, k + 1)):
                    result.add(canon(u, v))
    return result


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("n  canonical_words  gamma_equals_alphabet_size")
    for n in range(1, 6):
        words = list(canonical_words(n))
        equal = sum(gamma(w) == len(set(w)) for w in words)
        print(n, len(words), equal)
        assert equal == len(words)
    pairs = first_level()
    print("k  distinct_ordered_pairs  same_curve  gap_0  gap_1  larger_gap")
    for k in range(1, 7):
        if k > 1:
            pairs = extend(pairs, k)
        hist = Counter()
        for x, y in pairs:
            assert len(x) == len(y) == 2*k + 1 and x != y
            assert all(counts(x, j) == counts(y, j) for j in range(1, k + 1))
            if all(len(counts(x, j)) == len(counts(y, j))
                   for j in range(k + 1, len(x) + 1)):
                hist[abs(gamma(x) - gamma(y))] += 1
        total = sum(hist.values())
        print(k, len(pairs), total, hist[0], hist[1], total - hist[0] - hist[1])
        assert max(hist) == int(k == 5)


if __name__ == "__main__":
    main()
