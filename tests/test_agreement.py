"""Exhaust all small marked words of target size using a literal factor oracle."""
from io import StringIO
from itertools import combinations, product
import unittest

from verify import verify


def oracle(t, marks, k):
    factors, seen = set(), set()
    for a in range(len(t)):
        for b in range(a+1, len(t)+1):
            word = t[a:b]
            factors.add(word)
            if any(a <= p < b for p in marks):
                seen.add(word)
    return len({t[i:i+k] for i in range(len(t)-k+1)}) == len(t)-k+1 and factors == seen


class Agreement(unittest.TestCase):
    def test_arbitrary_mark_sets(self):
        # Include non-cycles for order two. At larger sizes restrict to valid
        # cycles, enumerated without any construction algorithm.
        checked = accepted = 0
        for q, k in [(1, 5), (2, 1), (2, 2), (2, 3), (3, 2)]:
            n = q**k
            for base in product(range(q), repeat=n):
                t = base + tuple(base[i % n] for i in range(k-1))
                if n > 4 and len({t[i:i+k] for i in range(n)}) != n:
                    continue
                for m in combinations(range(len(t)), len(t)//k):
                    text = ' '.join(str(x)+('*' if i in m else '') for i, x in enumerate(t))
                    try:
                        verify(StringIO(f'{q} {k}\n{text}'))
                        ok = True
                    except ValueError:
                        ok = False
                    self.assertEqual(ok, oracle(t, m, k), (q, k, t, m))
                    checked += 1
                    accepted += ok
        self.assertEqual(checked, 5 + 4 + 16*10 + 16*120 + 216*252)
        self.assertGreater(accepted, 0)
