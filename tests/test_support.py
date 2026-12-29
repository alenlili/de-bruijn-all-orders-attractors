"""The support construction has a different domain and quantifiers."""
from io import StringIO
from itertools import product
import unittest

from construct import cycle, unfold, write
from verify import verify


class Support(unittest.TestCase):
    def test_every_cut(self):
        for q in (2, 3, 4, 5):
            base = tuple(cycle(q, 4, method='support'))
            self.assertEqual(len(base), q**4)
            self.assertEqual(base[:4], (0,)*4)
            target = [set(product(range(q), repeat=j)) for j in range(1, 5)]
            for s in range(len(base)):
                a = tuple(cycle(q, 4, method='support', cut=s))
                self.assertEqual(a, base[s:]+base[:s])
                t = a + a[:3]
                for j in range(1, 5):
                    # Direct slices around each mark, including its two endpoints.
                    hits = {t[i:i+j] for p in range(3, len(t), 4)
                            for i in range(p-j+1, min(p+1, len(t)-j+1))}
                    self.assertEqual(hits, target[j-1], (q, s, j))

    def test_stream(self):
        # q=6 uses all 120 hooks in the order-six expansion.
        for q, k, s in [(3, 4, 80), (4, 4, 129), (5, 4, 624),
                        (3, 6, 0), (4, 6, 0), (5, 6, 0), (6, 6, 0)]:
            f = StringIO()
            write(q, k, f, method='support', cut=s)
            f.seek(0)
            n = q**k
            self.assertEqual(verify(f), (q, k, n+k-1, (n+k-1)//k,
                                         [q**i for i in range(1, k+1)]))
            base = tuple(cycle(q, k, method='support', cut=s))
            if s == 0:
                self.assertEqual(base[:k], (0,)*k)
            self.assertEqual(tuple(unfold(base, k)), base + base[:k-1])

    def test_domain(self):
        for q, k, s in [(1, 4, 0), (2, 6, 0), (3, 5, 0), (3, 4, -1), (3, 4, 81), (3, 6, 29)]:
            with self.assertRaises(ValueError):
                list(cycle(q, k, method='support', cut=s))
        with self.assertRaises(ValueError):
            list(cycle(3, 4, cut=1))
