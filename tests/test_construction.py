"""Direct, tuple-based checks independent of the certificate verifier."""
from itertools import product
import unittest

from rotations import Branch, Node, Tree, by_weight, counts, cycle, key, lyndon, rot, schedule


class Construction(unittest.TestCase):
    def test_small(self):
        for q, high in [(1, 13), (2, 11), (3, 7), (4, 6), (5, 5)]:
            for k in range(1, high + 1):
                with self.subTest(q=q, k=k):
                    s = tuple(cycle(q, k))
                    n = q**k
                    self.assertEqual(len(s), n)
                    t = s + tuple(s[i % n] for i in range(k - 1))
                    for j in range(1, k + 1):
                        seen = {t[i:i+j] for i in range(len(t)-j+1)
                                if (i+j)//k > i//k}
                        self.assertEqual(seen, set(product(range(q), repeat=j)))

    def test_enumeration(self):
        for q in [2, 3]:
            for k in range(1, 8):
                reps = {w for w in product(range(q), repeat=k)
                        if all(w < rot(w, i) for i in range(1, k))}
                self.assertEqual(list(lyndon(q, k)), sorted(reps))
                self.assertEqual(list(by_weight(q, k)),
                                 sorted(reps, key=lambda w: (-w.count(0), w)))
                self.assertEqual(len(reps)*k, counts(q, k)[k])

    def test_steps(self):
        for q, k in [(2, 4), (2, 6), (2, 8), (2, 9), (2, 10), (2, 12),
                     (2, 15), (3, 6), (3, 8), (4, 6)]:
            with self.subTest(q=q, k=k):
                tr = Tree(q, k).build()
                out = tuple(tr.tokens()) + (0,)*(k-1)
                self.assertEqual(out[:k], (0,)*(k-1)+(2 if q > 2 else 1,))
                self.assertEqual(out[-k:], (0,)*k)
                self.assertEqual(len(out), q**k+k-1)
                for i, (v, j) in enumerate(tr.walk()):
                    self.assertEqual(out[i:i+k], rot(v.word, j))
                    self.assertEqual(v.zero_marks.get(j), (k-1-i)%k
                                     if out[i+(k-1-i)%k] == 0 else None)

    def test_schedule(self):
        for q in [2, 3, 4, 5, 12, 17]:
            for k in range(3, 300):
                visited = set()
                last = [-1, -1]
                w = k-1
                for b in schedule(q, k):
                    self.assertNotIn(b.d, visited)
                    visited.add(b.d)
                    self.assertEqual(b.w, w)
                    self.assertNotEqual(w % b.d, b.c)
                    t = (b.c + b.sign*b.d) % k
                    self.assertGreater(t, last[int(b.extra)])
                    last[int(b.extra)] = t
                    w = b.after
                self.assertEqual(visited, {d for d in range(2, k) if k%d == 0})
                self.assertEqual((w - q + 1) % k, -pow(q,k,k) % k)

    def test_arbitrary_group_entries(self):
        # Directly place each possible anchor in the group, including ones
        # which the normal scheduling order may never use for small k.
        for q, high in [(2, 9), (3, 5)]:
            for d in range(2, high+1):
                k = 3*d
                for c in [0,1]:
                    for w in range(d):
                        if w == c:
                            continue
                        extra = d >= 5 and d%2 == 1
                        tr = Tree(q, k)
                        v = tuple(int(i%d != c) for i in range(k))
                        tr.root = Node(v, d, (2-c)%d)
                        tr.nodes = {key(v): tr.root}
                        tr.group(tr.root, Branch(d, extra, -1, c, w, (w-counts(q,k)[d])%k))
                        present = set()
                        for node in tr.nodes.values():
                            self.assertTrue(all(node.word[i] for i in range(w,k,d)))
                            self.assertEqual(node.period,
                                             len({rot(node.word,j) for j in range(k)}))
                            if node.period == d:
                                present.add(key(node.word[:d]))
                        expected = {x for x in product(range(q),repeat=d)
                                    if all(x < rot(x,j) for j in range(1,d))}
                        self.assertEqual(present, expected)
                        if extra:
                            z = tuple(0 if i == 1-c else x for i,x in enumerate(v))
                            self.assertNotIn(key(z), tr.nodes)

    def test_full_attractor(self):
        for q, k in [(2,6), (3,3), (2,4)]:
            seq = tuple(cycle(q,k))
            t = seq + seq[:k-1]
            marked = set(range(k-1, len(t), k))
            factors, hit = set(), set()
            for start in range(len(t)):
                for stop in range(start+1, len(t)+1):
                    factors.add(t[start:stop])
                    if not marked.isdisjoint(range(start, stop)):
                        hit.add(t[start:stop])
            self.assertEqual(factors, hit)


if __name__ == '__main__':
    unittest.main()
