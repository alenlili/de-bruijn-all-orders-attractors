"""Construct an order-k cycle with simultaneous minimum attractors. Python 3.10+."""
from __future__ import annotations
import argparse
import sys
from dataclasses import dataclass, field
from typing import Iterator

Word = tuple[int, ...]


def rot(w: Word, i: int) -> Word:
    return w[i:] + w[:i]


def key(w: Word) -> Word:
    return min(rot(w, i) for i in range(len(w)))


def put(w: Word, i: int, x: int) -> Word:
    return w[:i] + (x,) + w[i + 1:]


def lyndon(q: int, n: int) -> Iterator[Word]:
    """Generate just the representatives of least cyclic period n."""
    a = [0] * (n + 1)

    def visit(i: int, p: int):
        if i > n:
            if p == n:
                yield tuple(a[1:])
            return
        a[i] = a[i - p]
        yield from visit(i + 1, p)
        for x in range(a[i - p] + 1, q):
            a[i] = x
            yield from visit(i + 1, i)

    yield from visit(1, 1)


def predecessors(w: Word) -> list[int]:
    """Letters just before longest zero runs, or any letter if zero is absent."""
    n = len(w)
    scores = {}
    for j, x in enumerate(w):
        if x:
            t = 0
            while not w[(j + t + 1) % n]:
                t += 1
            scores[j] = t
    best = max(scores.values())
    return [j for j, size in scores.items() if size == best]


def divisors(k: int) -> list[int]:
    return [d for d in range(1, k + 1) if k % d == 0]


def counts(q: int, k: int) -> dict[int, int]:
    p = {}
    for d in divisors(k):
        p[d] = q**d - sum(v for e, v in p.items() if d % e == 0)
    return p


@dataclass(frozen=True)
class Branch:
    d: int
    extra: bool
    sign: int
    c: int
    w: int
    after: int


def schedule(q: int, k: int) -> Iterator[Branch]:
    """Coordinate of the mark before and after each group, modulo k."""
    p = counts(q, k)
    odd = [d for d in p if 5 <= d < k and d % 2]
    even = [d for d in p if 2 <= d < k and not d % 2]
    w = k - 1
    for d in ([d for d in odd if p[d] % k == 0]
              + [d for d in reversed(odd) if p[d] % k]):
        c = int(w % d == 0)
        yield Branch(d, True, 1 if p[d] % k == 0 else -1, c, w, (w - p[d]) % k)
        w = (w - p[d]) % k
    for d in (([3] if k > 3 and k % 3 == 0 else []) + even[::-1]):
        yield Branch(d, False, 1 if d == 3 else -1, 0, w, (w - p[d]) % k)
        w = (w - p[d]) % k


@dataclass(eq=False, slots=True)
class Node:
    word: Word
    period: int
    start: int
    children: dict[int, list[Node]] = field(default_factory=dict)
    zero_marks: dict[int, int] = field(default_factory=dict)


class Tree:
    """Each node owns a rotation class. A child is inserted before a parent step."""
    def __init__(self, q: int, k: int):
        self.q, self.k = q, k
        self.root = Node((0,) * (k - 1) + (1,), k, 0)
        self.nodes = {self.root.word: self.root}
        # For a protected child, first zero a particular coordinate to obtain its parent.
        self.protected: dict[Word, tuple[Word, int]] = {}

    def link(self, parent: Node, j: int, x: int, period: int | None = None) -> Node:
        k = self.k
        if x == parent.word[j]:
            raise ValueError('a link must change one letter')
        v = put(parent.word, j, x)
        rep = key(v)
        if rep in self.nodes:
            raise ValueError(f'duplicate rotation class {v}')
        d = period or k
        child = Node(v, d, (j + 1) % d)
        self.nodes[rep] = child
        parent.children.setdefault((j + 1) % parent.period, []).append(child)
        return child

    def bridge(self, u: Node, j: int, x: int) -> Node:
        """Change the j-th column of a periodic class, one copy at a time."""
        d = u.period
        for pos in range(j % d, self.k, d):
            u = self.link(u, pos, x, d if pos + d >= self.k else self.k)
        return u

    def walk(self):
        stack = [(self.root, 0, 0)]
        while stack:
            u, i, t = stack.pop()
            j = (u.start + i) % u.period
            kids = u.children.get(j, ())
            if t < len(kids):
                stack.append((u, i, t + 1))
                stack.append((kids[t], 0, 0))
            else:
                yield u, j
                if i + 1 < u.period:
                    stack.append((u, i + 1, 0))

    def lift(self, child: Word, j: int) -> tuple[Node, int]:
        """Align the parent of a primitive word with its stored representative."""
        d = len(child)
        raw = put(child, j, 0)
        par = self.nodes[key(raw) * (self.k // d)]
        t = next(t for t in range(d) if rot(raw, t) == par.word[:d])
        return par, (j - t) % d

    def group(self, root: Node, b: Branch):
        d, k, c = b.d, self.k, b.c
        a = (b.w - c) % d
        if not a:
            raise ValueError('zero column at the mark')
        # A path from a single zero to a single one. In the odd groups
        # of size at least five the first two zeros must be nonadjacent.
        order = list(range(1, a)) + list(range(d - 1, a, -1))
        if b.extra:
            if a < 3:
                order = list(range(d - 1, a, -1)) + list(range(1, a))
            order[0], order[1] = order[1], order[0]
        one = root
        for t in order:
            one = self.bridge(one, (t + c) % d, 0)
        for x in range(2, self.q):
            self.bridge(one, (a + c) % d, x)
        for v in sorted(lyndon(self.q, d), key=lambda s: -s.count(0)):
            if v * (k // d) not in self.nodes:
                j = predecessors(v)[0]
                parent, index = self.lift(v, j)
                self.bridge(parent, index, v[j])

    def core(self):
        k = self.k
        for x in range(2, self.q):
            self.link(self.root, k - 1, x)
        hub = self.root
        for j in range(k - 2, 0, -1):
            two = hub
            hub = self.link(hub, j, 1)
        for b in schedule(self.q, k):
            d, c = b.d, b.c
            h = 1 - c
            m = k // d
            u = two if b.extra else hub
            for l in range(2, m + 1):
                j = (c + b.sign * (l - 1) * d) % k
                u = self.link(u, j, 0, d if l == m and not b.extra else k)
                if b.extra and l < m:
                    # Force the regular word R and its parent B to inherit
                    # a mark from the word with three consecutive zeros.
                    r = put(u.word, h, 1)
                    other = (2 * c - h) % k
                    v = put(r, other, 0)
                    for w, i in ((r, other), (v, h)):
                        if key(w) in self.protected:
                            raise ValueError('protection paths conflict')
                        self.protected[key(w)] = (w, i)
            if b.extra:
                u = self.link(u, h, 1, d)
            self.group(u, b)
        const = self.link(hub, 0, 1, 1)
        for x in range(2, self.q):
            self.bridge(const, 0, x)
        for t, (u, j) in enumerate(self.walk()):
            r = (k - 1 - t) % k
            if not u.word[(j + r) % k]:
                u.zero_marks[j] = r
        if self.protected.keys() & self.nodes.keys():
            raise ValueError('protected class already in core')

    def complete(self):
        k = self.k
        for v in sorted(lyndon(self.q, k), key=lambda s: -s.count(0)):
            if v in self.nodes:
                continue
            if v in self.protected:
                v, j = self.protected[v]
                options = [j]
            else:
                options = predecessors(v)
                if v.count(0) == 1:  # Also allow deleting after that zero.
                    options.append((v.index(0) + 1) % k)
            for i in options:
                parent, pos = self.lift(v, i)
                mark = parent.zero_marks.get((pos + 1) % k)
                if mark is None or mark == k - 1:
                    self.link(parent, pos, v[i])
                    break
            else:
                raise ValueError(f'no permitted insertion for {v}')

    def build(self):
        self.core()
        self.complete()
        return self

    def tokens(self) -> Iterator[int]:
        for u, j in self.walk():
            yield u.word[j]
        yield 0  # The all-zero loop is traversed last.


def cycle(q: int, k: int) -> Iterator[int]:
    if min(q, k) < 1:
        raise ValueError('positive q and k required')
    if q == 1:
        yield 0
    elif k == 1:
        yield from range(q)
    elif k == 2:
        for a in range(q):
            yield a
            for b in range(a + 1, q):
                yield a
                yield b
    else:
        yield from Tree(q, k).build().tokens()


def write(q: int, k: int, f):
    print(q, k, file=f)
    row = []
    start = []
    for t, x in enumerate(cycle(q, k)):
        if t < k - 1:
            start.append(x)
        row.append(str(x) + ('*' if (t + 1) % k == 0 else ''))
        if len(row) == 24:
            print(*row, file=f)
            row.clear()
    for j in range(k - 1):
        t += 1
        row.append(str(start[j % len(start)]) + ('*' if (t + 1) % k == 0 else ''))
    if row:
        print(*row, file=f)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('q', type=int)
    p.add_argument('k', type=int)
    p.add_argument('-o', '--output')
    args = p.parse_args()
    if min(args.q, args.k) < 1:
        p.error('q and k must be positive')
    if args.output:
        with open(args.output, 'w', encoding='ascii') as f:
            write(args.q, args.k, f)
    else:
        write(args.q, args.k, sys.stdout)

