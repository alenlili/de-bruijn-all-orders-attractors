"""Two families of edge-disjoint obstructions. A cyclic word emits first letters."""
from itertools import product


def block(q, a, w, z):
    """q necklaces meeting at (a,w), entered at (w,z)."""
    return [*w, z] + [c for x in range(q) if x != z for c in (a, *w, x)] + [a]


def separated(q, k, r, b):
    """Letters 0..b-1 are B, then kr markers, r ports, then escape symbols."""
    if not (k >= 3 and r >= 1 and b >= max(k-1, r) and q >= (k+1)*r+b+1):
        raise ValueError("invalid alphabet split")
    for g in range(r):
        z = b+r*k+g
        for w in product(range(b), repeat=k-2):
            tour = []
            for i in range(k):
                tour.extend(block(q, b+g*k+i, w, z))
                if i < k-1:
                    tour.extend([*w, z, i, (sum(w)+g+i) % b])
            yield tour


def spine_tour(q, words, shift):
    """Rotate within the first spine segment, preserving every block."""
    k = len(words)
    if not 0 <= shift <= k or any(len(w) != k-2 for w in words):
        raise ValueError("invalid spine")
    tour = []
    for w in words:
        tour.extend(block(q, 1, w, 0))
        tour.extend([*w, 0, 0, 0])
    cut = q*k+shift
    return tour[cut:]+tour[:cut]


def sources(q, words):
    """Cyclic source words and tags. x is intentionally absent from the tag."""
    spine = []
    for i, w in enumerate(words):
        body = [(x, (i, 'W', j)) for j, x in enumerate(w)]
        spine.extend(body+[(0, (i, 'S', j)) for j in range(3)])
        for x in range(q):
            yield body+[(x, (i, 'C', 0)), (1, (i, 'C', 1))]
    yield spine


def dictionary(q, families, h):
    """Test the tag hypotheses using exact tuples, without building q**k edges."""
    k = len(families[0])
    d = k-h-1
    if not 1 <= h < k-1 or d < 2:
        raise ValueError("invalid fragment lengths")
    tags, edges, gaps = {}, set(), set()
    for number, words in enumerate(families):
        if len(words) != k or any(len(w) != k-2 for w in words):
            raise ValueError("bad dimensions")
        for src in sources(q, words):
            doubled = src+src[:k-1]
            for t in range(len(src)):
                edge = tuple(x for x, _ in doubled[t:t+k])
                if edge in edges:
                    raise ValueError("repeated k-word")
                if not any(edge[:h]):
                    raise ValueError("long zero run")
                edges.add(edge)
                fragment = edge[:d]
                tag = (number, doubled[t+d//2][1])
                if tags.setdefault(fragment, tag) != tag:
                    raise ValueError("ambiguous center")
                if tag[1][1] == 'S':
                    gaps.add(fragment)
    return len(edges), len(tags), len(gaps)
