"""Build Euler tours using integer-coded vertices. No external dependencies."""
from array import array
from math import gcd


def encode(word, q):
    value = 0
    for x in word:
        value = value*q+x
    return value


def edge_codes(c, q, k):
    v = encode(c[:k-1], q)
    modulus = q**(k-1)
    for j in range(len(c)):
        edge = v*q+c[(j+k-1) % len(c)]
        yield edge
        v = edge % modulus


def euler(q, k, removed, start):
    """Return first letters of residual edges in Euler order."""
    M = q**(k-1)
    cursor = [0]*M
    stack = [start]
    backward = []
    while stack:
        v = stack[-1]
        while cursor[v] < q and removed[v*q+cursor[v]]:
            cursor[v] += 1
        if cursor[v] == q:
            backward.append(stack.pop() // (M//q))
        else:
            stack.append((v*q+cursor[v]) % M)
            cursor[v] += 1
    backward.reverse()
    backward.pop()
    if len(backward) != len(removed)-sum(removed) or not backward:
        raise ValueError("residual graph disconnected or wrong start")
    return backward


def with_insertions(q, k, tours):
    """Insert disjoint closed walks into one residual tour. Return half-open spans."""
    removed = bytearray(q**k)
    roots = {}
    for i, tour in enumerate(tours):
        roots.setdefault(encode(tour[:k-1], q), []).append(i)
        for edge in edge_codes(tour, q, k):
            if removed[edge]:
                raise ValueError("repeated edge")
            removed[edge] = 1
    residual = euler(q, k, removed, next(iter(roots)))
    result = []
    spans = [None]*len(tours)
    for j, edge in enumerate(edge_codes(residual, q, k)):
        for i in roots.pop(edge//q, []):
            start = len(result)
            result.extend(tours[i])
            spans[i] = (start, len(result))
        result.append(residual[j])
    if roots:
        raise ValueError("unreachable base")
    return result, spans


def layered(q, k):
    """Return the all-phase cycle with its core first, and construction metadata."""
    if not (k >= 3 and (q >= k+3 or (q == k+2 and q % 2))):
        raise ValueError("outside the layer theorem")
    M, R = q**(k-1), q**(k-2)
    A = k*(k+1)//2-1
    z = next(x for x in range(q) if gcd(q, k*x-A) <= 2)
    g = gcd(q, k*z-A)
    offsets = [z]+[(z-1-c) % q for c in range(1, k)]
    succ = array('Q', ((c+1) % k*M + (v % R)*q + (v//R+offsets[c]) % q
                       for c in range(k) for v in range(M)))
    labels = array('q', [-1])*len(succ)
    parents = []
    for start in range(len(succ)):
        if labels[start] >= 0:
            continue
        v = start
        while labels[v] < 0:
            labels[v] = len(parents)
            v = succ[v]
        parents.append(len(parents))

    def root(index):
        while parents[index] != index:
            parents[index] = parents[parents[index]]
            index = parents[index]
        return index

    weights = [1]*len(parents)
    swaps = 0
    for w in range(R):
        for x in ([0, 3] if g == 2 else [0]):
            a = x*R+w
            b = a+R
            u, v = root(labels[a]), root(labels[b])
            if u != v:
                succ[a], succ[b] = succ[b], succ[a]
                if weights[u] > weights[v]:
                    u, v = v, u
                parents[u] = v
                weights[v] += weights[u]
                swaps += 1
    if swaps+1 != len(parents):
        raise ValueError("no spanning tree")
    v = 0
    core = []
    for _ in range(k*M):
        core.append((v % M)//R)
        v = succ[v]
        if v == 0:
            break
    if v or len(core) != k*M:
        raise ValueError("failed to join permutation cycles")
    result, _ = with_insertions(q, k, [core])
    return result, dict(base=z, gcd=g, initial_cycles=len(parents), swaps=swaps,
                        core_length=len(core))
