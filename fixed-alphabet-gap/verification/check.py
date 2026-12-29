"""Finite checks for the fixed-alphabet gap bounds. Python 3.10 or later.

Run with assertions enabled. Coordinates and word positions start at zero.
The script has no input files and writes only to standard output.
"""

from array import array
from collections import Counter, deque
from fractions import Fraction
from hashlib import sha256
from itertools import pairwise, product
from math import comb, isqrt


def check_prefix_count():
    cycle = b"00010111"
    q, k = 2, 3
    samples = 0
    assert len({(cycle * 2)[j:j+k] for j in range(len(cycle))}) == q**k
    for s in range(len(cycle)):
        text = (cycle * 3)[s:s + len(cycle) + k - 1]
        options = {}
        for length in range(1, k):
            for i in range(len(cycle)):
                options.setdefault(text[i:i + length], []).append((i, i + length - 1))
        mandatory = [(i, i + k - 1) for i in range(len(cycle))]
        assert len(options) == sum(q**length for length in range(1, k))
        assert all(len(v) == q**(k-len(w)) for w, v in options.items())
        counts = Counter()
        total = 0
        for choice in product(*options.values()):
            total += 1
            prev, prefix = -1, ()
            for lo, hi in sorted(mandatory + list(choice), key=lambda z: z[1]):
                if lo > prev:
                    u = k - (hi - prev)
                    assert 0 <= u <= k - (hi - lo + 1)
                    prefix += (u,)
                    counts[prefix] += 1
                    prev = hi
        assert total == 256
        for seq, count in counts.items():
            # The finite tail is at most the geometric tail in Lemma 2.
            bound = Fraction(1)
            for u in seq:
                if u:
                    bound *= sum(Fraction(1, q**v) for v in range(u, k))
            assert Fraction(count, total) <= bound
        samples += total
    assert samples == 2048
    print(f"Greedy prefixes: {len(cycle)} cuts, {samples} samples")


F = ((-1, -2, -3, -4), (2, 3, 4, 5))


def params(q, k):
    p = 0
    while q**p < 2*k:
        p += 1
    H = 5 + q*(p-2)
    n = 2*k-H-1
    D = [0]+[(-5-q*i) % k for i in range(p-1)]
    B = D+[a % k for col in F for a in col]
    assert H+7 <= k and p >= 2 and k < n < 2*k
    assert len(set(B+[1, 6])) == p+10
    return p, H, n, D, B


def put(x, j, a):
    return x[:j]+bytes([a])+x[j+1:]


def shift(x, j):
    j %= len(x)
    return x[j:]+x[:j]


def change(x, y):
    (j,) = (i for i in range(len(x)) if x[i] != y[i])
    return j


def schedule(q, k):
    p, _, n, D, B = params(q, k)
    I = n-k+5
    addresses = []
    # Direct division, no Gray-code updates.
    for i in range(n):
        m = (i-I) % (q**p)
        digits = [m//q**j % q for j in range(p+1)]
        addresses.append(bytes((a-b) % q for a, b in pairwise(digits)))
    assert len(set(addresses)) == n
    C = [D[change(a, b)] for a, b in pairwise(addresses)]
    C.append(C[-1])
    assert all(a*b == 0 for a, b in pairwise(C[:-1]))
    assert C[I-1] == D[-1] and addresses[I] == bytes(p)
    slots = []
    Q = set()
    seen = set()
    for i, addr in enumerate(addresses):
        prev = C[i-1] if i else 1
        r = (n-k-i) % k
        col = F[int(i == 0 or C[i] != 0)]
        arc = (C[i]-prev) % k or k
        assert all(0 < (a-prev) % k < arc for a in col)
        if r in D:
            j = D.index(r)
            assert i == (I+q*(j-1) if j else n-k)
            f = col[3 if j else 2] % k
            if j:
                block = {put(addr, j, b) for b in range(q)}
                assert not Q & block and {a for a in block if sum(a) % q == 0} == {addr}
                Q.update(block)
        else:
            f = next(a % k for a in col[:2] if a % k != r)
        # Generate the B restrictions only. An edit outside B leaves
        # the same restriction for all q choices of the final letter.
        main = addr + bytes(8)
        branch = put(main, B.index(f), 1)
        keys = [main]
        if r in B:
            keys.extend(put(branch, B.index(r), b) for b in range(q))
        else:
            keys.append(branch)
        for key in keys:
            assert key not in seen
            seen.add(key)
        slots.append((addr, f, r))
    assert slots[k-1][2] == D[-1] and slots[n-k][2] == 0
    assert len(Q) == (p-1)*q and sum(r == 0 for _, _, r in slots) == 1
    return slots


def fill(z, D, slots):
    x = bytearray(z)
    for addr, f, r in slots:
        for j, a in zip(D, addr):
            x[j] = a
        yield bytes(x), f, r


def reps(q, rows):
    for x, f, r in rows:
        yield x
        for b in range(q):
            yield put(put(x, f, 1), r, b)


def emit(q, rows):
    # First letters along each arc. Return arcs wait until all descendants finish.
    k = len(rows[0][0])
    word = bytearray()
    returns = []
    prev = 1
    for i, (x, f, r) in enumerate(rows):
        dest = change(x, rows[i+1][0]) if i+1 < len(rows) else prev
        assert x[f] == 0 and f != r and 0 < (f-prev) % k < ((dest-prev) % k or k)
        y = put(x, f, 1)
        word.extend(shift(x, prev+1)[:(f-prev) % k])
        word.extend(shift(y, f+1)[:(r-f) % k])
        for b in range(q):
            if b != y[r]:
                word.extend(shift(put(y, r, b), r+1))
        word.extend(shift(y, r+1)[:(f-r) % k])
        word.extend(shift(x, f+1)[:(dest-f) % k])
        returns.append(shift(x, dest+1)[:(prev-dest) % k])
        prev = dest
    for tail in reversed(returns):
        word.extend(tail)
    assert len(word) == (q+1)*len(rows)*k and word[:k-1] == shift(rows[0][0], 2)[:-1]
    return bytes(word)


def targets(rows):
    return [shift(put(x, f, 1), r+1)[:-1] for x, f, r in rows]


def check_hits(q, k, groups):
    for hits in groups:
        assert len(hits) == q and all(b-a == k for a, b in pairwise(hits))
    for a, b in pairwise(groups):
        assert a[-1] < b[0] and all((y-x+1) % k == 0 for x in a for y in b)


def direct(q, rows, word, used):
    # Exact equality of the observed windows and the expected whole orbits.
    k = len(rows[0][0])
    edges = {shift(w, j) for w in reps(q, rows) for j in range(k)}
    assert len(edges) == len(word) and not edges & used
    used.update(edges)
    wanted = {w: [] for w in targets(rows)}
    assert len(wanted) == len(rows)
    stream = word + word[:k-1]
    for j in range(len(word)):
        edge = stream[j:j+k]
        edges.remove(edge)
        if edge[:-1] in wanted:
            wanted[edge[:-1]].append(j)
    assert not edges
    check_hits(q, k, list(wanted.values()))


def circular_min(k, N, segments):
    # Events occur at the last symbol of each (k-1)-window.
    # Keep length of trailing unmarked run, and whether current group was hit.
    events = [(h+k-2, j == len(g)-1) for seg in segments for g in seg for j, h in enumerate(g)]
    assert all(a[0] < b[0] for a, b in pairwise(events))
    best = N+1
    for initial in range(k):
        dp = {(initial, False): 0}
        prev = events[-1][0]-N
        for pos, last in events:
            width = pos-prev
            nxt = {}
            for (age, hit), total in dp.items():
                # For new age e < width there is a last mark in this block,
                # width+age-e places after the preceding mark. Pack jumps <= k.
                for e in range(k):
                    if e < width:
                        cost = (width+age-e+k-1)//k
                    elif e == width+age:
                        cost = 0
                    else:
                        continue
                    ok = hit or e < k-1
                    if last and not ok:
                        continue
                    key = e, ok and not last
                    nxt[key] = min(nxt.get(key, N+1), total+cost)
            dp = nxt
            prev = pos
        best = min(best, dp.get((initial, False), N+1))
    assert best <= N
    return best


def packing(k, N, segments):
    # d+1 modulo k depends only on which pair of consecutive groups it is.
    groups = [g for seg in segments for g in seg]
    loss = 0
    shortest = N
    boundaries = []
    for i, a in enumerate(groups):
        b = groups[(i+1) % len(groups)]
        gaps = [y-x+(N if i+1 == len(groups) else 0) for x in a for y in b]
        assert min(gaps) > 0
        shortest = min(shortest, min(gaps))
        residues = {(d+1) % k for d in gaps}
        (rem,) = residues
        if (i+1) % len(segments[0]):
            assert rem == 0
        else:
            boundaries.append(rem)
        loss += rem
    num = N+len(groups)-loss
    assert num % k == 0 and num-N >= len(segments)*(len(segments[0])-k+1)
    return num//k, boundaries, shortest


def tiny():
    # Synthetic start sets only. In one case the final occurrence overlaps
    # the first across the seam. No de Bruijn hypothesis needed for this test.
    total = 0
    for k, N, segs in [(3, 9, [[[0, 3], [5, 8]]]),
                       (3, 15, [[[0, 3], [5, 8], [10, 13]]]),
                       (3, 10, [[[0, 3], [5, 8]]]),
                       (2, 12, [[[0, 2], [3, 5]], [[6, 8], [9, 11]]])]:
        windows = [sum(1 << ((j+a) % N) for a in range(k)) for j in range(N)]
        short = [sum(1 << ((j+a) % N) for j in g for a in range(k-1))
                 for seg in segs for g in seg]
        # k apart within each group, hence no within-mask carries here.
        masks = [s for s in range(1 << N) if all(s & w for w in windows+short)]
        opt = min(s.bit_count() for s in masks)
        bound, _, _ = packing(k, N, segs)
        assert bound <= opt == circular_min(k, N, segs)
        if N == 15:
            assert opt == 6 and len(segs[0]) == k and bound == N//k+1
        for s in masks:
            choices = [[h for h in g if any(s >> ((h+r) % N) & 1 for r in range(k-1))]
                       for seg in segs for g in seg]
            for hs in product(*choices):
                total += 1
                for u, v in pairwise(hs+(hs[0]+N,)):
                    assert sum(s >> (j % N) & 1 for j in range(u, v)) >= (v-u+1)//k
    assert total == 57312
    print(f"Interval checks: {total} marking/witness pairs in four synthetic cases")


def binary(w):
    v = 0
    for b in w:
        v = v*2+b
    return v


def whole():
    q, k = 2, 20
    N = 1 << k
    _, _, n, D, B = params(q, k)
    slots = schedule(q, k)
    used, insert = set(), {}
    wanted = {}
    for second in [10, 12]:
        z = bytes(int(j in (8, second)) for j in range(k))
        assert not any(z[j] for j in B+[1, 6])
        rows = list(fill(z, D, slots))
        word = emit(q, rows)
        direct(q, rows, word, used)
        key = shift(put(rows[0][0], 1, 1), 2)
        assert key not in insert and key[:-1] == word[:k-1]
        insert[key] = word
        wanted[key] = list(map(binary, targets(rows)))
    assert not used.intersection(insert)
    # Iterative Hierholzer, one byte per edge and packed integer stacks.
    seen = bytearray(N)
    for w in used:
        seen[binary(w)] = 1
    stack = array("I", [0])
    tour = array("I")
    while stack:
        e = (stack[-1] << 1) & (N-1)
        if not seen[e]:
            stack.append(e)
            seen[e] = 1
        elif not seen[e+1]:
            stack.append(e+1)
            seen[e+1] = 1
        else:
            tour.append(stack.pop())
    assert tour.pop() == 0 and len(tour) == N-len(used) and all(seen)
    keys = {binary(w): w for w in insert}
    cycle = bytearray()
    for e in reversed(tour):
        if e in keys:
            cycle.extend(insert[keys[e]])
        cycle.append(e >> (k-1))
    assert len(cycle) == N
    # Forget traversal offsets. Read every cyclic window from emitted symbols.
    text = cycle+cycle[:k-1]
    seen = bytearray(N)
    hits = {v: [] for vs in wanted.values() for v in vs}
    assert len(hits) == 2*n
    v = binary(text[:k-1])
    for i, bit in enumerate(text[k-1:]):
        if v in hits:
            hits[v].append(i)
        e = (v << 1) | bit
        assert not seen[e]
        seen[e] = 1
        v = e & ((N >> 1)-1)
    assert all(seen)
    segments = sorted([[hits[v] for v in vs] for vs in wanted.values()])
    for seg in segments:
        check_hits(q, k, seg)
    assert segments[0][-1][-1] < segments[1][0][0]
    packed, losses, shortest = packing(k, N, segments)
    opt = circular_min(k, N, segments)
    base = (N+k-1)//k
    bound = (N+2*(n-k+1)+k-1)//k
    assert base+1 == bound == packed == opt == 52430
    digest = sha256(cycle).hexdigest()
    assert digest == "d0d75ad9456e7192d7c698d975e23596c4c95b68d7b0debe3854642a39ee0d07"
    assert losses == [16, 12] and shortest == 19
    print(f"Binary order 20: {N} edges, {len(hits)} groups, "
          f"baseline {base}, restricted optimum {opt}")


def check_layouts():
    count = 0
    for q in (2, 3, 4, 5, 6, 9):
        for k in range(48, 160):
            schedule(q, k)
            count += 1
    assert count == 672
    print(f"Address layouts: {count}")


def negative_controls():
    # Wrong high-digit timing and mismatched external checksums.
    q, k = 2, 20
    slots = schedule(q, k)
    _, _, n, D, _ = params(q, k)
    I = n-k+5

    def block(j, step):
        return {put(slots[I+step*(j-1)][0], j, x) for x in range(q)}

    assert not block(1, 2) & block(4, 2)
    assert block(1, 1) & block(4, 1) == {bytes([0, 1, 0, 0, 0, 0])}
    i = next(i for i, row in enumerate(slots) if row[2] == 8)

    def branch(z):
        x, f, r = next(fill(z, D, [slots[i]]))
        return put(put(x, f, 1), r, 0)

    assert branch(bytes(k)) == branch(put(bytes(k), 8, 1))
    assert i == 18
    print("Negative controls: both address and external-sum collisions detected")


def check_segments(q, k, digits, expected):
    _, _, n, D, B = params(q, k)
    slots = schedule(q, k)
    free = sorted(set(range(k)) - set(B) - {1, 6})
    z = bytearray(k)
    for j, a in zip(free, digits, strict=True):
        z[j] = int(a)
    assert max(z) < q
    w = z.copy()
    w[free[0]] = (w[free[0]] + 1) % q
    w[free[1]] = (w[free[1]] - 1) % q
    assert w != z and sum(w) % q == sum(z) % q
    used = set()
    entrances = []
    for origin in (z, w):
        rows = list(fill(origin, D, slots))
        direct(q, rows, emit(q, rows), used)
        entrances.append(put(rows[0][0], 1, 1))
    for entry in entrances:
        assert all(shift(entry, j) not in used for j in range(k))
    assert len(used) == expected
    print(f"Two segments (q,k)=({q},{k}): {2*n} groups, {len(used)} edges")


def check_directions(q, k):
    _, H, _, _, block = params(q, k)
    ell = isqrt(isqrt(k))
    a = {7 + ell**2 * i + i**2 for i in range(ell)}
    reserved = set(block) | {1, 6}
    assert a.isdisjoint(reserved) and 2 * max(a) < k and ell**2 > H + 7
    low = a | reserved
    for s in range(1, k):
        shift = {(i + s) % k for i in a}
        assert len(shift & a) <= 1 and len(shift & reserved) <= 1
        assert len(shift - low) >= 4
    return k - 1


def tail(q, ell, cutoff):
    # Number of length-ell words with weight <= cutoff.
    c = total = 1
    for i in range(1, cutoff+1):
        c = c*(ell+1-i)*(q-1)//i
        total += c
    return total


def constants(q, e):
    # Just above an address-size jump. Neither words of length k nor
    # a length-k shift table are materialized.
    k = q**e//2+1
    p = e+1
    assert q**(p-1) < 2*k <= q**p
    H = 5+q*(p-2)
    ell = isqrt(isqrt(k))
    assert ell**4 <= k < (ell+1)**4
    assert ell**2 > H+7 and 2*(7+ell**2*(ell-1)+(ell-1)**2) < k
    den = q**ell
    c = cum = 1
    # Retain the last seven CDF numerators, ending at t+6.
    history = deque([cum], maxlen=7)
    u = 0
    while 2*k*cum <= den:
        u += 1
        c = c*(ell+1-u)*(q-1)//u
        cum += c
        history.append(cum)
    t = u-6
    assert 0 <= t and t+1 < ell
    assert 2*k*history[5] <= den < 2*k*history[6]
    # Independent direct binomial terms at both ends of the six-term gap.
    for j in (t+1, t+6):
        assert history[j-t]-history[j-t-1] == comb(ell, j)*(q-1)**j
    worst = tail(q, ell-2, t+3)
    assert q*q*worst <= history[5]
    union = Fraction((k-1)*q*q*worst, den)
    assert 2*union < 1
    mass = Fraction(2*k*history[0], den)

    # Segment-count bound relative to N/(8 q^12 k^2).
    Gfactor = Fraction(4*q*k*k*history[0], q**p*den)
    assert Gfactor == mass*Fraction(2*q*k, q**p) and Gfactor > mass
    return t, mass


def main():
    if not __debug__:
        raise SystemExit("Enable assertions by removing -O and unsetting PYTHONOPTIMIZE.")
    check_prefix_count()
    tiny()
    check_layouts()
    negative_controls()

    # Digits at the free external positions, in increasing coordinate order.
    cases = [
        (2, 64, "10111110011011000010110101111101101110010001010", 43008),
        (3, 65, "20002212210100102100221220221010200011110122020200", 59800),
        (4, 72, "3310330230032030202322012221212312313202301313112213311120", 93600),
        (6, 73, "141135013333144452555344435351240502320542300313115152320324", 136948),
    ]
    for case in cases:
        check_segments(*case)
    pairs = [(2, 1296), (3, 2401), (6, 4096)]
    shifts = [check_directions(q, k) for q, k in pairs]
    assert shifts == [1295, 2400, 4095]
    print(f"Nonzero shifts at t=0: {shifts}")
    whole()

    tests = [(2, (28, 40, 52)), (3, (18, 26, 33)), (6, (11, 16, 20))]
    results = [constants(q, e) for q, powers in tests for e in powers]
    thresholds, masses = zip(*results)
    assert thresholds == (18, 322, 3101, 41, 589, 4503, 64, 808, 5191)
    print(f"Binomial tails: {len(results)} cases, "
          f"2kF(t) range [{float(min(masses)):.6g}, {float(max(masses)):.6g}]")
    print("PASS")


if __name__ == "__main__":
    main()
