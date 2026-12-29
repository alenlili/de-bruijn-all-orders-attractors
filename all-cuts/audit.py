"""Independent checks from the output letters. No imports from the constructors."""
from hashlib import sha256


def require(test, message):
    if not test:
        raise ValueError(message)


def cycle(c, q, k):
    """Independent Horner evaluation on each window, no rolling state."""
    require(len(c) == q**k and all(0 <= x < q for x in c), "size/alphabet")
    extended = c+c[:k-1]
    seen = bytearray(len(c))
    for t in range(len(c)):
        v = 0
        for x in extended[t:t+k]:
            v = q*v+x
        require(not seen[v], f"repeated edge at {t}")
        seen[v] = 1
    require(all(seen), "missing edge")
    return sha256(bytes(c)).hexdigest() if q <= 256 else None


def core(c, q, k):
    """After cycle(), check the first k*q**(k-1) starts by slicing."""
    M = q**(k-1)
    for phase in range(k):
        words = {tuple(c[t:t+k-1]) for t in range(phase, M*k, k)}
        require(len(words) == M and all(len(w) == k-1 for w in words),
                "incomplete residue layer")


def protected(c, q, k, spans):
    """Find concentrated words without any knowledge of how a tour was built."""
    extended = c+c[:k-1]
    prev = 0
    counts = []
    for lo, hi in sorted(spans):
        require(prev <= lo < hi <= len(c), "overlap")
        prev = hi
        starts = {}
        for t in range(lo, hi):
            starts.setdefault(tuple(extended[t:t+k-1]), []).append(t)
        witnesses = [ts for ts in starts.values()
                     if len(ts) == q and len({t % k for t in ts}) == 1]
        # cycle() guarantees exactly q occurrences in the entire circle.
        require(len({ts[0] % k for ts in witnesses}) == k, "missing residue")
        counts.append(len(witnesses))
    return min(counts)


def uncovered(text, selected):
    """Directly compare all nonempty substrings, including lengths > k."""
    missed = set()
    hit = set()
    for i in range(len(text)):
        touched = False
        for j in range(i, len(text)):
            touched |= j in selected
            (hit if touched else missed).add(text[i:j+1])
    return sorted(missed-hit, key=lambda u: (len(u), u))


def window_covers(n, k, size):
    """Select the next point by the first uncovered window, allowing extra tail marks."""
    def visit(t, chosen):
        left = size-len(chosen)
        if not left:
            if t >= n:
                yield chosen
        elif left*k >= n-t:
            end = n+k-1-left
            for p in range(t, min(end, t+k-1)+1):
                yield from visit(p+1, chosen+(p,))
    yield from visit(0, ())


def literals(c, q, k, check_extra=False):
    """Exhaustively evaluate grids and search arbitrary sharp sets by raw slicing."""
    n = len(c)
    b = (n+k-1)//k
    phase_masks = [0]*(b*k-n+1)
    grid_success = []
    all_success = []
    exceptions = []
    for s in range(n):
        t = c[s:]+c[:s]
        t += t[:k-1]
        options = [tuple(range(k-1-e, n+k-1-e, k))[:b] for e in range(b*k-n+1)]
        missed = [uncovered(t, ps) for ps in options]
        for e, missing in enumerate(missed):
            if not missing:
                phase_masks[e] |= 1 << s
        grid = any(not missing for missing in missed)
        grid_success.append(grid)
        if grid:
            all_success.append(True)
            continue
        witness = next((ps for ps in window_covers(n, k, b)
                        if not uncovered(t, ps)), None)
        all_success.append(witness is not None)
        if check_extra and witness is None:
            witness = next((options[0]+(p,) for p in range(len(t)) if p not in options[0]
                            and not uncovered(t, options[0]+(p,))), None)
            require(witness is not None, "no b+1 witness")
        exceptions.append((s, missed, witness))
    return [phase_masks[0].bit_count(), sum(grid_success), sum(all_success)], phase_masks, exceptions


def source_check(q, families, h, tours):
    """Index by centers in the finished tours. Infer intended gap labels directly."""
    k = len(families[0])
    d = k-1-h
    a = d//2
    tags, edges = {}, set()
    require(len(families) == len(tours), "family size")
    for r, (words, tour) in enumerate(zip(families, tours)):
        raw = bytes(tour)
        doubled = raw+raw
        for i in range(len(raw)):
            e = doubled[i:i+k]
            require(e not in edges and bytes(h) not in e, "forbidden edge/run")
            edges.add(e)
        spine = b"".join(bytes(w)+bytes(3) for w in words)
        sources = [(spine, None)]
        for i, w in enumerate(words):
            sources.extend((bytes(w)+bytes([x, 1]), i) for x in range(q))
        for src, fixed in sources:
            for t in range(len(src)):
                start = (t-a) % len(src)
                edge = (src+src)[start:start+k]
                require(edge in edges, "source edge missing")
                if fixed is None:
                    i, pos = divmod(t, k+1)
                else:
                    i, pos = fixed, t
                typ = 'W' if pos < k-2 else ('S' if fixed is None else 'C')
                label = (r, i, typ, pos)
                require(tags.setdefault(edge[:d], label) == label, "ambiguous tag")
    return len(edges), len(tags), sum(v[2] == 'S' for v in tags.values())
