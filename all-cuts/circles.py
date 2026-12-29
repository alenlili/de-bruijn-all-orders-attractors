"""Small circular instances: enumerate gap compositions and lift through the seam."""
from itertools import combinations_with_replacement


def candidates(n, k, size):
    """Sorted subsets on a circle whose gaps are at most k."""
    total = k*size-n
    if total < 0 or size > n:
        return
    # Fix the smallest point. Enumerate the ordered gap deficits by stars and bars.
    for stars in combinations_with_replacement(range(size), total):
        gaps = [k]*size
        for i in stars:
            gaps[i] -= 1
        if min(gaps) <= 0:
            continue
        for first in range(gaps[-1]):
            points = [first]
            for g in gaps[:-1]:
                points.append(points[-1]+g)
            yield tuple(points)


def circular_solutions(c, q, k, size):
    """Check all lengths < k by factors crossing each selected circular point."""
    n = len(c)
    factors = []
    for p in range(n):
        factors.append({tuple(c[(p-offset+t) % n] for t in range(j))
                        for j in range(1, k) for offset in range(j)})
    target = sum(q**j for j in range(1, k))
    for points in candidates(n, k, size):
        if len(set().union(*(factors[p] for p in points))) == target:
            yield points


def compatible(points, n, k):
    return {s for s in range(n) if sum((p-s+1) % n <= k for p in points) >= 2}


def lifts(points, n, k, s):
    """Each consecutive pair of seam points specifies a linear set."""
    near = sorted((p-s+1) % n-1 for p in points if (p-s+1) % n <= k)
    for last in near[:-1]:
        yield tuple(sorted((p-s-last-1) % n+last+1 for p in points))
