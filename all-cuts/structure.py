"""Sharp profiles, cut masks and additive bounds. Positions start at zero."""
from itertools import combinations_with_replacement


def ceiling(a, b):
    return -(-a // b)


def parameters(q, k):
    if q < 2 or k < 2:
        raise ValueError("use q,k >= 2")
    n = q**k
    b = ceiling(n, k)
    return n, b, b*k-n


def marks(k, profile):
    return tuple(i*k-1-e for i, e in enumerate(profile, 1))


def profiles(q, k):
    _, b, slack = parameters(q, k)
    return combinations_with_replacement(range(slack+1), b)


def start_masks(c, k, j):
    """Bit a of A[u] says that cyclic start a spells u."""
    n = len(c)
    r = tuple(c) + tuple(c[:k-1])
    a = {}
    for i in range(n):
        u = r[i:i+j]
        a[u] = a.get(u, 0) | (1 << i)
    return a


def good_cuts(c, k, profile):
    """All cuts accepted by a fixed profile, as an n-bit integer (small cycles)."""
    n = len(c)
    b = ceiling(n, k)
    if (len(profile) != b or not 0 <= profile[0] <= profile[-1] <= b*k-n
            or any(x > y for x, y in zip(profile, profile[1:]))):
        raise ValueError("not a sharp profile")
    full = good = (1 << n) - 1
    for j in range(k-1, k//2, -1):
        offsets = {t % n for p in marks(k, profile)
                   for t in range(max(0, p-j+1), min(p, n+k-1-j)+1)}
        for a in start_masks(c, k, j).values():
            hits = 0
            for t in offsets:
                hits |= (a | (a << n)) >> t
                if hits & good == good:
                    break
            good &= hits
            if not good:
                return 0
    return good & full


def census(c, q, k):
    """Counts for e=0, union of phases and union of all sharp profiles."""
    n, b, slack = parameters(q, k)
    if len(c) != n:
        raise ValueError("wrong cycle size")
    phases = [good_cuts(c, k, (e,)*b) for e in range(slack+1)]
    union = 0
    for mask in phases:
        union |= mask
    any_profile = union
    if slack:
        for profile in profiles(q, k):
            if any_profile.bit_count() == n:
                break
            any_profile |= good_cuts(c, k, profile)
    return [phases[0].bit_count(), union.bit_count(), any_profile.bit_count()]


def upper(q, k):
    """Best (additive upper bound, h) by the disjoint-interval inequality."""
    n, b, _ = parameters(q, k)
    return min(((n+h-1+sum((h-j)*q**j for j in range(h//2+1, h)))//h-b, h)
               for h in range(1, k+1))


def forced(q, k, count):
    _, _, slack = parameters(q, k)
    return max(0, ceiling(count-slack, k))


def tag_parameters(q, k):
    """Exact integer version of the union-bound test in the paper."""
    H = k*(k+1)+q*k*k
    h = 3
    while q**(h-3) < 4*H:
        h += 1
    d = k-h-1
    if d < 16 or k < 8:
        return H, h, d, 0
    # Rounding both savings down weakens the sufficient test.
    a, b = (k-6)//2, (d-12)//4
    if 4*H*H*(q**a + q**b) > q**(a+b):
        return H, h, d, 0
    return H, h, d, ceiling(q**(d-3), 2*H*H)
