"""Check the attachment positions and exceptional suffixes without expanding q**k.
Uses actual subtree lengths and inclusion-exclusion for the period counts.
This is not a whole-word verifier. Run verify.py for explicit certificates.
"""
from collections import Counter
from itertools import combinations
from math import prod
import sys

from construct import schedule


def require(cond, *args):
    if not cond:
        raise ValueError(args)


def primitive(q, n):
    primes = []
    r = n
    for i in range(2, n + 1):
        if r % i == 0:
            primes.append(i)
            while r % i == 0:
                r //= i
    return sum((-1)**i * q**(n // prod(s)) for i in range(len(primes)+1)
               for s in combinations(primes, i))


def check(q, k):
    require(q >= 2 and k >= 3)
    branches = list(schedule(q, k))
    require(sorted(b.d for b in branches) == [d for d in range(2, k) if k%d == 0])
    # Count steps before S. Its first index is 3 mod k.
    time = (q-2)*k + (k-3)*(k-1)
    stats = Counter()

    def shift(start, target):
        return (target-start) % k

    def offset(step):
        return (-1-step) % k

    for extra in (True, False):
        start = 3 if extra else 2
        cursor = 0
        for b in (b for b in branches if b.extra == extra):
            d, c, h = b.d, b.c, 1-b.c
            m = k//d
            size = primitive(q, d)
            # Each edge of the tree of period d contributes m-1 auxiliary k-cycles.
            group = size + (size//d - 1)*(m-1)*k
            path_nodes = m-1 if extra else m-2
            total = path_nodes*k + group
            entry = (c + b.sign*d + 1) % k
            pos = shift(start, entry)
            require(cursor <= pos < shift(start, 0), 'slot order', b)
            time += pos - cursor
            cursor = pos
            require((entry+offset(time))%k == b.w, 'entry phase', b)
            require((entry+offset(time+total))%k == b.after, 'exit phase', b)
            require((b.w-c)%d and (b.after-c)%d, 'zero column', b)
            if extra:
                # For each Z_l calculate actual indices of the steps 0,1 and
                # the start of its child. Only steps 0,1 can lose a suffix.
                t = time
                zero = {c}
                for l in range(2, m+1):
                    j = (c+b.sign*(l-1)*d) % k
                    zero.add(j)
                    at = (j+1) % k
                    change = (c+b.sign*l*d) % k if l < m else h
                    wait = shift(at, change+1)
                    subtree = (m-l)*k + group
                    for a in [0,1]:
                        dt = shift(at, a)
                        step = t + dt + (subtree if dt >= wait else 0)
                        r = offset(step)
                        mark = (a+r) % k
                        require(mark not in zero, 'column intrusion', b, l, a)
                        if r > 1-a:
                            continue
                        require(mark == h, 'unexpected zero', b, l, a)
                        regular = bytes(x not in zero for x in range(k))
                        extra_zero = bytes(x != h and x not in zero for x in range(k))
                        # Every prefix length whose deletion would lose the mark.
                        for removed in range(r+1, 3-a):
                            tail = (extra_zero * 2)[a+removed:a+k]
                            if l < m:
                                # All permissible R_l anchors must lie in the suffix.
                                avoid = zero | {h, (2*c-h)%k}
                                require(len(avoid) < k and
                                        all((a+x)%k in avoid for x in range(removed)))
                                require((regular * 2)[a+removed:a+k] == tail, 'R suffix')
                                stats['protected'] += 1
                            else:
                                # Compare with the last edge of the group, from h.
                                last = t + wait + group - 1
                                witness = (h + offset(last)) % k
                                edge = (regular * 2)[h:h+k]
                                left = a + removed - h
                                right = left + len(tail)
                                require(witness not in zero and 0 <= left <= offset(last)
                                        < right <= k and edge[left:right] == tail,
                                        'last edge', b, l, a)
                                stats['last'] += 1
                    t += wait
                require((h+1 + offset(t) - c)%d, 'root', b)
                if b.w == h or b.after == h:
                    stats[f'h{h}'] += 1
                if b.c:
                    stats['c1'] += 1
            time += total
        if extra:
            s0 = time + shift(start, 0) - cursor
            s1 = s0 + 1
            time = s1 + 1
        else:
            hk = time + shift(start, k-1) - cursor
            h0 = hk + 1
            # An all-one loop, then q-2 paths to other nonzero constants.
            hf = h0 + 1 + 1 + (q-2)*(1+(k-1)*k)
            time = hf + 1
    if offset(s0) == 0:
        require(offset(hk) != 0, 'S at zero', q, k)
        stats['S0'] += 1
    if offset(s1) == 0:
        require(offset(hf) != 0, 'S at one', q, k)
        stats['S1'] += 1
    time += k-2 + 1  # S and its ancestors each have one step left, then 0**k.
    require(time <= q**k and (time - q**k)%k == 0, 'length', q, k)
    return stats


if __name__ == '__main__':
    if len(sys.argv) == 3:
        print(dict(check(*map(int, sys.argv[1:]))))
    else:
        cases = [(3,35), (5,77), (63,95), (5,154), (48,1615), (1304,1771)]
        for q, k in cases:
            print(f'q={q} k={k}', dict(check(q,k)))
        num = 0
        total = Counter()
        for k in range(3, 241):
            for q in [2, 3, 4, 5, 6, 7, 12, 17, 48, 63]:
                total.update(check(q, k))
                num += 1
        print(f'{num} schedule checks OK', dict(total))

