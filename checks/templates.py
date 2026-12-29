"""Independent support, hook and prefix checks. Run with --pairs for all witnesses."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CROSS = {'00001': (1, 27), '00011': (2, 46), '00111': (3, 37), '01111': (4, 12)}
HISTOGRAM = {2: (0, 4, 10, 11, 16, 3), 3: (0, 0, 36, 30, 59, 61),
             4: (0, 0, 24, 23, 82, 135), 5: (0, 0, 0, 8, 28, 84)}


def require(ok, *message):
    if not ok:
        raise ValueError(message)


def full(s, length):
    return {''.join(x) for x in product('012345'[:s], repeat=length) if len(set(x)) == s}


def blocks(k):
    name = {4: 'four.txt', 6: 'tours.txt'}[k]
    parts = (ROOT / 'data' / name).read_text(encoding='ascii').strip().split('\n\n')
    require(len(parts) == k-2, 'block count', k)
    return {s: ''.join(part.split()) for s, part in enumerate(parts, 2)}


def edges(k, words):
    roots = {4: ['000', '001', '012'], 6: ['00000', '00001', '00012', '00123', '01234']}[k]
    for s, w in words.items():
        require(w[:k-1] == w[1-k:] == roots[s-2], k, s, 'root')
        require(w[1:k] == roots[s-1], k, s, 'step 1')
        require(Counter(w[i:i+k] for i in range(len(w)+1-k)) == Counter(full(s, k)),
                k, s, 'wrong edge multiset')
    t = {4: 11, 6: 5}[k]
    require(words[2][t:t+k-1] == '1'*(k-1), k, 'loop vertex')
    top = words[k-1]
    extra = Counter()
    for p in permutations('01234'[:k-1]):
        v = ''.join(p)
        require(v in top[:-1], k, 'missing permutation', v)
        ring = v + str(k-1) + v
        extra.update(ring[i:i+k] for i in range(k))
    require(extra == Counter(full(k, k)), k, 'full support')


def lean_literals(k, words):
    # Compare the exact decimal representation, including the leading padding.
    source = {4: 'OrderFour.lean', 6: 'OrderSix.lean'}[k]
    text = (ROOT / 'lean' / source).read_text(encoding='utf8')
    entries = re.findall(r'def B(\d) : Block := ⟨(\d+), (\d+), (\d+)⟩', text)
    require(len(entries) == k-2, k, 'Lean block count')
    for s, num, count, order in entries:
        w = words[int(s)]
        require(int(order) == k and int(count)+k-1 == len(w) and
                num.zfill(len(w))[::-1] == w, k, s, 'Lean literal mismatch')


def four(words):
    p, q = words[2], words[3]
    pairs = {'012': (1, 4), '021': (9, 19), '102': (21, 31), '120': (2, 17),
             '201': (3, 14), '210': (6, 20), '001': (1, 4), '010': (2, 8), '101': (7, 9)}
    for u, (i, j) in pairs.items():
        w = q if '2' in u else p
        require(w[i:i+3] == w[j:j+3] == u and (j-i) % 4 in (2, 3), u)
    # Cross-block prefixes and the two possible parities in §8.3.
    for u, i, j in [('100', 7, 3), ('110', 11, 6), ('011', 15, 10)]:
        require(q[i:i+3] == p[j:j+3] == u and (j-1-i) % 4 in (2, 3), u)
    require(p[13:16] == '100' and p[12:15] == '110' and p[5:8] == '011', 'late P')
    require(q[22:25] == '022' and q[27:30] == '122', 'late Q')
    require((14+1+14+5-1-22) % 4 == 3, 'final 011')
    for h, t in [(0, 10), (1, 5)]:
        require((11+1+14*h+t-1-27) % 4 in (2, 3), 'inner 011')
    print('Order 4 OK: P, Q, ordered pairs, cross-block visits, 6 hooks')


def distance(i, j):
    return min((j-i) % 6, (i-j) % 6)


def six(words, verbose):
    total = 0
    for s, w in words.items():
        hist = Counter()
        for length in (4, 5):
            positions = defaultdict(list)
            for i in range(len(w)-5):
                positions[w[i:i+length]].append(i)
            for u in sorted(full(s, length)):
                loc = positions[u]
                if s == 2 and u in CROSS:
                    i, j = CROSS[u]
                    require(loc == [i, j] and i < 5 <= j and distance(i, j) == 2, u, loc)
                else:
                    options = [t for t in loc if s != 2 or t >= 5]
                    pair = max(combinations(options, 2), key=lambda p: distance(*p), default=None)
                    require(pair and distance(*pair) >= 6-length, s, u, loc)
                    i, j = pair
                hist[length, distance(i, j)] += 1
                if verbose:
                    print(s, u, i, j, distance(i, j))
        require(tuple(hist[l, d] for l in (4, 5) for d in (1, 2, 3)) == HISTOGRAM[s], s, hist)
        total += sum(hist.values())
    require(total == 614, total)
    print('Order 6 OK: 614 pairs, 4 exceptions, 120 hooks, 720 six-distinct edges')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', action='store_true')
    args = parser.parse_args()
    for k in (4, 6):
        words = blocks(k)
        edges(k, words)
        lean_literals(k, words)
        if k == 4:
            four(words)
        else:
            six(words, args.pairs)


if __name__ == '__main__':
    main()
