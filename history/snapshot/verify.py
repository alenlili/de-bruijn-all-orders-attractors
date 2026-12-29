"""Verify a linear de Bruijn certificate, with arbitrary mark spacing."""
from __future__ import annotations
import argparse
import sys
from collections import deque


def verify(f):
    head = f.readline().split()
    if len(head) != 2:
        raise ValueError('expected q k')
    q, k = map(int, head)
    if min(q, k) < 1:
        raise ValueError('positive parameters required')
    n = q**k
    target = (n + k - 1) // k
    if q == 1:
        count = marks = 0
        for line in f:
            for s in line.split():
                if s not in ('0', '0*'):
                    raise ValueError('invalid unary symbol')
                marks += s.endswith('*')
                count += 1
        if count != k or marks != 1:
            raise ValueError('wrong unary certificate')
        return (q, k, count, marks, [1]*k)
    power = [q**j for j in range(k+1)]
    seen = [bytearray(v) for v in power]
    prefix = []
    window = deque()
    i = marks = code = 0
    prev = -1
    for line in f:
        for s in line.split():
            if i >= n+k-1:
                raise ValueError('excess symbols')
            marked = s.endswith('*')
            x = int(s.removesuffix('*'))
            if not 0 <= x < q:
                raise ValueError(f'symbol outside alphabet at {i}')
            if i < k-1:
                prefix.append(x)
            elif i >= n and x != prefix[i-n]:
                raise ValueError(f'wrong repeated prefix at {i}')
            if marked:
                marks += 1
                prev = i
            if len(window) == k:
                code -= power[k-1] * window.popleft()
            code = q*code+x
            window.append(x)
            if len(window) == k:
                if prev <= i-k:
                    raise ValueError(f'length-{k} window missed at {i-k+1}')
                if seen[k][code]:
                    raise ValueError(f'repeated length-{k} word at {i-k+1}')
            for length in range(i-prev+1, len(window)+1):
                seen[length][code % power[length]] = 1
            i += 1
    if i != n+k-1:
        raise ValueError(f'wrong length {i}, expected {n+k-1}')
    if marks != target:
        raise ValueError(f'wrong mark count {marks}, expected {target}')
    for j in range(1, k+1):
        if 0 in seen[j]:
            v = seen[j].index(0)
            word = []
            for _ in range(j):
                v, x = divmod(v, q)
                word.append(x)
            raise ValueError(f'missed length-{j} factor {word[::-1]}')
    return q, k, i, marks, [s.count(1) for s in seen[1:]]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('files', nargs='*', default=['-'])
    args = p.parse_args()
    ok = True
    for path in args.files:
        try:
            if path == '-':
                result = verify(sys.stdin)
            else:
                with open(path, encoding='utf-8-sig') as f:
                    result = verify(f)
            print(path, 'OK q={} k={} length={} marks={} hit={}'.format(*result))
        except (OSError, ValueError) as exc:
            print(path, 'FAIL', exc, file=sys.stderr)
            ok = False
    return int(not ok)


if __name__ == '__main__':
    raise SystemExit(main())

