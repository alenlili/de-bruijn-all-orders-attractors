"""Validate an explicit linear certificate. No construction or template imports."""
import argparse
from itertools import chain
import json
import sys


class Seen:
    """Lazy blocks of 4096 bits per length, retaining the first missing code."""
    def __init__(self):
        self.blocks = {}
        self.count = 0

    def add(self, code):
        chunk, i = divmod(code, 4096)
        if chunk not in self.blocks:
            self.blocks[chunk] = bytearray(512)
        buf = self.blocks[chunk]
        j, r = divmod(i, 8)
        bit = 1 << r
        if buf[j] & bit:
            return False
        buf[j] |= bit
        self.count += 1
        return True

    def first_missing(self):
        i = 0
        while i in self.blocks:
            for j, byte in enumerate(self.blocks[i]):
                if byte != 255:
                    return 4096*i + 8*j + next(r for r in range(8) if not byte & (1 << r))
            i += 1
        return 4096*i


def decimal(raw):
    if not raw.isascii() or not raw.isdecimal():
        raise ValueError('expected unsigned decimal integer')
    return int(raw)


def legacy_four(data):
    if not isinstance(data, dict):
        raise ValueError('expected an order-four JSON object')
    q, cut, base, marks = (data.get(key) for key in ('sigma', 'cut', 'base_cycle', 'marks'))
    if type(q) is not int or q < 2 or type(cut) is not int or not 0 <= cut < q**4:
        raise ValueError('invalid order-four alphabet or cut')
    n = q**4
    if not isinstance(base, list) or len(base) != n or any(type(x) is not int for x in base):
        raise ValueError('invalid order-four cycle')
    if (not isinstance(marks, list) or any(type(p) is not int or not 0 <= p < n+3 for p in marks)
            or len(set(marks)) != len(marks)):
        raise ValueError('invalid or repeated mark')
    marked = set(marks)
    return q, 4, ((base[(i+cut) % n], i in marked) for i in range(n+3))


def parse(lines):
    lines = iter(lines)
    first = next(lines, '')
    if first.lstrip().startswith('{'):
        return legacy_four(json.loads(''.join(chain([first], lines))))
    head = first.split()
    if len(head) != 2:
        raise ValueError('expected q k')
    if head[0] == 'sigma':
        q, k = decimal(head[1]), 6
        if q < 3:
            raise ValueError('legacy order-six format requires q >= 3')
    else:
        q, k = map(decimal, head)
    if min(q, k) < 1:
        raise ValueError('positive parameters required')
    return q, k, ((decimal(s.removesuffix('*')), s.endswith('*'))
                  for line in lines for s in line.split())


def verify(f):
    q, k, symbols = parse(f)
    n = q**k
    target = (n+k-1)//k
    if q == 1:
        count = marks = 0
        for x, marked in symbols:
            if x != 0:
                raise ValueError('invalid unary symbol')
            marks += marked
            count += 1
        if count != k or marks != 1:
            raise ValueError('wrong unary certificate')
        return q, k, count, marks, [1]*k

    powers = [q**j for j in range(k+1)]
    seen = [Seen() for _ in powers]
    prefix = []
    last = -1
    size = count = code = 0
    for i, (x, marked) in enumerate(symbols):
        if i >= n+k-1:
            raise ValueError('excess symbols')
        if not 0 <= x < q:
            raise ValueError(f'symbol outside alphabet at {i}')
        if i < k-1:
            prefix.append(x)
        if i >= n and x != prefix[i-n]:
            raise ValueError(f'wrong repeated prefix at {i}')
        if marked:
            count += 1
            last = i
        code = (q*code + x) % n
        if i >= k-1:
            if last <= i-k:
                raise ValueError(f'length-{k} window missed at {i-k+1}')
            if not seen[k].add(code):
                raise ValueError(f'repeated length-{k} word at {i-k+1}')
        for j in range(i-last+1, min(k-1, i+1)+1):
            seen[j].add(code % powers[j])
        size += 1
    if size != n+k-1:
        raise ValueError(f'wrong length {size}, expected {n+k-1}')
    if count != target:
        raise ValueError(f'wrong mark count {count}, expected {target}')
    for j in range(1, k+1):
        if seen[j].count != powers[j]:
            v = seen[j].first_missing()
            word = []
            for _ in range(j):
                v, x = divmod(v, q)
                word.append(x)
            raise ValueError(f'missed length-{j} factor {word[::-1]}')
    return q, k, size, count, [s.count for s in seen[1:]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', nargs='*', default=['-'])
    ok = True
    for name in parser.parse_args().files:
        try:
            if name == '-':
                result = verify(sys.stdin)
            else:
                with open(name, encoding='utf-8-sig') as f:
                    result = verify(f)
            print(name, 'OK q={} k={} length={} marks={} hit={}'.format(*result))
        except (OSError, ValueError) as e:
            print(name, 'FAIL', e, file=sys.stderr)
            ok = False
    return int(not ok)


if __name__ == '__main__':
    raise SystemExit(main())
