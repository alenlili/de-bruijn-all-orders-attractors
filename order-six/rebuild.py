"""Deterministically reconstruct all four walks and check tours.txt. Python 3.10+."""
from pathlib import Path

if not __debug__:
    raise RuntimeError("rebuild.py needs assertions enabled")

from itertools import product, combinations

roots = {2: "00000", 3: "00001", 4: "00012", 5: "00123", 6: "01234"}
B = {2: "0000011111010111100100101010000101101001110001000110011011101100000"}

def words(s, k):
    return map("".join, product("01234"[:s], repeat=k))

def full(s, k):
    return {w for w in words(s, k) if len(set(w)) == s}

for s, x in [(3, 31), (4, 12), (5, 38)]:
    out = {}
    for v in words(s, 5):
        a = [c for c in "01234"[:s] if len(set(v+c)) == s]
        for j in range(len(a)-1, 0, -1):
            x = (16807*x) % 2147483647
            h = (j+1)*x // 2147483647
            a[h], a[j] = a[j], a[h]
        out[v] = a
    stack, rev = [roots[s]], []
    while stack:
        v = stack[-1]
        if out[v]:
            stack.append(v[1:] + out[v].pop())
        else:
            rev.append(stack.pop())
    B[s] = roots[s] + "".join(v[-1] for v in rev[-2::-1])

exc = {"00001": [1,27], "00011": [2,46], "00111": [3,37], "01111": [4,12]}
for s, w in B.items():
    assert w[:5] == w[-5:] == roots[s] and w[1:6] == roots[s+1]
    assert s != 2 or w[5:10] == "11111"
    E = [w[t:t+6] for t in range(len(w)-5)]
    assert len(E) == len(set(E)) and set(E) == full(s, 6)
    for k in (4, 5):
        counts = [0]*4
        for u in full(s, k):
            I = [t for t,e in enumerate(E) if e.startswith(u)]
            if s == 2 and u in exc:
                assert I == exc[u]
            elif s == 2:
                I = [t for t in I if t >= 5]
            d = max(min((i-j)%6, (j-i)%6) for i,j in combinations(I, 2))
            assert d >= 6-k
            counts[d] += 1
        print(s, len(E), k, counts[1:])


blocks = Path(__file__).with_name("tours.txt").read_text(encoding="ascii").strip().split("\n\n")
assert ["".join(b.split()) for b in blocks] == list(B.values())
print("OK  reconstructed all four walks and matched tours.txt")
