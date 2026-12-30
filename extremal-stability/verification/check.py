if not __debug__:
    raise RuntimeError("Enable assertions")
C = (
    "0000000010000011000011111011101100111010011011100010011000110110"
    "0000011100001010111010100111001111010110001011110110111110000010"
    "1100101001000101000010010101010001000111100011101111001011011010"
    "1111111101000110010000110100101110010010011111100110011010101101"
)
N, k = 256, 8
assert len(C) == N
T = C + C[:k-1]
assert len({T[i:i+k] for i in range(N)}) == N
occ = {}
for j in range(1, k):
    for i in range(N):
        occ.setdefault(T[i:i+j], []).append(i)
assert all(len(A) == 2**(k-len(u)) for u, A in occ.items())
miss = []
for p in range(k):
    miss.append({u for u, A in occ.items()
                 if all((p-i) % k >= len(u) for i in A)})
assert list(map(len, miss)) == [1, 1, 3, 5, 5, 3, 2, 3]
assert miss[0] == {"000111"} and occ["000111"] == [17, 66, 162, 169]
assert all((A[1]-A[0]) % N not in (k, N-k)
           for u, A in occ.items() if len(u) == k-1)
def need(s, u):
    return 1 + max((i-s) % N for i in occ[u])
def width(s):
    return max(min(need(s, u) for u in group) for group in miss)
assert min(map(width, range(N))) == 201
print("OK")
