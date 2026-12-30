# A binary counterexample of order five for equally spaced string attractors at all cuts and phases

**Research preprint · 2026-12-30 · v1.** This work has not undergone external peer review.

[中文全文](paper.zh-CN.md) · [Reproduction guide](README.md) · [Certificate](verification/witnesses.tsv) · [Earlier study](../all-cuts/paper.zh-CN.md)

**Abstract.** Every binary de Bruijn cycle of order five has a cut at which the phase-zero grid misses a word of length three or four. This gives a negative answer to the question of whether, for every alphabet size and order, one can choose a single cycle whose grid is a string attractor at every cut and every legal phase. Of the 2,048 cycles up to rotation, 2,032 admit a four-letter witness to failure. On each of the remaining 16 cycles the phase-zero grid hits every four-letter word at every cut, but misses a three-letter word at some cut. We give an exhaustive proof and a certificate with one witness per rotation class.

## 1. The question and the counterexample

Let $`q,k\ge2`$ be integers and put $`N=q^k`$, $`b=\lceil N/k\rceil`$ and $`S=bk-N`$. Write $`\mathrm{DB}(q,k)`$ for the set of $`q`$-ary de Bruijn cycles of order $`k`$. Each such cycle $`C`$ is a cyclic word of length $`N`$ in which every word of length $`k`$ has exactly one cyclic start. For a cut $`s\in\mathbb Z_N`$, define the unfolding $`T_s`$ and the equally spaced grid $`G_e`$ by

```math
T_s[i]=C[(s+i)\bmod N],\quad 0\le i\lt N+k-1,\qquad
G_e=\{ik-1-e:1\le i\le b\},\quad 0\le e\le S .
```

All indices are zero based. At each cut we place the grid anew in the coordinates of the unfolding. A set of marks **hits** a word if at least one occurrence of the word contains a mark. A full string attractor hits every distinct nonempty factor. An occurrence may use the $`k-1`$ positions in the copied tail, but must lie entirely within the unfolding.

Let $`P(C,s,e)`$ mean that $`G_e`$ is a full string attractor for $`T_s`$. Can we choose, for every pair $`q,k`$, a **single cycle** $`C`$ for which $`P(C,s,e)`$ holds at every cut and every legal phase? We prove

```math
\boxed{\quad \forall C\in\mathrm{DB}(2,5)\quad
\exists s\in\mathbb Z_{32}\quad \neg P(C,s,0).\quad}
```

Here $`N=32`$, $`b=7`$ and $`S=3`$, so the legal phases are $`0,1,2,3`$. Since the requirement includes phase zero, this statement suffices to disprove the universal claim. Throughout the proof we use only

```math
G_0=\{4,9,14,19,24,29,34\},\qquad |T_s|=36 .
```

## 2. The copied tail and missed words

For a binary word $`u`$ of length $`j\in\{3,4\}`$, let $`A_u`$ be the set of its cyclic starts on $`C`$. Each right extension of $`u`$ to length five occurs exactly once, so $`|A_u|=2^{5-j}`$. Put

```math
B_4=\{5,10,15,20,25,30\},\qquad B_3=B_4\cup(B_4+1).
```

**Criterion.** The grid $`G_0`$ misses $`u`$ in $`T_s`$ if and only if

```math
\{(a-s)\bmod32:a\in A_u\}\subseteq B_j.
\tag{1}
```

**Proof.** Each cyclic start gives a complete occurrence starting at a position in $`0,\ldots,31`$. Among these starts, a four-letter occurrence avoids all marks exactly when its start is congruent to zero modulo five. For a three-letter occurrence the corresponding residues are zero and one. We must also count occurrences starting in the copied tail.

* The possible linear starts for length four are $`0,\ldots,32`$. The occurrence starting at 32 repeats the four-letter word at 0 and contains the mark at 34.
* The possible linear starts for length three are $`0,\ldots,33`$. The occurrences starting at 32 and 33 repeat the three-letter words at 0 and 1, respectively. Both contain the mark at 34.

Thus a missed four-letter word cannot start at 0, and a missed three-letter word cannot start at 0 or 1. The remaining possible starts are exactly $`B_4`$ and $`B_3`$, respectively. This accounts for all occurrences. $`\square`$

If the two cyclic starts of a four-letter word $`u`$ are $`a<a'`$, there is a cut at which $`G_0`$ misses $`u`$ if and only if

```math
a'-a\in D=\{5,7,10,12,15,17,20,22,25,27\}.
\tag{2}
```

Indeed, $`D`$ consists of the differences modulo 32 of two distinct elements of $`B_4`$. If $`a'-a\equiv p'-p\pmod{32}`$ for $`p,p'\in B_4`$, the cut $`s=(a-p)\bmod32`$ takes the two starts to $`p,p'`$, respectively. The converse follows directly from (1).

## 3. Exhaustive enumeration

Read a five-letter window as a binary integer $`x=16a+v`$, most significant bit first. Here $`a\in\{0,1\}`$ is the first letter and $`0\le v<16`$ encodes the four-letter suffix. One step along the cycle takes this window to its successor $`2v+c`$, where $`c`$ is the new letter. The successor permutation consists of a single cycle on all 32 windows. For each $`v`$, the windows $`0v`$ and $`1v`$ must have distinct successors, so a unique bit $`f(v)`$ satisfies $`c=a\mathbin{\mathrm{xor}}f(v)`$ for both windows. Here $`0v`$ and $`1v`$ denote concatenation of a letter with the four-letter suffix.

Encode $`f`$ by the mask $`M=\sum_{v=0}^{15}2^v f(v)`$. If $`f(0)=0`$, the all-zero window is a fixed point. If $`f(15)=0`$, the all-one window is a fixed point. Thus both bits must be one. Taking all odd integers from hexadecimal `8001` through `FFFF` enumerates exactly the $`2^{14}`$ assignments to the remaining 14 bits. For each $`M`$, start at $`x_0=0`$ and iterate

```math
x_{i+1}=2(x_i\bmod16)+
\left(\lfloor x_i/16\rfloor\mathbin{\mathrm{xor}}
f(x_i\bmod16)\right).
```

Keep the mask if $`x_{32}=0`$ and $`x_0,\ldots,x_{31}`$ are distinct. Read off the first letters of these 32 windows in order. Consecutive windows overlap in four letters, so the cyclic five-letter window starting at $`i`$ is precisely $`x_i`$, even when it crosses the origin. Each retained mask therefore gives a de Bruijn cycle.

Conversely, every cycle can be rotated to place its unique `00000` window at the origin and then determines every bit of the mask uniquely. If $`C'[i]=C[(i+t)\bmod32]`$, then $`T_s(C')=T_{s+t}(C)`$, so rotation merely relabels the cuts. The enumeration therefore gives exactly one representative of each rotation class. We need no formula for the number of cycles.

## 4. The finite calculation and conclusion

For a given cycle, let $`r`$ count the distinct four-letter words satisfying (2). The grid misses each of these words at some cut, which may depend on the word. Taking the first four bits of each $`x_i`$ and applying (2) for every retained mask gives the following distribution.

| $`r`$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Rotation classes | 16 | 60 | 102 | 260 | 482 | 644 | 382 | 100 | 2 |

The following self-contained Python program reproduces the table. For every mask with $`r=0`$, it also prints a cut and a three-letter word missed at that cut, together with all its linear starts. For this last step the program constructs the length-36 unfolding directly, lists every start of the word and checks each occurrence interval.

```python
from collections import Counter

D = {5, 7, 10, 12, 15, 17, 20, 22, 25, 27}
G = {4, 9, 14, 19, 24, 29, 34}
counts = Counter()
for M in range(0x8001, 0x10000, 2):
    x, W = 0, []
    for i in range(32):
        W.append(x)
        v = x % 16
        x = 2*v + ((x // 16) ^ ((M >> v) & 1))
    if x != 0 or len(set(W)) != 32:
        continue
    r = 0
    for u in range(16):
        a, b = [i for i in range(32) if W[i] // 2 == u]
        r += int((b - a) in D)
    counts[r] += 1
    if r:
        continue
    C = ''.join(str(w // 16) for w in W)
    for u in range(8):
        word = format(u, '03b')
        for s in range(32):
            T = (C * 3)[s:s+36]
            A = [i for i in range(34) if T[i:i+3] == word]
            if A and all(G.isdisjoint(range(i, i+3)) for i in A):
                print(format(M, '04X'), s, word, A)
                break
        else:
            continue
        break
    else:
        raise ValueError(M)
print(sorted(counts.items()))
```

All starts in the table are zero-based positions in $`T_s`$. In each row all four starts lie in $`B_3`$.

| $`M`$ (hex) | $`s`$ | Missed word | All linear starts |
|---|---:|:---:|---|
| 85CF | 4 | `001` | 10, 16, 20, 31 |
| 86C3 | 4 | `001` | 5, 16, 25, 31 |
| 8A4D | 9 | `001` | 15, 20, 26, 31 |
| 8B4F | 19 | `001` | 16, 21, 25, 30 |
| 9A57 | 16 | `011` | 6, 20, 25, 31 |
| A35D | 14 | `110` | 5, 11, 16, 30 |
| B251 | 0 | `100` | 5, 10, 26, 31 |
| B353 | 1 | `100` | 16, 21, 25, 30 |
| BAC5 | 24 | `001` | 5, 11, 16, 30 |
| C361 | 26 | `100` | 5, 11, 20, 31 |
| CACD | 24 | `001` | 5, 11, 16, 30 |
| CE8B | 4 | `001` | 6, 20, 25, 31 |
| D173 | 21 | `100` | 10, 21, 25, 31 |
| EA59 | 6 | `100` | 6, 20, 25, 31 |
| F2D1 | 6 | `100` | 6, 20, 25, 31 |
| F3A1 | 26 | `100` | 5, 11, 16, 30 |

By (2), each of the 2,032 rotation classes with $`r>0`$ has a cut at which the grid fails. The 16 rows above cover all remaining classes. Missing even one nonempty factor rules out a full string attractor. This proves the negative result in §1. $`\square`$

## 5. Certificate and independent verification

The [certificate](verification/witnesses.tsv) contains one row per rotation class in increasing order of $`M`$. Its four columns give $`M`$ in hexadecimal, the cut $`s`$, a missed word and all its linear starts in $`T_s`$. With Python 3.10 or later, run the following commands from the directory containing this paper.

```sh
python -B verification/check.py
python -B verification/enumerate_masks.py
```

The [independent verifier](verification/check.py) starts with `00000`. At each step it tries appending both 0 and 1, rejecting a choice only if it repeats a five-letter window. Once the walk has used 32 windows, the last four letters must again be `0000`. Every normalized de Bruijn cycle passes these tests by following its own letters. Conversely, every accepted branch closes and contains all windows, so the search yields exactly the required cycles.

The verifier recovers $`M`$ from adjacent five-letter windows of each cycle and uses it as a key to match cycles and certificate rows one to one. For each row it cuts the cycle, appends the copied tail and checks every possible start of the reported word. It verifies the list of starts and checks that each occurrence is disjoint from $`G_0`$. It also recomputes the distribution of $`r`$ independently by examining all cuts. These checks use neither (1) nor (2) and do not enumerate cycles by feedback permutations.

The [certificate generator](verification/enumerate_masks.py) enumerates masks as in §3 and searches for witnesses directly by (1). By default it compares the generated rows with the stored certificate. Both programs give 2,048 classes and the same distribution as in §4.

## 6. Prior classifications and the order of quantifiers

The [SCOPE2026 classification of binary order-five unfoldings](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/12/every-binary-order-five-de-bruijn-unfolding-has-an-optimal-seven--2b87c9462895/RESULT.md) enumerated candidate sets of seven marks for all 65,536 unfoldings and proved that the minimum string attractor size is seven for each unfolding. The marks may depend on both the cycle and the cut, and their spacing may vary.

A [circular census](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/18/complete-minimum-circular-attractor-census-of-binary-order-five--664e6800e498/RESULT.md) from the same project lists the number of seven-position circular attractors for each cycle. A [second circular classification](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/11/02/every-binary-order-five-de-bruijn-cycle-has-a-seven-position-cir--c734112dafbd/RESULT.md) used successor permutations and Euler tours to cross-check the enumeration of cycles. We also use these two enumerations. For the prescribed grid we exhibit a missed word in every rotation class. Our calculation is independent of the outputs of those classifications.

For these same parameters, [§3 of the all-cuts study (in Chinese)](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/74aa41204edbbad40c34ed9fa91c4dc218dc0d03/all-cuts/paper.zh-CN.md) gives a cycle on which one can choose a successful phase at each cut, so $`\exists C\,\forall s\,\exists e\,P(C,s,e)`$ holds. This allows the phase to change with the cut. The statement we disprove is $`\exists C\,\forall s\,\forall e\,P(C,s,e)`$. It suffices to find, for each cycle, one cut and one legal phase at which the grid fails. In our proof the failing cut may depend on the cycle, while the phase is always zero.
