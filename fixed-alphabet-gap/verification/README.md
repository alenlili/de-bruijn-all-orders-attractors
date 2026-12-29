# Reproducing the fixed-alphabet gap checks

Run from the repository root with Python 3.10 or later.

```sh
python -B fixed-alphabet-gap/verification/check.py
```

The [script](check.py) uses only the standard library. It needs no data files,
network access or installation. Keep assertions enabled. From this directory
the equivalent command is `python -B check.py`. A successful run exits with
status 0 and ends with `PASS`.

## Expected output

```text
Greedy prefixes: 8 cuts, 2048 samples
Interval checks: 57312 marking/witness pairs in four synthetic cases
Address layouts: 672
Negative controls: both address and external-sum collisions detected
Two segments (q,k)=(2,64): 224 groups, 43008 edges
Two segments (q,k)=(3,65): 230 groups, 59800 edges
Two segments (q,k)=(4,72): 260 groups, 93600 edges
Two segments (q,k)=(6,73): 268 groups, 136948 edges
Nonzero shifts at t=0: [1295, 2400, 4095]
Binary order 20: 1048576 edges, 52 groups, baseline 52429, restricted optimum 52430
Binomial tails: 9 cases, 2kF(t) range [0.00023904, 0.327099]
PASS
```

## What is checked

- **Greedy prefixes (Section 2).** For each cut of the binary cycle
  `00010111`, enumerate all 256 choices of one occurrence per short word.
  Count each observed prefix of the greedy spacing deficits. Exact rational
  arithmetic checks the probability bound using the finite tails of the
  geometric sums in Lemma 2.
- **Interval packing (Section 3).** Four synthetic circular start patterns
  exercise overlapping occurrences at the join, a maximal rounding loss and
  the contribution of the last group. Enumerate every valid marking and
  every choice of a hit per group. Compare the minimum with a circular dynamic
  program. These patterns test interval conditions alone.
- **Addresses and segments (Sections 4–5).** Check all orders 48 through 159
  for alphabet sizes 2, 3, 4, 5, 6 and 9. Test the one-coordinate changes,
  open arcs, disjoint high-digit address sets and decoding from the reserved
  coordinates. The negative controls deliberately change the high-digit
  timing step from 2 to 1 and, separately, allow unequal external sums.
  Both changes produce collisions in the binary order-20 example.
- **Local windows.** Each of the four segment rows covers two closed walks.
  The first external word is stored in increasing order of free coordinates.
  The second adds 1 and subtracts 1 modulo the alphabet size at the first
  two free coordinates. Read every cyclic window from the emitted letters,
  check equality with the prescribed rotations, recover the short-word
  starts and check both entry orbits. No full cycle is built at these orders.
- **Shifts and probabilities (Section 6).** For `(2,1296)`, `(3,2401)` and
  `(6,4096)`, test every nonzero shift of the specified set A. Setting the
  letters on A and the protected coordinates to zero and all other external
  letters to one gives the special case `t=0`. This is separate from the
  quantile calculation. For `k = floor(q^e / 2) + 1`, use exponents
  `28,40,52` for q=2, `18,26,33` for q=3 and `11,16,20` for q=6.
  Integer counts check the threshold in (11), the union bound after deleting
  two coordinates and the normalization in (9). Only the printed range is
  rounded. These nine tests do not construct length-k words.

## One complete cycle

The binary order-20 check uses the schedule in Sections 4–5 and two explicit
external words, `1100` and `1010` on coordinates 8, 10, 12 and 14.
Both protected letters are zero. The script removes 3,120 edges, traverses
the remaining 1,045,456 edges by Hierholzer's algorithm and inserts the two
segments at the prescribed entries. It then scans all cyclic windows of the
result and recovers the 52 groups without relying on insertion offsets.

The SHA-256 digest of the cycle, one numeric byte per symbol in traversal
order with no repeated tail, is
`d0d75ad9456e7192d7c698d975e23596c4c95b68d7b0debe3854642a39ee0d07`.

The restricted optimum requires a mark in each length-20 window and a hit
for each of the 52 designated length-19 words. At the end of each short
occurrence, the dynamic program tracks the trailing unmarked run and whether
the current group has been hit. It matches initial and final states around
the circle. The minimum of 52,430 agrees with (4) and gives a lower bound on
the full attractor size. The script does not compute the full optimum.

These finite checks support reproducibility. The asymptotic estimates and
the general connectivity argument require the proofs in the paper.
