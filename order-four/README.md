# Minimum string attractors at every cut of an order-four de Bruijn cycle

[中文说明与证明](README.zh-CN.md)

**Theorem.** For every alphabet size σ ≥ 3 there is a **single** order-four de Bruijn cycle with the following property. Cut it anywhere, read one turn, and append the first three symbols of that turn. Mark positions **4, 8, 12, …** of the resulting linear word, counting from 1. These marks simultaneously minimize the size of a sharp 4-attractor, a 4-attractor and a full string attractor. Their common minimum is

<pre>⌈σ⁴ / 4⌉ = ⌊(σ⁴ + 3) / 4⌋.</pre>

This answers the order-four case of the existence question before [Whittington, Theorem 29](https://arxiv.org/pdf/2407.15599#page=17) for these alphabet sizes. The theorem here allows every cut of the constructed cycle. It leaves open which other cycles have a suitable cut.

## Run the construction

From the repository root, with Python 3.10 or later and the standard library

~~~sh
python verify.py q3.json q4.json q5.json
python all_cuts.py
python construct.py 7 --cut 137 -o q7.json
python verify.py q7.json
~~~

[construct.py](construct.py) emits the rooted cycle, the cut and the marks. In JSON, `base_cycle` is unrotated, `cut` is its zero-based starting index and `marks` lists zero-based positions **after** rotation and extension. [verify.py](verify.py) reconstructs the linear word, checks the count of marks, uniqueness of its four-symbol windows and marked occurrences of all words of lengths 1 to 4. It uses neither template. [all_cuts.py](all_cuts.py) also checks the prescribed positions and runs the verifier at every cut. One cut takes O(σ⁴) elementary operations and space. Trying every cut this way takes O(σ⁸) time.

| File | Cut in file | Marks | Cuts checked by `all_cuts.py` |
|---|---:|---:|---:|
| [q3.json](q3.json) | 0 | 21 | 81 |
| [q4.json](q4.json) | 0 | 64 | 256 |
| [q5.json](q5.json) | 29 | 157 | 625 |

For σ = 3 at cut 0, each space below follows a marked symbol. The last three zeros are the copied prefix. The last mark is on the very last symbol.

~~~text
0000 1201 2100 2110 2011 2021 0221
0122 0102 1200 1001 1010 1111 2112
2121 2221 1100 0200 2202 0222 2000
~~~

## 1. Reduce the problem to pairs of starts

Use **zero-based** indices from here on. Write N = σ⁴ and let T consist of one turn starting at the chosen cut followed by its first three symbols. A word is covered if **some** occurrence in T contains a mark, including either endpoint. The sharp condition covers all distinct words of length 4, the ordinary 4-attractor covers lengths 1 through 4, and the full condition covers every nonempty factor. These are the linear definitions in [Whittington, pp. 2 and 16](https://arxiv.org/pdf/2407.15599#page=2).

Each of the N four-symbol windows occurs exactly once. One mark belongs to at most four windows, so at least ⌈N/4⌉ marks are necessary. Take all positions congruent to 3 modulo 4 in the interval [0, N+2]. There are ⌊(N+3)/4⌋ of them. Every four-symbol window has exactly one mark, and every longer occurrence contains such a window. The last mark is N−1 for even σ and N+2 for odd σ.

The mark in `xxxx` lies in a copy of each of `x`, `xx` and `xxx`. The mark in `xyxy` belongs to one of its two copies of `xy`. Only nonconstant triples remain.

**Sufficient condition.** Fix an origin on the cycle. For each nonconstant triple find two starts u and v with

<pre>0 ≤ u &lt; v &lt; N,     v − u ≡ 2 or 3 (mod 4).</pre>

Indeed, cutting at c takes t to t−c, plus N if t &lt; c. Both occurrences remain complete because the prefix was copied. The new start of v minus that of u is either v−u or v−u−N. Since N is 0 or 1 modulo 4, neither difference is divisible by 4. A triple misses all marks exactly when its start is 0 modulo 4. At least one of the two occurrences is covered at every cut.

## 2. Assemble the cycle

Use symbols 0 through m = σ−1. A four-symbol word `xyzw` is a directed edge from `xyz` to `yzw`. A closed walk can be given by a word whose last three symbols repeat its first three. Its steps are the successive four-symbol windows. Output only the **first symbol** of each edge. Consecutive edges overlap in three symbols, so the next three outputs after `x` on edge `xyzw` are `yzw`, even across the origin.

A closed walk inserted just before a step at its own starting vertex returns to that vertex. Every old edge survives, and the step numbers from the insertion onward increase by the number of inserted edges. We use two templates, each including the repeated terminal vertex.

~~~text
P = 00010011010111000                         (14 edges)
Q = 001201210021102011202102210122010212001   (36 edges)
~~~

Replace digits in increasing order by the indicated symbols in P(a,b) and Q(a,b,c), where a &lt; b &lt; c. Step numbers always refer to the original template, starting at 0.

1. Start with the loop `0000` as origin. Follow P(0,i) in increasing order of i from 1 to m. Before step 11 of each such outer P, at vertex `iii`, take the loop `iiii` and then the inner tours P(i,j) for i &lt; j ≤ m in increasing order. Inner tours have no child P.
2. In **every** P(a,b), before step 1 at `aab`, insert Q(a,b,c) for b &lt; c ≤ m in increasing order.
3. In Q(a,b,c), for each permutation `xyz` of its three symbols, use the first original step starting at `xyz`. Just before it, insert the four-edge walks `xyzdxyz` in increasing order of d for c &lt; d ≤ m.

Each expanded Q has length 36 + 24(m−c). Thus inserting an expanded Q or inserting a four-edge walk preserves the residues of all old step numbers modulo 4.

## 3. Every edge appears once

Group edges by the set of symbols they use. Each single symbol owns exactly one loop. Each pair owns one P, with original edges

~~~text
0001 0010 0100 1001 0011 0110 1101
1010 0101 1011 0111 1110 1100 1000
~~~

These are all 14 binary words using both digits. For each three-symbol set there is exactly one Q. The following tables account for all its original steps. A prefix with three different digits admits all three last digits. The last column gives two ordered starts meeting the sufficient condition.

| Prefix | Ends in 0 | Ends in 1 | Ends in 2 | Starts |
|---|---:|---:|---:|---|
| 012 | 1 | 4 | 26 | 1, 4 |
| 021 | 19 | 9 | 32 | 9, 19 |
| 102 | 12 | 31 | 21 | 21, 31 |
| 120 | 34 | 2 | 17 | 2, 17 |
| 201 | 29 | 14 | 3 | 3, 14 |
| 210 | 6 | 24 | 20 | 6, 20 |

A prefix with two different digits must end the edge with the missing digit. Entries in the last two columns correspond in order. A constant prefix cannot use all three digits in four places.

| Last digit | Prefixes | Steps |
|---|---|---|
| 0 | 112, 121, 122, 211, 212, 221 | 16, 5, 27, 10, 33, 23 |
| 1 | 002, 020, 022, 200, 202, 220 | 8, 13, 22, 35, 18, 28 |
| 2 | 001, 010, 011, 100, 101, 110 | 0, 30, 15, 7, 25, 11 |

For four different symbols, exactly one rotation places the largest symbol d last. Its representative `xyzd` determines exactly one insertion in step 3 above. That walk supplies all four rotations. Thus the single closed walk uses every edge exactly once. As a count check, writing C(σ,r) for a binomial coefficient,

<pre>σ + 14 C(σ,2) + 36 C(σ,3) + 24 C(σ,4) = σ⁴.</pre>

The output is a de Bruijn cycle. Each edge's step number really is a start of its three-symbol prefix.

## 4. Check the remaining start differences

The first Q table settles triples with three different symbols, since all insertions inside Q have length divisible by four. For a fixed pair a &lt; b write 0 for a and 1 for b. Ignore multiples of four in all distance calculations.

In every P, the following pairs are before step 11 and survive the insertion at step 1 with the indicated differences.

| Triple | Steps | Difference modulo 4 |
|---|---|---:|
| 001 | 1, 4 | 3 |
| 010 | 2, 8 | 2 |
| 101 | 7, 9 | 2 |

For `100`, `110` and `011` distinguish three cases.

**Outer P(0,i) with i &lt; m.** Q(0,i,m) is inserted before step 1. Its steps 7, 11 and 15 start with the three triples respectively, all at residue 0 relative to the beginning of P because 1+7, 1+11 and 1+15 are multiples of four. Their later starts at P steps 3, 6 and 10 give residues of the differences 3, 2 and 2.

**Last outer P(0,m).** The only insertion before step 11 is one loop. For `100` use steps 3 and 13, at distance 11. For `110` use 6 and 12, at distance 7. For `011`, now `0mm`, look at the preceding P(0,m−1), which exists since m ≥ 2. It contains one loop, one inner P and one Q. Step 22 of that Q has prefix `022`, hence `0mm`. The distance to step 5 of the last P is congruent to

<pre>(14 + 1 + 14) + 5 − (1 + 22) ≡ 3 (mod 4).</pre>

**Inner P(i,j), 0 &lt; i &lt; j.** There is no insertion at step 11. The pairs 3, 13 and 6, 12 give differences 10 and 6 for `100` and `110`. For `011`, now `ijj`, step 27 of the earlier Q(0,i,j) has prefix `122`. Its start relative to the outer P(0,i) is 1+27 ≡ 0. There are h = j−i−1 earlier inner tours at this vertex. The start of P(i,j) is congruent to 11+1+14h ≡ 2h. Use step 10 when h is even and step 5 when h is odd. The respective differences are 2 and 3 modulo 4.

This supplies the required pair for every nonconstant triple and proves the theorem for every cut. □

## Relation to other results

- [Mantaci et al., Proposition 41](https://pages.di.unipi.it/rosone/Papers/MRRRS_TCS2021.pdf#page=25) give bounds for linear de Bruijn words and a binary example. [Whittington, Theorem 29](https://arxiv.org/pdf/2407.15599#page=17) uses a particular Lyndon unfolding for **prime order**. Order four also admits length-two Lyndon blocks. See the [Lean formalization of the prime-order theorem](https://github.com/google-deepmind/formal-papers-2024/tree/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2407.15599).
- The [binary order-four classification](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/13/complete-attractor-rank-profile-of-binary-order-four-de-bruijn-u--b89f933847cc/RESULT.md) already includes four rotation classes that work at every cut for σ = 2.
- [Universal Cycles of Discrete Functions, Theorem 4](https://arxiv.org/pdf/0805.1672#page=3) provides cycles for surjective words. The choice of templates, the splices and the start differences above secure the marking property across all cuts.
