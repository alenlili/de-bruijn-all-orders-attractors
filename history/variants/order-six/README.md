# Minimum string attractors for order-six de Bruijn sequences

[中文说明与证明](README.zh-CN.md)

**Theorem.** For every alphabet of size q ≥ 3 there is a cyclic de Bruijn word of order six with the following property. Label the symbols 0 through q − 1. Cut just before the unique window `000000`, read one turn R and append its first five symbols. Mark the **6th, 12th, 18th, …** positions in this linear word T, including its appended part. This one set is a minimum sharp 6-attractor, a minimum 6-attractor and a minimum full string attractor. All three minima equal

<pre>⌈q⁶ / 6⌉ = ⌊(q⁶ + 5) / 6⌋.</pre>

This settles the order-six case for q ≥ 3 of the existence conjecture just before [Whittington, Theorem 29](https://arxiv.org/pdf/2407.15599#page=17). Both the cycle and the cut can be chosen. There is a failing rotation of our ternary example at the end of this proof.

## Reproduce offline

Use Python 3.10 or later and its standard library, from this directory.

~~~sh
python rebuild.py
python check_tours.py
python verify.py q3.txt q4.txt q5.txt
python construct.py 6 | python verify.py -
~~~

[rebuild.py](rebuild.py) reconstructs the fixed data deterministically. [check_tours.py](check_tours.py) checks the four walks and 614 local pairs. Add `--pairs` to print each local alphabet size, prefix, two steps, forward difference modulo six and circular distance. [construct.py](construct.py) reads [tours.txt](tours.txt) and streams the marked word. Use `python construct.py 7 -o example.txt` to save an instance. [verify.py](verify.py) reads only such a certificate. The first line is `sigma q`. Each subsequent decimal token is one symbol, with a trailing `*` for a mark. Line breaks in the body have no significance.

The verifier checks length, alphabet, copied suffix, uniqueness and coverage of every six-window, number of marks and the sets of shorter words hit. It uses base-q encodings at each length and the last marked position. A length-k suffix ending at position i is hit exactly when that position's most recent mark is at least i − k + 1. No particular spacing is assumed. The q = 6 run should report `length=46661` and `marks=7776`.

## 1. What must be hit?

Use **zero-based** indices from here on. An occurrence is hit if its closed interval contains a mark. For each distinct factor in the required range at least one occurrence must be hit. The ranges are length six for sharp, lengths one through six for a 6-attractor and all positive lengths for a full attractor. See [Definition 1 and the sharp variant](https://arxiv.org/pdf/2407.15599#page=2) and the [linear unfolding convention](https://arxiv.org/pdf/2407.15599#page=16).

Write N = q⁶. In the linear word T of length N + 5, all N windows of length six are different, each occurring only once. A position meets at most six windows, so every one of the three notions needs at least ⌈N/6⌉ marks. Use

<pre>Γ = {p ∈ [0, N + 4] : p ≡ 5 (mod 6)}.</pre>

Each six-window contains exactly one mark. There are ⌊(N + 5)/6⌋ marks. Every longer interval contains a six-window. For a word u of length 1, 2 or 3, repeat u to fill a six-window. Its mark hits one copy of u. Every position of a constant six-window also belongs to a constant four-window and a constant five-window within it.

Only nonconstant words of lengths four and five remain. For two starting positions define

<pre>D(i,j) = min((j − i) mod 6, (i − j) mod 6).</pre>

| Length k | Starting residues missing Γ | Enough for two occurrences |
|---|---|---|
| 4 | 0, 1 | D(i,j) ≥ 2 |
| 5 | 0 | D(i,j) ≥ 1 |

Two misses would have distance at most one or zero respectively. A common shift preserves the distance. We will find witnesses as **prefixes of edges**, so their starts always lie between 0 and N − 1 in the final linear word.

## 2. Four finite walks

Vertices are words of length five. A word of length six is an edge from its first five letters to its last five. For a closed walk of L steps write its starting vertex followed by the L appended symbols. In this representation the edge at step t is the six-window at t for 0 ≤ t < L. The last five symbols repeat the starting vertex.

A word's support is its set of distinct letters. For 2 ≤ s ≤ 5 use the s-th alphabet {0,…,s−1}. The four blocks in [tours.txt](tours.txt), in increasing s, specify the walks B₂ through B₅. Ignore line breaks within a block. Relabel each block in increasing order onto any support of the same size.

| Walk | Edges | Start and end | Vertex at step 1 | Vertex at step 5 used below |
|---|---:|---|---|---|
| B₂ | 62 | 00000 | 00001 | 11111 |
| B₃ | 540 | 00001 | 00012 | |
| B₄ | 1560 | 00012 | 00123 | |
| B₅ | 1800 | 00123 | 01234 | |

**Finite lemma.** In each block the edges list exactly once all six-letter words with that full support. For every word u of length k = 4 or 5 with that support there are two original steps i < j whose edges begin with u and have D(i,j) ≥ 6 − k. In B₂ both steps can be taken at or after step 5 except for the following four pairs.

| Prefix | i | j | j − i | Difference mod 6 |
|---|---:|---:|---:|---:|
| 00001 | 1 | 27 | 26 | 2 |
| 00011 | 2 | 46 | 44 | 2 |
| 00111 | 3 | 37 | 34 | 4 |
| 01111 | 4 | 12 | 8 | 2 |

Here is an exhaustive way to verify the lemma. For each s form the set of all strings of length six over the local alphabet and keep those using every letter. Compare its multiplicity-one list to the windows in the block. Repeat the enumeration for lengths four and five. For each such prefix list all its edge indices. In B₂ check the two indices in each exceptional row exactly, and discard indices below 5 for the other words. Take the maximum D over pairs of remaining indices. These are the counts for D = 1, 2, 3 in that order. There is no missing pair or zero maximum.

| Walk | Four letters | Five letters | Total |
|---|---|---|---:|
| B₂ | 0, 4, 10 | 11, 16, 3 | 44 |
| B₃ | 0, 0, 36 | 30, 59, 61 | 186 |
| B₄ | 0, 0, 24 | 23, 82, 135 | 264 |
| B₅ | 0, 0, 0 | 8, 28, 84 | 120 |

The two scripts implement these finite checks. In [rebuild.py](rebuild.py) B₂ is literal. For B₃, B₄ and B₅ the numbers 31, 12 and 38 fix the outgoing-edge orders for a stack-based Euler walk. The actual walks are checked independently of how they were found.

## 3. Splice once per support

Insertions occur immediately **before the specified original step**. At one location use increasing order of the added symbol. A closed walk inserted at its own starting vertex returns to that vertex, so the old edges keep their labels and order. Step numbers at and after the insertion increase by its edge count.

1. Start at `00000` with the loop `000000`. Then take B₂(0,b) for b = 1,…,q−1 in order. In each such outer walk, just before step 5 the vertex is five copies of b. Take the one-edge loop of b and then all inner B₂(b,c) for b < c < q. Inner pairs have no insertion at step 5.
2. In **every** Bₛ on an increasing list A of size s = 2, 3 or 4, just before step 1 take Bₛ₊₁ on A followed by c for every c greater than the largest member of A. The shared vertex is given by the first table of Section 2. This applies to inner pairs too.
3. In every B₅ on A, for each permutation v of A use its first original visit as a vertex. Such a visit exists since v followed by the least letter of A is an edge. For each d larger than every letter of A, insert the six-step walk written as v d v. It starts and ends at v.

The loops supply all constant words. Every pair occurs once, in the outer list when it contains zero and in the inner list otherwise. Each support of size three through five has the unique parent obtained by removing its largest letter. The finite lemma covers the edges on each such support. With six distinct letters each rotation class has exactly one representative v d with its largest letter last. The inserted walk gives all six rotations exactly once. Thus the closed walk uses every edge once. For a check, with C(q,s) denoting a binomial coefficient,

<pre>q + 62 C(q,2) + 540 C(q,3) + 1560 C(q,4)
  + 1800 C(q,5) + 720 C(q,6) = q⁶.</pre>

Only the last case requires six distinct rotations. The least cyclic period divides six. Period one occurs on the loops. The q² − q period-two words are repetitions of a nonconstant pair in B₂. The q³ − q period-three words are repetitions of a nonconstant triple in B₂ or B₃. The block checks use individual words, so short periods cause no multiplicity error.

Emit the first letter of each traversed edge. Successive edges overlap in five symbols. Iterating the overlap shows that each six-window of the cyclic output is its original edge, even across insertion points. The first edge fixes the cut. Appending the first five symbols preserves the last five windows and every prefix witness in T. This argument uses ordinary integer step numbers after the cut.

## 4. What happens to the residues?

The six-step insertions and the original lengths 1800, 1560 and 540 are divisible by six. By induction from B₅ down to B₃, their expanded lengths are multiples of six. Within each such walk every original step therefore gets the same shift modulo six.

In B₂ the step-1 insertion still has length divisible by six. Each expanded inner B₂ has length 62 + 6h for an integer h ≥ 0. For an outer B₂(0,b) let G be the entire insertion length before step 5. For an inner B₂ set G = 0. In the outer case

<pre>G = 1 + Σ (expanded length of B₂(b,c)),  b &lt; c &lt; q
  ≡ 1 + 2(q − 1 − b)  (mod 6).</pre>

The loop contributes one even when b = q − 1. Hence G is odd in every outer walk. If its block begins at p, the position of original step t is congruent modulo six to p + t for t below 5 and p + t + G otherwise. Both witnesses of every ordinary binary prefix are at or after 5, hence their distance is preserved. The four exceptions straddle step 5. Their original differences are 2 or 4 modulo six, which suffice for an inner walk. Adding an odd G in an outer walk gives an odd difference, never zero modulo six. These are all five-letter words, so this suffices.

Section 1 now gives the three simultaneous minima for all q ≥ 3.

## 5. A check on the cut

In [the ternary example](q3.txt), B₂(0,1) starts at 1. The insertion at step 1 has 540 edges and the gap at step 5 has 63. The two starts for `00001` move to 1 + 1 + 540 = 542 and 1 + 27 + 540 + 63 = 631. Position 545 hits the first. There are 122 marks, the last at 731 inside the copied tail.

Rotate the 729-symbol cycle left by 29, append its new first five symbols and mark the same positions. The only starts of `22021` are 162, 282 and 726. All miss. This rules out that marking at that cut. It leaves the possibility of other optimal markings there open.

## Context

[Whittington's Theorem 29](https://arxiv.org/pdf/2407.15599#page=17) applies to prime orders. At order six the Lyndon lengths also include two and three. The [order-four construction](https://github.com/alenlili/de-bruijn-order-four-attractors/tree/51e1f05d2896bdbee6525838331ba2494a0557c7) uses support-based splicing and proves a stronger quantifier over cuts for that order. [Universal cycles for surjections, Theorem 4](https://arxiv.org/pdf/0805.1672#page=3) provide local coverage. The extra conditions here concern the spacing of visits to four- and five-letter prefixes and the effect of each splice on that spacing.
