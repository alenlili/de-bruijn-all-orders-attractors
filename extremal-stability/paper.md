# Local concentration of short-word occurrences and phase stability in near-worst-case de Bruijn cycles

**Research preprint · 2026-12-30 · v1.** This work has not undergone external peer review.

[中文全文](paper.zh-CN.md) · [Reproduction guide](README.md) · [Finite check](verification/README.md) · [Fixed-alphabet bounds](../fixed-alphabet-gap/paper.md)

**Abstract.** Fix an alphabet of size $`q\ge2`$ and put $`N=q^k`$. For any fixed $`c\gt 0`$ and all sufficiently large $`k`$, suppose that the minimum size of an unrestricted circular string attractor for a de Bruijn cycle of order $`k`$ exceeds $`\lceil N/k\rceil`$ by at least $`cN/k^2`$. Then for some bounded positive integer $`d`$ there are $`\Omega_{q,c}(N/k)`$ distinct words of length $`k-d`$ with the following property. For each such word, all $`q^d`$ of its starting positions on the circle lie in an arc of length $`O_{q,c}(k)`$ and, modulo $`k`$, lie in a run of $`d`$ consecutive residues. The intervals from the first start of each word through the end of the long window at its last start can be chosen pairwise disjoint.

Moreover, for any choice of origin, a positive fraction of the blocks of length $`Ak^2`$ in the resulting partition have the following property. Arrange the positions in rows of length $`k`$, allow row-by-row phase adjustments within a given total budget, and add independent random increments at subblock boundaries. With probability close to one, nearly all initial phases still miss several local words after marks have been added at the joins. We use a phase adjustment threshold for each block to bound the normalized gap from above. The proof must also handle short words with occurrences in different blocks, in particular the pairwise conflicts arising from binary words of length $`k-1`$.

Among rotation classes, the proportion attaining the gap above is at most $`\exp(-\Omega_{q,c}(N))`$. Yet for any fixed positive relative tolerance from the true worst-case gap, there are exponentially many near-worst-case cycles whose successor maps differ pairwise on a linear number of distinct words of length $`k`$. We also bound the change in the optimum when several contiguous paths are preserved and the remaining edges are reordered arbitrarily.

## 1. The problem and the results

### 1.1. Quantifiers

Fix an alphabet of size $`q`$, denoted by $`\Sigma`$, and let $`k\ge2`$. Positions are indexed from zero, and intervals are closed on the left and open on the right. The cycle $`C`$ has $`N=q^k`$ positions, with exactly one circular starting position for each word of length $`k`$. For $`0\le d\lt k`$ and a word of length $`k-d`$, say $`u`$, let $`A_u`$ be the set of all its circular starting positions. Counting right extensions gives $`|A_u|=q^d`$.

A set of marks on the circle hits $`u`$ if at least one occurrence contains a mark. A circular string attractor must hit every distinct circular factor of lengths $`1,\ldots,N`$, allowing occurrences to cross the origin. Write $`\gamma_c(C)`$ for the minimum size when the marks can be placed freely. Each window of length $`k`$ must contain a mark, so every longer occurrence also contains one. Each mark belongs to $`k`$ long windows. Write

```math
\begin{gathered}
b=\lceil N/k\rceil,\qquad
g(C)=\frac{k^2}{N}\bigl(\gamma_c(C)-b\bigr),\\
D(q,k)=\max_C\bigl(\gamma_c(C)-b\bigr),\qquad
M_k=\frac{k^2}{N}D(q,k).
\end{gathered}
```

[Theorem 1 of the fixed-alphabet paper](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/23534d3b1e1c92108f5615ded3037130ce2c5085/fixed-alphabet-gap/paper.zh-CN.md) gives $`0\lt \liminf M_k\le\limsup M_k\lt \infty`$. We distinguish three requirements.

* **Attaining the worst-case order of growth** means that $`g(C)\ge c`$ for some $`c\gt 0`$ independent of $`k`$. Up to a change of constants, this is equivalent to attaining at least a fixed positive fraction of the worst-case additive gap.
* **Being within a relative tolerance of the worst case** means that $`g(C)\ge(1-\theta)M_k`$, where $`0\lt \theta\lt 1`$. Requiring $`\theta=o(1)`$ along a sequence amounts to asking that the ratio of the gaps tend to one. Comparing only the total numbers of marks would give $`\gamma_c(C)/(b+D(q,k))\to1`$ for all cycles.
* **Stability under perturbations** requires specifying which local structures are preserved, which rearrangements are allowed and how much the structure or the optimum can change. We also ask whether cycles within a given relative tolerance of the worst case can cluster around a small number of successor permutations.

Starting at $`s`$, read once around the cycle and then read another $`k-1`$ letters. Write $`T_s`$ for the resulting linear word and $`\gamma(T_s)`$ for its linear optimum. We have

```math
\min_s\gamma(T_s)=\gamma_c(C),\qquad
\gamma_c(C)\le\gamma(T_s)\le\gamma_c(C)+1. \qquad\text{(1)}
```

Linear marks project onto the circle. Conversely, place the circular marks in the first $`N`$ positions of the unfolding and mark position $`N-1`$ as well. This preserves all witnesses that extend into the appended suffix. Cutting immediately after a mark saves the extra mark. See [Theorem 1 of the all-cuts paper](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/23534d3b1e1c92108f5615ded3037130ce2c5085/all-cuts/paper.zh-CN.md). Thus the normalized gap at any cut differs from $`g(C)`$ by at most $`k^2/N`$. Throughout the proofs below the circular marks may be placed freely.

### 1.2. Necessary structure of the occurrence positions

Assign consecutive integer coordinates to a segment of starting positions in the forward direction, then reduce these coordinates modulo $`k`$. The choice of coordinates is essential when $`k\nmid N`$. For $`|u|=k-d`$ define

```math
F_d(t)=\{t-d,\ldots,t-1\}\pmod k,\qquad
F(u)=\bigcap_{t\in A_u} F_d(t).
```

Here all starts must belong to the same segment. The set $`F_d(t)`$ consists precisely of the residues of marks for which a grid of step $`k`$ on the integer line misses $`[t,t+k-d)`$. We have $`F(u)\ne\varnothing`$ if and only if all residues of $`A_u`$ lie in a run of $`d`$ consecutive residues.

**Theorem 1 (Pairwise disjoint short arcs).** For every $`c\gt 0`$ there are positive integers $`P,R`$ and a constant $`\delta\gt 0`$ depending only on $`q,c`$ with the following property. For all sufficiently large $`k`$, in every cycle with $`g(C)\ge c`$ one can choose a single $`1\le d\le P`$, which may depend on the cycle, and at least $`\delta N/k`$ distinct words of length $`k-d`$ satisfying both conditions below.

1. All $`q^d`$ starts of each word lie in an arc of at most $`Rk`$ positions, and $`F(u)\ne\varnothing`$.
2. Write $`t_-,t_+`$ for the first and last starts in the arc. The intervals $`[t_-,t_++k)`$ for the chosen words are pairwise disjoint. Consecutive starts of the same word within its arc differ by $`jk+e`$, where $`1\le j\le R+1`$ and $`|e|\le d-1`$.

If instead the unrestricted circular minimum for hitting just the two lengths $`k-1,k`$ is at least $`b+cN/k^2`$, we may specify $`d=1`$.

Each interval has length at least $`k`$, so their number has the largest possible order of growth. In particular, if for every fixed $`P,R`$ one can find only $`o(N/k)`$ such disjoint intervals, then $`g(C)\to0`$. The theorem allows step counts other than $`j=1`$ and makes no claim that the two longest lengths always determine the full attractor problem.

**Comparison with adding marks for each phase.** Given a cover of the long windows by $`b`$ marks, adding one mark per missed word completes an attractor. Thus every such cover misses at least $`\gamma_c(C)-b`$ words. This follows directly from the earlier grid criterion and the method of adding marks. For any origin and any residue $`p`$, mark the positions in $`[0,N)`$ with residue $`p`$. If there are only $`b-1`$ marks, also mark $`N-1`$. The circular gaps are now at most $`k`$. If an occurrence of a missed word crosses the origin, no extra mark was added and the next mark $`N+p`$ comes no later than $`bk+p`$ on the grid extended to the right. Hence at every start of a missed word we have $`p\in F_d(t)`$. This observation constrains only the residues. Theorem 1 simultaneously constrains the actual distances, the length deficit and the number of disjoint intervals. The next theorem also controls phases that can vary within each block.

## 2. Local phase thresholds

### 2.1. Computing the thresholds from the table of starts

Take positive integers $`A,P,R,J`$ and a parameter $`0\lt \zeta\lt 1/4`$. We fix these parameters before letting $`k`$ grow. Starting at any origin, partition the circle into $`m=\lfloor N/(Ak^2)\rfloor`$ successive blocks of length $`Ak^2`$, denoted by $`B`$, and a shorter remainder. Index each block separately from zero and divide it into $`Ak`$ rows of $`k`$ positions each. Group consecutive rows into subblocks of $`R`$ rows each, allowing a shorter final subblock. Write

```math
i(t)=\lfloor t/k\rfloor,\qquad j(t)=\lfloor i(t)/R\rfloor.
```

Include in the local collection only words with $`1\le d\le P`$ for which **all circular starts lie in the same subblock**. These words of length $`k-d`$ form $`\mathcal L_B`$. Write $`j(u)`$ for the subblock index of such a word. Only the starts are constrained. An occurrence may end outside that subblock.

First fix an arbitrary integer sequence $`0=f_0\le\cdots\le f_{Ak-1}`$, called the phase adjustment, and write $`f_*=f_{Ak-1}`$. Each subblock also has an offset $`Z_j`$, with $`Z_0=0`$. The increments $`Z_{j+1}-Z_j`$ are mutually independent and uniform on $`\{0,\ldots,2J-1\}`$. Compute

```math
\begin{aligned}
F_f(u)&=\bigcap_{t\in A_u}\bigl(F_d(t)+f_{i(t)}\bigr),\\
U_B(f,Z)&=\bigcup_{u\in\mathcal L_B}\bigl(F_f(u)+Z_{j(u)}\bigr)\subseteq\mathbb Z_k,\\
p_B(f)&=\Pr_Z\{|U_B(f,Z)|\ge(1-\zeta)k\}.
\end{aligned} \qquad\text{(2)}
```

These sets record only the restrictions imposed by the starts. For initial phase $`x`$, the mark in row $`i`$ has residue $`x-f_i-Z_{\lfloor i/R\rfloor}`$. Section 4 specifies extra marks at the joins that make $`x\notin U_B(f,Z)`$ sufficient to hit $`\mathcal L_B`$. A phase inside the union can still succeed because of the extra marks.

Define the threshold of a block by

```math
h(B)=\min\left(\{2P\}\ \cup
 \left\{\frac{f_*}{Ak}:\ f_*\le 2PAk,\quad p_B(f)\lt 1-\zeta\right\}\right).
\qquad\text{(3)}
```

If $`h(B)\gt t\ge0`$, then for **every** adjustment with $`f_*\le tAk`$, at least a fraction $`1-\zeta`$ of the increment sequences make the union cover at least a fraction $`1-\zeta`$ of the phases. We specify $`f`$ first and then compute the fraction. The favorable event may depend on $`f`$.

The threshold requires no knowledge of a minimum attractor or of any other cycle. For fixed rational tolerances we can enumerate all sequences and compare integers exactly. There are at most $`\binom{(2P+1)Ak}{Ak}`$ phase adjustments and at most $`(2J)^{Ak/R}`$ offset sequences. Both counts are $`\exp(O(k))`$, hence polynomial in the input length $`N`$. For the short-arc count using only $`f=0`$, we can also filter the table of starts directly.

### 2.2. A uniform upper bound and stability

**Theorem 2 (Upper bound via local thresholds).** Given $`0\lt \tau\lt 1`$ and $`0\lt \zeta\lt 1/4`$, take

```math
 A=\lceil 32/\tau\rceil,\qquad J=P^3,\qquad R=\lceil 4AJ/\zeta\rceil,
```

where $`P`$ is a sufficiently large integer depending on $`q,\tau,\zeta`$. Then for all sufficiently large $`k`$, every cycle and every choice of origin satisfy

```math
\boxed{\displaystyle g(C)\le \tau+\frac1m\sum_B h(B).} \qquad\text{(4)}
```

Section 6.2 gives a stronger form that takes account of the actual number of missed words. The total offset never exceeds $`2JAk/R\le\zeta k/2`$. If we require only the words of lengths $`k-1,k`$ to be hit, retain only $`d=1`$ in (2) and keep the cap $`2P`$ in (3). Then (4) holds for the corresponding unrestricted minimum.

**Corollary 3.** For $`0\le t\lt 2P`$, let $`\pi_t`$ be the fraction of blocks with $`h(B)\gt t`$. Then

```math
\pi_t\ge \frac{(g(C)-\tau-t)_+}{2P-t}.
\qquad\text{(5)}
```

In particular, when $`g(C)\ge c`$, taking $`\tau,t\gt 0`$ with $`\tau+t\lt c`$ gives a positive fraction of blocks. If $`g(C)\ge(1-\theta)M_k`$, the average threshold is at least $`M_k-\theta M_k-\tau`$, and the numerator in (5) can be replaced by $`((1-\theta)M_k-\tau-t)_+`$. Both lower bounds hold for every choice of origin. Inequality (5) follows because the average threshold is at most $`t+(2P-t)\pi_t`$.

There are two further deterministic stability conclusions. In any block with $`h(B)\gt t`$, for each adjustment with $`f_*\le tAk`$ and each interval of consecutive residues modulo $`k`$, denoted by $`I`$, we have

```math
\sum_{u\in\mathcal L_B}|F_f(u)\cap I|\ \ge\ |I|-2\zeta k. \qquad\text{(6)}
```

Take an offset sequence $`Z`$ meeting the coverage requirement in (2). From the left end of $`I`$ remove $`\lfloor\zeta k/2\rfloor`$ positions. If the interval is too short, the conclusion is immediate. Every covered position that remains comes from an original phase in $`I`$. Each original phase of a given word contributes only once, and at most $`\zeta k`$ positions are uncovered. This proves (6). The left side counts multiplicities across words, so one cannot simply replace it by the size of the union.

Suppose we delete the records of some words from a block, with the sum of their deficits $`d`$ equal to $`w_B`$. Then for all $`f,Z`$ the union in (2) loses at most $`w_B`$ positions. In any block with $`h(B)\gt t`$ and for every $`f`$ within budget, the probability is still at least $`1-\zeta`$ that at least $`(1-\zeta)k-w_B`$ positions are covered. If the total weight deleted around the circle is $`W`$, then for any $`\xi\gt 0`$ at least $`m\pi_t-W/(\xi k)`$ blocks still have coverage fraction at least $`1-\zeta-\xi`$ with the stated probability. This gives stability of the local evidence itself. Section 7 gives a separate continuity bound for the optima of two actual cycles.

### 2.3. Outline of the proof

In each block with a low threshold, fix an adjustment attaining the minimum in (3). A positive fraction of the offset sequences then leave a linear number of initial phases available. We need to find phases that can be used simultaneously. We first count words within a block by the actual span of their starts to handle the extra restrictions across subblocks. For a word with starts in at least three blocks, a joint probability bound for three phases suffices. When the starts occupy just two blocks, one block must contain at least two starts unless the word is binary of length $`k-1`$. The local repetition count still yields a saving in all other cases.

A binary word of length $`k-1`$ with one start in each of two blocks rules out a pair of phases. Estimating each pair separately and adding marks afterwards can cost $`\Theta(N/k^2)`$ marks. In Section 5 we use the same random offsets to disperse these conflicts and then select phases in rounds, avoiding all such conflicts among the vast majority of blocks. For the few remaining blocks we use a fallback scheme that guarantees a mark in every window of length $`k-P`$. We then add up all the costs.

## 3. Local repetition counts for long words

Sections 3–6 use the parameter relations of Theorem 2. All $`O,o`$ estimates are uniform in the cycle, the origin and the phase adjustments already fixed. Write $`T=\lceil4\log_q k\rceil`$ and take $`k`$ large enough that $`P\lt T\lt k/8`$. The number of words with length deficit $`d\gt T`$ is $`O_q(Nq^{-T})=o(N/k^2)`$, so we can add one mark per such word at the end.

Call a position exceptional if its window of length $`k`$ contains two identical substrings of length $`\lfloor k/4\rfloor`$ with different starting positions. There are at most $`k^2Nq^{-\lfloor k/4\rfloor}`$ exceptional positions on the circle. Once the two starts are fixed, the letters of the later substring are determined from left to right by earlier letters, even when the substrings overlap. A block is exceptional if it or the following $`k`$ positions contain an exceptional position. Call all other blocks regular. The total length of the exceptional blocks is $`o(N/k^a)`$ for every fixed $`a`$.

**Lemma 4 (Repetition count).** Let $`S`$ be a union of intervals of starting positions and $`S^+`$ the union obtained by extending each interval $`k`$ positions to the right. Put $`l=\lceil k/2\rceil`$ and suppose that in $`S^+`$ each word of length $`l`$ has at most $`Q`$ starts. For $`1\le d\le T`$ write $`r_u=|A_u\cap S|`$. Then

```math
\sum_{|u|=k-d}r_u\log r_u\ \le
 \frac{|S^+|\log Q}{\lfloor(k-l)/d\rfloor},\qquad 0\log 0=0. \qquad\text{(7)}
```

If $`S`$ is an interval of length at most $`hk`$ within a regular block, with $`h\ge1`$, the left side is $`O(d(h+1)\log(2h+2))`$. For a union of any $`s`$ blocks it is $`O_A(dsk\log(2sk))`$.

**Proof.** Choose a uniform start in $`S^+`$ and let $`H_j`$ be the entropy of the first $`j`$ letters, using natural logarithms. The windows of length $`k`$ are distinct, so $`H_k-H_l\le\log Q`$. For $`j=l,l+d,\ldots`$ with $`j+d\le k`$, group the starts in $`S`$ by their words of length $`k-d`$ and shift every group $`k-d-j`$ positions to the right. The groups remain disjoint and lie in $`S^+`$. Within each group the first $`j`$ letters agree and the following $`d`$ letters form pairwise distinct strings. These $`d`$ letters are exactly the last $`d`$ letters of the original long windows.

After conditioning on the first $`j`$ letters, condition also on the group index, assigning all ungrouped positions to one extra group. Conditioning can only decrease entropy or leave it unchanged, as also follows from the concavity of $`-x\log x`$. Thus the conditional entropy of the next $`d`$ letters, $`H_{j+d}-H_j`$, is at least $`\sum_u r_u\log r_u/|S^+|`$. Summing over the nonoverlapping increments proves (7).

In the regular-block case, two starts in $`S^+`$ of the same word of length $`l`$ must be more than $`k/8`$ apart, since otherwise the earlier position would be exceptional. Thus $`Q\le1+8(h+1)`$. For a union of arbitrary blocks we can simply take $`Q=|S^+|\le s(Ak^2+k)`$. $`\square`$

**Corollary 5.** In a regular block $`B`$ consider a collection of words of length $`k-d`$ with $`1\le d\le T`$. Suppose that for each word we designate at least $`\max(2,q^d/2)`$ starts whose first and last positions differ by at most $`hk`$, where $`1\le h\le 2Ak`$ is an integer. Then the number of distinct words in the collection is at most

```math
 C_A\,d k q^{-d}\log(2h+2). \qquad\text{(8)}
```

Here and below $`C_A`$ can be taken to depend only on $`A`$. Divide $`B`$ into pieces of $`hk`$ positions and apply (7) to each piece together with the next, truncating at the boundary. All designated starts of each word lie in at least one such union. Each word contributes at least $`(q^d/2)\log 2`$, and there are at most $`Ak/h+1`$ unions. This gives (8).

**Derivation of Theorem 1 from Theorem 2.** Take $`\zeta=1/8`$, then choose $`\tau,t\gt 0`$ satisfying $`\tau\lt 1`$ and $`\tau+t\lt c`$. Take $`P`$ large enough that $`2P\gt c`$. By (5), a positive fraction of regular blocks have $`h(B)\gt t`$. In each such block take $`f=0`$. By (2), at least $`(1-\zeta)k/P`$ words satisfy $`F(u)\ne\varnothing`$, with all starts of each word in the same subblock. This gives $`\Omega_{q,c}(N/k)`$ distinct words around the circle. Choose a deficit $`d`$ occurring most frequently.

By Lemma 4, each selected subblock contains only $`O_{P,R}(1)`$ such words. Take one per subblock and remove witnesses that are too close in circular order. More precisely, each interval $`[t_-,t_++k)`$ can intersect only those intervals whose subblocks of starts are within $`2(R+1)k`$ of its own. There are only boundedly many such subblocks, since only the last subblock of each block can have fewer than $`Rk`$ positions and $`Ak^2`$ is much larger than $`Rk`$. Repeatedly keep one interval and discard all those intersecting it. This leaves $`\Omega_{q,c}(N/k)`$ intervals. By $`F(u)\ne\varnothing`$, the difference between consecutive starts modulo $`k`$ has a representative with $`|e|\le d-1`$. In a regular block the distance exceeds $`k/8`$, ruling out $`j=0`$. When we check only the two longest lengths, (2) itself uses only $`d=1`$. This proves the implication.

## 4. Extra marks between rows and occurrences within a block

### 4.1. Placing marks for a given initial phase

Fix a block $`B`$ and $`f,Z`$, and write $`a_i=f_i+Z_{\lfloor i/R\rfloor}`$. Given $`x\in\mathbb Z_k`$, put a mark in row $`i`$ at column $`p_i=(x-a_i)\bmod k`$, using the representatives $`0,\ldots,k-1`$. If $`p_{i+1}\gt p_i`$, add a mark between the two row marks at distance $`k`$ from the earlier one. Also mark the last position of the block. Since $`a_i`$ is nondecreasing, the number of times a wraparound causes $`p_i`$ to increase is at most $`1+a_{Ak-1}/k`$, even when a single increment spans several full turns. Thus the total number of marks is at most

```math
 Ak+\frac{f_*}{k}+\frac{\zeta}{2}+2. \qquad\text{(9)}
```

From any position $`t`$ in a row, the distance to the first mark at or to its right is at most $`(p_{i(t)}-t)\bmod k`$. For a start beyond its row mark this is guaranteed by the mark in the next row or by the extra mark, and in the last row by the mark at the end of the block. Hence all long windows starting in the block contain a mark, and an occurrence of length $`k-d`$ can miss the marks only if

```math
 x\in F_d(t)+a_{i(t)}. \qquad\text{(10)}
```

**Fallback scheme.** Take $`f_i=Pi`$. For sufficiently large $`k`$, consecutive increments lie in $`[P,P+2J]`$ and are less than $`k`$. At a wraparound, that is, when $`p_{i+1}\gt p_i`$, retain the extra mark at distance $`k`$ from the preceding row mark and add another at distance $`k-P`$ from that same row mark. This splits the original gap $`2k-(a_{i+1}-a_i)`$ into three gaps of lengths $`k-P,P,k-(a_{i+1}-a_i)`$, all at most $`k-P`$. Without a wraparound the gap is already at most $`k-P`$. In the last row, in addition to the final mark of the block, mark the position $`P`$ places before it. If the mark in the first row is at column $`k-P`$ or later, also mark column $`k-P-1`$ in that row. The first mark is now at distance at most $`k-P-1`$ from the beginning of the block, the last position is marked, and every window of length $`k-P`$ starting in the block contains a mark. Since we retain all marks used in (9), condition (10) still holds for all $`d`$. There are at most $`1+PA+\zeta/2`$ wraparounds and at most three additional marks in the first and last rows together, for a total of at most $`Ak+2PA+\zeta+5`$ marks.

### 4.2. Additional restrictions across subblocks

Among words with all circular starts in $`B`$ and $`1\le d\le T`$, call those outside $`\mathcal L_B`$ the *remaining words* of the block. Put

```math
 E_B(f,Z)=\sum_{u\ \text{is a remaining word in this block}}
 \left|\bigcap_{t\in A_u}(F_d(t)+a_{i(t)})\right|.
```

In the version for the two longest lengths, here and below we count only the short words required in that version. By (10), deleting all these intersections costs at most $`E_B`$ phases. If $`x`$ is independently uniform, at most $`E_B/k`$ extra marks are needed on average for these words.

**Lemma 6 (Offset estimate).** In a regular block, for every $`f`$ fixed in advance,

```math
 \frac{\mathbb E_Z E_B(f,Z)}{k}
 \le C_{A,q}\log(2R+2)
 \left(\frac1J+\sum_{d\gt P} d^2q^{-d}\right).
 \qquad\text{(11)}
```

The constant is independent of $`P,R,J`$. For the parameters of Theorem 2, the right side tends to zero as $`P`$ grows.

**Proof.** The offset difference across $`s\ge1`$ subblock boundaries is a sum of $`s`$ uniform increments. Write each increment as $`Y+JX`$, where $`Y`$ is uniform on $`0,\ldots,J-1`$ and $`X`$ is a fair binary variable, all variables being independent. The sum $`\sum Y`$ is uniform modulo $`J`$. Given all the $`Y`$ variables, the largest point probability of $`\sum X`$ is $`O(1/\sqrt{s})`$. This last estimate follows from the central binomial coefficient. For even $`s=2n`$ the probability is $`\prod_{j=1}^n(1-1/(2j))\le(n+1)^{-1/2}`$, and for odd values one more convolution suffices. Thus the probability of any integer value of the offset difference is at most $`C/(J\sqrt{s})`$. Since the total offset is less than $`k`$, the bound still holds after reduction modulo $`k`$.

A remaining word with all its starts in a single subblock must have $`d\gt P`$. Taking $`h=R`$ in (8) and counting at most $`d`$ per word gives the tail sum in (11). Otherwise, take the first and last starts and let $`s`$ be the difference of their subblock indices. The expected size of the intersection for these two starts is at most $`Cd^2/(J\sqrt{s})`$, because each end gives $`d`$ residues and each pair specifies one offset difference. The fixed phase adjustment only changes which value is specified. Group the words according to $`2^r\le s\lt 2^{r+1}`$. All their starts have span at most $`(2^{r+1}+1)Rk`$. We can use (8) with $`h=\min(Ak,(2^{r+1}+1)R)`$. The total contribution divided by $`k`$ is at most

```math
 \frac{C_A'}{J}\sum_{d\ge1}d^3q^{-d}
 \sum_{r\ge0}2^{-r/2}\bigl(\log(2R+2)+r\bigr).
```

The two sums give the required bound. $`\square`$

### 4.3. Which candidates to keep in each block

Fix $`A,\zeta`$ and take $`P`$ large enough that the right side of (11) is less than $`\zeta^2/16`$. In a regular block with $`h(B)\lt 2P`$, take a minimizer $`f`$ in (3). With probability greater than $`\zeta`$ we have $`|U_B(f,Z)|\lt (1-\zeta)k`$, and with probability at most $`\zeta/4`$ we have $`E_B\gt \zeta k/4`$. Hence for a positive fraction of the offset sequences, at least $`\zeta k/2`$ candidate phases remain after deleting the union in (2) and the intersections for all the remaining words. Each candidate is guaranteed to hit every required short word with all its starts in this block, for $`1\le d\le T`$. In Section 5 we impose one more condition with failure probability $`o(1)`$ before fixing the offsets.

For each regular block prepare a separate choice of fallback offsets, which may differ from those above. Take $`f_i=Pi`$. By (11) some offsets give $`E_B/k\le\zeta^2/16`$. Choose the initial fallback phase independently and uniformly. For $`d\le P`$ the fallback scheme already guarantees that every occurrence contains a mark. Thus in a fallback block, words with all their starts in that block require at most $`\zeta^2/16`$ further marks on average, still restricting to $`d\le T`$.

## 5. Pairwise conflicts between blocks

In this section we select phases only for regular blocks with $`h(B)\lt 2P`$, which we call eligible blocks. If $`q=2`$, for each word of length $`k-1`$ whose two starts lie in different eligible blocks, put an edge between the two blocks and record both starts, allowing parallel edges. This gives a multigraph $`G`$. For $`q\gt 2`$ use the graph with no edges. A part will mean the set of candidates from one eligible block, and a vertex will mean one candidate phase.

Once the offsets have been fixed in all blocks, each edge of $`G`$ specifies a phase at each end, namely the unique value given by (10) for $`d=1`$. Join the corresponding vertices, ignoring the edge if either phase is absent from the candidates, and merge parallel edges. Write $`\Gamma`$ for the resulting simple graph. It has no edges within parts. If the selected vertices are pairwise nonadjacent, no pair of blocks selected in this way can miss both occurrences of the word joining them. Each phase corresponds to only one possible start per row, so the maximum degree of $`\Gamma`$ is at most $`Ak`$.

### 5.1. Dispersing the conflicts

Write $`N_\Gamma(v)`$ for the neighborhood of a vertex $`v`$ and $`L`$ for the adjacency matrix of $`\Gamma`$. Both asymptotic estimates below must hold uniformly over all parts and vertices.

**Lemma 7.** We can fix offsets as required in Section 4.3 for all eligible blocks simultaneously, retaining at least $`\zeta k/2`$ candidates per part, so that

```math
\max_{v,B}|N_\Gamma(v)\cap B|=o(k),\qquad
\max_v\sum_y |N_\Gamma(y)\cap N_\Gamma(v)|^2=o(k^3).
\qquad\text{(12)}
```

In the first estimate, $`B`$ denotes any part. The left side of the second estimate equals $`\max_v (L^4)_{vv}`$.

**Proof.** In $`G`$, any $`s`$ blocks span at most $`O_A(sk\log(2sk))`$ edges, by applying (7) to their union with $`d=1`$. Every block in $`G`$ has degree at most $`Ak^2`$. For each block as center, take the multigraph induced by the blocks at graph distance at most two from the center. It contains at most $`O_A(k^4)`$ blocks. Every nonempty subset of blocks in this subgraph has average internal degree $`O_A(k\log k)`$. Repeatedly remove a block of minimum current internal degree and orient its edges to the blocks still present outwards from the removed block. This gives each such local graph a predetermined orientation of maximum outdegree $`O_A(k\log k)`$. The orientations of different local graphs need not agree.

Now consider just one block $`B`$ and form the following groups of starts.

* For each neighboring block, list the starts in $`B`$ of all edges joining it to that neighbor.
* For each of the above local graphs containing $`B`$, list the starts of all edges directed out of $`B`$ in that graph.

Each group has $`O_A(k\log k)`$ starts. For the first type this follows from the bound on edges spanned by two blocks. Each block belongs to at most $`O_A(k^4)`$ local graphs, so there are only $`O_A(k^4)`$ groups. These groups are determined before the offsets are chosen.

Fix a group and a phase $`x`$. Let $`Y`$ count the starts in the group satisfying $`x=t-1+a_{i(t)}\pmod k`$. If $`Y\ge k^{9/10}`$, there is at most one such start per row, so we can form at least $`c_r k^{9r/10}`$ tuples in increasing order of row index, with successive row indices differing by at least $`\lceil\sqrt{k}\rceil`$. These are $`r`$-tuples with $`r=100`$. Indeed, each choice rules out only $`O(\sqrt{k})`$ rows, and we divide by $`r!`$ at the end.

Conversely, for any fixed tuple with these separations, expose the offsets successively from left to right. The first equality holds with probability at most one. Each subsequent step crosses at least $`\sqrt{k}/(2R)`$ new boundaries. By the point probability bound in the proof of Lemma 6, conditional on all increments exposed so far, the probability that the next start satisfies the equality is at most $`O_{R,J}(k^{-1/4})`$. Hence

```math
 \Pr\{Y\ge k^{9/10}\}
 \le \frac{(C_A k\log k)^r(C_{R,J}k^{-1/4})^{r-1}}{c_r k^{9r/10}}
 =o(k^{-6}).
```

Taking a union bound over all groups of this block and all $`k`$ phases gives failure probability $`o(1)`$. Intersecting the success event with the event of probability bounded away from zero of Section 4.3 lets us fix the offsets separately in each block. This avoids taking a union bound over exponentially many blocks.

Groups of the first type give the first estimate in (12). To prove the second, fix a vertex $`v`$ and retain only the parts in the local graph centered at its block. All two-step walks from $`v`$ remain in this graph. Orient the restricted simple graph using the groups of the second type. For merged parallel edges choose any one of their directions. Write $`U`$ for the directed adjacency matrix. Each row sum is at most $`k^{9/10}`$ and each column sum at most $`Ak`$. Applying Cauchy–Schwarz row by row gives $`\|U z\|_2^2\le k^{9/10}Ak\|z\|_2^2`$. Hence the local undirected adjacency matrix $`L_0=U+U^\mathsf T`$ satisfies $`\|L_0\|_2=o(k)`$. With $`e_v`$ the coordinate unit vector, we obtain

```math
 \|L^2e_v\|_2^2=\|L_0^2e_v\|_2^2
 \le \|L_0\|_2^2\,\|L_0 e_v\|_2^2=o(k^2)\,O(k).
```

This proves (12). $`\square`$

### 5.2. Selection in rounds

**Lemma 8 (Partial independent transversal).** Let a simple graph have $`n`$ parts and no edges within parts, with between $`a k`$ and $`k`$ vertices in each part and maximum degree at most $`Bk`$, where $`0\lt a\le1`$ and $`B\gt 0`$ are fixed. Suppose (12) holds. For any fixed $`\eta\gt 0`$ and all sufficiently large $`k`$, there is a random selection procedure with the following three properties.

1. At most one vertex is selected from each part, and the selected vertices are pairwise nonadjacent.
2. The expected number of unselected parts is at most $`\eta n`$.
3. For any $`r\le3`$ distinct parts and prescribed subsets $`I_1,\ldots,I_r`$ of their respective vertex sets, the probability that all these parts have a selected vertex in their prescribed subset is at most $`C_{a,B,\eta}\prod_j(|I_j|/k)`$.

**Proof.** If $`n=0`$ there is nothing to select. Put $`K=B/a`$. Choose a sufficiently small fixed $`0\lt p\lt 1/2`$ such that $`Kp\lt \min(1/2,\eta/4)`$, and put $`\rho=1-Kp`$. Fix the number of rounds $`s`$ so that $`(1-p)^s\lt \eta/4`$. At the beginning of round $`i`$, each part of the remaining graph has at least $`a_i k`$ vertices and the maximum degree is at most $`B_i k`$, where

```math
 a_0=a,\quad B_0=B,\qquad
 a_{i+1}=\rho(1-p/4)a_i,\qquad B_{i+1}=\rho(1-p/2)B_i.
```

We have $`B_i/a_i\le K`$. The parameters are independent of $`k,n`$. Deleting vertices can only decrease both counts in (12). In what follows we condition on the entire history up to the beginning of the round.

Activate each part independently with probability $`p`$. Each active part nominates one of its vertices uniformly at random. If the nominee is adjacent to another nominee, the part is abandoned. Otherwise its nominee is selected. All active parts leave the process. For a given nominee the conditional probability of a conflict is at most $`p B_i/a_i\le Kp`$. To prevent conflicts in later rounds, delete all neighbors of all nominees, including the neighbors of nominees from abandoned parts.

For each vertex $`x`$, temporarily disregard whether its part leaves the process. The probability that it has no nominated neighbor is $`r_x\ge\rho`$. For vertices with no nominated neighbor, use a coin with retention probability $`\rho/r_x`$, independently across vertices and independently of the nominations. Let $`T_x`$ indicate that both tests are passed, and let $`S_x`$ require in addition that the part itself is inactive. Since there are no edges within parts, $`T_x`$ is independent of activation of its own part. Thus

```math
 \mathbb E T_x=\rho,\qquad \mathbb E S_x=(1-p)\rho.
```

Uniformly over parts $`V`$ and vertices $`v`$, we have

```math
 \operatorname{Var}\sum_{x\in V} T_x=o(k^2),\qquad
 \operatorname{Var}\sum_{x\in N_\Gamma(v)}S_x=o(k^2). \qquad\text{(13)}
```

Here $`\Gamma`$ denotes the remaining graph for this round. To see these bounds, regard the outcome of the trial in each part as either inactivity or the nomination of a particular vertex. An indicator takes the value one if the outcomes in all parts avoid the corresponding forbidden sets and the vertex passes its coin test. For two distinct vertices the covariance is at most the sum, over parts, of the probabilities of outcomes forbidden by both vertices. Indeed, in each part the probability of avoiding both forbidden sets is at most the product of the individual avoidance probabilities plus the probability of an outcome forbidden by both. Replace the factors in the product one at a time. The independent coins only multiply the difference by a factor at most one.

For $`T_x,T_z`$, the outcomes forbidden by both come from common neighbors, each contributing at most $`p/(a_i k)`$. Put $`D_0=\max_{v,V}|N_\Gamma(v)\cap V|=o(k)`$. Summing the number of common neighbors over ordered pairs of vertices in the same part gives
$`\sum_y |N_\Gamma(y)\cap V|^2\le D_0 |V|B_i k=o(k^3)`$.
Including the diagonal terms gives the first estimate.

For $`S_x,S_z`$ in a neighborhood, at most $`D_0 B_i k=o(k^2)`$ ordered pairs lie in the same part. Use the bound one for each. For vertices in different parts, in addition to the common neighbors, the prohibition on activating one vertex's own part may also forbid the nomination of a neighbor of the other vertex. The extra contribution per pair is at most $`2D_0p/(a_i k)=o(1)`$. The second estimate in (12) bounds the sum of the common-neighbor counts over ordered pairs in the neighborhood by $`o(k^3)`$. This gives the second variance estimate.

**Cleaning up the remaining graph.** In each part that has yet to leave, first retain only vertices with $`S_x=1`$. The next two tests use the indicators $`T_x,S_x`$ already computed in this round and the neighborhoods before cleanup. Abandon an entire remaining part if $`\sum_{x\in V}T_x\lt \rho(1-p/8)a_i k`$. Delete a vertex if $`\sum_{x\in N_\Gamma(v)}S_x\gt B_{i+1}k`$. The expectation of the first sum is at least $`\rho a_i k`$ and that of the second is at most $`(1-p)\rho B_i k`$. By (13) and Chebyshev's inequality, the first operation abandons $`o(n)`$ parts in expectation, and the second flags $`o(nk)`$ vertices for deletion in expectation. Also abandon any part that loses more than $`\rho p a_i k/8`$ vertices to the second operation in this round. The expected number of such parts is again only $`o(n)`$. The surviving parts and vertices satisfy both bounds for the next round.

At the beginning of round $`i`$ the expected number of parts is at most $`n(1-p)^i`$. Hence the expected total number abandoned because of conflicts is at most $`\sum_{i\ge0}n(1-p)^i Kp^2=Kpn`$. Adding the $`o(n)`$ parts lost in expectation during the fixed number of cleanup steps and the expected number left at the end gives the second property. Finally, specify the nomination rounds for the parts in question. Conditional on the history at the beginning of each round, the probability that all the relevant nominations in this round fall in the prescribed sets is at most the product of the corresponding $`|I_j|/(a_i k)`$. A part that has already left cannot nominate again. Condition successively on the rounds and take a union bound over at most $`s^r`$ assignments of rounds to obtain the third property. This estimate uses only the fact that selection requires prior nomination. $`\square`$

## 6. Combining the covers and bounding the cost

**Proof of Theorem 2.** First fix $`q,\tau,\zeta`$ and $`A`$, then set $`J=P^3`$ and $`R=\lceil4AJ/\zeta\rceil`$. Take $`P`$ large enough to meet the requirements of Section 4.3, and finally take $`k`$ sufficiently large. Mark every position in the exceptional blocks and the remainder, at total cost $`o(N/k^2)`$. Proceed as follows in the other blocks.

* Use the fallback scheme in each regular block with $`h(B)=2P`$.
* For the eligible blocks, fix the candidates by Lemma 7, then apply Lemma 8 with $`a=\zeta/2`$, degree bound $`Ak`$ and $`\eta=\tau/(8P)`$. Use (9) for selected blocks and the fallback scheme for unselected blocks.
* After all these selections are complete, choose an initial phase independently and uniformly for each fallback block. For words missed within a block, add marks as in Section 4.3. We may ignore these extra marks when estimating misses across blocks.

First consider $`1\le d\le T`$. If a word has a start in a region where every position is marked, it is already hit. Among the other words, those whose starts all lie in one block have been handled by the steps above. For a word with starts in several blocks, specify one occurrence in each of any $`r\le3`$ distinct regular blocks fixed in advance. The probability that all the specified occurrences miss the marks is at most

```math
 C\,(d/k)^r . \qquad\text{(14)}
```

Indeed, in each block and under either scheme, (10) gives at most $`d`$ possible phases for a miss. Split into at most $`2^r`$ cases according to the schemes ultimately used in these blocks. For every block designated to use the fallback scheme, condition on the entire selection procedure and include a factor $`d/k`$. To bound the probability for the other blocks, apply the third property of Lemma 8 and drop the requirement that the designated fallback blocks actually use that scheme. This order of conditioning avoids assuming independence among the blocks retained by the procedure.

If a word has starts in at least three blocks, choose one occurrence in each of three blocks. By (14), the total expected number of marks needed when adding one per missed word of this kind is at most

```math
 O\left(\frac{N}{k^3}\sum_{d=1}^T d^3 q^{-d}\right)=o(N/k^2).
```

If the starts occupy exactly two blocks and $`q^d\ge3`$, assign the word to a block with at least as many starts as the other. This block has at least $`\max(2,q^d/2)`$ starts. Apply (8) with $`h=Ak`$ and then (14) with $`r=2`$ to bound the total expectation by

```math
 O\left(m\sum_{d=1}^T dkq^{-d}\log(2Ak+2)\,\frac{d^2}{k^2}\right)=o(m).
```

Finally, $`q^d=2`$ is the binary case with $`d=1`$. If either block uses the fallback scheme, the word is hit. If both blocks are selected, missing both occurrences would contradict the independence of the selected set in $`\Gamma`$. No extra marks are needed in this case.

**Total cost.** Each full regular block has a base cost of $`Ak`$, for a sum of at most $`N/k`$. In a selected block the excess over the base cost is at most $`Ah(B)+\zeta/2+2`$. In a fallback block it is at most $`2PA+\zeta+5`$, with at most $`\zeta^2/16`$ further marks in expectation for words within the block. Thus charging $`Ah(B)+6`$ per block covers these additional costs, except that an eligible block switching to the fallback scheme incurs an extra charge of at most $`2PA`$. At most $`\eta m`$ blocks make this switch in expectation. After adding marks for words missed across blocks, marking the designated regions in full and adding one mark per word with $`d\gt T`$, we hit all words. Every occurrence longer than $`k`$ contains a long window and is therefore hit. Some feasible solution costs at most the expectation. Using $`mAk^2\le N`$, we obtain

```math
 g(C)\le \frac1m\sum_B h(B)+\frac6A+2P\eta+o(1).
```

Since $`6/A+2P\eta\lt \tau`$, this proves (4). The same proof works for the two longest lengths alone by omitting all other words from the unions and the counts of extra marks. $`\square`$

### 6.1. A simpler bound using only the number of disjoint intervals

Let $`W_{P,R}(C)`$ be the maximum number of intervals satisfying the two structural conditions in Theorem 1, with the same $`d\le P`$ throughout the family. For fixed $`d`$, enumerate the admissible arcs by trying each start of each word as its first start. Fix one arc to be included and select the rest greedily in the complementary interval, always taking an arc that ends earliest. Exchanging the first arc to finish in an optimal solution for the earliest-finishing candidate leaves all subsequent arcs available, proving correctness. Try all choices of the first arc and of $`d`$, taking zero if no arc is available. Any two candidates for the same word intersect.

**Corollary 9 (Short-arc counts under edits).** For every $`\omega\gt 0`$ there exist, depending only on $`q,\omega`$, constants $`P,R,C_0`$ such that for all sufficiently large $`k`$ and every cycle,

```math
 g(C)\le\omega+C_0\frac{k W_{P,R}(C)}N. \qquad\text{(15)}
```

Suppose we split the cycle at $`r`$ cuts, rearrange the pieces while preserving their internal directions and then replace $`s`$ letters. If the result $`C'`$ is again a de Bruijn cycle with the same parameters, then

```math
 |W_{P,R}(C)-W_{P,R}(C')|\le r+s. \qquad\text{(16)}
```

**Proof.** Take $`\tau\lt \min(1,\omega/2)`$ and $`\zeta=1/8`$ in (4). Suppose $`n_+`$ regular blocks satisfy $`h(B)\gt 0`$. Section 3 first yields at least $`(1-\zeta)k/P`$ words from each such block. Choosing a common deficit $`d`$ and removing intersecting intervals gives $`W_{P,R}\ge c_0 k n_+`$ for some fixed $`c_0\gt 0`$. The average threshold is at most $`2P(n_+/m+o(1))`$. Substitution gives (15).

Take a maximum family of disjoint intervals. Only intervals cut in their interior or containing a replaced position can be damaged, at most $`r+s`$ in all. In an intact interval all $`q^d`$ occurrences of the original word survive, so there can be no occurrence elsewhere. The relative distances and residue conditions are unchanged. In the reverse direction, first undo the replacements and then restore the original pieces at the joins. Again, only the two endpoint cycles need to be de Bruijn cycles. $`\square`$

By (16), $`o(N/k)`$ such operations preserve a positive fraction of the disjoint witnesses. This only concerns the survival of witnesses. The response of the optimum also depends on occurrences outside the witnesses.

### 6.2. How many words must still be missed after adding marks at the joins?

The union in (2) can be computed from residues alone. To distinguish which restrictions remain effective after marks are added at the joins, we give the following strengthening.

For any $`f,Z,x`$, place marks exactly as in the ordinary scheme of Section 4.1, including the extra marks at wraparounds and the last position of the block. Let $`L_B(f,Z,x)`$ count the distinct words of $`\mathcal L_B`$ that are actually missed. This count requires only the starts and word lengths in the block, since any occurrence crossing its right boundary contains the final mark. For a nonnegative integer $`l`$, put

```math
 \begin{aligned}
 p_B^{[l]}(f)
 &=\Pr_Z\bigl\{\#\{x\in\mathbb Z_k:L_B(f,Z,x)\gt l\}\ge(1-\zeta)k\bigr\},\\
 \widehat h(B)
 &=\min\left(\{2P\}\cup
  \left\{\frac{f_*/k+l}{A}:\ f_*/k+l\le 2PA,\quad p_B^{[l]}(f)\lt 1-\zeta\right\}\right).
 \end{aligned}
```

**Stronger form of Theorem 2.** In (4) and (5) we may replace $`h`$ throughout by $`\widehat h`$, computing the fraction of blocks in (5) with the new threshold as well. By (10), an actual miss forces $`x`$ into the union in (2). Taking $`l=0`$ therefore gives $`\widehat h(B)\le h(B)`$. Computing the new threshold requires only trying at most $`2PA+1`$ additional mark budgets and scanning the starts for each $`x`$.

**Proof.** Take all regular blocks with $`\widehat h(B)\lt 2P`$ as the new eligible blocks and rebuild the multigraph $`G`$ of Section 5 accordingly. In each eligible block fix a minimizing pair $`f,l`$. With probability greater than $`\zeta`$, more than $`\zeta k`$ initial phases each actually miss at most $`l`$ local words, meaning words in $`\mathcal L_B`$. Use these phases in place of the phases outside the union in Section 4.3. Still delete all the intersections for the remaining words of the block. Lemmas 6 and 7 again leave at least $`\zeta k/2`$ candidates. After selection in rounds, at most $`l`$ additional marks per selected block suffice to hit the missed local words. Combining this budget with the term $`f_*/k`$ from the ordinary scheme gives a total charge of $`A\widehat h(B)`$. The extra marks preserve the necessity of (10), so the estimates across blocks are unchanged. Fallback blocks independently use the original fallback scheme. The necessary budget is already included for blocks with $`\widehat h(B)=2P`$, and we may still charge an additional $`2PA`$ for other blocks switched to the fallback scheme. Each term in the total cost estimate of Section 6 remains valid. $`\square`$

Thus if $`\widehat h(B)\gt t\ge0`$, for each adjustment with $`f_*\le tAk`$ take $`l=\lfloor At-f_*/k\rfloor`$. With probability at least $`1-\zeta`$, at least $`(1-\zeta)k`$ initial phases each actually miss at least $`l+1`$ local words. We can also strengthen (6) by replacing its right side with $`(l+1)(|I|-2\zeta k)`$, because each such phase receives contributions from at least $`l+1`$ distinct words before the offsets are removed. For each fixed choice of $`f,Z`$, deleting word records of total weight $`w_B`$ changes the number of missed words for at most $`w_B`$ phases. The set of affected phases may depend on $`f,Z`$.

For example, fix $`c\gt 0`$ and suppose $`g(C)\ge c`$. Take $`t=c/2`$, $`\tau\lt \min(1,c/4)`$ and $`2P\gt c`$. For any origin there are at least $`(c/2-\tau)m/(2P-c/2)`$ blocks in which the following holds for every adjustment with $`f_*\le cAk/4`$. With probability at least $`1-\zeta`$, at least $`(1-\zeta)k`$ initial phases each actually miss at least $`\lfloor cA/4\rfloor+1`$ local words. Count the missed words after the ordinary scheme has added marks at wraparounds and at the end of the block, checking all occurrences of each word. One further mark may hit several missed words at once, so this count alone cannot serve as a lower bound on the unrestricted minimum.

## 7. How the optimum changes when contiguous paths are preserved

### 7.1. Reordering a subset of the edges

Regard a word of length $`k`$ as a directed edge from its prefix of length $`k-1`$ to its suffix of length $`k-1`$. A cycle gives a cyclic ordering of all the edges. Conversely, outputting the first letter of the edge at each step of such an Euler tour gives a de Bruijn cycle, since consecutive edges overlap in $`k-1`$ letters. Every occurrence of length at most $`k`$ is given by the corresponding prefix of its starting edge. Here a path means a contiguous sequence of directed edges, with repeated vertices allowed.

**Theorem 10 (Stability under reordering).** Suppose two cycles $`C,C'`$ share $`t\ge1`$ edge-disjoint paths, each contiguous in both cycles. The paths may occur in different orders. Suppose they preserve $`N-M`$ edges in all. Put $`\rho=M/N`$ and write

```math
 B_q=2\log_q\frac5{1-q^{-1/2}},\qquad H_q(V)=\sum_{v\gt V}v^2q^{-v}.
```

For any positive integer $`V`$, provided $`k\ge4V+2B_q`$ and $`k`$ is sufficiently large, we have

```math
 |g(C)-g(C')|\le
 \frac{3tk^2}{N}+2(2V+B_q)\rho+24H_q(V). \qquad\text{(17)}
```

Thus for fixed $`0\lt \alpha\le1`$, when $`\rho\le\alpha`$ the right side may be taken to be $`3tk^2/N+O_q(\alpha\log(e/\alpha))`$. If $`\rho=o(1)`$ and $`t=o(N/k^2)`$, then $`|g(C)-g(C')|=o(1)`$. These conclusions also control changes in the relative shortfall from the true worst case, since $`M_k`$ is bounded below by a fixed positive constant.

**Proof.** In $`C'`$ take a minimum circular attractor $`P'`$. We have $`|P'|\le3N/k`$, as one can place $`\lceil N/\lceil k/2\rceil\rceil`$ marks with gaps at most $`\lceil k/2\rceil`$ and add one mark for each shorter word. The set $`E`$ of edges outside the preserved paths is the same on both sides and occupies at most $`t`$ segments on either side. Transfer the marks of $`P'`$ on the common paths to $`C`$ according to the edges carrying them. Also mark the end of each common path and of each nonempty $`E`$ segment. In $`C'`$ the $`E`$ segments together can accommodate at least $`M/k-t`$ disjoint long windows, whose marks have been discarded. Thus the number of marks so far is at most

```math
 |P'|-M/k+3t. \qquad\text{(18)}
```

Any occurrence starting in a segment and extending past its end contains the final mark. Witnesses internal to common paths survive. Hence for each word of length $`k-v`$ still to be hit, say $`u`$ with $`1\le v\lt k`$, the number of occurrences starting with an edge in $`E`$, denoted by $`m(u)`$, is the same on both sides and is at least one. In $`C`$ each such occurrence lies entirely within an $`E`$ segment. All occurrences of this word starting on common paths in $`C'`$ miss the marks, since otherwise the same starting edge in $`C`$ would give a witness through a transferred mark or a final mark.

For each word still to be hit with $`v\le V`$, fix one occurrence in $`E`$. Do the same for each word with $`v\gt V`$ and $`m(u)\lt q^v/2`$. For each word of the latter kind, more than $`q^v/2`$ starts on common paths in $`C'`$ give occurrences that miss the marks. For fixed $`v`$, at most $`v|P'|`$ starts give misses, since extending any missed occurrence to the right to form a window of length $`k`$ puts a mark in the $`v`$ appended positions. Thus for the intervals chosen for the latter kind of word the sum of the length deficits $`v`$ is at most

```math
 \Delta=2|P'|H_q(V).
```

For each other word still to be hit, choose independently and uniformly among its $`m(u)\ge q^v/2`$ occurrences in $`E`$. The probability of choosing any particular interval is at most $`2q^{-v}`$.

If $`M=0`$, (18) suffices. Otherwise concatenate the segments of $`C`$ belonging to $`E`$ into a line of length $`M`$. Add all windows of length $`k`$ on this line, allowing extra long-window constraints across the joins. Scan these together with the intervals chosen above in nondecreasing order of right endpoint, marking the rightmost position of each interval that has yet to be hit. Denote the marked positions by $`y_i`$ and put $`y_0=-1`$ and $`u_i=k-(y_i-y_{i-1})`$. The presence of all long windows bounds the gaps by $`k`$. The interval triggering a mark starts after the previous mark, so $`0\le u_i\le v`$, where $`v`$ is the length deficit of the triggering interval.

We now apply the prefix count from [Section 2 of the fixed-alphabet paper](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/23534d3b1e1c92108f5615ded3037130ce2c5085/fixed-alphabet-gap/paper.zh-CN.md) to a mixture of deterministic and random intervals. Specifying the first $`a`$ values of $`u_i`$ determines the endpoints. Let $`I`$ be the set of indices triggered by random intervals. The sum of $`u_i`$ over the other indices is at most $`Va+\Delta`$, since each deterministic interval can trigger a mark only once. For a random step, the right endpoint and length determine the interval, and summing over lengths gives weight at most $`\sum_{v\ge u_i}2q^{-v}\le4q^{-u_i}`$. If two random steps require different occurrences of the same word, their joint probability is zero because we sample only one occurrence per word. Otherwise we use independence across words. The probability of the specified prefix is therefore at most

```math
 \sum_{I\subseteq\{1,\ldots,a\}}4^{|I|}
 q^{-\sum_i u_i+Va+\Delta}=5^a q^{-\sum_i u_i+Va+\Delta}.
```

If at least $`a`$ marks are made, then $`\sum_i u_i\ge ak-M`$. Multiply the bounds for these sequences by $`q^{(\sum_i u_i+M-ak)/2}\ge1`$ and extend the sum to all sequences of nonnegative integers to obtain

```math
 \Pr\{\text{at least }a\text{ marks}\}
 \le q^{[M+2\Delta-a(k-2V-B_q)]/2}.
```

Taking $`a=\lfloor(M+2\Delta)/(k-2V-B_q)\rfloor+1`$ shows that some choice requires at most $`(M+2\Delta)/(k-2V-B_q)`$ additional marks. After we put the marks back in $`E`$ all internal witnesses remain valid. By (18) and $`k-2V-B_q\ge k/2`$,

```math
 \gamma_c(C)-\gamma_c(C')\le 3t+
 \frac{2(2V+B_q)M}{k^2}+\frac{4\Delta}{k}.
```

Substituting $`|P'|\le3N/k`$ and interchanging the cycles gives (17). The choice $`V=\max(1,\lceil2\log_q(1/\alpha)\rceil)`$ gives the conclusion for fixed $`\alpha`$. When $`\rho`$ tends to zero, first fix $`V`$ and let $`k`$ grow, then let $`V`$ grow. $`\square`$

### 7.2. Cycles close to the true worst case can be far apart

Write $`\operatorname{succ}_C(w)`$ for the successor of the length-$`k`$ edge $`w`$ in the cycle. Define

```math
 d_s(C,C')=\#\{w\in\Sigma^k:\operatorname{succ}_C(w)\ne\operatorname{succ}_{C'}(w)\}.
```

This is the Hamming distance between successor permutations and is invariant under rotation of the cycles. If exactly $`s\gt 0`$ edges have different successors, cutting after these edges gives at most $`s`$ common paths preserving all edges. After transferring marks, it suffices to add a mark at the end of each path. Thus $`|\gamma_c(C)-\gamma_c(C')|\le d_s(C,C')`$, which also holds for identical cycles. Bound (17) also allows many successors to change within a few segments.

**Theorem 11 (A separated family).** For every $`\epsilon\gt 0`$ there exists $`\lambda=\lambda(q,\epsilon)\gt 0`$ such that, for all sufficiently large $`k`$ and every center cycle $`C`$, there are at least $`\exp(\lambda N)`$ cycles $`C_i`$ satisfying

```math
\begin{gathered}
 |g(C_i)-g(C)|\le\epsilon,\qquad
 d_s(C_i,C)\ge\lambda N,\\ d_s(C_i,C_j)\ge\lambda N\quad(i\ne j).
\end{gathered}
 \qquad\text{(19)}
```

For $`0\lt \epsilon\le1`$ we may take $`\lambda\gg_q (\epsilon/\log(e/\epsilon))^2`$. In particular, taking a true extremal cycle as the center, for any fixed $`0\lt \theta\lt 1`$ the conclusion applies to the family with $`g(C_i)\ge(1-\theta)M_k`$. The separation constant may depend on $`\theta`$.

**Proof.** At each vertex of length $`k-1`$, say $`u`$, the original cycle pairs incoming edges $`xu`$ with outgoing edges $`uy`$, giving a permutation of the letters. Arbitrarily changing these local permutations produces a cycle cover of all edges, possibly with several cycles.

Choose $`0\lt \alpha\lt 1/2`$ so that the $`O_q(\alpha\log(e/\alpha))`$ term in the fixed-fraction estimate from (17) is less than $`\epsilon/2`$. Then choose $`K`$ so that $`3/K\lt \epsilon/2`$. We may take $`\alpha`$ to be a sufficiently small fixed multiple of $`\epsilon/\log(e/\epsilon)`$ for $`0\lt \epsilon\le1`$. Cut the original cycle into $`r=\lfloor N/(Kk^2)\rfloor`$ segments whose lengths differ by at most one, and choose $`f=\lfloor\alpha r/2\rfloor`$ of them uniformly without replacement as the variable portion. Their total length is at most $`\alpha N`$.

First designate two distinct incoming edges at each vertex. Discard any vertex at which either designated edge is the last edge of a segment, losing at most $`r`$ vertices. At every remaining vertex the probability that both designated incoming edges belong to the variable portion is at least $`f(f-1)/(r(r-1))\ge\alpha^2/16`$, and is larger if the two lie in the same segment. Thus we may fix a choice with $`m_0\ge\alpha^2N/(32q)`$ available vertices. At each of them decide independently whether to swap the successors of the two designated incoming edges. Both original successors also lie in the variable portion, so every unchosen segment is preserved intact.

Every resulting cycle cover has $`O_q(N/k)`$ cycles. Those of length at least $`k/2`$ number at most $`2N/k`$. For length $`\ell\lt k/2`$ there are at most $`q^\ell`$ cycles, since the periodic extension of the $`\ell`$ letters read from a starting point of the cycle determines the first edge, and distinct cycles share no edge. Whenever more than one cycle remains, some successor relation of the original single cycle crosses between two current cycles. The swap there is still in force, and undoing it merges exactly those two cycles. Repeat until a single cycle remains, undoing at most $`O_q(N/k)`$ swaps.

Thus in the binary cube of dimension $`m_0`$, each bit string lies within distance $`o(m_0)`$ of a valid string producing a single cycle. Among the valid strings take a maximal family containing the all-zero string with pairwise distances greater than $`m_0/8`$. Every bit string lies within distance $`m_0/8+o(m_0)\le m_0/4`$ of this family. A ball of radius $`m_0/4`$ contains at most $`2^{m_0 h_2(1/4)}`$ strings, where $`h_2(x)=-x\log_2 x-(1-x)\log_2(1-x)`$, by expanding $`(1/4+3/4)^{m_0}`$. Hence even after removing the all-zero string there remain $`\exp(\Omega(m_0))`$ valid strings. Each differing bit changes exactly two successors. Apply (17) to these single cycles, using the unchosen segments as common paths with $`t\le r`$, to obtain (19). When the center is a true extremal cycle, given $`0\lt \theta\lt 1`$ we may use $`\liminf M_k\gt 0`$ to fix $`0\lt \epsilon\lt \theta\liminf_{k\to\infty} M_k`$. Then for all sufficiently large $`k`$ we have $`g(C_i)\ge M_k-\epsilon\ge(1-\theta)M_k`$. $`\square`$

Consequently, for a fixed positive relative tolerance, $`\exp(o(N))`$ templates with successor-distance balls of radius $`o(N)`$ cannot cover all near-worst-case cycles. Each ball contains at most one member of the family above. Allowing alphabet relabeling and reversal changes nothing, since each template has at most $`2q!`$ such representations. Reversal replaces successors by predecessors and reverses the edge labels, preserving distance. The separation constant may tend to zero with the tolerance. The theorem makes no assertion about the number of exact extremizers.

## 8. Proportion among all rotation classes

**Theorem 12 (Exponential rarity).** Fix a labeled alphabet and identify cycles only up to rotation. Choose $`C`$ uniformly among all rotation classes. For all fixed positive integers $`P,R`$ and every fixed $`\delta\gt 0`$, there exists $`\beta\gt 0`$ such that for all sufficiently large $`k`$,

```math
 \Pr\{W_{P,R}(C)\ge\delta N/k\}\le e^{-\beta N}. \qquad\text{(20)}
```

Consequently, for every $`c\gt 0`$ we have $`\Pr\{g(C)\ge c\}\le\exp(-\Omega_{q,c}(N))`$. There is also a constant $`\nu=\nu(q,c)\gt 0`$ such that, with the exception of at most a fraction $`e^{-\nu N}`$ of the rotation classes, every cycle differs from **every** cycle with $`g\ge c`$ in at least $`\nu N`$ successors.

**Proof.** At each vertex of length $`k-1`$, say $`u`$, choose a uniform permutation $`\pi_u`$ of the letters, independently across vertices, and give edge $`xu`$ the successor $`u\pi_u(x)`$. By the correspondence between Euler tours and window orders, conditioning on a single cycle gives a uniform rotation class. The probability of a single cycle is $`1/N`$. Equivalently, the classical count of rotation classes is $`(q!)^{q^{k-1}}/q^k`$. See [Tesler, *Multi de Bruijn Sequences*, equation (1)](https://arxiv.org/pdf/1708.03654#page=1) and [Theorem 9.1](https://arxiv.org/pdf/1708.03654#page=26).

We give a direct verification. Write $`L`$ for the permutation matrix on edges, with rows indexed by the current edge and columns by its successor, and put $`Q=\mathbb E L`$. In a principal minor, group the rows by the terminal vertex of their edge and the columns by the initial vertex of theirs. If any group has unequal numbers of rows and columns, the corresponding minors of $`L,Q`$ both vanish. If the counts agree but some group contains at least two rows, swapping two such rows preserves the distribution and reverses the sign of the determinant. Its expectation is zero, and the same two rows of $`Q`$ are identical. In the remaining case each group has at most one row and the groups are independent. Expanding in principal minors gives

```math
 \mathbb E\det(I-zL)=\det(I-zQ)=1-z.
```

The last equality holds because all entries of $`Q^k`$ are equal, and $`Q`$ acts as the identity on constant vectors and is nilpotent on the zero-sum subspace. For each sample, the determinant on the left is the product of $`1-z^{\text{cycle length}}`$ over all cycles. At $`z=1`$ its derivative is $`-N`$ for a single cycle and zero otherwise. This gives the stated probability.

**Extracting prescribed letters.** On a single cycle satisfying the event, fix a family of witnesses. In each disjoint interval take the first two starts $`t,t+h`$, with $`k-P+1\le h\le Rk`$. Their prefixes of length $`k-P`$ agree. Given the label of the first edge, take $`h-P`$ steps from that edge, appending one letter at each step. In coordinates with $`t`$ as origin, for $`\max(k,h)\le j\lt h+k-P`$ the appended letter at position $`j`$ must equal the one at position $`j-h`$. Thus at least $`k-2P`$ appended values are prescribed before their respective queries.

The vertices queried start successively at $`t+1,\ldots,t+h-P`$. Apply (7) to this short segment with $`d=1`$, using only the fact that each word of length $`\lceil k/2\rceil`$ has multiplicity at most $`(R+1)k`$. It follows that the total number of queries to vertices queried repeatedly within the segment is $`O_R(\log k)`$. Thus in each interval at least $`k-O_{P,R}(\log k)`$ queries with prescribed letters use a vertex queried only once within the segment. The query positions of different segments are disjoint. Each such vertex is queried at most $`q-1`$ more times across all other intervals, including steps for which the appended letter is unspecified.

Retain each interval independently with probability $`1/2`$. For each such query, the probability of retaining its interval and discarding all other intervals that query the same vertex is at least $`2^{-q}`$. Hence we can select a subfamily in which at least $`\delta 2^{-q-1}N`$ queries with prescribed letters each use a vertex queried only once in the entire subfamily.

**Counting first in the independent model.** List only the set of initial edges of the retained intervals and specify $`h`$ for each initial edge. Process the initial edges in lexicographic order. Their positions on the circle need not be given. There are at most $`N/k`$ intervals, so the number of lists is at most

```math
 \sum_{j=0}^{\lfloor N/k\rfloor}\binom Nj(Rk)^j
 \le\exp(O_R(N\log k/k))=\exp(o(N)).
```

Fix a list. Starting from each initial edge in turn, query the permutation tables step by step without conditioning on a single cycle. Before each query we know whether this is the first query at the current vertex and whether the letter to be appended is prescribed, and if so we know its value. For a first query with a prescribed value the conditional probability of agreement is exactly $`1/q`$, since the permutation at that vertex is still unexposed. The probability of at least $`s`$ such queries occurring and all agreeing is at most $`q^{-s}`$. This follows by conditioning recursively on the history just before the $`i`$-th such query, counting the event as a failure if there are fewer than $`i`$ such queries. No independence between walks in different segments is required.

Take $`s=\lceil\delta 2^{-q-1}N\rceil`$, sum over the lists and then condition on a single cycle. The bound is $`N\exp(o(N))q^{-s}`$, giving (20). Together with Theorem 1 this gives the second assertion. Finally, a ball of radius $`\nu N`$ around a successor permutation contains at most $`\sum_{j\le\nu N}\binom Nj q^j`$ possible permutations, since each edge has only $`q`$ possible successors. For $`0\lt \nu\lt 1/2`$ this count is at most $`\exp(N(h_2(\nu)\log 2+\nu\log q))`$. Choose $`\nu`$ small enough that multiplying by the rare fraction in the second assertion still gives at most $`e^{-\nu N}`$. $`\square`$

For fixed $`0\lt \theta\lt 1`$, take $`0\lt c\lt (1-\theta)\liminf M_k`$ to apply Theorems 11 and 12 together. The family within the given relative tolerance of the worst case contains exponentially many widely separated members. Even together with a neighborhood of small linear radius it accounts for only an exponentially small fraction of all cycles. In particular, the structural conditions in Theorem 1 do not hold automatically for arbitrary cycles.

## 9. Limits of the necessary conditions

### 9.1. Attaining the lower bound with many groups of equally spaced starts

**Proposition 13.** For every fixed $`q\ge2`$ and every sufficiently large prime order $`k`$, there exists a cycle with $`\gamma_c(C)=b`$ and $`W_{1,q}(C)=\Omega_q(N/k)`$. Moreover, all $`q`$ starts of each chosen word can form an arithmetic progression of common difference $`k`$ within its arc.

**Construction.** Choose letters $`0,1`$. We use the rotation cycles and zero padding of [Sections 1.3, 2, 4, 6 and 7 of the all-orders paper](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/23534d3b1e1c92108f5615ded3037130ce2c5085/paper.zh-CN.md). The distinct rotations of an array of length $`k`$, taken in order of successive left shifts, form a closed walk. These rotation cycles partition the edges. Call a class mixed if it contains both zero and nonzero letters. Since $`k`$ is prime, each mixed class has $`k`$ edges. Array coordinates are taken modulo $`k`$. Suppose we obtain a child array from its parent by replacing the zero at position $`j`$ by a nonzero letter. Starting at $`j+1`$, both arrays give the same vertex of length $`k-1`$. We can insert the child cycle just before this step of the parent cycle, starting the child at $`j+1`$ as well.

Take $`0^{k-1}x`$ with $`x\ne0`$ as the roots of the mixed classes. Specify the main chain $`A_i=0^{k-i}1^i`$, $`1\le i\le k-1`$. For $`i\lt k-1`$, change the last zero of $`A_i`$ to a one to attach $`A_{i+1}`$. For each other nonroot mixed class, choose a longest circular run of zeros and change the nonzero letter immediately preceding it to zero to determine the parent class. Break ties using only the binary pattern of zero and nonzero positions. First take the lexicographically least rotation of the pattern, then choose a longest circular zero run whose start is leftmost. A nonconstant binary pattern of prime length has a unique such rotation. Changing the letter to zero leaves a mixed class with a unique longest zero run. Parent arrays on the main chain also have this uniqueness property. The number of nonzero letters decreases at each step toward a root, giving a rooted forest.

Starting each root at coordinate zero, traverse its tree by the insertion rule above. Each root starts and ends at vertex $`0^{k-1}`$. Put the tree rooted at $`A_1`$ last. When several children are inserted at the same step, traverse the next cycle of the main chain last among them. In addition, traverse all edges containing no zero in an Euler tour starting at $`1^{k-1}`$. Insert it just before the step of $`A_{k-1}`$ starting at coordinate one. The shift graph on the nonzero letters has equal indegree and outdegree at each vertex, and one can reach any target vertex by successively appending its letters. Hence such a tour exists. Finally traverse the all-zero loop to close the walk. Every edge is used exactly once.

**Attaining the bound.** Read from the first root and append the usual suffix, placing marks at $`k-1,2k-1,\ldots,bk-1`$. Every long window contains exactly one mark. First consider the forest of mixed classes before inserting the tour on the nonzero letters. At the start of each root, the mark falls on the array's last position, since every tree already traversed has length divisible by $`k`$. At each step around a rotation cycle the reading coordinate increases by one and the offset of the mark in the window decreases by one, both modulo $`k`$. Thus the marked array coordinate stays fixed. When we insert a child cycle, parent and child are aligned at the same coordinate, and traversing the subtree takes a multiple of $`k`$ steps. The nonzero letter marked in the parent cannot change to zero, so the child also has a nonzero letter marked.

Once the tour on the nonzero letters is inserted, the windows starting before it retain their edge labels and mark offsets, and the tour itself contains only nonzero letters. On returning, all that remains in the mixed forest is the last step of each $`A_i`$. Indeed, $`A_i`$ starts at coordinate $`k-i+1`$, and just before the step at coordinate $`k-i`$ we insert the next main cycle or the tour on the nonzero letters after all other insertions at that step. On returning, only that step remains, with first letter $`1`$. Thus every long window beginning with zero but containing a nonzero letter has a nonzero letter marked. Given a short word containing a nonzero letter, pad it on the left with zeros to length $`k`$. The window's mark must lie inside the short word. For any all-zero word of shorter length, choose an occurrence containing the mark in the all-zero window. By (1), $`\gamma_c(C)=b`$.

**Counting leaf cycles.** Put $`h=\lceil\log_q k\rceil+3`$. Consider arrays having at least four circular zero runs, with exactly two longest runs, both of length $`h`$. Such arrays form a positive fraction of the $`q^k`$ arrays with a distinguished start. Indeed, fix two starts at circular distance at least $`2h+4`$. With independent uniform letters, the probability that both starts carry zero runs of length $`h`$ flanked on both sides by nonzero letters is $`(1-1/q)^4 q^{-2h}`$. Any other all-zero window of length $`h`$ is impossible if it meets the prescribed positions, and otherwise has conditional probability $`q^{-h}`$. By a union bound, the conditional probability of any additional such window is at most $`kq^{-h}\le q^{-3}`$. The remaining free positions contain a linear number of disjoint triples of consecutive positions. Each triple independently has a fixed positive probability of reading nonzero, zero, nonzero. The probability of fewer than two successes tends to zero. Thus conditional on the prescribed patterns the probability of meeting all requirements is bounded below by a positive constant. On success, the two longest runs are uniquely determined. There are $`\Omega(k^2)`$ admissible unordered pairs of starts, and summing over them gives no double counting.

This gives $`\Omega_q(N/k)`$ mixed classes. All are leaves, since the lack of a unique longest zero run prevents them from being parents. The position $`j`$ to be changed in a leaf depends only on the binary pattern. Varying that letter over all nonzero letters gives $`q-1`$ classes, distinct by their letter counts, all attached at the same step of the same parent array. After the change to zero, the parent has at least three zero runs and lies off the main chain. Starting at $`j+1`$, denote the word of length $`k-1`$ by $`u`$. Each of the $`q-1`$ leaf cycles starts at $`u`$ and takes $`k`$ steps, after which the parent cycle also departs from $`u`$. This accounts for all $`q`$ outgoing edges of that vertex, so no other cycle can be inserted at that step. Consequently all starts of $`u`$ occur in order at $`t,t+k,\ldots,t+(q-1)k`$, where $`t`$ is the first step of the group.

Each group begins with $`(q-1)k`$ steps devoted exclusively to its leaf cycles. These stretches are disjoint across groups. Choose groups that are nonadjacent in circular order, retaining at least half the number of groups rounded down. Consecutive retained groups start at least $`2(q-1)k\ge qk`$ steps apart, so the full intervals of length $`qk`$ are pairwise disjoint. $`\square`$

Proposition 13 rules out inferring a positive gap directly from the order of the short-arc count in (15). It leaves open whether the finer phase conditions in (2)–(4) admit some form of converse bound.

### 9.2. A finite example that can be checked directly

The following binary example has order eight, with $`N=256`$ and $`b=32`$. The unrestricted circular minimum is $`33`$, whereas checking only words of lengths seven and eight gives $`32`$. No word of length seven has its two starts at distance $`8`$. Suppose we require one common arc of starting positions to contain, for each of the eight grid phases, all starts of a word missed by that phase. The shortest such arc has length $`201\gt 3k^2`$, counting positions.

Indeed, any set of $`32`$ marks covering all length-eight windows has circular gaps at most eight and average gap eight. Hence it must be a single residue grid. Only the finite example in this subsection relies on the computational proof below. The program verifies that all length-eight windows are distinct, then checks each word of lengths one through seven. All eight grids fail. The grid of residue zero misses only the six-letter word $`000111`$, and adding a mark at position $`17`$ suffices. For each left endpoint of the arc, the program first minimizes the required arc length over the missed words for each phase, then takes the maximum over phases. It tries every left endpoint.

```python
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
```

This example rules out the stronger requirements above if imposed at every order. It leaves open stronger constants or length restrictions for sufficiently large orders. The eight grids here rule out all solutions of size $`32`$ because the gaps are rigid when $`k\mid N`$. In general, failure of a prescribed grid does not establish a lower bound on the unrestricted minimum. The binary cycle of order eight identified in [the SCOPE2026 report](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/18/first-differing-optimal-circular-attractors-among-binary-de-brui--0ebbb098ef3c/RESULT.md) as $`V`$ also requires $`33`$ marks. In that example every grid misses a word of length seven, and covering lengths seven and eight alone already requires $`33`$ marks.

## 10. Related work and scope

**Origin of the problem.** Just before Theorem 29, [Whittington, *Online String Attractors*, p. 17](https://arxiv.org/pdf/2407.15599#page=17) discusses how to choose an unfolding and which cycles force the largest attractors. We study the offline minimum. For circular attractors we follow [Mantaci et al., *A Combinatorial View on String Attractors*, Definition 25](https://pages.di.unipi.it/rosone/Papers/MRRRS_TCS2021.pdf#page=16). A linear rotation obtained by reading just one turn and an unfolding with the appended suffix in (1) allow different ranges of witnessing occurrences.

**Earlier results.** [Sections 3 and 5 of the all-cuts paper](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/23534d3b1e1c92108f5615ded3037130ce2c5085/all-cuts/paper.zh-CN.md) give a starting-position criterion for grids and a lower bound using segments. In a particular construction, [Lemma 3 and Section 8 of the fixed-alphabet paper](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/23534d3b1e1c92108f5615ded3037130ce2c5085/fixed-alphabet-gap/paper.zh-CN.md) arrange groups of starts with common difference $`k`$ in order of decreasing residues. The [binary order-five paper](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/23534d3b1e1c92108f5615ded3037130ce2c5085/binary-order-five-grid/paper.zh-CN.md) studies prescribed grids. [Section 6 of the factor statistics paper](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/23534d3b1e1c92108f5615ded3037130ce2c5085/factor-profile-separation/paper.zh-CN.md) compares linear unfoldings with the same statistics. Here we deduce geometric constraints on all occurrences from the unrestricted minimum of an arbitrary cycle. We do not infer that the groups must appear in the order used in the earlier construction.

**Transversals.** [Loh and Sudakov, Theorem 1.1](https://arxiv.org/pdf/0706.2124#page=2) and [Glock and Sudakov, Theorem 1.2](https://arxiv.org/pdf/2003.01683#page=2) both give full independent transversals. The former requires maximum degree at most $`D_0`$ in the whole graph. The latter requires that in each part the average of the degrees of its vertices in the whole graph be at most $`D_0`$. Both also require, for fixed $`\varepsilon\gt 0`$, that each part have size at least $`(1+\varepsilon)D_0`$ and that each vertex have at most $`\gamma D_0`$ neighbors in any one other part, for sufficiently small $`\gamma=\gamma(\varepsilon)\gt 0`$. Activation in rounds, random nominations and vertex deletion have precedents in [Section 3 of the latter paper](https://arxiv.org/pdf/2003.01683#page=6). Here the ratio of part size to degree may be small. Lemma 7 also controls closed walks of length four, and Lemma 8 gives the joint probability bound we need at the cost of allowing a small fraction of parts to go unselected.

**Short returns in the binary case.** The successor map $`T`$ in [Section 1.1 of Long's preprint](https://hexagonmath.org/pdf/2612.08319v1#page=1) independently chooses either permutation with equal probability at each vertex of length $`k-1`$. This is the unconditioned binary model of Section 8. Write $`\bar x`$ for the state obtained by flipping only the first bit of state $`x`$. Long uses $`d`$ for our order $`k`$, so the short-return parameter is $`B=200k^2`$. According to the statement of [Lemma 5, part 2](https://hexagonmath.org/pdf/2612.08319v1#page=4), with probability at least $`1-O(N^{-6})`$, at most $`N^{1/10}`$ states $`x`$ admit an integer $`1\le j\le 200k^2+1`$ such that $`T^j x\in\{x,\bar x\}`$.

Returning to our notation, suppose a single cycle satisfies $`W_{P,R}(C)\ge\delta N/k`$. For each chosen word take any right extension to length $`k-1`$, using the word itself when $`d=1`$. Both starts of the extension lie in the original short arc. Denote them in order along the arc by $`s\lt t`$. Read states of length $`k`$ starting one position before each of these starts. This gives distinct states with a common suffix, $`x,\bar x`$, so $`T^{t-s}x=\bar x`$. The chosen words have equal length and are distinct, hence the chosen suffixes are distinct and so are the resulting states $`x`$. For fixed $`P,R,\delta`$ and all sufficiently large orders we have $`t-s\le Rk\lt 200k^2+1`$ and $`\delta N/k\gt N^{1/10}`$. Therefore all single-cycle successor tables satisfying $`W_{P,R}(C)\ge\delta N/k`$ belong to the exceptional event in that lemma, with total probability at most $`O(N^{-6})`$. Dividing by the single-cycle probability $`1/N`$, we see that the lemma already gives an $`O(N^{-5})`$ upper bound on the left side of (20) in the binary case. Section 8 independently proves the exponential bound for every fixed alphabet. The implication from a large gap in the unrestricted minimum to concentration on short arcs still requires Theorem 1 of the present paper.

We have given necessary structure, bounds on the perturbations it tolerates and two limitations on converse implications. The results do not classify all cycles attaining the maximum or identify the local threshold with the unrestricted circular minimum.
