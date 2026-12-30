# Gaps in minimum string attractor size for words with equal factor complexity and short-word frequencies

**Research preprint · 2026-12-30 · v1.** This work has not undergone external peer review.

[中文全文](paper.zh-CN.md) · [Reproduction guide](README.md) · [Finite checks](verification/README.md) · [Fixed-alphabet bounds](../fixed-alphabet-gap/paper.md)

**Abstract.** Consider two words of equal length that have the same number of distinct factors at each length and the same number of occurrences of each word of length at most $`k`$. How far apart can the sizes of their minimum full string attractors be? With $`q\ge2`$ letters available and word length $`n\ge14`$, the gap is always zero when $`n\le2k`$. When $`n\gt 2k`$, the maximum absolute difference is $`\Theta(n/\max\{k,\log_q n\})`$, with constants independent of all three parameters. The same order of growth holds even if we require all repeated factors and their multiplicities to agree. Our proof uses two thirteen-bit templates to replicate covering constraints on adjacent positions in many distinguishable blocks. For lengths close to $`2k`$, a separate binary construction gives minimum sizes two and three.

For linear unfoldings of $`q`$-ary de Bruijn cycles of order $`k`$, we impose the same two statistical conditions. For fixed $`q`$ the maximum gap is $`\Theta_q(q^k/k^2)`$. This follows by combining a count based on the boundary word with earlier results on attaining the counting bound and on the worst cycle. We also show that if we extend the length by an arbitrary amount and prescribe the corresponding factor complexity function at every length, the maximum gap stays within an additive constant of the original worst-cycle gap. At the same length and the same $`k`$, allowing the common complexity function to vary changes the order of the maximum gap.

## 1. Definitions and main results

Let $`\Sigma=\{0,\ldots,q-1\}`$, where $`q\ge2`$. A word in $`\Sigma^n`$ may use only a subset of the alphabet. All three parameters $`q,n,k`$ are positive integers. Positions are indexed from zero and intervals are closed on the left and open on the right. Write $`|W|_u`$ for the number of linear occurrences of $`u`$ in $`W`$, counted by starting position and allowing overlaps. Define

```math
p_W(j)=\#\{u\in\Sigma^j:|W|_u\gt 0\},\qquad
X\equiv_k Y\ \Longleftrightarrow
|X|_u=|Y|_u\quad(1\le |u|\le k).
```

The factor complexity function $`p_W`$ counts distinct factors at each length. The equality $`p_X=p_Y`$ allows the factors themselves to differ. We call the relation $`X\equiv_kY`$ $`k`$-Abelian equivalence, following [Karhumäki, Saarela and Zamboni, Definition 2.1](https://arxiv.org/pdf/1301.5104#page=4). For $`1\le j\le n`$, both words have $`n-j+1`$ windows of length $`j`$, so comparing the counts of each word of length $`j`$ is equivalent to comparing its relative frequencies. For $`j\gt n`$ we use only counts, which are all zero.

A set of positions hits a word $`u`$ if it intersects the interval of at least one occurrence of $`u`$. A **full string attractor** hits every distinct nonempty factor. Write $`\gamma(W)`$ for its minimum size, following [Kempa and Prezza, Definition 3.1](https://arxiv.org/pdf/1710.10964#page=5). We may choose the positions freely and independently in the two words. Throughout this paper $`k`$ bounds the lengths at which we compare frequencies. The attractors must cover all lengths.

For a nonempty family $`\mathcal F\subseteq\Sigma^n`$, write

```math
\Delta_k(\mathcal F)=
\max_{\substack{X,Y\in\mathcal F\\p_X=p_Y,\ X\equiv_kY}}
|\gamma(X)-\gamma(Y)|,\qquad
F_q(n,k)=\Delta_k(\Sigma^n).
```

We allow $`X=Y`$. Imposing the additional condition

```math
\max\{|X|_u,|Y|_u\}\ge2\ \Longrightarrow\ |X|_u=|Y|_u
\qquad (u\ne\varepsilon),
\qquad\text{(1)}
```

gives the corresponding quantities $`\Delta_k^{*}(\mathcal F)`$ and $`F_q^{*}(n,k)`$. Condition (1) matches every repeated factor of any length, including its multiplicity. For words of equal length it already implies equal factor complexity. At each length the total number of windows is fixed. After all occurrences of repeated factors are removed, each remaining window contributes a distinct factor.

**Theorem 1 (general linear words).** If $`n\le2k`$, then $`F_q(n,k)=0`$. If $`n\ge14`$ and $`n\gt 2k`$, put $`M=\max\{k,\log_q n\}`$. Then

```math
\boxed{\quad 2^{-28}\frac{n}{M}
\ \le\ F_q^{*}(n,k)\ \le\ F_q(n,k)\ \le\ 6\frac{n}{M} .\quad}
\qquad\text{(2)}
```

Thus for each fixed $`q\ge2`$, when $`k=O(\log n)`$ the maximum gap is $`\Theta(n/\log n)`$, and when $`\log_q n\le k\lt n/2`$ it is $`\Theta(n/k)`$. The finite bounds (2) also allow $`q`$ to vary with $`n`$. Sections 2–5 give a self-contained proof.

**Finite supplement (with a computational proof).** For all $`q\ge2`$ and $`n,k\ge1`$, the quantities $`F_q(n,k)`$ and $`F_q^{*}(n,k)`$ vanish for exactly the same parameters. They vanish if and only if at least one of the following conditions holds.

```math
n\le 2k,\qquad n\le 5,\qquad
(n,k)\in\{(7,3),(9,4),(13,6)\}.
\qquad\text{(2a)}
```

For all remaining parameters, (2) holds. Section 8 gives the finite exclusions needed for $`n\lt14`$ and explains how to reproduce them.

**Theorem 2 (de Bruijn unfoldings).** Let $`q,k\ge2`$ and put $`N=q^k`$, $`L=N+k-1`$ and $`b=\lceil N/k\rceil`$. An order-$`k`$ de Bruijn cycle $`C`$ is a cyclic word of length $`N`$ in which every word in $`\Sigma^k`$ has exactly one cyclic start. A cut $`s\in\mathbb Z_N`$ gives the linear word

```math
T_s(C)[i]=C[(s+i)\bmod N]\qquad (0\le i\lt L).
```

Let $`\mathcal B_{q,k}`$ denote the family of all these unfoldings. As in the earlier studies, define

```math
D(q,k)=\max_C\min_s\bigl(\gamma(T_s(C))-b\bigr).
```

Then

```math
D(q,k)\le\Delta_k^{*}(\mathcal B_{q,k})
=\Delta_k(\mathcal B_{q,k})\le D(q,k)+1.
\qquad\text{(3)}
```

For each fixed $`q\ge2`$, as $`k\to\infty`$, the maximum gap in (3) is $`\Theta_q(q^k/k^2)`$. The same order holds even if we prescribe the common first window in advance. Section 6 identifies the earlier theorems we use and explains how to pair the unfoldings. Section 7 extends the result to any $`n\ge L`$ with the prescribed complexity function $`p(j)=\min\{q^j,N,n-j+1\}`$.

**Comparing the two maxima.** At $`n=L`$ the condition $`p(k)=N`$ singles out precisely the de Bruijn unfoldings. For fixed $`q`$ and increasing $`k`$,

```math
F_q(L,k)=\Theta_q(q^k/k),\qquad
\Delta_k(\mathcal B_{q,k})=\Theta_q(q^k/k^2).
```

The first maximum allows any common complexity function. The second fixes the function for which all windows of length $`k`$ are distinct. The ratio of these maxima is $`\Theta_q(k)`$.

## 2. General upper bounds and the range of zero gap

### 2.1. Transferring short witnesses

Suppose $`X,Y\in\Sigma^n`$ and $`X\equiv_kY`$, and put $`t=\lceil k/2\rceil`$. Take a minimum attractor of $`X`$. Around each mark take the window extending $`t-1`$ positions to either side, truncating it at the ends of the word. Its length is at most $`2t-1\le k`$. Choose an occurrence of the same window in $`Y`$ and place a mark at the same offset. Every occurrence of length at most $`t`$ hit by the original mark lies entirely within the window. Since the two words have the same sets of short factors, the transferred marks hit every such factor of $`Y`$.

In $`Y`$ also place marks wherever $`(t+1)\mid(i+1)`$ holds for the position $`i`$. Every interval of length at least $`t+1`$ now contains a mark. Interchanging the words gives

```math
|\gamma(X)-\gamma(Y)|\le \left\lfloor\frac{n}{\lceil k/2\rceil+1}\right\rfloor.
\qquad\text{(4)}
```

This argument uses only equality of the sets of factors of lengths at most $`k`$.

For any $`W\in\Sigma^n`$, using a similar grid of spacing $`a`$ and adding one mark for each distinct factor of length less than $`a`$ gives

```math
\gamma(W)\le\lfloor n/a\rfloor+\sum_{j=1}^{a-1}q^j.
```

Take $`\lambda=\log_q n`$ and $`a=\lfloor\lambda/2\rfloor+1`$. For $`n\ge2`$ the right-hand side is at most $`2n/\lambda+2\sqrt n\le6n/\lambda`$, since $`\lambda\le\log_2 n\le2\sqrt n`$. Together with (4) this proves the upper bound in (2).

### 2.2. Lengths at most twice the order of equivalence

Suppose $`X\equiv_kY`$. When $`n\le k`$ the given counts include those of the entire words. When $`n\gt k`$ the identity

```math
\mathbf{1}_{u\text{ is a prefix of }W}
=|W|_u-\sum_{c\in\Sigma}|W|_{cu}
\qquad (1\le|u|\lt k)
\qquad\text{(5)}
```

and its suffix analogue show that the two words have the same prefix and the same suffix of length $`k-1`$. If $`n\le2k-1`$, at most one position remains, and the letter counts determine it. Thus $`X=Y`$.

When $`n=2k`$, two distinct equivalent words must have the form $`X=PabS,\ Y=PbaS`$, where $`a\ne b`$ and $`|P|=|S|=k-1`$. Karhumäki, Saarela and Zamboni prove in [Lemma 2.4 (p. 5)](https://arxiv.org/pdf/1301.5104#page=5) that uniqueness holds for $`n\le2k-1`$. Their [Theorem 2.6 (p. 6)](https://arxiv.org/pdf/1301.5104#page=6) classifies all distinct equivalent pairs for $`n=2k`$. We give a direct counting argument for the reversal property needed here.

Identify the letters with their distinct integer labels. For $`1\le d\le k-1`$ the quantity

```math
H_d(W)=\sum_{i=0}^{n-d-1}W[i]W[i+d]
```

is determined by the counts of factors of length $`d+1`$. Let $`l_d`$ be the $`d`$-th letter to the left of the middle pair and $`r_d`$ the $`d`$-th letter to its right, counting outward from the pair. Set $`l_0=r_0=0`$. Keeping only products involving the middle pair gives

```math
0=H_d(X)-H_d(Y)=(a-b)\bigl[(l_d-r_d)-(l_{d-1}-r_{d-1})\bigr].
```

For $`d=1`$ the middle products cancel because $`ab=ba`$. Induction gives $`l_d=r_d`$. Hence $`S`$ is the reversal of $`P`$ and $`Y`$ is the reversal of $`X`$. For $`k=1`$ the two flanks are empty and the conclusion still holds. Reversal reflects both occurrence intervals and sets of marks, preserving the minimum size.

## 3. Binary pairs near the zero-gap range

We prove that whenever $`n\ge14`$ and $`n\gt 2k`$, we have $`F_q^{*}(n,k)\ge1`$. When the given length cannot accommodate enough blocks for Section 4, this lower bound suffices for (2). Each of the following two constructions gives a pair with minimum sizes exactly two and three.

### 3.1. Length at least $`2k+2`$

First suppose $`k\ge2`$. Put $`d=n-2k\ge2`$ and take

```math
X=0^k1\,0^{k-1}1^d,\qquad Y=0^{k-1}1\,0^k1^d .
```

For $`1\le j\le k`$, consider the windows containing the first $`1`$. Those of length $`j`$ list each word $`0^i1\,0^{j-1-i}`$ exactly once, for $`0\le i\lt j`$. Counts of windows lying entirely within the zero runs depend only on the unordered pair of run lengths. The remaining windows either lie in the final run $`1^d`$ or cross into it. Their counts also agree, since at least $`k-1`$ zeros precede this run. Thus $`X\equiv_kY`$.

More generally, any factor containing `10` occurs only once, since the unique `10` fixes its position. A factor containing both letters but no `10` has the form $`0^i1^j`$ with $`i,j\ge1`$. It occurs at both zero-to-one boundaries exactly when $`j=1`$ and $`i\le k-1`$. The short-word counts already cover these factors. The counts of all-zero and all-one factors depend only on the multisets of the respective run lengths. Thus (1) holds as well.

In $`X`$ all occurrences of $`0^k`$, $`10^{k-1}`$ and $`11`$ lie in three pairwise disjoint regions, one for each word, so at least three marks are needed. Mark the last position of the first run, the single $`1`$ in the second run and the first position of the fourth run. This covers all three boundaries. All-zero and all-one words have witnesses in the first and fourth runs, respectively.

In $`Y`$ mark the first position of the zero run of length $`k`$ and the first position of the final run $`1^d`$. Any occurrence containing the first $`1`$ and extending at least one position farther to the right is hit. If an occurrence ends at the first $`1`$, it has the form $`0^i1`$ and can be moved to the boundary of the final run. The remaining factors are covered directly by these two marks or within the corresponding constant runs. The two distinct letters require at least two marks. These minima also agree with the [SCOPE2026 classification of binary words with four runs](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/25/exact-minimum-string-attractor-classification-and-census-for-bin--212a740ee6b2/RESULT.md).

For $`k=1`$ and $`n\ge6`$ use the pair from this subsection with order two.

### 3.2. Length exactly $`2k+1`$

Let $`a,b`$ be integers satisfying

```math
1\le a,\qquad a+2\le b\le2a+1,\qquad k=a+b+1
```

Here $`b`$ denotes only a zero-run length. For $`k=5`$ or $`k\ge7`$ we can take $`a=\lfloor(k-3)/2\rfloor`$ and $`b=k-1-a`$. Put

```math
X=0^a1\,0^b1\,0^{b-1}1\,0^a1,\qquad
Y=0^a1\,0^{b-1}1\,0^b1\,0^a1 .
\qquad\text{(6)}
```

**Windows of length $`k`$.** Neither word has an all-zero window of length $`k`$. Three occurrences of $`1`$ require at least $`(b-1)+a+3=k+1`$ positions. Classify windows containing two occurrences of $`1`$ by the number $`g`$ of zeros between them.

- For $`g=b`$ or $`b-1`$ we must distribute $`k-g-2`$ zeros between the two sides, a total of $`a-1`$ or $`a`$, respectively. At least $`a`$ zeros are available on each side, so every distribution occurs exactly once.
- For $`g=a`$ the second $`1`$ in the window ends the entire word. The only possibility is to place $`b-1`$ zeros on the left, which occurs exactly once.

The three gaps are distinct. For a window containing a single $`1`$, let $`i`$ count the zeros to the left of that $`1`$. We need $`a+b-i`$ zeros on the right. Inspecting the available zeros on both sides of each of the four occurrences of $`1`$ gives the following table. Both endpoints of each range are included.

| Word | First 1 | Second 1 | Third 1 | Fourth 1 |
|---|---|---|---|---|
| $`X`$ | $`a`$ | $`a+1,\ldots,b`$ | None | None |
| $`Y`$ | None | $`a,\ldots,b-1`$ | $`b`$ | None |

Thus the two words have exactly the same windows of length $`k`$, each occurring once. They share a suffix of length $`k-1`$. Applying the suffix form of (5) successively recovers the shorter counts, so $`X\equiv_kY`$. All longer windows are unique, proving (1) as well.

**Two marks and three marks.** In $`X`$, starting just after the first $`1`$, count off $`b-a`$ zeros and mark the last of them. Also mark the third $`1`$. Every occurrence containing at least two copies of $`1`$ contains a mark. All-zero words have witnesses in the longest zero run. Consider a factor containing a single $`1`$, say $`0^i1\,0^j`$.

- If $`i\gt a`$, this $`1`$ must be the second or the third. In the former case the occurrence extends far enough to the left to cover the marked zero. In the latter case the letter itself is marked.
- If $`i\le a`$ and $`j\ge b-a`$, use a witness at the first $`1`$. If $`i\le a`$ and $`j\lt b-a`$, then $`j\le b-a-1\le a`$, so we can use a witness at the third $`1`$.

Hence $`\gamma(X)=2`$. In $`Y`$ the words $`10^{b-1}1`$, $`0^b`$ and $`10^a1`$ have unique occurrences in pairwise disjoint intervals. Mark the second and third occurrences of $`1`$ and any zero between them. This hits all occurrences containing at least two copies of $`1`$. For a word containing a single $`1`$, an occurrence at the first $`1`$ can be moved to the second $`1`$ and one at the final $`1`$ to the third $`1`$. All-zero words have witnesses in the longest zero run. Thus $`\gamma(Y)=3`$.

For instance, $`a=1,b=3`$ gives $`k=5,n=11`$ and the pair `01000100101` and `01001000101`. We may mark $`\{3,8\}`$ and $`\{4,5,8\}`$, respectively. The common complexity vector is $`(2,3,5,6,7,6,5,4,3,2,1)`$.

## 4. Repeating the separation within a single pair of words

Section 3 gives a constant gap. To add up many such gaps, we must keep a few marks in one block from providing witnesses for many other blocks. We must also control the new factors formed across block boundaries. We first construct a covering problem on thirteen positions. We then give each block a row label and a column label. The pair uniquely identifies the block to which the constraints belong, while each individual label can be shared by many blocks.

### 4.1. Two templates

Consider the following binary words, with positions $`0,\ldots,12`$.

```text
U = 0010110111100
V = 0010111101100
```

The **type** of a segment of length $`m`$ records the parity of its starting position and the sequence of its $`m`$ bits. The table lists the three-bit segments in order of increasing start within each parity class.

| Template | Even starts | Odd starts |
|---|---|---|
| $`U`$ | `001 101 110 011 111 100` | `010 011 101 111 110` |
| $`V`$ | `001 101 111 110 011 100` | `010 011 111 101 110` |

The same three-bit types occur in both templates, each exactly once. Take the first two bits of each entry in the lists and add the segment consisting of the last two bits of the template. This gives the two-bit types with multiplicities. Repeating the procedure for the two-bit types gives the one-bit types. Thus the type counts agree at all three lengths. The two templates also have the same first three bits and the same last three bits.

From $`0,\ldots,11`$ choose a set $`I`$ of starting positions subject to two requirements.

1. Every two-bit type occurs at least once at a start in $`I`$.
2. For each $`0\le i\le10`$, at least one of $`i,i+1`$ belongs to $`I`$.

**Lemma 3.** The minimum number of starts for $`U`$ is eight. For $`V`$ at least nine starts are necessary.

**Proof.** Both templates contain all eight two-bit types. For $`U`$ take

```math
I=\{0,2,3,5,6,8,9,11\}.
\qquad\text{(7)}
```

For $`V`$, if we chose only eight starts, we would have to omit one position from each of the following four pairs. Each pair gives the starts of a type occurring twice.

```math
\{1,3\},\qquad\{2,10\},\qquad\{4,6\},\qquad\{5,9\}.
```

Omitting $`2`$ would leave it adjacent to the omitted position in the first pair, so we must omit $`10`$ instead. This forces us to choose $`9`$ and omit $`5`$. We must still omit one of $`4,6`$, a contradiction. $`\square`$

### 4.2. Row and column labels and two copies of each bit

Take an integer $`h\ge1`$. Use $`0,\ldots,h-1`$ as row labels and $`h,\ldots,2h-1`$ as column labels. Put

```math
d=\lceil\log_q(2h)\rceil,\qquad r=\max\{3,\lceil k/3\rceil\}.
```

Write each label $`z`$ as a $`d`$-digit base-$`q`$ numeral $`x_1\cdots x_d`$, padding with leading zeros. For a template bit $`w\in\{0,1\}`$ define

```math
A_z=0x_1\,0x_2\cdots 0x_d0,\qquad
D_z(w)=A_z\,w\,0\,w\,A_z,\qquad C=1^r.
\qquad\text{(8)}
```

Call $`D_z(w)`$ a codeword. It has length $`s=4d+5`$, and the two occurrences of $`w`$ in the middle are the two copies of the template bit. Even for $`q\gt 2`$, every codeword begins and ends with zero and contains no `11`.

Each row-column pair $`(u,v)`$ gives one block. In this block take the template $`W`$ and encode its bit at position $`i`$ as $`D_{z_i}(W[i])`$, using $`z_i=u`$ at even positions and $`z_i=v`$ at odd positions. Arrange the $`h^2`$ blocks in lexicographic order, first by row and then by column, and concatenate their lists of codewords. Insert one copy of $`C`$ between each pair of consecutive codewords and one copy of $`C`$ at each end of the whole list. The total length is

```math
N_h=13h^2(s+r)+r .
\qquad\text{(9)}
```

If $`N_h\le n`$, append $`n-N_h`$ zeros. Template $`U`$ gives $`X`$ and template $`V`$ gives $`Y`$.

**The role of the intervals.** Within a block let $`E_i`$ run from the right copy of bit $`i`$ through the left copy of bit $`i+1`$, including both copies. The word in this interval is

```math
W[i]\, A_{z_i}\, C\, A_{z_{i+1}}\,W[i+1].
\qquad\text{(10)}
```

Every occurrence of $`1^r`$ in the entire word is exactly one full separator $`C`$. Thus each occurrence of (10) must align with a separator. The initial separator has no letters to its left. The label to the left of the final separator is a row label, so a match would require a column label on the right. The padding zeros cannot supply a nonzero column label. At a boundary between blocks both labels are row labels. Inside a block two consecutive labels are always a row label and a column label in some order. Their order determines the parity of the start and their values identify a unique block. Thus the occurrences of (10) are exactly the intervals of the same two-bit type in this block.

The intervals $`E_i`$ over all blocks are pairwise disjoint. A single zero separates consecutive intervals $`E_i,E_{i+1}`$ in a block. Reading both intervals together with this zero determines the block and the three-bit type. The resulting word therefore occurs only once in the entire linear word.

### 4.3. Counting occurrences at every length

An interval **sees** a template bit if it contains at least one of its two copies. This test depends only on positions. Fix a length $`j`$ and partition the windows in both words into two classes by the same rule on positions.

**Class I** consists of windows that see at least four bits in some block. Take four consecutive such bits. The window extends at least from the right copy of the first bit through the left copy of the fourth. In particular it contains a unique three-bit witness from the preceding subsection. The word in the window therefore occurs only once. Its length satisfies

```math
j\ge3(s+r)-1\gt k .
```

**Class II** consists of windows that see at most three bits in each block. We pair these windows occurrence by occurrence, preserving their contents.

First consider the windows that see bits in just one block and for which all $`m`$ consecutive bits seen lie at indices $`1,\ldots,11`$ of that block, where $`1\le m\le3`$. For each block and each $`m`$ the two templates still have the same counts of each type of $`m`$-bit segment when we count only these interior segments. Indeed, the only segments removed from the full count are those containing position $`0`$ or $`12`$, and the templates agree at the corresponding ends. Pair the interior segments of each type bijectively between the two templates.

For bit $`i`$ of this block, let $`L_i,R_i`$ be the positions of its left and right copies, respectively, in the entire word. If the window sees exactly the interior segment $`i,\ldots,i+m-1`$, it must lie in the half-open interval $`[R_{i-1}+1,L_{i+m})`$. Otherwise it would see a copy of a neighboring bit. This is the largest interval that avoids the adjacent copies on both sides and contains all the codewords of the segment. It starts with the trailing label of the preceding codeword, continues through a separator and all the codewords of the segment, each followed by its separator, and ends with the leading label of the next codeword.

Paired segments lie in corresponding blocks, start at positions of the same parity and have the same contents. Their maximal intervals therefore have equal lengths, agree letter by letter and have copies at the same relative positions. Translating the window by the difference of the left endpoints preserves its contents and the bits it sees. This holds even if the window reads only one copy of its first or last bit. The opposite translation gives the inverse map.

Pair the remaining class II windows at identical positions. If such a window sees bits in only one block, it sees a prefix or suffix of at most three bits of that block. If it sees bits in more than one block, it can see only the end of one block and the beginning of the next, since spanning a whole block would expose all thirteen bits. The templates agree at each of these ends. A window seeing no copy reads only letters that are independent of the template.

Thus the class II counts agree for each word. If a word occurs at least twice on either side, all its occurrences on that side belong to class II, since the contents of any class I window occur only once in the entire word. The pairing gives equally many class II occurrences on the other side, so that side cannot have a class I occurrence of this word either. This proves (1) and hence $`p_X=p_Y`$. For $`j\le k`$ all windows belong to class II, so $`X\equiv_kY`$.

### 4.4. A lower bound for the larger minimum

In each block of $`Y`$, any attractor must hit every distinct word of the form (10). It must also hit the interval spanned by each pair of consecutive intervals $`E_i,E_{i+1}`$ together with the gap between them, since the word in that interval is unique.

Project each mark in $`E_i`$ to the start $`i`$ and each mark between $`E_i`$ and $`E_{i+1}`$ to $`i`$. Ignore marks outside these intervals and gaps in this block, and discard duplicates. The first requirement ensures that every two-bit type is represented. The second ensures that at least one index in each adjacent pair is selected. These are precisely the conditions of Lemma 3. The positions used for the projections in different blocks are disjoint, so

```math
\gamma(Y)\ge9h^2.
\qquad\text{(11)}
```

### 4.5. An upper bound for the smaller minimum

In each block of $`X`$ take the eight starts in (7) and mark the first position of the separator in each corresponding $`E_i`$. Add three more sets of marks.

1. For each distinct codeword $`D_z(w)`$ that occurs, choose one copy and mark all $`s`$ of its positions. This uses at most $`4hs`$ marks.
2. At a boundary between blocks, the last codeword of one block, the separator and the first codeword of the next form a word. Choose one occurrence of each such boundary word and mark the first position of its middle separator. Both endpoint bits of the template are zero. The two labels refer either to the same row or to consecutive rows, so there are at most $`2h-1`$ distinct boundary words.
3. Mark the first position of the entire word and, if there is padding, the first padding zero. This uses at most two marks.

Consider an occurrence of any factor. If it meets the padding, it either contains the first padding zero or has an all-zero witness of the same length starting there. We may therefore restrict attention to occurrences before the padding.

- A factor meeting no codeword is a power of $`1`$ and can be hit in the initial separator.
- If the occurrence meets exactly one codeword, it can include at most portions of the adjacent separators on either side. It can be reproduced and hit at the fully marked copy of the same codeword.
- If the occurrence meets at least two codewords, it contains the entire separator between each consecutive pair it meets. Internal boundaries $`0`$ and $`11`$ in each block are marked. No two unmarked internal boundaries are adjacent, and the internal boundaries on either side of each boundary between blocks are marked. Thus every occurrence meeting three or more codewords is hit. If it meets just two consecutive codewords in the same block, use the selected pair of the same two-bit type in that block. If it crosses between blocks, use the selected copy of the same boundary word. In both cases the portions of separators on the two outer sides can be retained unchanged, and this occurrence contains the mark at the start of the middle separator.

We conclude that

```math
\gamma(X)\le8h^2+4hs+2h+1,\qquad
F_q^{*}(n,k)\ge h^2-4hs-2h-1 \quad(n\ge N_h).
\qquad\text{(12)}
```

## 5. From the number of blocks to arbitrary lengths

For $`h\ge512`$, the assumption $`q\ge2`$ and (8) give

```math
4s+2+1/h\le16\log_2 h+55\le h/2.
```

The last inequality holds at $`512`$, and the right-hand side grows faster thereafter. Thus the lower bound in (12) is at least $`h^2/2`$.

Suppose $`n\ge N_{512}`$. Among the solutions of $`N_h\le n`$ with $`h`$ a power of two, choose the largest $`h`$. Then $`n\lt N_{2h}`$ and $`4h\le n`$. In computing $`N_{2h}`$ we have $`d\le\log_q n+1`$, so $`s\le4\log_q n+9\le13M`$, while $`r\le3k\le3M`$. Hence

```math
n\lt N_{2h}\le(52h^2+1)\,16M\le848h^2M,\qquad
F_q^{*}(n,k)\gt \frac{n}{1696M}.
```

If $`n\lt N_{512}`$, then at $`h=512`$ we have $`d\le10`$ and $`s\le45`$, so

```math
n\lt N_{512}\le(13\cdot512^2+1)\,48M\lt 2^{28}M .
```

Under the assumptions $`n\ge14,\ n\gt 2k`$, Section 3 gives $`F_q^{*}(n,k)\ge1`$. Combining the two cases with Section 2 proves Theorem 1. $`\square`$

**The constants.** The conservative lower-bound constant in (2) comes from treating short lengths uniformly. If $`k=o(n)`$, among all integers satisfying $`N_h\le n`$ we can take the largest $`h`$. For each fixed block parameter $`u`$ we have $`N_u=O_u(k+1)=o(n)`$, so $`h\to\infty`$. The inequality $`h+1\le2\sqrt n`$ gives $`\lceil\log_q(2(h+1))\rceil\le\tfrac12\log_q n+3`$. Hence

```math
n\lt N_{h+1}\le13(h+1)^2(2\log_q n+k/3+20)+r .
```

Since $`r=o(n)`$, $`(h+1)^2\sim h^2`$ and $`s=O(\log h)`$ in (12), we obtain

```math
F_q^{*}(n,k)\ge(1-o(1))\frac{n}{26\log_q n+13k/3+260}.
\qquad\text{(13)}
```

In particular, when $`\log_q n=o(k)`$, $`k\to\infty`$ and $`k=o(n)`$, we have $`\liminf kF_q^{*}(n,k)/n\ge3/13`$.

## 6. The maximum gap for de Bruijn unfoldings

We return to $`q,k\ge2`$, $`N=q^k`$, $`L=N+k-1`$ and $`b=\lceil N/k\rceil`$. For brevity write $`\mathcal B=\mathcal B_{q,k}`$ and $`D=D(q,k)`$.

### 6.1. Earlier results used in the proof

[Mantaci et al., Proposition 41](https://pages.di.unipi.it/rosone/Papers/MRRRS_TCS2021.pdf#page=25) give bounds on attractor size for linear de Bruijn words. [Whittington, p. 17](https://arxiv.org/pdf/2407.15599#page=17) distinguishes the problems of choosing a cycle, choosing a cut on a given cycle and finding the worst cycle. We use the following results from three public preprints. All three links point to the same commit.

1. [The all-orders study, Theorem 1 and Sections 1.3 and 4.1 (in Chinese)](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/7375c8fcf89806bb1a81607b900f713990128337/paper.zh-CN.md) gives a cycle $`C_-`$ with the following property. If the unique start of $`0^k`$ on the cycle is $`z`$, then the cut $`s=(z+1)\bmod N`$ gives $`\gamma(T_s(C_-))=b`$. The all-zero window starts at $`N-1`$ in the unfolding, so it is the last window. At order two every unfolding attains the bound.
2. [The all-cuts study, Theorems 1 and 7 (in Chinese)](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/7375c8fcf89806bb1a81607b900f713990128337/all-cuts/paper.zh-CN.md) shows that the minimum sizes at different cuts of the same cycle differ by at most one. For fixed $`k\ge3`$, as $`q\to\infty`$, it gives $`D=\Theta_k(q^{k-1})`$.
3. [The fixed-alphabet gap study, Theorem 1 (in Chinese)](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/7375c8fcf89806bb1a81607b900f713990128337/fixed-alphabet-gap/paper.zh-CN.md) shows that for each fixed $`q\ge2`$ we have $`D=\Theta_q(q^k/k^2)`$, with the lower bound valid for every sufficiently large integer $`k`$.

We recall the part of the cut bounds that we need. Let $`\gamma_c(C)`$ be the minimum number of marks on the circle that hit all cyclic factors of lengths $`1,\ldots,N`$, allowing occurrences to cross the origin. Both on the circle and in the unfolding, each window of length $`k`$ is unique and must itself contain a mark. All longer windows are then hit as well. Each mark covers at most $`k`$ windows of length $`k`$, giving the lower bound $`b`$.

Projecting the linear marks onto the circle still hits all cyclic factors of lengths at most $`k`$. Conversely, place the circular marks in the first $`N`$ positions of the unfolding and also mark position $`N-1`$. Each circular witness of length at most $`k`$ can be read starting in the first $`N`$ positions. Any witness extending into the copied tail passes through position $`N-1`$. Cutting immediately after a mark saves the extra mark. Thus

```math
\min_s\gamma(T_s(C))=\gamma_c(C),\qquad
\gamma_c(C)\le\gamma(T_s(C))\le\gamma_c(C)+1,\qquad
\max_C\gamma_c(C)=b+D .
\qquad\text{(14)}
```

### 6.2. The boundary word determines the equivalence class

In each unfolding $`T`$ the windows of length $`k`$ list all words of that length without repetition. For lengths greater than $`k`$ the first window of length $`k`$ determines the start uniquely. Hence

```math
p_T(j)=\min\{q^j,L-j+1\}\qquad(1\le j\le L).
```

Conversely, suppose $`W\in\Sigma^L`$ and $`p_W(k)=N`$. View each word of length $`k`$ as a directed edge from its prefix of length $`k-1`$ to its suffix of the same length. Reading the windows along $`W`$ traverses every edge once. Each vertex has indegree and outdegree $`q`$, so the walk starts and ends at the same vertex. The first and last $`k-1`$ letters therefore agree. The first $`N`$ letters give the required cycle, and $`W\in\mathcal B`$.

Let $`v=T[0,k-1)=T[N,L)`$ be the boundary word. For $`u\in\Sigma^j`$ and $`1\le j\le k`$,

```math
|T|_u=q^{k-j}+|v|_u.
\qquad\text{(15)}
```

Count the contribution of the first $`N`$ starts by the right extensions of $`u`$ to length $`k`$. All remaining occurrences lie entirely in the copied tail. At $`j=k-1`$ only one word has an extra occurrence beyond the usual $`q`$. That word is $`v`$. Thus two unfoldings are $`k`$-Abelian equivalent if and only if they have the same boundary word. This is the explicit counting form of the [prefix and suffix criterion, Lemma 2.3](https://arxiv.org/pdf/1301.5104#page=4) for unfoldings. Since all windows of length $`k`$ or greater are unique, equivalent unfoldings also satisfy (1).

### 6.3. Choosing two cycles

Among the cycles satisfying $`\gamma_c(C_+)=b+D`$, choose one and denote it by $`C_+`$. Denote the cyclic starts of $`0^k`$ on $`C_-`$ and $`C_+`$ by $`z_-`$ and $`z_+`$, respectively. On each cycle take $`s_{\pm}=(z_{\pm}+1)\bmod N`$, so that we begin reading one position after the start of the all-zero window. Both words now have last window $`0^k`$ and boundary word $`0^{k-1}`$. By Section 6.1, $`\gamma(T_{s_-}(C_-))=b`$ and $`\gamma(T_{s_+}(C_+))\ge b+D`$. The minimum size for any unfolding lies in $`[b,b+D+1]`$. Together with (15) this proves (3).

Given any $`w\in\Sigma^k`$, start both of these cycles at $`w`$. Their common boundary word is the prefix of $`w`$ of length $`k-1`$. The minimum attractor size of the first unfolding is at most $`b+1`$ and that of the second is at least $`b+D`$. Thus with the common first window prescribed, the maximum gap lies between $`\max\{0,D-1\}`$ and $`D+1`$. The same bounds hold if we prescribe only the common boundary word. The same two cycles work for every prescribed word. Only the cuts need to change.

Substitution of the results in Section 6.1 proves Theorem 2. For fixed $`k\ge3`$ as $`q\to\infty`$ the same argument gives order $`\Theta_k(q^{k-1})`$. At order two, hitting each constant two-letter word ensures that every letter is hit. A grid of spacing two already attains $`b`$, and the maximum gap among the original unfoldings is zero.

### 6.4. Two ternary unfoldings that can be checked by hand

Take the [ternary order-three example attaining the bound in the all-orders study](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/7375c8fcf89806bb1a81607b900f713990128337/data/ternary-three.txt) and the [cycle in Section 10.3 of that study (in Chinese)](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/7375c8fcf89806bb1a81607b900f713990128337/paper.zh-CN.md). First compare $`T_0(A)`$ and $`T_0(B)`$. In each case start at the first letter shown below and append `00`.

```text
A = 002102202001201011222121110
B = 000222021221012010011121102
```

A direct scan shows that each three-letter word occurs once. The letter counts are $`11,9,9`$. Among the two-letter words, `00` occurs four times and each of the others three times. With only nine marks, each mark must cover exactly three starts of three-letter windows, and the nine sets of starts must be disjoint. From left to right the only possible marks are $`\{2,5,\ldots,26\}`$. On $`T_0(A)`$ these marks hit every two-letter word. On $`T_0(B)`$ they miss only `01`, whose starts are $`12,15,18`$. The constant three-letter words ensure that every letter is hit. On the second unfolding it suffices to add position $`12`$. The two minima are therefore nine and ten.

These unfoldings share the boundary word `00`, but their last windows are `000` and `200`, respectively. To obtain `000` as the last window in both unfoldings as in Section 6.3, note that the all-zero windows on the two cycles start at $`26,0`$, respectively. We must therefore take $`T_0(A)`$ and $`T_1(B)`$. On the latter unfolding the nine-mark grid misses only `21`, whose starts are $`6,9,21`$. Adding position $`6`$ suffices. This pair also has minimum sizes nine and ten and can be used directly for the extension in Section 7.1.

## 7. The full complexity function after extending the length

Keep $`q,k,N,L,b,D`$ fixed, take any integer $`t\ge0`$ and put $`n=L+t`$. Define

```math
P(j)=\min\{q^j,N,n-j+1\},\qquad
\mathcal P=\{W\in\Sigma^n:p_W(j)=P(j)\ (1\le j\le n)\}.
```

Here $`P(j)`$ is constant from length $`k`$ through length $`k+t`$, with value $`N`$. For $`t=0`$ we have $`\mathcal P=\mathcal B`$.

**Theorem 4.** For every $`t\ge0`$,

```math
D\le\Delta_k^{*}(\mathcal P)\le\Delta_k(\mathcal P)\le D+3.
\qquad\text{(16)}
```

When $`t\ge1`$ the two conditions $`p_W(k)=p_W(k+1)=N`$ characterize membership in $`\mathcal P`$. This characterization follows from the known shape of the complexity function of a finite word. Section 7.2 also proves the property of window positions needed for (16). For every $`t`$ we have $`\Delta_{k+1}(\mathcal P)=0`$.

### 7.1. Appending zeros after an all-zero last window

Among unfoldings with last window $`0^k`$, take any $`T`$ and write $`W=T0^t`$. Since $`T`$ has a unique all-zero window of length $`k`$, the final zero run of $`W`$ has length exactly $`k+t`$. By (15),

```math
|W|_u=q^{k-j}+\mathbf{1}_{\{u=0^j\}}(k-j+t)
\qquad (u\in\Sigma^j,\ 1\le j\le k).
```

Any factor of length at least $`k`$ containing a nonzero letter contains a window of length $`k`$ with a nonzero letter. This window occurs only once. Thus for $`k\le j\le n`$ all repetitions come from the final zero run, giving

```math
p_W(j)=n-j+1-\max(0,k+t-j)=\min\{N,n-j+1\}.
```

All these words $`W`$ therefore belong to $`\mathcal P`$, are pairwise $`k`$-Abelian equivalent and satisfy (1).

We also have the exact equality $`\gamma(W)=\gamma(T)`$. In passing from $`T`$ to $`W`$ the original marks already hit the original last window, so every all-zero factor has a witness in the final zero run. Each window of length $`k`$ containing a nonzero letter is still unique and still contains a mark. This also covers longer factors containing a nonzero letter. Conversely, take an attractor of $`W`$ and discard the marks on the appended positions. Every occurrence of a factor of length at most $`k`$ containing a nonzero letter lies in $`T`$, so such factors still have witnesses. If any marks were discarded, add one mark in the original last window. Otherwise the witness for the entire final zero run already contains a mark in the original last window. Thus every all-zero factor and every window of length $`k`$ is hit, giving an attractor of $`T`$ without increasing the number of marks.

Extending the two unfoldings paired by their all-zero last windows in Section 6.3 proves the lower bound in (16). For this subfamily the upper bound is still $`D+1`$. We next give an upper bound for the entire family with the prescribed complexity function.

### 7.2. Two values of the complexity function determine all lengths

Suppose $`t\ge1`$ and $`p_W(k)=p_W(k+1)=N`$. Anisiu and Cassaigne (2004) describe the shape of the complexity function of a finite word in [Theorem 5](https://ictp.acad.ro/anisiu/papers/2004-Anisiu-Cassaigne-Properties.pdf#page=7) and [Theorem 6](https://ictp.acad.ro/anisiu/papers/2004-Anisiu-Cassaigne-Properties.pdf#page=8). It first increases strictly, then stays constant and finally decreases by one at each step to $`p_W(n)=1`$. Here all words of length $`k`$ occur, so for $`1\le j\le k`$ we have $`p_W(j)=q^j`$. The two consecutive values equal to $`N`$ show that the constant part starts at $`k`$ and ends at $`n-N+1=k+t`$. This gives $`P`$.

To transfer marks in Section 7.3 we also need to locate the occurrences of windows that have appeared earlier. We give a direct proof that their starts form an interval and satisfy (17). This also yields the entire complexity function independently.

Put $`m=n-k+1=N+t`$ and list $`v_z=W[z,z+k)`$ in their original order, $`0\le z\lt m`$. First view the $`v_z`$ as vertices, with each pair of consecutive windows giving a directed transition. Distinct transitions correspond bijectively to factors of length $`k+1`$, so there are exactly $`N`$ vertices and $`N`$ distinct transitions.

Let $`i`$ be the index of the first repeated vertex. Write $`v_i=v_a`$ with $`a\lt i`$ and put $`d=i-a`$. By the time we read $`v_i`$ we have seen $`i`$ distinct vertices and $`i`$ distinct transitions, since the steps taken so far have distinct source vertices. There are $`N-i`$ unseen vertices left. The first visit to each requires a new transition, exhausting the remaining supply.

Thus after $`v_i`$, every previously unused transition must lead to a new vertex on its first use. Until we first leave the set of known vertices, the walk can only repeat periodically from $`v_a`$, following the unique successor already used at each step. Once the walk reaches a new vertex, its next step, if any, must use a new transition. All subsequent vertices are therefore new. The walk makes $`t`$ repeat visits in total, so the indices of these visits form exactly the interval $`[i,e)`$, where

```math
e=i+t,\qquad v_z=v_{z-d}\quad(i\le z\lt e).
\qquad\text{(17)}
```

We allow $`e=m`$.

For $`0\le j\le n-k`$, the contents of a window of length $`k+j`$ are uniquely determined by its $`j+1`$ consecutive vertices. If its start $`z`$ satisfies $`i\le z`$ and $`z+j\lt e`$, (17) reproduces the occurrence by shifting it $`d`$ places to the left. At any other start, either the first vertex itself occurs for the first time or the sequence includes the first occurrence of $`v_e`$. In either case the sequence cannot have appeared earlier. The latter case arises only when $`e\lt m`$. Thus the number of windows of length $`k+j`$ whose contents have already appeared is exactly $`\max(0,t-j)`$, giving $`p_W(k+j)=\min\{N,n-k-j+1\}`$. Every word shorter than the original window length occurs as well, so $`W\in\mathcal P`$. The converse follows directly from the definition of $`P`$.

### 7.3. Rearranging at most three intervals and transferring marks

Now view the $`v_z`$ as edges between words of length $`k-1`$. Retaining all first occurrences gives two directed walks

```math
A=(v_0,\ldots,v_{i-1}),\qquad B=(v_e,\ldots,v_{m-1}).
```

Together they contain every edge exactly once. The full graph has equal indegree and outdegree at each vertex. If $`B`$ is empty, $`A`$ is closed. If $`A`$ ends where $`B`$ starts, $`AB`$ is closed. In the remaining case, the multiset of the two initial vertices must equal the multiset of the two terminal vertices, so the walks $`A,B`$ are individually closed. The start of $`B`$ is then the terminal vertex of $`v_{e-1}`$. Repeated use of (17) shows that $`A`$ contains the edge $`v_{e-1}`$. When $`A`$ visits that vertex we can therefore insert the entire walk $`B`$.

The resulting Euler tour is a concatenation of at most three contiguous intervals of window starts in the original word, with the order inside each interval unchanged. Outputting the first letter of each edge in turn gives a de Bruijn cycle $`C`$. We partition the **starts** of the windows of length $`k`$. The corresponding intervals of letters may overlap.

Take a minimum circular attractor of $`C`$. For each mark, take the edge starting at the marked position and move the mark to the start of the first occurrence of that edge in $`W`$. Also mark the last start in each nonempty interval of starts. This adds at most three marks.

Any circular witness of length at most $`k`$ can be read in full from the first occurrence of its initial edge in $`W`$, since all $`k`$ letters of that edge are retained. If the witness stays within its interval of starts, the original mark has moved with it. If it extends beyond the last start of the interval, it contains the added mark there. In particular, each word of length $`k`$ is unique on the circle, so in $`W`$ the first occurrence of every window of length $`k`$ actually contains a mark.

Finally consider any occurrence of length $`k+j`$ with $`j\gt 0`$, starting at $`z`$. If the initial window is a first occurrence, it is hit. Otherwise $`i\le z\lt e`$. If $`z+j\ge e`$, then $`e\lt m`$ and the occurrence contains the marked window $`v_e`$. If $`z+j\lt e`$, use (17) to shift the entire occurrence $`d`$ positions to the left. Repeat until its start lies in $`[a,i)`$. This gives a witness for the same word whose first window is hit. Thus

```math
b\le\gamma(W)\le\gamma_c(C)+3\le b+D+3 .
```

The lower bound follows from the $`N`$ distinct words of length $`k`$. The upper bound holds for every word with the prescribed complexity function, independently of any frequency comparison with another word. Together with (3) for $`t=0`$ this proves (16).

### 7.4. Matching one more order

A word is uniquely determined by the counts of factors of lengths at most $`k+1`$ if and only if its $`(k+1)`$-Abelian equivalence class is a singleton. Karhumäki, Puzynina, Rao and Whiteland give a general necessary and sufficient condition for singleton classes in terms of return words in [Proposition 5.3](https://arxiv.org/pdf/1605.03319#page=9). For Theorem 4 we give a direct proof, using outdegrees in the transition graph, of a sufficient condition involving only two values of the complexity function.

Suppose the word has length at least $`k`$ and satisfies $`p_W(k+1)\le p_W(k)`$. For length exactly $`k`$ set $`p_W(k+1)=0`$. The counts of all words of lengths $`k,k+1`$ uniquely determine $`W`$.

Use the distinct factors of length $`k`$ in the word as vertices and its distinct factors of length $`k+1`$ as transitions. Evaluating $`|W|_u-\sum_{c\in\Sigma}|W|_{cu}`$ for each length-$`k`$ word $`u`$ recovers the first vertex. The number of uses of every transition is known. Count outdegrees by distinct transitions. At most one vertex has outdegree zero, since it can occur only at the end of the walk. If all outdegrees are at most one, follow the walk from the first vertex for the given number of steps. Otherwise, since there are at most as many distinct transitions as vertices, exactly one branch vertex has outdegree two, one terminal vertex has outdegree zero and all other vertices have outdegree one.

Follow each outgoing edge from the branch vertex until the walk returns to that vertex or reaches the terminal vertex. There is no choice along the way. Both outgoing edges were used, so neither can lead into another cycle with no exit. Exactly one branch must lead to the terminal vertex and can be taken only last. The other returns to the branch vertex. The count of the first edge of this returning branch determines how many times it is traversed. The entire order is forced. The first window and the new letter read at each step recover the whole word.

Every word in $`\mathcal P`$ satisfies $`p_W(k+1)\le p_W(k)`$, so $`\Delta_{k+1}(\mathcal P)=0`$. This proves Theorem 4. $`\square`$

In summary, for each fixed $`q\ge2`$, as $`k\to\infty`$, (16) shows uniformly over all $`t\ge0`$ that the maximum gap is $`\Theta_q(q^k/k^2)`$. If we fix $`q,k`$ and increase $`t`$, the maximum gap for this complexity function has an upper bound independent of $`t`$, whereas the general maximum gap grows without bound with $`n`$.

## 8. A complete criterion for zero gap at short lengths

Section 2 covers all $`n\le2k`$. When $`n\ge6`$ and $`n\ge2k+2`$, Section 3.1 gives a separation satisfying (1). For $`n=2k+1`$, Section 3.2 covers $`k=5`$ and all $`k\ge7`$. To complete (2a) we need only two finite enumerations.

### 8.1. Enumeration and verification

Applying the same bijective renaming of letters to both words preserves both statistical conditions and both minimum sizes. Number the letters used as $`0,1,\ldots`$ in order of first occurrence. Read a single word from left to right. For a pair, read the first word and then the second. This avoids any a priori bound on the number of available letters.

For each word $`W`$ to be checked and each of its nonempty factors $`u`$, form the set

```math
R_u=\bigcup_{i:\,W[i,i+|u|)=u}\{i,\ldots,i+|u|-1\}.
```

Enumerate subsets of positions in increasing order of size. The first subset intersecting every $`R_u`$ gives the exact minimum.

**Lengths at most five.** Start with the empty word. At each step append any letter already used or the least unused letter. This enumerates exactly the words up to renaming. The numbers of classes at lengths $`1,\ldots,5`$ are $`1,2,5,15,52`$, respectively. For each of these $`75`$ words, $`\gamma`$ equals the number of letters actually present, namely $`p_W(1)`$. Thus no separation occurs in this range.

**Length $`2k+1`$.** Enumerate only ordered pairs of distinct words. For $`k=1`$ generate each word $`X`$ of length three by the preceding rule and let $`Y`$ range over its permutations other than itself, removing duplicates. At each subsequent step use all equivalent pairs of order $`k-1`$ to generate candidates of order $`k`$. Retain pairs with matching short-word frequencies. **Do not filter by factor complexity at this stage.**

Completeness follows directly from [Karhumäki, Saarela and Zamboni, Lemma 2.5 (p. 6)](https://arxiv.org/pdf/1301.5104#page=6). If $`k\ge2`$ and $`X\equiv_kY`$, then (5) and its suffix analogue show that the first letters agree and the last letters agree. For every $`1\le j\le k-1`$, deleting the first and last letters removes exactly two occurrences of length $`j`$, the prefix and the suffix. Even if their contents agree, the two starts are distinct and we subtract both occurrences. The corresponding prefixes and suffixes agree between the words, so the two interior words are still $`(k-1)`$-Abelian equivalent. They have length $`2(k-1)+1`$ and remain distinct.

Conversely, extend each pair of interior words by a common first letter and a common last letter. If the interior words use $`m`$ letters in total, the first letter can be an old letter or the new letter $`m`$. The last letter can be any letter now in use or a further new letter. This includes using the same new letter at both ends and introducing two distinct new letters. Check the count of each word of lengths one through $`k`$ again and remove duplicates up to simultaneous renaming. This gives all equivalent pairs. Check factor complexity at the remaining lengths only when computing the gaps at this order.

### 8.2. Enumeration results

The table counts ordered pairs up to simultaneous renaming. The last two columns include only pairs satisfying both statistical conditions.

| $`k`$ | Equivalent pairs of distinct words | Of these, with equal complexity | Gap zero | Gap one |
|---:|---:|---:|---:|---:|
| 1 | 11 | 11 | 11 | 0 |
| 2 | 21 | 21 | 21 | 0 |
| 3 | 40 | 40 | 40 | 0 |
| 4 | 60 | 60 | 60 | 0 |
| 5 | 94 | 94 | 90 | 4 |
| 6 | 118 | 118 | 118 | 0 |

No row contains a larger gap. To reproduce both enumerations, run the [finite verification program](verification/boundary.py) from the directory containing this paper with Python 3.10 or later and assertions enabled. It uses only the standard library.

```sh
python -B verification/boundary.py
```

These finite exclusions hold for every available alphabet size, since restricting the number of letters used to at most $`q`$ can only reduce the set of candidates. For every choice of parameters with positive gap, Section 3 gives a binary pair satisfying (1). This proves that the two maxima vanish exactly in the cases listed in (2a). For the remaining cases with $`n\lt14`$, a gap of at least one suffices for the lower bound in (2). Section 2 still supplies the upper bound.

## 9. Scope of the results

For general linear words the maximum gap depends jointly on the length, the number of available letters and the order of the frequency comparison. The bounds in (2) determine the order of growth wherever the gap is positive. We have not determined the best universal constants or the exact maximum for every choice of parameters. Requiring every letter of an alphabet whose size varies with $`n`$ to occur changes the problem. For example, when $`q=n`$ and every letter must occur, the minimum size is always $`n`$.

For de Bruijn unfoldings, (15) reduces frequency matching to the choice of cuts. Equations (3) and (16) give finite comparisons for each pair $`q,k`$. Their asymptotic orders rely on the earlier results in Section 6.1. When $`q,k`$ grow together, neither comparison determines a uniform asymptotic formula for $`D(q,k)`$. The result for the prescribed complexity function also allows the two words to have different optimal sets of marks.
