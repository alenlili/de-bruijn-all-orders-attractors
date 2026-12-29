# The exact order of the worst-case additive gap for de Bruijn cycles over a fixed alphabet

**Research preprint · 2026-12-29 · v1.** This work has not undergone external peer review.

[中文全文](paper.zh-CN.md) · [Reproduction guide](README.md) · [Earlier study](../all-cuts/paper.zh-CN.md)

**Abstract.** Starting at a cut of a $`q`$-ary de Bruijn cycle of order $`k`$, read one turn and then $`k-1`$ more letters. Every length-$`k`$ window must contain a mark, so a string attractor needs at least $`\lceil q^k/k\rceil`$ marks. For each fixed $`q\ge 2`$, the worst cycle requires $`\Theta_q(q^k/k^2)`$ additional marks even at its best cut. The upper bound holds at every cut of every cycle. We prove it by sampling one occurrence of each short word and counting the possible sequences of positions marked by a greedy algorithm. A single cycle enforces the lower bound at every cut, even if we require hits only for words of lengths $`k-1`$ and $`k`$. The key is to arrange the occurrences of a sequence of short words so that their starting residues decrease by one modulo $`k`$ from one word to the next. Within each segment, length-$`k`$ windows then tile the gap between consecutive chosen short occurrences exactly.

## 1. Problem and main result

Let $`q,k\ge 2`$ be integers and take the alphabet $`\Sigma=\mathbb Z/q\mathbb Z`$. Write

```math
N=q^k,\qquad L=N+k-1,\qquad b=\lceil N/k\rceil,\qquad S=kb-N.
```

All indices are zero based. A $`q`$-ary de Bruijn cycle $`C`$ of order $`k`$ is a cyclic word of length $`N`$ in which every word of length $`k`$ has exactly one cyclic start. The unfolding at a cut $`s\in\mathbb Z_N`$ is the linear word $`T_s[i]=C[s+i]`$ for $`0\le i<L`$, with indices on the right taken modulo $`N`$.

A set $`P`$ of positions **hits** a word if at least one occurrence of the word contains a position in $`P`$. A string attractor hits every nonempty factor. Write $`\gamma(T_s)`$ for its minimum size. On the circle we require hits for all cyclic factors of lengths $`1,\ldots,N`$, allowing occurrences to cross the origin. Write $`\gamma_c(C)`$ for the minimum size of a circular attractor. We study offline minima and follow [§1 of the all-cuts study](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/fbf7c168dd7818fdbfbf69093ed95872ccd65b40/all-cuts/paper.zh-CN.md) in defining

```math
D(q,k)=\max_C\min_{s\in\mathbb Z_N}\bigl(\gamma(T_s)-b\bigr).
```

**Theorem 1.** For every fixed $`q\ge2`$, as $`k\to\infty`$,

```math
\boxed{D(q,k)=\Theta_q\!\left(\frac{q^k}{k^2}\right).}
```

More precisely, for any fixed real number $`x`$ with $`1<x<q`$, put

```math
C_q(x)=\log_x\!\left(1+\frac{x}{(1-q^{-1})(q-x)}\right).
```

Then

```math
\frac{1}{8q^{12}}
\ \le\ \liminf_{k\to\infty}\frac{k^2D(q,k)}{q^k}
\ \le\ \limsup_{k\to\infty}\frac{k^2D(q,k)}{q^k}
\ \le\ C_q(x).
\tag{1}
```

For example, one may take $`x=\sqrt q`$. The finite upper bound (3) holds at every cut of every cycle whenever $`k>C_q(x)`$. It gives a uniform upper bound of $`C_q(x)+o(1)`$ on the normalized gap, though the marks may depend on the cut. For every $`\varepsilon>0`$ and all sufficiently large $`k`$, there is a cycle on which every cut $`s`$ satisfies $`k^2(\gamma(T_s)-b)/q^k\ge 1/(8q^{12})-\varepsilon`$. Inequality (1) still holds if we require hits for all words of lengths $`k-1`$ and $`k`$ only. The proof does not assume that $`q`$ is prime or that $`k\mid N`$.

**Previous bounds and improvements.** For fixed $`q`$, Theorem 5, Lemma 6 and Corollary 10 of the all-cuts study give an upper bound of $`O_q(N\log k/k^2)`$ and a lower bound of $`\Omega_q(N/k^7)`$. Here we remove the factor $`\log k`$ from the upper bound. Two improvements give the lower bound. First, we arrange about $`2k`$ groups of short occurrences in each segment. Counting marks in excess of the first in each long window, we obtain a total over the **whole circle** of at least $`k-O_q(\log k)`$ times the number of segments. Second, we can splice $`\Omega_q(N/k^2)`$ such segments into a single cycle without interrupting any of them. Each segment uses $`\Theta_q(k^2)`$ edges, so this is the correct order for the number of segments of this length.

**Reduction to the circle.** For $`1\le j\le k`$, each word of length $`j`$ has $`q^{k-j}`$ cyclic starts, as we see by counting its right extensions to length $`k`$. Each occurrence can be read starting in the first $`N`$ positions of $`T_s`$. The unfolding has exactly $`N`$ length-$`k`$ windows. As on the circle, their words are distinct, so every window itself must contain a mark. Each mark lies in at most $`k`$ such windows, giving the lower bound $`b`$ for both minima. Once all long windows are hit, every longer occurrence also contains a mark.

Projecting the linear marks onto the circle preserves every witness of length at most $`k`$, so $`\gamma_c(C)\le\gamma(T_s)`$. Conversely, cut immediately after a mark of a minimum circular attractor and place all its marks in the first $`N`$ positions of the unfolding. Every circular witness of length at most $`k`$ can be read starting in those positions. If it extends into the copied tail, it passes through the marked position $`N-1`$. Thus

```math
\min_s\gamma(T_s)=\gamma_c(C),\qquad D(q,k)=\max_C\gamma_c(C)-b .
\tag{2}
```

This is the part of Theorem 1 of the all-cuts study that we need. The same projection and lifting argument applies when only the two specified lengths are required.

## 2. Sampling occurrences and counting greedy mark positions

Fix any cycle $`C`$ and cut $`s`$. For each length $`1,\ldots,k-1`$ and each word of that length, choose one occurrence uniformly among those starting in $`[0,N)`$. The occurrence may end in the copied tail. Make the choices independently for different words. Hitting the chosen occurrence intervals and all length-$`k`$ windows gives a full string attractor.

Scan these intervals in nondecreasing order of their rightmost positions. Whenever an interval is still unhit, mark its right endpoint. Write $`y_1<y_2<\cdots`$ for the marked positions and set $`y_0=-1`$. The interval that triggers the $`i`$th mark lies strictly to the right of $`y_{i-1}`$. Also $`y_i-y_{i-1}\le k`$, since otherwise the length-$`k`$ window starting at $`y_{i-1}+1`$ would already have forced a mark. We can therefore write

```math
u_i=k-(y_i-y_{i-1})\in\{0,\ldots,k-1\}.
```

**Lemma 2.** Given $`a`$ nonnegative integers $`u_1,\ldots,u_a`$, the probability that the algorithm places at least $`a`$ marks and that the first $`a`$ marks yield exactly these values is at most $`\prod_{i=1}^a w(u_i)`$, where

```math
w(0)=1,\qquad w(u)=\frac{q^{-u}}{1-q^{-1}}\quad(u\ge1).
```

**Proof.** The prescribed values determine $`y_i=ik-1-\sum_{j=1}^i u_j`$ uniquely. Impossible sequences have probability zero. For $`u_i>0`$, the triggering interval must have length $`k-v_i`$ for some $`u_i\le v_i\le k-1`$. Its right endpoint is known, so each $`v_i`$ determines a single interval.

Fix $`v_i`$ for every index with $`u_i>0`$. If any of the resulting intervals is outside the sampling range, or if two spell the same short word, the intervals cannot all be chosen. In the latter case their right endpoints are distinct and we sample only once for each short word. Otherwise independence across words gives probability $`\prod_{i:u_i>0}q^{-v_i}`$ that all these intervals are chosen. Independence is used for the prescribed intervals only. The greedy steps need not be independent. We retain only these necessary conditions and drop the constraints for $`u_i=0`$. In the union bound over all assignments of the $`v_i`$, each positive $`u_i`$ contributes a factor of at most $`\sum_{v\ge u_i}q^{-v}=w(u_i)`$. $`\square`$

If the algorithm places at least $`a`$ marks, then $`y_a\le L-1`$, or equivalently $`\sum_{i=1}^a u_i\ge ak-L`$. For $`1<x<q`$, every such sequence satisfies $`x^{L-ak+\sum_i u_i}\ge1`$. Multiplying by this factor and extending the sum to all sequences of $`a`$ nonnegative integers, we obtain from Lemma 2

```math
\begin{aligned}
\Pr(\text{at least }a\text{ marks})
&\le x^{L-ak}\left(\sum_{u\ge0}w(u)x^u\right)^a\\
&=x^{L-ak}\left(1+\frac{x}{(1-q^{-1})(q-x)}\right)^a
=x^{L-a(k-C_q(x))}.
\end{aligned}
```

When $`k>C_q(x)`$, take $`a=\lfloor L/(k-C_q(x))\rfloor+1`$. The last bound is strictly less than one, so some choice of occurrences gives

```math
\gamma(T_s)\le\left\lfloor\frac{N+k-1}{k-C_q(x)}\right\rfloor .
\tag{3}
```

Subtracting $`b\ge N/k`$ and multiplying by $`k^2/N`$ gives

```math
\frac{k^2(\gamma(T_s)-b)}{N}
\le \frac{kC_q(x)}{k-C_q(x)}+\frac{k^2(k-1)}{N(k-C_q(x))}.
```

The right-hand side is independent of $`C,s`$ and tends to $`C_q(x)`$. This proves the upper bound in (1).

## 3. Groups of starts with decreasing residues

We measure interval lengths by the number of positions. Within each segment of the circle, unwrap the starts in the forward direction and compute residues modulo $`k`$ in these local integer coordinates.

**Lemma 3.** Let $`n\ge2`$. Suppose there are $`G\ge1`$ disjoint segments of consecutive cyclic starts. Each segment contains $`n`$ groups of starts in order. Group $`i`$ consists of all the starts of a particular word of length $`k-1`$ on the entire circle, namely

```math
t_i,\ t_i+k,\ \ldots,\ t_i+(q-1)k,\qquad 0\le i<n.
```

Suppose $`t_i+(q-1)k<t_{i+1}`$ and $`t_{i+1}-t_i\equiv-1\pmod k`$ for $`0\le i<n-1`$. If a set $`P`$ of circular marks hits every word of length $`k`$ and the word specified by each group, then

```math
k|P|-N\ \ge\ G(n-k+1).
\tag{4}
```

**Proof.** Choose one occurrence containing a mark in each group. List the $`Gn`$ chosen starts in cyclic order. Consider consecutive chosen starts $`h,h+d`$ at forward distance $`d`$, including the pair from the last start back to the first. The number of marks in the half-open interval $`[h,h+d)`$ is at least

```math
\left\lfloor\frac{d+1}{k}\right\rfloor.
```

If $`d<k-1`$, this bound is zero. Otherwise first take the hit occurrence $`[h,h+k-1)`$ and pack as many disjoint length-$`k`$ windows as possible from the left into the remaining $`d-(k-1)`$ positions. Each such window spells a word that occurs only once, so it contains a mark.

Within a segment the chosen starts of consecutive groups differ by a positive integer congruent to $`-1`$ modulo $`k`$. Thus $`d+1`$ is a multiple of $`k`$ and the floor loses nothing. Only the $`G`$ gaps from the last group of one segment to the first group of the next can leave a remainder, at most $`k-1`$ each. The half-open intervals partition the circle and the distances $`d`$ sum to $`N`$, so

```math
k|P|\ge N+Gn-G(k-1).
```

The argument allows short occurrences to overlap across segment boundaries. $`\square`$

Each circular mark belongs to exactly $`k`$ long windows. Thus the left-hand side of (4) sums the number of marks minus one over all long windows. We will take $`n=2k-O_q(\log k)`$. Dividing this total over the entire circle by $`G`$ then gives at least $`k-O_q(\log k)`$. This average includes the gaps between segments.

## 4. Splicing rotation classes into a segment

### 4.1. Rotation cycles and splice points

Use the directed de Bruijn graph with words of length $`k-1`$ as vertices. Each word of length $`k`$ is an edge from its length-$`(k-1)`$ prefix to its length-$`(k-1)`$ suffix. As we follow a closed walk, we emit the first letter of each edge. Consecutive edges overlap in $`k-1`$ letters, so the cyclic length-$`k`$ window starting at any step spells the label of that edge. An Euler tour traversing each edge exactly once therefore gives the required cycle.

Index the coordinates of a length-$`k`$ word by $`\mathbb Z_k`$. The distinct rotations in each rotation class, read in order by shifting one place to the left at each step, form a closed walk called a *rotation cycle*. These cycles partition the edges. A word with $`k`$ distinct rotations is *primitive* and its rotation cycle has length $`k`$. For a representative $`w`$ and a coordinate $`r`$, write

```math
V_r(w)=w_{r+1}w_{r+2}\cdots w_{r+k-1}.
```

At this vertex of the rotation cycle the next edge starts at coordinate $`r+1`$ and has label $`V_r(w)w_r`$. One step takes us from the vertex at coordinate $`r`$ to the vertex at coordinate $`r+1`$. Two words differing only at coordinate $`r`$ share the vertex at $`r`$, so we can switch cycles there. Write $`w[r\gets x]`$ for the result of setting coordinate $`r`$ of $`w`$ to $`x`$.

For each segment we choose an external word that determines all its cycles, as detailed in §§5–6. A segment uses $`n\ge2`$ main cycles $`X_i`$, each with $`q`$ branch cycles, for $`0\le i<n`$. We identify cycles with their representatives for now and impose the following conditions.

1. $`X_i,X_{i+1}`$ differ only at coordinate $`c_i`$ for $`0\le i<n-1`$. The entry coordinate of the first cycle is $`c_{-1}=1`$. Set $`c_{n-1}=c_{n-2}`$.
2. On $`X_i`$ go from the entry $`c_{i-1}`$ to $`c_i`$ in order of increasing coordinates, making a full turn if the endpoints coincide. The open arc contains a designated coordinate $`f_i`$ at which $`X_i`$ is zero.
3. Put $`Y_i=X_i[f_i\gets 1]`$. Choose $`r_i\ne f_i`$ with $`r_{i+1}\equiv r_i-1\pmod k`$ for consecutive indices. The representatives of the $`i`$th group of branch cycles are $`Y_i[r_i\gets x]`$ for $`x\in\Sigma`$, including $`Y_i`$ itself.
4. All these representatives across all segments are primitive and belong to pairwise distinct rotation classes.

### 4.2. Order of traversal

At $`f_i`$ on $`X_i`$, splice in the cycle of $`Y_i`$. Follow it from $`f_i`$ to $`r_i`$. Before continuing, traverse each of the other $`q-1`$ branch cycles in turn, making a full turn from $`r_i`$ back to $`r_i`$ on each. Then complete the cycle of $`Y_i`$ back to $`f_i`$. Since $`r_i\ne f_i`$, the traversal includes a departure from $`r_i`$ on $`Y_i`$ itself.

This gives $`q`$ departures from $`V_{r_i}(Y_i)`$ spaced exactly $`k`$ steps apart. These departures use the edges $`V_{r_i}(Y_i)x`$ for $`x\in\Sigma`$, exhausting all outgoing edges of the vertex. They therefore give all the starts of this length-$`(k-1)`$ word in the final Euler tour.

Start at the entry of $`X_0`$. For $`i<n-1`$, when we reach the designated $`c_i`$ on $`X_i`$, splice in the entire remaining closed walk starting on $`X_{i+1}`$. Finish $`X_i`$ only upon returning. If the entry coincides with $`c_i`$, make a full turn before the splice. Condition 2 ensures that we finish the $`i`$th group of branch cycles before entering the next main cycle. Switching cycles preserves the vertex coordinate and each edge traversal increases the coordinate by one. Hence the first start $`t_i`$ in group $`i`$ of this segment satisfies

```math
t_i-t_0\equiv r_i-r_0\equiv-i\pmod k.
```

The segment is a closed walk of length $`(q+1)nk`$ from $`V_1(X_0)`$ back to itself. As long as each segment remains contiguous in the final Euler tour, its groups of starts satisfy Lemma 3.

## 5. Assigning addresses and distinguishing branch cycles

Fix $`q`$ and take $`k`$ sufficiently large. In this section we distinguish the representatives in a fixed coordinate system. Section 6 rules out coincidences under nontrivial rotations.

### 5.1. Coordinates, addresses and times

Set

```math
p=\lceil\log_q(2k)\rceil,\qquad H=5+q(p-2),\qquad n=2k-H-1.
\tag{5}
```

Then $`p\ge2`$, $`H=O_q(\log k)`$ and $`k<n<2k\le q^p`$. Designate $`p`$ address coordinates

```math
d_0=0,\qquad d_j=-5-q(j-1)\quad(1\le j<p)
```

and two ordered lists of four auxiliary coordinates each

```math
F_-=(-1,-2,-3,-4),\qquad F_+=(2,3,4,5).
```

Let $`B`$ be the union of the address and auxiliary coordinates, so that $`|B|=p+8`$. On the remaining coordinates $`E=\mathbb Z_k\setminus B`$ take an external word $`z`$ with zeros at the two guard positions $`1,6`$. Both $`B`$ and the guard positions lie in the short arc $`[-H,6]`$. The other positions in this arc remain free external coordinates.

Put

```math
r_i=n-k-i\pmod k,\qquad I=n-k+5,\qquad 0\le i<n.
```

The coordinate $`r_i`$ reaches $`d_0`$ at time $`i_0=n-k`$ and $`d_j`$ at time

```math
i_j=I+q(j-1)\qquad(1\le j<p).
\tag{6}
```

All these times lie in $`[n-k,k-1]`$, with the last exactly $`k-1`$. Adding or subtracting $`k`$ takes each time outside $`[0,n-1]`$, so each address coordinate is reached exactly once.

Let $`m_i`$ be the least nonnegative residue of $`i-I`$ modulo $`q^p`$. Write its ordinary base-$`q`$ expansion as

```math
m_i=\sum_{j=0}^{p-1} b_{i,j}q^j,\qquad 0\le b_{i,j}<q,\qquad b_{i,p}=0.
```

The main representative $`X_i`$ agrees with $`z`$ on $`E`$, has zeros at all auxiliary coordinates and has address

```math
a_i(d_j)=b_{i,j}-b_{i,j+1}\pmod q.
\tag{7}
```

Summing from the highest digit down recovers all the $`b_{i,j}`$. Since the $`m_i`$ are distinct, so are the addresses. Passing from $`m_i`$ to $`m_{i+1}`$ adds one modulo $`q^p`$. This increments each digit in an initial block $`0,\ldots,j`$ by one modulo $`q`$ and leaves all higher digits fixed. For the transition from $`q^p-1`$ to zero, take $`j=p-1`$. Thus only $`d_j`$ changes in (7), and we set $`c_i=d_j`$. If $`c_i\ne0`$, we must have $`b_{i,0}=q-1`$, so at least one of any two consecutive changes is at coordinate $`0`$. This gives a Gray code path for every integer $`q\ge2`$.

### 5.2. Choosing auxiliary coordinates

On each main cycle, the open arc in condition 2 of §4.1 contains at least one full list of auxiliary coordinates. The first cycle starts at $`1`$ and passes through all of $`F_+`$ before reaching any address coordinate. On an intermediate cycle ending at $`0`$ we can use $`F_-`$. If the endpoint is nonzero, the entry is $`0`$ and we can use $`F_+`$. The last cycle makes a full turn and either list works.

Use the same choices for every segment. Take $`F_+`$ on the first cycle. On each subsequent cycle take $`F_-`$ if the endpoint is $`0`$ and $`F_+`$ otherwise. Choose $`f_i`$ by the following rules.

* If $`r_i`$ is not an address coordinate, take the first entry of the list unless it equals $`r_i`$, in which case take the second.
* If $`r_i=d_0`$, take the third entry.
* If $`r_i=d_j`$ with $`j\ge1`$, take the fourth entry.

In all cases $`r_i\ne f_i`$. In the last case the address may change, but we can still identify the time. Write

```math
Q_j=\{a_{i_j}[d_j\gets x]:x\in\Sigma\}\qquad(1\le j<p).
```

**Lemma 4.** The sets $`Q_1,\ldots,Q_{p-1}`$ are pairwise disjoint.

**Proof.** Since $`j-1<q^{j-1}`$, equation (6) gives $`m_{i_j}=q(j-1)<q^j`$. Hence $`a_{i_j}`$ is zero at every coordinate $`d_j,\ldots,d_{p-1}`$. Its digit sum modulo $`q`$ is $`b_{i_j,0}=0`$, so $`a_{i_j}`$ is the unique address in $`Q_j`$ with digit sum zero modulo $`q`$.

Take $`1\le l<j<p`$. Every address in $`Q_l`$ is zero at $`d_j`$, so the only possible point of intersection with $`Q_j`$ is $`a_{i_j}`$. Its digit sum is zero modulo $`q`$. Membership in $`Q_l`$ would therefore force $`a_{i_j}=a_{i_l}`$, contradicting the distinctness of the addresses. $`\square`$

### 5.3. Recovering the parameters of a representative

**Lemma 5.** Suppose the chosen external words $`z`$ are distinct and all have the same sum $`\sum_{e\in E}z_e`$ modulo $`q`$. Then all representatives are distinct in fixed coordinates. The letters on $`B`$ alone determine $`i`$ and whether the cycle is a main cycle or a branch cycle. For every assignment of letters to $`B`$, there is a guard position at which **all** representatives consistent with that assignment are zero.

**Proof.** If all auxiliary coordinates are zero, we have a main representative and the address gives $`i`$. A branch representative has the letter $`1`$ at $`f_i`$ and may have one more nonzero auxiliary coordinate. If there are two, $`r_i`$ is an auxiliary coordinate and the address is unchanged. If there is only one, it is $`f_i`$. Its position in the list distinguishes the three cases of §5.2. Either of the first two entries indicates an unchanged address. The third gives the unique time $`i_0`$. For the fourth, Lemma 4 determines $`j`$ and hence $`i_j`$ uniquely.

Once we know $`i`$, the only possible change to the external word in a branch representative is at the known coordinate $`r_i`$. If it lies in $`E`$, the common sum modulo $`q`$ uniquely determines the original letter there. Otherwise we can already read all of $`z`$. The branch parameter $`x`$ is the letter now at $`r_i`$. This recovers all parameters.

Main representatives are zero at positions $`1`$ and $`6`$. Once $`i`$ is known, a branch representative can differ from its main representative at a guard position only if that position is $`r_i`$. Thus at least one of the two guard positions must be zero for every compatible representative. If no representative is consistent with the assignment, either guard position works. $`\square`$

## 6. Choosing enough rotation classes simultaneously

For a set $`U`$ of coordinates and a word $`w`$, write $`W_U(w)=|\{j\in U:w_j\ne0\}|`$. The idea is to put substantially fewer nonzero letters on a fixed set $`A`$ than on any of its nontrivial translates. We can then recognize the original orientation even after filling $`B`$ arbitrarily and changing one further coordinate.

**Lemma 6.** We can choose a set $`A\subset E\setminus\{1,6\}`$, an integer $`t\ge0`$ and $`G`$ external words satisfying the hypotheses of Lemma 5, with zeros at both guard positions, so that every word $`w`$ obtained by filling $`B`$ arbitrarily in any of these external words satisfies

```math
W_A(w)\le t,\qquad W_{A+s}(w)\ge t+4\quad(s\in\mathbb Z_k\setminus\{0\}).
\tag{8}
```

Here $`t+1<|A|`$ and

```math
G\ge (1-o(1))\frac{q^k}{8q^{12}k^2}.
\tag{9}
```

**Proof.** We proceed in three steps.

**Intersections of translates.** Take $`\ell=\lfloor k^{1/4}\rfloor`$ and

```math
A=\{7+\ell^2 j+j^2:0\le j<\ell\}.
```

Its largest element is $`O(k^{3/4})`$, hence less than $`k/2`$ for sufficiently large $`k`$. The minimum circular spacing then exceeds $`\ell^2`$, and $`\ell^2>H+7`$. Thus $`A`$ avoids the short arc $`[-H,6]`$ and every translate of $`A`$ meets that arc in at most one point. In a positive difference $`\ell^2(j-i)+(j^2-i^2)`$ we have $`0<j^2-i^2<\ell^2`$. Division by $`\ell^2`$ gives $`j-i`$ as the quotient, and the remainder then determines $`j+i`$. Since all positive differences are less than $`k/2`$, the nonzero directed differences are distinct modulo $`k`$. Hence for $`s\ne0`$,

```math
|(A+s)\cap A|\le1,\qquad
|(A+s)\cap(B\cup\{1,6\})|\le1 .
\tag{10}
```

**Choosing the threshold.** Let $`\theta=1-1/q`$ and let $`X`$ count the nonzero letters in $`\ell`$ independent uniform draws from the alphabet. Write $`F(u)=\Pr(X\le u)`$. Choose an integer $`t`$ such that

```math
F(t+5)\le\frac1{2k}<F(t+6)
\tag{11}
```

We show that $`t\to\infty`$ and $`F(t)\sim1/(2k)`$.

For any fixed $`0<\alpha<\theta`$ and any $`0<y<1`$,

```math
F(\lfloor\alpha\ell\rfloor)
\le \bigl(y^{-\alpha}(1-\theta+\theta y)\bigr)^\ell.
```

This follows by applying Markov's inequality to $`y^X`$. The expression in parentheses equals $`1`$ at $`y=1`$ and has derivative $`\theta-\alpha>0`$ there. Thus we can fix $`y`$ just below $`1`$ so that the expression is less than $`1`$. Since $`\ell/\log k\to\infty`$, we have $`F(\lfloor\alpha\ell\rfloor)=o(1/k)`$. By (11), eventually $`t+5\ge\lfloor\alpha\ell\rfloor`$ and $`t+5<\ell`$. Letting $`\alpha`$ increase to $`\theta`$ gives $`\liminf t/\ell\ge\theta`$.

Write $`P_u=\Pr(X=u)`$. For any fixed positive integer $`M`$, uniformly over $`t-M+1\le u\le t+5`$, we have

```math
\frac{P_{u+1}}{P_u}=(q-1)\frac{\ell-u}{u+1}\le1+o(1),
```

since $`(q-1)(1-\theta)/\theta=1`$. Each of the next six terms $`P_{t+1},\ldots,P_{t+6}`$ is therefore at most $`1+o(1)`$ times any one of the preceding $`M`$ terms $`P_{t-M+1},\ldots,P_t`$. It follows that

```math
\limsup_{k\to\infty}\frac{F(t+6)-F(t)}{F(t)}\le \frac6M .
```

Letting $`M\to\infty`$ and using $`F(t)\le1/(2k)<F(t+6)`$ gives the claimed asymptotic equivalence.

**Controlling all translates at once.** Choose the external letters independently and uniformly, except for the guard positions, which are fixed at zero. Condition on $`W_A\le t`$. For each $`s\ne0`$, discard from $`A+s`$ any points in $`A`$, in $`B`$ or at guard positions. By (10) this removes at most two points. The letters at the remaining positions are still independent and uniform. If at most $`t+3`$ of them are nonzero, completing the sample to $`\ell`$ letters with independent uniform draws yields at most $`t+5`$ nonzero letters. Thus the conditional probability of having at most $`t+3`$ nonzero letters on the retained positions is at most $`F(t+5)\le1/(2k)`$.

A union bound over the $`k-1`$ translates gives a conditional success probability of at least $`1/2`$. On success the retained positions of each translate alone contain at least $`t+4`$ nonzero letters, so (8) holds simultaneously for all fillings of $`B`$. There are $`k-p-10`$ free external coordinates. Group the successful external words by their coordinate sum modulo $`q`$ and take the largest class. This gives

```math
G\ge q^{k-p-10}\,\frac{F(t)}{2q}
=(1+o(1))\frac{q^{k-p-11}}{4k}.
```

Since $`q^p<2qk`$, we obtain (9). $`\square`$

Every main representative satisfies (8). A branch representative differs in at most one coordinate from $`Y_i`$, which also satisfies (8). Thus every representative $`w`$ satisfies

```math
W_A(w)\le t+1,\qquad W_{A+s}(w)\ge t+3\quad(s\ne0).
\tag{12}
```

Put $`\rho_s(w)_j=w_{j+s}`$. Then $`W_A(\rho_s(w))=W_{A+s}(w)`$. No nontrivial rotation of a representative can be a representative, even the original one. Together with Lemma 5, this shows that all the rotation cycles we use have length $`k`$ and are pairwise edge-disjoint. All conditions of §4.1 now hold.

## 7. Splicing whole segments into the remaining graph

Remove from the de Bruijn graph all rotation cycles used by the segments. The remaining graph is a union of complete rotation cycles, so at each vertex the indegree equals the outdegree. For any word $`w`$ of length $`k`$, put

```math
J(w)=\{s\in\mathbb Z_k: W_{A+s}(w)\le t+1\}.
```

By (12), if $`w`$ is a removed edge, then $`J(w)`$ has exactly one element $`s`$, the word $`\rho_s(w)`$ is its representative, and the weight in every other orientation is at least $`t+3`$.

**Lemma 7.** All nonisolated vertices of the remaining graph lie in one weakly connected component.

**Proof.** The rotation cycles of words differing in a single coordinate share a vertex. Thus it suffices to connect each remaining word to $`1^k`$ by changing one letter at a time and using only remaining words. We may rotate a word along the way, since this merely chooses another representative of the same cycle. As $`t+1<|A|`$, we have $`J(1^k)=\varnothing`$, so the loop $`1^k`$ is indeed present.

Changing a zero to a one cannot add an orientation to $`J`$. If $`|J|>1`$, replace zeros by ones successively until $`|J|\le1`$ for the first time. This must happen because $`J`$ is empty once all zeros have been changed. Before that step, no word can be a removed edge. The step that brings $`|J|`$ down to one is also safe. Some orientation just lost from $`J`$ has weight exactly $`t+2`$, which rules out a removed edge. A direct drop to zero is safe as well.

If just one orientation remains, rotate first so that $`J=\{0\}`$. Fix the letters on $`B`$ and use Lemma 5 to choose a guard position that is zero in every compatible representative. Make this position nonzero by changing it to one if it is zero. Now keep this position and $`B`$ fixed while replacing the zeros in $`A`$ by ones successively. This is possible because $`A`$ is disjoint from both the guard positions and $`B`$. Throughout these changes only orientation zero can still belong to $`J`$. The nonzero guard position rules out every compatible representative, so we cannot enter a removed cycle. In the end $`W_A=|A|>t+1`$, so $`J`$ is empty.

Once $`J`$ is empty we can set each remaining letter in turn to one without decreasing the weight in any orientation. This connects the word to $`1^k`$. $`\square`$

In a finite directed graph with equal indegree and outdegree at each vertex, start at any nonisolated vertex and follow unused directed edges until no further step is possible. The walk must end at its starting vertex. If the nonisolated vertices are weakly connected and unused edges remain, some vertex of the closed walk is incident with an unused edge. The unused edges still form a balanced graph, so we can start another closed walk there and splice it in. Repetition gives an Euler tour. By Lemma 7 we can first traverse the entire remaining graph this way.

We must also provide an entry point for every segment. In the first main representative $`X_0`$ of a segment, change the zero at guard position $`1`$ to one, obtaining $`w`$. No weight has decreased, so $`J(w)\subseteq\{0\}`$. If $`w`$ were a removed edge, it would itself be a representative. Its auxiliary coordinates are all zero, so it could only be a main representative. But all main representatives are zero at guard position $`1`$, a contradiction. Thus the rotation cycle of $`w`$ remains in the graph and passes through $`V_1(X_0)`$.

When the Euler tour of the remaining graph reaches each entry point, splice in the entire closed walk of §4 for the corresponding segment. If several segments share an entry point, traverse them one after another. Insert no further edges inside any segment. The resulting tour uses every edge exactly once. It emits a de Bruijn cycle and preserves the $`G`$ disjoint segments required by Lemma 3.

## 8. Combining the bounds

On the cycle constructed in §7, let $`P`$ be any set of circular marks that hits all words of lengths $`k-1`$ and $`k`$. We impose no other requirement. By (4) and (5),

```math
|P|-b\ge
\left\lceil\frac{G(n-k+1)-S}{k}\right\rceil
=\left\lceil\frac{G(k-H)-S}{k}\right\rceil .
\tag{13}
```

Here $`0\le S<k`$ and $`H/k\to0`$. Substituting (9) and using $`k^2/q^k\to0`$ gives

```math
|P|-b\ge (1-o(1))\frac{q^k}{8q^{12}k^2}.
```

For fixed $`q`$, the inequalities needed to place the coordinates, the threshold estimate (11) and the count (9) all hold for every sufficiently large integer $`k`$. The segments share the same coordinates and addresses, with one segment for each chosen external word. We choose $`P`$ only after constructing the cycle. Thus the lower bound holds simultaneously for all feasible sets of marks on that cycle. By the projection in §1 it also holds for every linear solution at every cut. Thus, for any $`\varepsilon>0`$ and all sufficiently large $`k`$, the normalized gap at every cut of this cycle is at least $`1/(8q^{12})-\varepsilon`$. Together with (3), this proves Theorem 1. $`\square`$

Since $`b\sim q^k/k`$, the relative gap $`D(q,k)/b`$ for the worst cycle at its best cut is $`\Theta_q(1/k)`$. Inequality (1) gives a positive lower bound on the limit inferior and a finite upper bound on the limit superior. Whether the two limits agree remains open.

## 9. Prior work and scope of the checks

**The problem and earlier bounds.** [Whittington, *Online String Attractors*, p. 17](https://arxiv.org/pdf/2407.15599#page=17) distinguishes the choice of an unfolding for a given cycle from the worst-case question over cycles. In *A Combinatorial View on String Attractors*, Mantaci, Restivo, Romana, Rosone and Sciortino define circular string attractors in [Definition 25](https://pages.di.unipi.it/rosone/Papers/MRRRS_TCS2021.pdf#page=16) and give an asymptotic upper bound for de Bruijn words in [Proposition 41](https://pages.di.unipi.it/rosone/Papers/MRRRS_TCS2021.pdf#page=25). Their bound already implies an additive upper bound of $`O_q(N\log k/k^2)`$ for fixed $`q`$.

We refer to [*Optimality at all cuts of a single de Bruijn cycle and the worst-case additive gap* (in Chinese)](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/fbf7c168dd7818fdbfbf69093ed95872ccd65b40/all-cuts/paper.zh-CN.md) at commit `fbf7c168dd7818fdbfbf69093ed95872ccd65b40`. We use the order of maximization and minimization in its §1, the reduction to the circle in Theorem 1, the greedy interval algorithm in Theorem 5 and the construction in §5 that spaces all departures from a vertex $`k`$ steps apart. Lemma 6 of that study guarantees one extra hit per segment, and Corollary 10 gives the previous fixed-alphabet estimates.

**Proof methods.** Section 2 counts greedy mark positions after sampling occurrences, giving (3). Section 3 partitions the circle at the chosen starts and sums over all successive distances, retaining the contribution of the last group in each segment. Section 4 recursively splices main and branch cycles to obtain decreasing residues. Section 5 uses differences of adjacent digits, higher address coordinates spaced $`q`$ apart and eight auxiliary coordinates to make the address sets in Lemma 4 pairwise disjoint. Section 6 places the guard positions in the same short arc as the address and auxiliary coordinates. The choice of $`\ell`$ and the comparison of consecutive terms in a binomial tail give (9). The weights on translates distinguish orientations, and the guard positions let us prove connectivity in §7.

**Finite checks.** The [verification program](verification/check.py) enumerates all 2,048 sampling outcomes across the eight cuts of the binary order-three cycle `00010111`. For each cut it groups the outcomes by prefixes of the sequence of spacing deficits $`u_i`$ and checks the probability bound of Lemma 2. It also checks 672 address layouts.

For each of $`(q,k)=(2,64),(3,65),(4,72),(6,73)`$, the program takes two external words with equal coordinate sums modulo $`q`$. It reads back every length-$`k`$ window and all starts of the specified short words directly from the assembled segments, checking 43,008, 59,800, 93,600 and 136,948 edges, respectively. It also checks (10) and the special case $`t=0`$ of (8) at $`(2,1296),(3,2401),(6,4096)`$.

The segment checks compare edge sets directly. The checks on translates use separately chosen words. These tests do not generate entire cycles at the large orders above. The general claims about the binomial tail and the remaining graph follow from the proofs in §§6–7. See the [reproduction guide](README.md) and [verification notes](verification/README.md) for instructions and additional checks.
