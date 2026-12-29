# Minimum string attractors on de Bruijn unfoldings

[中文全文](paper.zh-CN.md) · [Reproduction guide](README.md) · [Lean statements](lean/Study.lean)

**Abstract.** For every nonempty finite alphabet and every positive order we construct a de Bruijn cycle and choose a cut so that one regular grid minimizes three kinds of string attractor. The size is the counting lower bound. Our proof separates enumeration of the long windows from the placement of short witnesses. A rotation tree keeps track of the mark through changes of period. A second construction by support controls differences between visits and gives a single order-four cycle valid at every cut, and a streaming order-six construction rooted at the all-zero window. A ternary cycle distinguishes existence from a universal assertion about prescribed cycles. At each of its 27 cuts the sharp minimum is nine and the other two minima are ten.

## 1. Windows, cuts and the common lower bound

### 1.1. Problem and results

Number the letters of $`\Sigma`$ by $`0,\ldots,q-1`$. Let $`q,k\ge1`$ be integers, $`N=q^k`$ and $`L=N+k-1`$. A cycle $`C`$ of length $`N`$ is de Bruijn of order $`k`$ if its cyclic windows of length $`k`$ list $`\Sigma^k`$ exactly once. Choose an origin for writing the cycle. All indices are **zero based**. At a cut $`0\le s<N`$ write

```math
T_s[i]=C[(s+i)\bmod N]\quad(0\le i<L),\qquad
G=\{i:0\le i<L,\ i\bmod k=k-1\}.
```

Each of the last $`k-1`$ letters is a separate position, even if the continuation takes more than one turn. The grid is applied afresh after the cut. There is no further wraparound in a linear occurrence. Write $`T=T_s`$ when the cut is understood.

An occurrence at $`i`$ of a word $`u`$ of length $`j>0`$ occupies $`[i,i+j)`$ with $`i+j\le L`$. A set $`M\subseteq[0,L)\cap\mathbb Z`$ hits $`u`$ if **some** occurrence meets $`M`$. A sharp $`k`$-attractor hits each distinct length-$`k`$ factor, a $`k`$-attractor hits all factors of lengths one through $`k`$, and a string attractor hits every nonempty factor. A minimum is taken over arbitrary position sets on this same linear word. Write $`\mathcal P(C,s)`$ if $`G`$ attains all three minima.

**Theorem 1 (all orders).** For each $`q,k\ge1`$ there exist $`C`$ and $`s`$ with $`\mathcal P(C,s)`$. The common minimum is $`\lceil N/k\rceil`$. Thus the existence question immediately before [Whittington's Theorem 29](https://arxiv.org/pdf/2407.15599#page=17) has an affirmative answer. The construction in §§2–7 chooses the origin after the zero loop for $`q\ge2,k\ge3`$.

**Theorems 2 and 3 (fixed orders).** For $`q\ge3`$, at order four we prove $`\exists C\,\forall s\,\mathcal P(C,s)`$ (§8). At order six we prescribe the cut just **before** the unique window $`0^6`$ on a cycle constructed by the same support rule (§9). Orders four and six impose different spacing requirements on short prefixes. Section 8.4 also treats the smaller alphabets at order four.

**Proposition 4 (prescribed cycle).** At $`q=k=3`$ there exists a cycle for which every cut requires ten positions for a $`k`$-attractor (§10). This gives a negative answer to the separate question about every given cycle. Section 11 gives costs, certificates and the relationship with earlier results.

### 1.2. What remains after counting

There are exactly $`N`$ starts of length-$`k`$ windows in $`T`$. Since their words are unique, each individual interval must be hit. A position belongs to at most $`k`$ such intervals. Therefore

```math
|M|\ \ge\ \lceil N/k\rceil
=\lfloor (N+k-1)/k\rfloor=|G|.
```

Every length-$`k`$ interval contains exactly one grid point. Every longer interval contains such an interval. In fact any sharp attractor already hits every longer occurrence, so the bounded and unrestricted minima agree for each unfolding, including those where $`G`$ fails.

**Residue criterion.** For $`1\le j\le k`$ an occurrence starting at $`i`$ meets the grid exactly when $`(i\bmod k)+j\ge k`$. Indeed its next grid point has offset $`r=k-1-(i\bmod k)`$. It suffices to give a hit for every word of length below $`k`$ since each such word occurs inside some length-$`k`$ window. Both constructions use this criterion. The first controls the letter at offset $`r`$ and the second controls the residues of two starts of the same word.

**Rigidity at equality.** If $`N=bk`$, any sharp attractor of size $`b`$ must equal $`G`$. Each mark must account for exactly $`k`$ consecutive starts and their sets must be disjoint. The mark covering start zero must therefore be $`k-1`$. The next uncovered start is $`k`$, forcing $`2k-1`$, and induction finishes. Equivalently, a point $`p`$ with $`p\bmod k\ne k-1`$ can be avoided by $`b`$ disjoint windows. For $`0\le i<b`$ use start $`ik`$ if $`i<\lfloor p/k\rfloor`$ and $`ik+k-1`$ otherwise. The remaining $`b-1`$ marks cannot hit them all. This second proof is used in [Lean](lean/Obstruction.lean).

### 1.3. Base cases and the suffix criterion for Theorem 1

For $`q=1`$ we have $`T=0^k`$. For $`k=1`$ list the letters once. For $`k=2`$ an Euler tour on the letters using all ordered pairs, including loops, gives a cycle. The marked occurrence of $`xx`$ hits $`x`$ for every letter. Henceforth in §§2–7 assume $`q\ge2,k\ge3`$.

For a shorter word $`u`$, locate the window $`0^{k-|u|}u`$. If its mark survives deletion of the added zeros, we are done. Thus for **each** window consider **each** all-zero prefix containing its mark whose deletion leaves a nonempty suffix. It suffices to find a hit occurrence of that suffix. All-zero factors are hit inside $`0^k`$, where a subinterval of any required length can be chosen to contain its mark.

The task is now to build a tour with few kinds of marked leading zeros. We first reserve a nonzero column in each group of equal least period. When joining groups we allow a controlled exception at a neighboring zero. Before filling the unused rotation classes, we specify which classes must furnish a substitute occurrence. The disjointness argument in §5 is what lets these three choices coexist.

## 2. Splicing rotation classes

A length-$`k`$ word is an edge from its length-$`(k-1)`$ prefix to its length-$`(k-1)`$ suffix. Take indices of an array $`X`$ of length $`k`$ modulo $`k`$. Its least cyclic period $`d`$ divides $`k`$. Reading the rotations starting at $`d`$ consecutive indices gives a closed walk using each distinct rotation exactly once. Call this a class. A word of least cyclic period equal to its length is primitive.

**Reading a closed walk.** Inserting a closed walk at a matching vertex preserves all old edge labels. Emit just the first letter of each edge. If $`E_i`$ is the label at step $`i`$ of a complete tour of $`N`$ steps, iterating the overlap gives $`E_i[r]=E_{(i+r)\bmod N}[0]`$. Since $`i+r<L`$ after unfolding, every edge prefix is a genuine linear occurrence. Section 8 uses this same fact.

**Splice rule for rotation classes.** If $`X`$ and $`Y`$ differ only at coordinate $`j`$, their edges starting at $`j+1`$ have the same initial vertex. Immediately before that step of $`X`$, insert the closed walk of $`Y`$ starting at $`j+1`$. Reduce indices modulo the respective least periods as necessary. Children can themselves have children, and several children can be placed at one step. Every existing edge label is preserved.

At global step $`i`$, the window mark has offset $`r=(k-1-i)\bmod k`$. If the edge starts at index $`t`$, its marked array coordinate is

```math
w=t+r\pmod k.
```

It stays constant while $`i`$ and $`t`$ advance together. An insertion of $`J`$ steps changes it to $`w-J`$ on return. At entry use $`t=j+1`$ for both arrays. On a period-$`d`$ array only $`w\bmod d`$ matters for the letter. Representing the same start by $`t+d`$ translates $`w`$ by $`d`$ while preserving the actual offset $`r`$.

In particular, insert a fresh primitive length-$`k`$ class, starting with $`vx`$, just before an edge $`v0`$, where $`x\ne0`$. If the old edge was marked on a nonzero symbol or in its last position, the new walk is marked entirely on nonzero symbols. Its marked coordinate stays fixed for the whole turn. Further insertions of length $`k`$ preserve all existing offsets.

## 3. Connecting a single period group

Let $`P(d)`$ count primitive words of length $`d`$. Partitioning by least cyclic period gives

```math
q^d=\sum_{e\mid d}P(e), \qquad P(1)=q.
```

In particular $`d\mid P(d)`$ by the size of each primitive rotation class. Fix $`1<d<k`$ dividing $`k`$ and put $`m=k/d`$. A column consists of the coordinates congruent modulo $`d`$. A period-$`d`$ array consists of $`m`$ copies of a length-$`d`$ word. To change one letter of that word, change the $`m`$ entries in its column one by one, in steps of $`d`$, splicing at each change. There are $`m-1`$ intermediate arrays.

**Group lemma.** Start with the period-$`d`$ array having zeros exactly in column $`c`$ and ones elsewhere. Given $`w\not\equiv c\pmod d`$, we can join all classes of least period $`d`$ by a tree expanded into column changes. All edges of the resulting walk are marked on nonzero symbols. Its length is $`P(d)`$ modulo $`k`$. For odd $`d\ge5`$, the tree can avoid a direct edge between its root and the class with two adjacent zeros and otherwise ones in the length-$`d`$ word.

**Proof.** Work first at length $`d`$, translating $`c`$ to zero and reserving position $`a=(w-c)\bmod d`$. Grow the zero run from position 0 until only the one at $`a`$ remains. One order of changes is $`1,\ldots,a-1`$ followed by $`d-1,\ldots,a+1`$ in descending order. For odd $`d\ge5`$, if $`a\ge3`$ begin with 2 then 1. If $`a<3`$, grow from the other side first, beginning with $`d-2`$ then $`d-1`$. Continue growing the single run while avoiding $`a`$. The first two zeros are then nonadjacent, and two zeros in a word of odd length force primitivity since any repetition count divides both two and the length. Every other step has a unique longest cyclic zero run, which also forces primitivity. At $`d=2`$ the path may have just one vertex.

From the single one, change that symbol to each other nonzero letter, attaching all classes with just one nonzero symbol. Now process the remaining classes in increasing order of the number of nonzero symbols. For each new class change a nonzero symbol immediately **before** a longest cyclic zero run to zero. When there are no zeros, change any letter. The resulting parent still has a nonzero symbol and has a unique longest zero run, strictly longer than any old one. It is primitive and already present. Rotate the child to agree with the stored parent except at that one position. Restoring a nonzero symbol cannot erase the parent's reserved nonzero entry. The root was already attached to its chosen path, so it cannot later become a child of the forbidden two-zero class. Nor can the latter be added as its child in this increasing order.

Restore the original column numbering and expand each tree edge into individual changes. The entire reserved column stays nonzero in the intermediate arrays as well. Every walk length in this tree is a multiple of $`d`$, so insertions preserve the mark coordinate modulo $`d`$. The period-$`d`$ nodes contribute $`P(d)`$ steps. The intermediate nodes contribute multiples of $`k`$. Their primitivity and disjointness are proved in §5.

## 4. Joining the groups

### 4.1. Main path

Let $`A_i=0^{k-i}1^i`$ for $`1\le i\le k-1`$. Start at index 0 of $`A_1`$. First attach the classes $`0^{k-1}x`$ for $`2\le x<q`$ here in increasing order. Each takes $`k`$ steps marked at coordinate $`k-1`$, on $`x`$. At $`A_i`$ for $`i<k-1`$, change the last zero to one to enter $`A_{i+1}`$. Return through the ancestors after reaching the end. Place the all-zero loop last. The cut is immediately after that loop, at vertex $`0^{k-1}`$. Thus if the zero window starts at $`z`$ in an external numbering of the cycle, use $`s=(z+1)\bmod N`$. The final window in $`T_s`$ starts at $`N-1`$.

Each $`A_i`$ is entered at $`k-i+1`$ modulo $`k`$. Before descending to the next level it takes $`k-1`$ of its own steps. Its single remaining edge starts at $`k-i`$, with first letter one. Up to entry into $`S`$, every descent therefore preserves marked coordinate $`k-1`$. Write

```math
S=A_{k-2}=00\,1^{k-2},\qquad H=A_{k-1}=0\,1^{k-1}.
```

The walk of $`S`$ starts at $`3\bmod k`$, goes through index 1 and descends into $`H`$ before index 2. The walk of $`H`$ starts at 2 and ends with indices 0 and 1. Before its step at 1, attach $`1^k`$. From $`1^k`$ attach a path to each $`x^k`$, $`2\le x<q`$, changing positions $`0,\ldots,k-1`$ to $`x`$ in order. These zero-free paths and $`1^k`$ contribute $`q-1`$ steps modulo $`k`$.

### 4.2. Groups attached to S

Let $`\delta`$ denote the direction of a path. Process the odd proper divisors $`d\ge5`$ of $`k`$. First take those with $`k\mid P(d)`$ in increasing order and set $`\delta=+1`$. Then take the others in decreasing order and set $`\delta=-1`$. Start with $`w=k-1`$ and for each group choose

```math
c=\begin{cases}1 & w\equiv0\pmod d,\\ 0 & w\not\equiv0\pmod d,\end{cases}
\qquad h=1-c,\qquad w'=(w-P(d))\bmod k.
```

Both $`w`$ and $`w'`$ avoid column $`c`$ since $`d\mid P(d)`$. Let $`R_l`$ have zeros exactly at the following set and ones elsewhere. Let $`Z_l`$ have the additional zero at $`h`$.

```math
F_l=\{c,c+\delta d,\ldots,c+(l-1)\delta d\}\pmod k,\qquad 1\le l\le m=k/d.
```

Starting with $`Z_1=S`$, add one zero at a time to reach $`Z_m`$. Restore the one at $`h`$ to enter $`R_m`$, the root in §3. Attach the whole group and update $`w`$ to $`w'`$.

The first change is at $`j=(c+\delta d)\bmod k`$, so insertion is before index $`j+1`$ of $`S`$. In the first batch $`w=k-1`$ and $`c=0`$, giving $`j=d\le k/2`$. In the second $`j=k-d+c\ge k/2`$. Distinct odd divisors differ by at least two. Equality across the boundary would require using $`k/2`$ twice. Hence the slots are strictly increasing and are all visited before index 0. Each connecting walk outside the group contributes a multiple of $`k`$. On each $`Z_l`$ with $`l\ge2`$, the coordinate is $`w`$ before its one child and $`w'`$ after it. Only the extra zero at $`h`$ can be marked. This cannot happen in the first batch, where $`w=w'=k-1`$.

For example, at $`q=3,\ k=35`$ the counts $`P(7)=2184`$ and $`P(5)=240`$ give the successive coordinates $`34,20,25`$. The second group must use $`c=1`$ because $`5\mid20`$.

### 4.3. Groups attached to H

Of the remaining proper divisors greater than one, take 3 first if present and then the even divisors in decreasing order. Set $`c=0`$ and take $`\delta=+1`$ for 3, $`\delta=-1`$ otherwise. Go directly from $`R_1=H`$ through $`R_2,\ldots,R_m`$ to the group rooted there. The first changed coordinates are 3 if present, then $`k-d`$ for even $`d`$. They increase strictly, with insertion before the corresponding $`j+1`$, all before index 0 of $`H`$. Again subtract $`P(d)`$ modulo $`k`$ on each return.

For $`d>1`$, $`P(d)`$ is even by induction over divisors using $`q^d-q`$ even. For odd $`d>1`$, the same induction gives $`3\mid P(d)`$ since $`q^d\equiv q\pmod3`$. Consequently the group for 3, when present, starts at $`w\equiv-1\pmod3`$. When there are even groups, $`k`$ is even and $`w`$ remains odd through the groups. In either case $`w\not\equiv0\pmod d`$. Every mark on these connecting paths and in these groups is on a nonzero letter.

Call the closed walk so far, including the final zero loop, the core.

## 5. Disjointness and reserved witnesses

### 5.1. Intermediate classes of a column change

In a strict intermediate array $`X`$ for modulus $`1<d<k`$, every column except one is constant. In the exceptional column the cyclic order in steps of $`d`$ has two nonempty runs of distinct letters $`x,y`$. Let $`\Delta_j(X)`$ be the Hamming distance to the rotation by $`j`$. Then $`\Delta_d(X)=2`$, with exactly one ordered change $`x\to y`$. Any rotation preserving $`X`$ must fix that position. Thus $`X`$ is primitive.

At a fixed $`d`$ the exceptional column determines the two endpoint arrays by filling it with one or the other letter. Rotation rotates both endpoints. The tree in §3 uses each unordered pair of adjacent classes at most once. Intermediate nodes on the same connection differ in their letter counts. The $`R_l`$ for $`2\le l<m`$ in §4.3 have one constant endpoint and one of least period $`d`$. Those same intermediate classes for §4.2 are reserved for later use.

**Two moduli.** Suppose an array admits descriptions for both $`1<e<d<k`$, with $`e,d`$ dividing $`k`$. We show that changing one symbol yields an array of period strictly smaller than $`d`$ dividing $`d`$.

* If $`e\mid d`$, consider the exceptional column modulo $`e`$, of length $`n=k/e`$. A shift by $`d`$ shifts this column by $`p=d/e`$. If one run has length $`b`$, its symmetric difference with its shift has size $`2\min(b,n-b,p,n-p)`$. Indeed, take the shorter run and the shorter direction of shift. The number of points leaving the run is the lesser of the two lengths. Since $`\Delta_d=2`$ and $`2\le p\le n/2`$, one run has length one. Restoring that symbol gives an array of period $`e`$.
* Otherwise look at the $`d`$ columns under shift $`e`$. Comparing the exceptional column to its predecessor and successor in this permutation contributes at least one difference on each side. As $`\Delta_e=2`$, each contributes exactly one and all other comparisons agree. Going around the rest of this column orbit shows that both neighbors have the same constant value, including when they coincide. Repair the one differing symbol. All comparisons under shift $`e`$ now agree, and all columns modulo $`d`$ are constant. The repaired array has period $`\gcd(e,d)`$.

This repair is necessarily one of the two endpoints for modulus $`d`$. It contradicts primitivity of both length-$`d`$ endpoints in §3. In an $`R_l`$ connection the only smaller-period endpoint is the all-one word, at distance $`l\ge2`$. This rules out simultaneous use. For example, $`Z_4`$ with $`k=20,d=5,c=0`$ also has a column description modulo 10, but there one endpoint has least period 5 and so cannot be used in the period-10 tree.

Each $`A_i`$, each extra $`0^{k-1}x`$, and each intermediate node between nonzero constants consists of two nonempty constant runs. They are primitive and distinct by the letters and counts. For one of them to have $`\Delta_d=2`$ in the indicated range, the same symmetric-difference formula forces a singleton run. The array would then be one change from a constant endpoint, already excluded.

### 5.2. Connecting paths with an extra zero

For $`2\le l\le m`$ the array $`Z_l`$ has exactly one adjacent zero pair, at 0 and 1, and at least one isolated zero. It is primitive and outside the main path. If it were a column intermediate of modulus $`e>1`$, one member of the pair would have to be in the exceptional column, or else the pair would repeat. The other member is in a constant zero column. Each zero of the exceptional column would form a pair, so that column contains just one zero. Changing one member of the pair to one must therefore give a period-$`e`$ array.

Changing $`h`$ gives $`R_l`$, primitive for $`l<m`$. Changing $`c`$ instead gives cyclic gaps between zeros, read in direction $`\delta`$, of $`l-2`$ copies of $`d`$ and the two gaps

```math
d-\varepsilon,\quad (m-l+1)d+\varepsilon,\qquad \varepsilon=\delta(h-c)\in\{-1,1\}.
```

The latter two are distinct, each occurring once, so the result is primitive. The only remaining case is $`l=m`$ and changing $`h`$, which gives $`R_m`$ of least period $`d`$. Now $`Z_m`$ itself is a strict intermediate for modulus $`d`$ between the single-zero and adjacent-double-zero arrays, both primitive at length $`d`$. Section 5.1 excludes simultaneous use under another modulus. At $`d`$ the tree in §3 deliberately avoided this edge.

### 5.3. Protecting the other occurrence

For §4.2 and $`2\le l<m`$, we need the mark of $`R_l`$ to avoid both zero letters and coordinate $`h`$. Let $`b=(2c-h)\bmod k`$, the other neighbor of $`c`$. Add a zero at $`b`$ to $`R_l`$ to obtain $`U_l`$, then at $`h`$ to obtain $`D_l`$. Prescribe the parent relations

```math
D_l\longrightarrow U_l\longrightarrow R_l.
```

Both changes restore ones. If $`D_l`$ is marked on a nonzero symbol, that marked coordinate is inherited and avoids both neighbors. Rotating to the stored representative translates the coordinates together.

Translate the unique zero pair of $`U_l`$ to 0 and 1. This gives the description of $`Z_l`$ with $`c`$ replaced by $`1-c`$. Section 5.2 for $`l<m`$ applies. To distinguish all these $`Z_l,U_l`$, first recover $`l`$ from the zero count. Delete the pair from the set of zero positions. With at least two positions left, their minimum circular distance is $`d`$. With just one left, its distance to the nearer end of the pair is $`d`$ or $`d-1`$, determining the odd integer $`d`$. For that $`d`$ the schedule has only one direction and one choice of $`c`$. The residue of the remaining zeros modulo $`d`$ distinguishes the two alternatives after alignment of the pair.

The word $`D_l`$ has one triple of consecutive zeros and at least one isolated zero. All other consecutive gaps are at least $`d-1\ge4`$. This gives primitivity and separates it from the previous paths. If it were a column intermediate with modulus $`e\ge3`$, each adjacent pair in the triple would have to meet the exceptional column, since otherwise the pair would repeat at distance $`e`$. Thus the middle zero is exceptional and the outer two are in constant columns. This repeats a distance-two pair of zeros, although there is only one. For $`e=2`$ at least one zero of the triple is in a constant column, also yielding several distance-two pairs since $`k\ge15`$. Different prescriptions may share a parent. Each prescribed child has only one prescription.

## 6. Completing the tour

All periods smaller than $`k`$ have now been used. Insert the remaining primitive length-$`k`$ classes in order of increasing number of nonzero symbols. Single-nonzero classes are already present. We show inductively that every new class can be marked entirely on nonzero symbols.

For the prescribed children use §5.3. Their parents have fewer nonzero symbols and the $`D_l`$ themselves are added in this completion. For any other new array $`X`$, change a letter immediately before a longest cyclic zero run to zero to get $`Y`$. If there are no zeros change any letter. As in §3 the parent is primitive and already present. Call the changed position $`j`$. The parent edge starting at $`j+1`$ ends in this zero. If its mark is on a nonzero letter or at the last position, §2 applies. This always works for zero-free $`X`$.

Otherwise $`Y`$ has a unique longest zero run of length at least two, with another zero immediately after $`j`$. The groups, the paths in §4.3 and previously added completion classes have only nonzero marks. The only possible obstructions are as follows.

* **Main path.** For $`Y=A_i`$, the step at $`j+1`$ starts inside the zero run and therefore precedes descent. Except on $`S`$ its coordinate is $`k-1`$, a one. On $`S`$ we must have $`j=0`$ and $`X=x0\,1^{k-2}`$. If $`x=1`$, this is the already used $`H`$. Otherwise change the one immediately **after** the unique zero to zero instead. This new parent has a unique letter $`x\ge2`$, so it is primitive and outside the two binary obstructions. It has fewer nonzero symbols, so it is available.
* **An array $`Z_l`$.** Necessarily $`j=0`$ and the edge starts at index 1. Column $`c`$ cannot be marked. A marked zero away from the last position therefore requires $`h=1,c=0`$. The first batch is impossible, so $`\delta=-1`$. The zeros of $`X`$ are isolated, at $`1,-d,-2d,\ldots,-(l-1)d`$. The gap before the selected zero at 1 is the even number $`d+1`$. If every choice failed, every gap would be even. When $`l\ge3`$ there is a gap $`d`$, a contradiction. When $`l=2`$, two failures imply $`k=d+e+2`$ with $`d,e\ge5`$ divisors of $`k`$. Take $`d\ge e`$. Then $`d<k<3d`$, forcing $`k=2d=2e+4`$, so $`e\mid4`$, impossible.

Each insertion has length $`k`$ and preserves all old offsets. The result uses every class exactly once. Consecutive edge labels overlap in $`k-1`$ positions, including across the final loop. Thus the first symbols of successive edges, read cyclically for $`k`$ steps, reproduce each edge label. Cutting as in §4.1 gives precisely the $`N`$ windows with starts $`0,\ldots,N-1`$. Even the last ends at $`N+k-2`$, within $`T`$. The last window is $`0^k`$.

## 7. Rescuing the short factors

It remains to consider marked leading zeros as in §1. The zero loop was handled there. Returning edges of the main path start with a one, and before entering $`S`$ the outward edges are marked on nonzero letters.

### 7.1. The extra zero h

On $`Z_l`$ the only possible marked zero is at $`h`$. A leading run containing it lies in the pair at 0 and 1. Once the prefix containing the mark is removed, the suffix agrees with the corresponding part of the edge of $`R_l`$ starting at the same index. For $`l<m`$ the protection in §5.3 keeps the mark off both 0 and 1, so it lies in that suffix.

For $`l=m`$, use the edge of $`R_m`$ starting at $`h`$. The walk of $`Z_m`$ enters at $`j+1`$ with $`j=(c+(m-1)\delta d)\bmod k`$ outside the pair. It inserts the whole group immediately after the step at $`h`$ and before that at $`h+1`$. If $`h=0`$ the only problematic start is 0. If $`h=1`$ the problematic starts are 0 and 1. All occur before the insertion. Thus an exception requires $`w=h`$. This cannot be the first batch, so $`P(d)\not\equiv0\pmod k`$ and $`w'\ne h`$.

The group starts at index $`h+1`$ of $`R_m`$ and its **last edge** is the rotation starting at $`h`$, because the root takes $`d`$ steps and its children precede their attachment steps. At entry the offset is $`w-(h+1)`$ modulo $`k`$. Subtract the group length minus one to obtain the last offset $`(w'-h)\bmod k`$. It is nonzero. The mark also avoids column $`c`$. For a problematic start at $`h`$ this covers the suffix after deleting the first symbol, or the first two when $`h=0`$ since the second is in column $`c`$. If $`h=1`$ and the start was 0, exactly two zeros were deleted. The required suffix is the interior of the backup edge after removing its first and last symbols. Its last symbol is in column $`c=0`$, so the mark remains inside.

### 7.2. The two main path exceptions

Let $`w_S`$ be the coordinate after the groups at $`S`$ and before entering $`H`$, $`w_H`$ the coordinate after the groups at $`H`$ and before the nonzero constants, and $`w_F`$ the coordinate after those constants. The period partition, $`k\mid P(k)`$, and the contribution $`q-1`$ give the congruences modulo $`k`$

```math
w_S\equiv -1-\sum_{\substack{d\mid k,\ 5\le d<k\\ d\ {\mathrm{odd}}}}P(d),
\qquad w_H\equiv -1-N+q,\qquad w_F\equiv -N.
```

On $`H`$, deleting a leading zero leaves only ones, covered inside $`1^k`$. The same holds when deleting both leading zeros on $`S`$. The remaining cases delete precisely one marked initial zero. The following backup edges have the desired word as their length-$`(k-1)`$ suffix. Use representatives between 0 and $`k-1`$.

| Condition | Suffix needed | Edge of H | Sufficient condition |
|---|---|---|---|
| $`w_S=0`$ | $`0\,1^{k-2}`$ | $`10\,1^{k-2}`$ starting at $`k-1`$ | $`w_H\ne k-1`$ |
| $`w_S=1`$ | $`1^{k-2}0`$ | $`1^{k-1}0`$ starting at 1 | $`w_F\ne1`$ |

When $`3\mid k`$ we have $`w_S\equiv2\pmod3`$ by §4.3, excluding both rows. Suppose $`3\nmid k`$.

For odd $`k`$, there are no groups at $`H`$, so $`w_H=w_S`$ and the first row works. In the second row, $`w_S=w_F=1`$ would force $`q\equiv1\pmod k`$, giving $`w_F\equiv-q^k\equiv-1\pmod k`$, a contradiction.

For even $`k`$, $`w_S`$ is odd, excluding the first row. Suppose $`w_S=w_F=1`$. Since $`q^k\equiv-1\pmod k`$ and a square cannot equal 3 modulo 4, write $`k=2m`$ with $`m>1`$ odd. The groups at $`S`$ are precisely the divisors of $`m`$ greater than one, whence

```math
q^m\equiv q-2\pmod k,\qquad (q^m)^2\equiv-1\pmod k.
```

Let $`p`$ be the least prime factor of $`m`$. Modulo $`p`$, the element $`q^m`$ has order four. Every prime factor of $`p-1`$ is smaller than $`p`$, so $`\gcd(m,p-1)=1`$. Raising to the power $`m`$ preserves multiplicative order on the nonzero residues modulo $`p`$. Hence $`q`$ also has order four, and $`q^m`$ is either $`q`$ or $`-q`$. The first contradicts $`q^m\equiv q-2\pmod p`$ since $`p`$ is odd. The second forces $`q\equiv1\pmod p`$, again impossible.

This proves both rows and exhausts the possible losses of a mark. Applying §1 to every shorter word proves the theorem. $`\square`$

## 8. Splicing by support and an order-four cycle for every cut

The general construction gives existence. To control what happens when the cut moves, we now prescribe the order of visits to short prefixes. We use the same splicing rule in orders four and six. The two orders differ in which distances between visits survive the splices and the cut.

### 8.1. A splicing lemma for both orders

Throughout §§8–9 take $`k\in\{4,6\}`$. A word's **support** is the set of letters it uses. Let $`m=q-1`$. For $`2\le r\le k-1`$, let $`B_r`$ be a closed walk on local letters $`0,\ldots,r-1`$. Write it as the starting vertex followed by the successive appended letters. Step $`t`$ is the length-$`k`$ window at $`t`$. The final $`k-1`$ letters repeat the starting vertex. On a support $`A`$ of size $`r`$, relabel the digits in increasing order to obtain $`B_r(A)`$.

**Lemma.** Suppose the edges of each $`B_r`$ list exactly once each length-$`k`$ word using all $`r`$ local letters. Suppose $`B_2`$ starts at $`0^{k-1}`$ and visits $`1^{k-1}`$ at step $`\tau>1`$. For $`2\le r<k-1`$, require the vertex at step 1 of $`B_r`$ to be the root of $`B_{r+1}`$. Then the following rules give a de Bruijn cycle. Always insert **before the original step**, processing new letters in increasing order.

1. Take the loop $`0^k`$, then the outer walks $`B_2(0,b)`$ for $`1\le b\le m`$. At step $`\tau`$ of each outer walk take the loop $`b^k`$, then all inner walks $`B_2(b,c)`$ for $`b<c\le m`$. Inner walks have no such insertion.
2. At step 1 of every $`B_r(A)`$ with $`r<k-1`$, including inner walks, take $`B_{r+1}(A\cup\{c\})`$ for each $`\max A<c\le m`$.
3. In $`B_{k-1}(A)`$, use the first original visit to each permutation $`v`$ of $`A`$. Insert the walk written $`v d v`$ for each $`\max A<d\le m`$.

**Proof.** Each required permutation is visited since $`v`$ followed by the least letter of $`A`$ is an edge. Every insertion returns to its attachment vertex. Singletons own the loops. A pair occurs in the outer list if it contains zero and in exactly one inner list otherwise. Every larger support up to size $`k-1`$ has a unique parent obtained by deleting its maximum. Finally, for $`k`$ distinct letters only one rotation puts the maximum last. It specifies exactly one walk $`v d v`$, which supplies all $`k`$ rotations. Thus each edge occurs once. Emitting first letters gives $`C`$, rooted at the loop $`0^k`$. This counts even short-period edges individually.

If a block begins at $`p`$ and the total expanded length inserted at its original step $`a`$ is $`J_a`$, its step $`t`$ now starts at

```math
p+t+\sum_{a\le t}J_a.
```

Consequently only insertions at $`i<a\le j`$ change the difference between steps $`i<j`$. For either fixed order, traversal from the root takes $`\Theta(N)`$ word operations and can stream with $`O(1)`$ working words beyond the fixed templates. The recursion depth is bounded by the order, and each iteration emits an edge or enters a nonempty child. Storing the cycle for arbitrary cuts takes $`O(N)`$ words.

### 8.2. Order four and the effect of crossing the cut

**Theorem 2.** For each $`q\ge3`$ the single order-four cycle constructed below has, for **every** $`0\le s<N`$, the same grid $`G`$ on $`T_s`$ attaining all three minima $`\lceil q^4/4\rceil`$. The last mark is $`N-1`$ for even $`q`$ and $`N+2`$ for odd $`q`$.

A mark in `xxxx` hits constant words of lengths one through three, and a mark in `xyxy` hits one copy of `xy`. A nonconstant triple misses the grid at a given occurrence precisely when its start is zero modulo four. It suffices to find, at the root, starts $`0\le u<v<N`$ of each such triple with $`v-u\equiv2`$ or $`3\pmod4`$.

Indeed the cut sends $`t`$ to $`t-s+N\mathbf{1}_{t<s}`$. The copied prefix completes even an occurrence starting at $`N-1`$. Keeping the original labels of the two starts, the second minus the first is $`v-u-N`$ when $`u<s\le v`$ and $`v-u`$ otherwise. Since $`N=q^4\equiv0`$ or $`1\pmod4`$, neither difference vanishes modulo four. At most one occurrence misses. This is why the order of the two starts matters.

### 8.3. The two templates and the ordered witnesses

Use [the following templates](data/four.txt) with $`B_2=P`$, $`B_3=Q`$ and $`\tau=11`$.

```text
P = 00010011010111000
Q = 001201210021102011202102210122010212001
```

The roots are `000` and `001`. Steps 1 and 11 of $`P`$ visit `001` and `111`. Sliding a four-letter window gives 14 distinct edges in $`P`$ using both letters and 36 distinct edges in $`Q`$ using all three. This exhausts the respective sets since $`2^4-2=14`$ and $`3^4-3\cdot2^4+3=36`$. The lemma gives the count

```math
q+14\binom q2+36\binom q3+24\binom q4=q^4.
```

Each expanded $`Q(a,b,c)`$ has length $`36+24(m-c)`$. All insertions within it and its own insertion in $`P`$ thus contribute zero modulo four. The following rows give original steps whose edges have the indicated prefix. All pairs in the $`P`$ row precede step 11.

| Walk | Prefix and two steps | Differences modulo four |
|---|---|---|
| Q | `012` (1,4), `021` (9,19), `102` (21,31) | 3, 2, 2 |
| Q | `120` (2,17), `201` (3,14), `210` (6,20) | 3, 3, 2 |
| P | `001` (1,4), `010` (2,8), `101` (7,9) | 3, 2, 2 |

Three prefixes remain in local binary notation, in the order `100`, `110`, `011`.

**Outer $`P(0,i)`$ with $`i<m`$.** Steps 7, 11 and 15 of $`Q(0,i,m)`$ supply these prefixes. Relative to the start of $`P`$ each has residue zero, since $`1+7,1+11,1+15`$ are multiples of four. Their later visits at steps 3, 6 and 10 of $`P`$ give differences 3, 2 and 2 modulo four.

**Last outer $`P(0,m)`$.** Only the loop is inserted at step 11. The pairs (3,13) and (6,12) give distances 11 and 7 for the first two prefixes. For the third, $`0mm`$, use the preceding $`P(0,m-1)`$, which exists because $`q\ge3`$. It contains one loop, one inner $`P`$ and one $`Q`$. Step 22 of that $`Q`$ begins with `022`, meaning $`0mm`$. The distance to step 5 of the last $`P`$ satisfies

```math
(14+1+14)+5-(1+22)\equiv3\pmod4.
```

**Inner $`P(i,j)`$ with $`0<i<j`$.** The same two pairs now have distances 10 and 6. For $`ijj`$, step 27 of the earlier $`Q(0,i,j)`$ begins with `122`, at residue $`1+27\equiv0`$ relative to $`P(0,i)`$. With $`h=j-i-1`$ previous inner walks, $`P(i,j)`$ begins at residue $`11+1+14h\equiv2h`$. Take step 10 if $`h`$ is even and step 5 otherwise. The differences are respectively 2 and 3 modulo four. This completes the ordered pairs and proves the all-cuts theorem.

### 8.4. The small alphabets

The last outer block in §8.3 used a preceding block, which requires $`q\ge3`$. For $`q=2`$ the same insertion rule reduces to `0000100110101111`. The support lemma still gives the 16 distinct windows. For the triples in lexicographic order the two cyclic starts are

```text
000    001    010    011     100     101     110     111
0,1    2,5    3,9    6,11    4,15    8,10    7,14    12,13
```

Each pair has different residues modulo four, and subtracting the cut preserves that fact since $`4\mid16`$. This verifies every cut directly. The unary case has one cut by §1.3. The general Lean statement of Theorem 2 retains the hypothesis $`q\ge3`$. The binary table is a separate elementary proof.

## 9. Order six at the six-zero window

**Theorem 3.** For each $`q\ge3`$ the following order-six cycle starts at the unique `000000` window. On $`T_0`$ the grid $`G`$ attains all three minima $`\lceil q^6/6\rceil`$. This gives an independent construction at a prescribed window. Its proof reduces the short-word problem for unbounded $`q`$ to 614 local pairs and a parity calculation. The cut is fixed throughout.

### 9.1. Required separation

A word of length one, two or three tiles a six-letter word by repetition, and the mark in that window hits one tile. A mark in a constant window also hits constant words of lengths four and five. For nonconstant prefixes of length $`\ell=4,5`$ define

```math
D(i,j)=\min\{(j-i)\bmod6,(i-j)\bmod6\}.
```

A four-letter occurrence misses only at residues 0 and 1, a five-letter occurrence only at 0. Thus $`D(i,j)\ge6-\ell`$ ensures at least one hit. The distance is invariant under a common shift. A change of cut can shift just one witness by an extra $`N`$, so this calculation alone gives no all-cuts assertion.

### 9.2. A finite lemma with reproducible inputs

Read the four blank-line-separated blocks of [tours.txt](data/tours.txt) in order, ignoring whitespace inside each block. Use $`\tau=5`$ in the splicing lemma.

| Walk | Edges | Initial and final vertex | Vertex at step 1 | Required vertex at step 5 |
|---|---:|---|---|---|
| B₂ | 62 | 00000 | 00001 | 11111 |
| B₃ | 540 | 00001 | 00012 | |
| B₄ | 1560 | 00012 | 00123 | |
| B₅ | 1800 | 00123 | 01234 | |

For a self-contained way to recover the data, take $`B_2`$ literally as

```text
0000011111010111100100101010000101101001110001000110011011101100000
```

For $`r=3,4,5`$ initialize $`x`$ to 31, 12, 38 respectively. Visit all local five-letter vertices $`v`$ in lexicographic order. Form the increasing list $`A_v`$ of letters $`c`$ for which $`vc`$ uses all $`r`$ letters. For $`j`$ descending from $`|A_v|-1`$ through 1, set

```math
x\gets16807x\bmod2147483647,\qquad h=\lfloor(j+1)x/2147483647\rfloor
```

and swap entries $`j,h`$ using zero-based indices. Carry $`x`$ across vertices. Start a stack at the tabulated root. At top $`v`$, if $`A_v`$ is nonempty remove its last letter $`c`$ and push the five-letter suffix of $`vc`$. Otherwise pop the vertex to a list. When the stack empties, reverse the list and write its first vertex followed by the last letter of each subsequent vertex. The following direct check of the resulting words is independent of the choice of outgoing orders.

**Finite lemma.** The table holds and each walk contains each full-support six-letter edge exactly once. Every full-support local word of length four or five has two prefix steps $`i<j`$ with $`D(i,j)\ge6-\ell`$. In $`B_2`$ one may require both steps to be at least 5 except in the four rows below, where the complete lists of steps are given.

| Prefix | $`i`$ | $`j`$ | $`j-i`$ | $`(j-i)\bmod6`$ |
|---|---:|---:|---:|---:|
| `00001` | 1 | 27 | 26 | 2 |
| `00011` | 2 | 46 | 44 | 2 |
| `00111` | 3 | 37 | 34 | 4 |
| `01111` | 4 | 12 | 8 | 2 |

**Exhaustive check.** For each $`r`$, compare the indicated vertices directly and form the list of six-windows at all starts $`0\le t<|B_r|-5`$, where the bars count stored letters. Sort it and compare with the sorted enumeration of all $`r^6`$ words filtered to those using all letters, each once. For each $`\ell=4,5`$ apply the same filter to all $`r^\ell`$ words. For each surviving word list the indices of windows beginning with it. Check the exceptional lists exactly. For all other binary words discard indices below 5. Maximize $`D`$ over distinct remaining indices, rejecting an empty pair set or a maximum below $`6-\ell`$. Counts of maxima 1, 2, 3, including the exceptions, are

| Walk | Length four | Length five | Total |
|---|---|---|---:|
| B₂ | 0, 4, 10 | 11, 16, 3 | 44 |
| B₃ | 0, 0, 36 | 30, 59, 61 | 186 |
| B₄ | 0, 0, 24 | 23, 82, 135 | 264 |
| B₅ | 0, 0, 0 | 8, 28, 84 | 120 |

The all-zero four-letter entry for $`B_5`$ follows from the support size. For a six-letter support there are $`5!=120`$ attachment vertices and 720 edges in their six-step walks. The independent [template checks](checks/templates.py) are included in `python -B check.py`.

### 9.3. Transporting the witnesses

The splicing lemma gives

```math
q+62\binom q2+540\binom q3+1560\binom q4+1800\binom q5+720\binom q6=q^6.
```

In particular, the $`q^2-q`$ words of least period two lie in binary blocks. The $`q^3-q`$ of least period three lie in binary or ternary blocks. These are repetitions of nonconstant pairs and triples respectively. Only the final, six-distinct-letter case uses six distinct rotations.

Choose the block on the exact support of a nonconstant word of length four or five and translate its local pair by increasing relabeling. The six-step walks and the lengths 1800, 1560 and 540 are divisible by six. Inducting from $`B_5`$ down to $`B_3`$, each expanded length is divisible by six and the original steps in each such block receive a common shift modulo six. The same divisibility holds for the insertion before step 1 in $`B_2`$.

Let $`J`$ denote the length inserted at step 5 of a binary block. It is zero for an inner block, whose expanded length is therefore $`62+6h`$ for some $`h\ge0`$. In an outer block $`B_2(0,b)`$ we have

```math
J=1+\sum_{c=b+1}^{m}(62+6h_c)\equiv1+2(m-b)\pmod6.
```

Even at $`b=m`$ the loop contributes one. Hence every outer $`J`$ is odd. Both ordinary witnesses lie at or after step 5 so their distance survives. The four exceptional pairs straddle that step. In an inner block their differences remain 2 or 4 modulo six. In an outer block adding odd $`J`$ makes each difference odd, hence nonzero modulo six. All four prefixes have length five, so this is sufficient. Each witness is an edge prefix starting before $`N`$ and survives in $`T_0`$ by the copied tail. This proves the theorem.

For example, with $`q=3`$, $`B_2(0,1)`$ starts at 1. The insertions at steps 1 and 5 have lengths 540 and 63. The starts for `00001` become $`1+1+540=542`$ and $`1+27+540+63=631`$. Mark 545 hits the first. The last of the 122 marks, at 731, lies in the copied tail.

## 10. What each failure proves

Three tests separate a grid, a cut and a cycle. In every row the long windows are all distinct and hit. The question is whether the short words are hit as well.

| Cycle and left shift | Failure | What can be changed |
|---|---|---|
| Ternary order six of §9, $`s=29`$ | $`G`$ misses `22021` | The same cut admits 122 marks |
| Ternary Lyndon cycle below, $`s=0`$ | No nine-mark solution | Another cut admits nine marks |
| Cycle of Proposition 4, every $`s`$ | No nine-mark solution | A different cycle admits nine marks |

### 10.1. A failed grid at a successful cut

Use the order-six support construction on three letters. At cut 29 the only linear starts of `22021` are 162, 282 and 726. All are multiples of six, so the intervals end one position before a grid point. Here $`729=6\cdot122-3`$, so §1.2 does not force the grid. In fact **the same cut is optimal with a shifted grid**,

```math
M=\{4+6j:0\le j<122\}.
```

The first and last marks are 4 and 730. They leave at most five unmarked positions at either end and between consecutive marks. To check short factors, for each $`1\le a\le6`$ form the set of slices $`T_{29}[i:i+a]`$ for $`p\in M`$ and $`\max(0,p-a+1)\le i\le\min(p,L-a)`$. Its sizes are $`3,9,27,81,243,729`$ in order. These are exhaustive finite counts, reproducible from the recipe in §9 or the [marked text](data/six-cut29.txt). The lower bound proves optimality. No universal statement about cuts of order-six cycles follows.

### 10.2. A failed cut on a successful cycle

Write [Whittington's example](https://arxiv.org/pdf/2407.15599#page=17) on digits as `000100201101202102211121222`. The pair `10` starts at 3, 9 and 15 at cut zero. None meets $`G=\{2,5,\ldots,26\}`$. Since $`27=9\cdot3`$, rigidity rules out **every** nine-mark set there. Exactly nine cuts, those with $`s\equiv0\bmod3`$, have this failure. The other 18 work, including cut 25. To see the count, list the three cyclic starts for each pair. Only `10` has all starts in the same residue class. Subtracting the cut preserves residue differences, and the extra pair at linear start 27 duplicates start zero in the same residue class.

### 10.3. A cycle for which changing the cut never suffices

**Proof of Proposition 4.** Use the following cycle, with the first displayed digit indexed zero.

```text
000222021221012010011121102
```

The table lists **every** cyclic start of a given pair and the following letter at each start, in the same order. It can be checked by reading triples in the displayed string with `00` appended.

| Pair | Cyclic starts | Following letters |
|---|---|---|
| `00` | 0, 1, 17 | 0, 2, 1 |
| `01` | 12, 15, 18 | 2, 0, 1 |
| `02` | 2, 6, 25 | 2, 1, 0 |
| `10` | 11, 16, 24 | 1, 0, 2 |
| `11` | 19, 20, 23 | 1, 2, 0 |
| `12` | 8, 13, 21 | 2, 0, 1 |
| `20` | 5, 14, 26 | 2, 1, 0 |
| `21` | 7, 10, 22 | 2, 0, 1 |
| `22` | 3, 4, 9 | 2, 0, 1 |

The 27 starts partition a turn. Each row contains each possible following letter exactly once, so each ternary triple occurs once. For any cut, the starts from a row become $`(i-s)\bmod27`$. The extra start 27 again has the pair and residue of start zero. A pair misses exactly when **all** its starts are zero modulo three. Thus the only missed pair is

| $`s\bmod3`$ | 0 | 1 | 2 |
|---|---|---|---|
| Pair | `01` | `21` | `20` |

The constant triples ensure singleton coverage. By rigidity there is no alternative nine-mark set, at any cut. Conversely add one mark at the first linear start of the missing pair. This preserves all previous hits and supplies the only missing word. Hence for every cut the minima, in the order sharp, bounded and full, are **9, 10, 10**. In contrast the [positive instance](data/ternary-three.txt) from Theorem 1 on the same alphabet and order has minima **9, 9, 9**. $`\square`$

[The direct check](checks/examples.py) lists the actual linear starts, covers all lengths through 29, and independently branches on the first uncovered triple to recover the sole sharp solution. [The Lean proof](lean/Obstruction.lean) combines an exact finite check of the 27 unfoldings with the general rigidity lemma to exclude arbitrary lists of at most nine marks. The ten-mark upper bound follows from the table and is also checked by direct enumeration.

## 11. Algorithms, cost and context

### 11.1. From the proof to emitted letters

The two engines share the linearization and marking rule in [construct.py](construct.py). [rotations.py](rotations.py) implements §§2–7. [support.py](support.py) implements the recursion of §8.1 for both fixed orders. At order two the general generator emits, for each $`a`$ in increasing order, the letter $`a`$ followed by the pairs $`ab`$ for increasing $`b>a`$. Within these segments one finds the loops below the maximum, all increasing pairs, and the decreasing pairs whose first letter is below the maximum. The remaining pairs begin at the maximum and occur at the joins, including the final wrap.

The enumerator `lyndon` uses the standard prenecklace recursion. Here is a short justification. Keep prefixes of length $`n`$ whose every suffix is lexicographically at least the prefix of the same length. Let $`p`$ be the least linear period, allowing $`n`$ itself. A new symbol must be at least $`x_{n-j}`$ for every tied shift $`j`$ (every period including $`n`$). The largest such threshold is $`x_{n-p}`$. Indeed the comparison at shift $`j-p`$ ties for the first $`n-j`$ symbols by the two periods, so $`x_{n-j}\le x_{n-p}`$. Equality at the largest threshold retains period $`p`$. A larger symbol breaks all ties and sets the least period to $`n+1`$. The first letter is unrestricted. At the final length, keeping only full period gives exactly the strictly least rotations. For a strictly least rotation every suffix comparison is weakly satisfied. A tied proper suffix in a strictly least rotation would force the trailing complementary block to be smaller than the prefix of that block's length, contradicting another rotation. Conversely, strict suffix comparisons directly imply strict rotation comparisons.

`Tree.link` fixes the common vertex, `bridge` changes one column, and `walk` visits the children before their parent step. `core` records offsets only for edges marked on zero. `complete` needs no new zero entries by §6. The zero loop is emitted separately by `tokens`.

For example, the [binary order-six rotation construction](data/binary-six.txt) emits the following unfolding. Mark the last symbol of each complete group.

```text
000001 010001 000011 010011 000111 001111 011001 001011 011101 010111 111000 000
```

There are 11 marks in 69 positions. The hit counts from length one to six are $`2,4,8,16,32,64`$. This instance also has a separate edge-table proof in `Attractors.BinarySix.optimal`. It is outside the alphabet range of Theorem 3.

### 11.2. Resource bounds

Count operations on words large enough for positions, symbols and integers up to $`O(N+k)`$. Arithmetic on such integers is charged at unit cost and dictionary lookups use an expected constant number of probes. We include tuple hashing, copying and comparison in the estimates. Text formatting and bit costs of multiple-precision arithmetic are separate.

* **Rotation tree.** For $`q\ge2`$ the number of nodes is $`\sum_{d\mid k}P(d)/d=O(N/k)`$. The term for $`k`$ is at most $`N/k`$. Proper divisors contribute at most $`\sum_{d\le k/2}q^d\le2q^{k/2}=O(N/k)`$ since $`k/2^{k/2}`$ is bounded. Each node uses $`O(k)`$ words for its array, key, slots and records. Reservations concern distinct nodes. Stable buckets grouped by nonzero count hold at most one representative per class. The total working space is $`O(N)`$ words.
* The prefix recursion at length $`d`$ visits at most $`\sum_{j=0}^d q^j`$ prefixes. Summed over divisors this is $`O(N)`$, with at most $`O(k)`$ work per visited prefix including generator propagation. Testing all rotations of an array costs $`O(k^2)`$. A class can try $`O(k)`$ deletions, each with a fresh key and a scan to realign the parent, at most $`O(k^3)`$ per class. Every actual link creates a distinct node. The two traversals cost $`O(N)`$ and the divisor arithmetic takes $`O(k^2)`$ operations. Thus a conservative expected bound for this implementation is $`O(Nk^2)`$ time. This is an upper bound for the explicit construction, with no optimality claim for its running time.
* **Support tree.** At the root cut the two fixed orders take $`\Theta(N)`$ time and $`O(1)`$ working words beyond the fixed tables, as in §8.1. At a requested order-four cut $`s`$ the implementation buffers $`s`$ letters. The $`k-1`$ copied letters need only bounded extra storage here. For unary input the general generator writes $`k`$ letters in $`O(k)`$ time and constant auxiliary space.
* **Verification.** For each right endpoint, [verify.py](verify.py) stores the last marked position and updates the base-$`q`$ code of the last $`k`$ letters modulo $`N`$. For each length $`j`$ a suffix exists once there are $`j`$ letters. It is hit precisely if its start does not exceed the last mark. Its code modulo $`q^j`$ identifies it uniquely at that length, including leading zeros. Repeated or unhit long windows, invalid symbols, wrong counts and a wrong tail are rejected. The required short counts are $`q^j`$. Seen codes use lazy bit blocks with $`O(\sum_{j=1}^k q^j)=O(N)`$ total bit capacity for $`q\ge2`$, plus indexing and $`O(k)`$ words. Verification of the streaming format takes $`O(Lk)`$ expected word operations. Unary verification takes linear time. All three algorithms process explicit output, which can be exponentially long in $`k`$.

[The phase checker](checks/phases.py) instead uses inclusion-exclusion for the primitive counts and computes the time of each exceptional step. It compares the required suffix with the actual backup interval. At $`(q,k)=(48,1615)`$ it checks 186 protected occurrences and two group-end occurrences. At $`(1304,1771)`$ it checks 318 and two, including a witness stripped at both ends. These are local tests. Neither enormous unfolding is generated.

### 11.3. Prior work and proof scope

1. [Mantaci, Restivo, Romana, Rosone and Sciortino, *A Combinatorial View on String Attractors*, Proposition 41](https://pages.di.unipi.it/rosone/Papers/MRRRS_TCS2021.pdf#page=25) give bounds for linear de Bruijn words. Theorem 1 attains the rounded lower bound on a chosen unfolding. Section 10 explains why equality can fail on other inputs.
2. [Whittington, *Online String Attractors*, p. 17](https://arxiv.org/pdf/2407.15599#page=17) asks the existence question and a separate question about each cycle. Theorem 29 there uses a particular Lyndon unfolding for prime orders. Left padding by the least letter motivates §1.3. For composite orders the short rotation classes change the mark coordinate. The schedule and substitute occurrences handle these changes without assuming primality. This is an offline result.
3. [Sawada, Sears, Trautrim and Williams, *Concatenation trees*](https://arxiv.org/pdf/2308.12405#page=5) discuss joining rotation classes. [LaBounty-Lay, Bechel and Godbole, *Universal Cycles of Discrete Functions*, Theorem 4](https://arxiv.org/pdf/0805.1672#page=3) treat surjective words for more positions than letters. Both are relevant to traversal. Our additional requirement is a hit at the prescribed phase after insertion and unfolding. The proofs here construct the needed tours directly.
4. The SCOPE2026 reports on [binary order four](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/13/complete-attractor-rank-profile-of-binary-order-four-de-bruijn-u--b89f933847cc/RESULT.md), [binary order five](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/12/every-binary-order-five-de-bruijn-unfolding-has-an-optimal-seven--2b87c9462895/RESULT.md) and [ternary order three](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/13/exact-attractor-dichotomy-for-ternary-order-three-de-bruijn-unfo--4d487f87bd40/RESULT.md) are finite classifications. The first already includes binary cycles working at every cut. The last reports 1,632 rotation classes with no nine-mark cut. Proposition 4 verifies one explicit instance independently. It does not require reproducing that classification.

The [proof map](lean/README.md) distinguishes the unconditional existence result, the two specified support constructions and the finite obstruction. Lean uses classical choice in the existence proof. The implementation fixes representatives, directions and tie orders. No theorem equates every Python output to the existential Lean witness. The [source history](history/README.md) distinguishes the initial fixed-order results from their subsequent inclusion in the all-orders repository.
