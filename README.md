# Minimum string attractors on de Bruijn cycles of every order

[完整中文证明和复验说明](README.zh-CN.md)

## Which cuts work?

| Result | Start at the [repository root](https://github.com/alenlili/de-bruijn-all-orders-attractors) | Check in that directory |
|---|---|---|
| **All orders** · For every q, k ≥ 1, choose a cycle and a suitable cut together. | Stay at the root | `python -B -m unittest -v` · [Complete Lean proof](COMPOSITE.md) |
| **[Order four](order-four/README.md)** · For q ≥ 3, the same cycle works at every cut with equally spaced marks. | `cd order-four` | `python -B all_cuts.py` · [Lean proof](order-four/FORMAL.md) |
| **[Order six](order-six/README.md)** · For q ≥ 3, cut immediately before the unique window `000000`. | `cd order-six` | `python -B verify.py q3.txt q4.txt q5.txt` · [Lean proof](order-six/FORMAL.md) |

Rotate the [ternary order-six cycle](order-six/q3.txt) left by 29 symbols and the same grid misses `22021`. This rules out that grid at that cut. Other markings might still be optimal there. The order-four and order-six scripts check finite examples. The corresponding Lean files prove the general statements in the table.

In each subproject, “repository root” means that subdirectory. Run the commands below from the top level of this repository. The original snapshots are

- [`order-four/`](order-four/) ← `alenlili/de-bruijn-order-four-attractors` @ `64d71215f3aaa377992d953e51f28a934c0850f7`
- [`order-six/`](order-six/) ← `alenlili/de-bruijn-order-six-attractors` @ `2b32f75733590bbeee8f4413789dad8079d8d654`

## Existence at every order

**Theorem.** For every integer $`k\ge 1`$ and every nonempty finite alphabet $`\Sigma`$ of size $`q`$, there is a cyclic de Bruijn word of order $`k`$ and a cut with the following property. Read one turn of length $`N=q^k`$ and continue cyclically for $`k-1`$ more symbols to obtain a linear word $`T`$. Mark the following **one-based** positions, including positions in the repeated tail.

```math
\Gamma=\{jk\mid 1\le j\le\lfloor (N+k-1)/k\rfloor,\ j\in\mathbb Z\}.
```

The same set is a minimum sharp $`k`$-attractor, a minimum $`k`$-attractor and a minimum unrestricted string attractor. Its size is $`\lceil N/k\rceil`$.

This proves the existence conjecture just before Theorem 29 in [Philip Whittington, *Online String Attractors*, p. 17](https://arxiv.org/pdf/2407.15599#page=17). Both the cycle and the cut may be chosen. The separate question about **every** prescribed cycle has negative examples, discussed below.

The proof groups rotation classes by least period. A path changing one column at a time keeps marks off zero inside each group. Some connecting paths can put a mark on a leading zero. We reserve a second occurrence for exactly the suffixes that might lose that mark. The argument applies to unbounded orders and uses no search or finite tables.

## Run the construction

Use Python 3.10 or newer, with only the standard library. The arguments are alphabet size followed by order.

```sh
python -B construct.py 2 6 -o sample.txt
python -B verify.py sample.txt
python -B construct.py 3 10 | python -B verify.py -
python -B -m unittest -v
python -B check_phases.py
```

The first line of a certificate gives `q k`. Each subsequent integer denotes a symbol, with a trailing `*` for a mark. [The verifier](verify.py) accepts arbitrary mark spacing. It checks the alphabet, length, repeated prefix, mark count, uniqueness and coverage of the length-$`k`$ windows, and the $`q^j`$ required words at each length $`j`$. It encodes suffixes in base $`q`$ and uses the latest mark to decide which suffixes are hit. It does not import [the constructor](construct.py). Both tools use space growing with $`q^k`$.

For $`q=2,\ k=6`$ the linear word has length 69. In each complete block below, mark its last symbol. The final three symbols are unmarked.

```text
000001 010001 000011 010011 000111 001111 011001 001011 011101 010111 111000 000
```

The 11 marks hit 2, 4, 8, 16, 32 and 64 distinct factors at successive lengths. [The phase check](check_phases.py) works without constructing the entire word. It recomputes group lengths by inclusion-exclusion and checks the placement of the short witnesses. For example, `python -B check_phases.py 48 1615` exercises both kinds of witness in §7.1. At $`q=1304, k=1771`$ the exceptional group with $`d=11`$ needs the interior of a backup edge. Both cases check the schedule and local intervals only.

For the expected failure below, the verifier exits with status 1 and reports the missed pair `[1, 0]`. This is the ternary Lyndon example from Whittington. All 27 triples are hit, but the pair begins at offsets 3, 9 and 15, missing every mark. Moving the cut two symbols earlier succeeds.

```sh
python -c "s='00010020110120210221112122200'; print(3,3); print(*(x+'*' if i%3==2 else x for i,x in enumerate(s)))" | python -B verify.py -
```

[Attractors.lean](Attractors.lean) uses Lean 4.24.0 and its standard library. Run `lean -j1 Attractors.lean`. The theorem `tour_optimal` derives linear coverage at every length and the sharp lower bound from edge overlap, exact enumeration and the local suffix condition `Rescue`. Other lemmas check the rounding, the unique ordered change in a bridge, the two-gap obstruction and the last-edge witness. `BinarySix.optimal` applies the reduction to the concrete binary example, checking its edge table in both directions. The general construction of the rotation tree and its satisfaction of the hypotheses are proved in the text.

## 1. A reduction to leading zeros

Use **zero-based** indices from now on, and name the symbols $`0,\ldots,q-1`$. A factor is hit if at least one occurrence contains a marked position, including either endpoint. A sharp attractor asks this for length exactly $`k`$. The other two versions ask it for all nonempty factors of length at most $`k`$, or of any length.

The $`N`$ length-$`k`$ windows in $`T`$ are all different, so every one must be hit. A position belongs to at most $`k`$ of them. Thus even the sharp version needs at least $`\lceil N/k\rceil`$ marks. The proposed grid has $`\lfloor(N+k-1)/k\rfloor=\lceil N/k\rceil`$ positions. Each length-$`k`$ window contains exactly one mark. Every longer interval contains such a window.

For $`q=1`$ we have $`T=0^k`$. For $`k=1`$ list the letters once. For $`k=2`$ an Euler tour on the letters using all ordered pairs, including loops, gives a cycle. The marked occurrence of $`xx`$ hits $`x`$ for every letter. Henceforth $`q\ge 2`$ and $`k\ge 3`$.

For any shorter word $`u`$, locate the window $`0^{k-|u|}u`$. If its mark survives deletion of the added zeros, we are done. Thus for **each** window, consider **each** all-zero prefix containing its mark whose deletion leaves a nonempty suffix. It suffices to find a hit occurrence of that suffix. All-zero factors are already hit inside $`0^k`$, where a subinterval of any required length can be chosen to contain its mark.

## 2. Splicing rotation classes

A length-$`k`$ word is an edge from its length-$`(k-1)`$ prefix to its length-$`(k-1)`$ suffix. Take indices of an array $`X`$ of length $`k`$ modulo $`k`$. Its least cyclic period $`d`$ divides $`k`$. Reading the rotations starting at $`d`$ consecutive indices gives a closed walk using each distinct rotation exactly once. Call this a class. A word of least cyclic period equal to its length is primitive.

**Splice rule.** If $`X`$ and $`Y`$ differ only at coordinate $`j`$, their edges starting at $`j+1`$ have the same initial vertex. Immediately before that step of $`X`$, insert the closed walk of $`Y`$ starting at $`j+1`$. Reduce indices modulo the respective least periods as necessary. Children can themselves have children, and several children can be placed at one step. Every existing edge label is preserved.

At global step $`i`$, the window mark has offset $`r=(k-1-i)\bmod k`$. If the edge starts at index $`t`$, its marked array coordinate is

```math
w=t+r\pmod k.
```

It stays constant while $`i`$ and $`t`$ advance together. An insertion of $`L`$ steps changes it to $`w-L`$ on return. At entry use $`t=j+1`$ for both arrays. On a period-$`d`$ array only $`w\bmod d`$ matters for the letter. Representing the same start by $`t+d`$ translates $`w`$ by $`d`$ while preserving the actual offset $`r`$.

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

Let $`A_i=0^{k-i}1^i`$ for $`1\le i\le k-1`$. Start at index 0 of $`A_1`$. First attach the classes $`0^{k-1}x`$ for $`2\le x<q`$ here in increasing order. Each takes $`k`$ steps marked at coordinate $`k-1`$, on $`x`$. At $`A_i`$ for $`i<k-1`$, change the last zero to one to enter $`A_{i+1}`$. Return through the ancestors after reaching the end. Place the all-zero loop last. The cut is immediately after that loop, at vertex $`0^{k-1}`$.

Each $`A_i`$ is entered at $`k-i+1`$ modulo $`k`$. Before descending to the next level it takes $`k-1`$ of its own steps. Its single remaining edge starts at $`k-i`$, with first letter one. Up to entry into $`S`$, every descent therefore preserves marked coordinate $`k-1`$. Write

```math
S=A_{k-2}=00\,1^{k-2},\qquad H=A_{k-1}=0\,1^{k-1}.
```

The walk of $`S`$ starts at $`3\bmod k`$, goes through index 1 and descends into $`H`$ before index 2. The walk of $`H`$ starts at 2 and ends with indices 0 and 1. Before its step at 1, attach $`1^k`$. From $`1^k`$ attach a path to each $`x^k`$, $`2\le x<q`$, changing positions $`0,\ldots,k-1`$ to $`x`$ in order. These zero-free paths and $`1^k`$ contribute $`q-1`$ steps modulo $`k`$.

### 4.2. Groups attached to S

Process the odd proper divisors $`d\ge5`$ of $`k`$. First take those with $`k\mid P(d)`$ in increasing order and set $`s=+1`$. Then take the others in decreasing order and set $`s=-1`$. Start with $`w=k-1`$ and for each group choose

```math
c=\begin{cases}1 & w\equiv0\pmod d,\\ 0 & w\not\equiv0\pmod d,\end{cases}
\qquad h=1-c,\qquad w'=(w-P(d))\bmod k.
```

Both $`w`$ and $`w'`$ avoid column $`c`$ since $`d\mid P(d)`$. Let $`R_l`$ have zeros exactly at the following set and ones elsewhere. Let $`Z_l`$ have the additional zero at $`h`$.

```math
F_l=\{c,c+sd,\ldots,c+(l-1)sd\}\pmod k,\qquad 1\le l\le m=k/d.
```

Starting with $`Z_1=S`$, add one zero at a time to reach $`Z_m`$. Restore the one at $`h`$ to enter $`R_m`$, the root in §3. Attach the whole group and update $`w`$ to $`w'`$.

The first change is at $`j=(c+sd)\bmod k`$, so insertion is before index $`j+1`$ of $`S`$. In the first batch $`w=k-1`$ and $`c=0`$, giving $`j=d\le k/2`$. In the second $`j=k-d+c\ge k/2`$. Distinct odd divisors differ by at least two. Equality across the boundary would require using $`k/2`$ twice. Hence the slots are strictly increasing and are all visited before index 0. Each connecting walk outside the group contributes a multiple of $`k`$. On each $`Z_l`$ with $`l\ge2`$, the coordinate is $`w`$ before its one child and $`w'`$ after it. Only the extra zero at $`h`$ can be marked. This cannot happen in the first batch, where $`w=w'=k-1`$.

For example, at $`q=3,\ k=35`$ the counts $`P(7)=2184`$ and $`P(5)=240`$ give the successive coordinates $`34,20,25`$. The second group must use $`c=1`$ because $`5\mid20`$.

### 4.3. Groups attached to H

Of the remaining proper divisors greater than one, take 3 first if present and then the even divisors in decreasing order. Set $`c=0`$ and take $`s=+1`$ for 3, $`s=-1`$ otherwise. Go directly from $`R_1=H`$ through $`R_2,\ldots,R_m`$ to the group rooted there. The first changed coordinates are 3 if present, then $`k-d`$ for even $`d`$. They increase strictly, with insertion before the corresponding $`j+1`$, all before index 0 of $`H`$. Again subtract $`P(d)`$ modulo $`k`$ on each return.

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

Changing $`h`$ gives $`R_l`$, primitive for $`l<m`$. Changing $`c`$ instead gives cyclic gaps between zeros, read in direction $`s`$, of $`l-2`$ copies of $`d`$ and the two gaps

```math
d-\varepsilon,\quad (m-l+1)d+\varepsilon,\qquad \varepsilon=s(h-c)\in\{-1,1\}.
```

The latter two are distinct, each occurring once, so the result is primitive. The only remaining case is $`l=m`$ and changing $`h`$, which gives $`R_m`$ of least period $`d`$. Now $`Z_m`$ itself is a strict intermediate for modulus $`d`$ between the single-zero and adjacent-double-zero arrays, both primitive at length $`d`$. Section 5.1 excludes simultaneous use under another modulus. At $`d`$ the tree in §3 deliberately avoided this edge.

### 5.3. Protecting the other occurrence

For §4.2 and $`2\le l<m`$, we need the mark of $`R_l`$ to avoid both zero letters and coordinate $`h`$. Let $`b=(2c-h)\bmod k`$, the other neighbor of $`c`$. Add a zero at $`b`$ to $`R_l`$ to obtain $`B_l`$, then at $`h`$ to obtain $`D_l`$. Prescribe the parent relations

```math
D_l\longrightarrow B_l\longrightarrow R_l.
```

Both changes restore ones. If $`D_l`$ is marked on a nonzero symbol, that marked coordinate is inherited and avoids both neighbors. Rotating to the stored representative translates the coordinates together.

Translate the unique zero pair of $`B_l`$ to 0 and 1. This gives the description of $`Z_l`$ with $`c`$ replaced by $`1-c`$. Section 5.2 for $`l<m`$ applies. To distinguish all these $`Z_l,B_l`$, first recover $`l`$ from the zero count. Delete the pair from the set of zero positions. With at least two positions left, their minimum circular distance is $`d`$. With just one left, its distance to the nearer end of the pair is $`d`$ or $`d-1`$, determining the odd integer $`d`$. For that $`d`$ the schedule has only one direction and one choice of $`c`$. The residue of the remaining zeros modulo $`d`$ distinguishes the two alternatives after alignment of the pair.

The word $`D_l`$ has one triple of consecutive zeros and at least one isolated zero. All other consecutive gaps are at least $`d-1\ge4`$. This gives primitivity and separates it from the previous paths. If it were a column intermediate with modulus $`e\ge3`$, each adjacent pair in the triple would have to meet the exceptional column, since otherwise the pair would repeat at distance $`e`$. Thus the middle zero is exceptional and the outer two are in constant columns. This repeats a distance-two pair of zeros, although there is only one. For $`e=2`$ at least one zero of the triple is in a constant column, also yielding several distance-two pairs since $`k\ge15`$. Different prescriptions may share a parent. Each prescribed child has only one prescription.

## 6. Completing the tour

All periods smaller than $`k`$ have now been used. Insert the remaining primitive length-$`k`$ classes in order of increasing number of nonzero symbols. Single-nonzero classes are already present. We show inductively that every new class can be marked entirely on nonzero symbols.

For the prescribed children use §5.3. Their parents have fewer nonzero symbols and the $`D_l`$ themselves are added in this completion. For any other new array $`X`$, change a letter immediately before a longest cyclic zero run to zero to get $`Y`$. If there are no zeros change any letter. As in §3 the parent is primitive and already present. Call the changed position $`j`$. The parent edge starting at $`j+1`$ ends in this zero. If its mark is on a nonzero letter or at the last position, §2 applies. This always works for zero-free $`X`$.

Otherwise $`Y`$ has a unique longest zero run of length at least two, with another zero immediately after $`j`$. The groups, the paths in §4.3 and previously added completion classes have only nonzero marks. The only possible obstructions are as follows.

* **Main path.** For $`Y=A_i`$, the step at $`j+1`$ starts inside the zero run and therefore precedes descent. Except on $`S`$ its coordinate is $`k-1`$, a one. On $`S`$ we must have $`j=0`$ and $`X=x0\,1^{k-2}`$. If $`x=1`$, this is the already used $`H`$. Otherwise change the one immediately **after** the unique zero to zero instead. This new parent has a unique letter $`x\ge2`$, so it is primitive and outside the two binary obstructions. It has fewer nonzero symbols, so it is available.
* **An array $`Z_l`$.** Necessarily $`j=0`$ and the edge starts at index 1. Column $`c`$ cannot be marked. A marked zero away from the last position therefore requires $`h=1,c=0`$. The first batch is impossible, so $`s=-1`$. The zeros of $`X`$ are isolated, at $`1,-d,-2d,\ldots,-(l-1)d`$. The gap before the selected zero at 1 is the even number $`d+1`$. If every choice failed, every gap would be even. When $`l\ge3`$ there is a gap $`d`$, a contradiction. When $`l=2`$, two failures imply $`k=d+e+2`$ with $`d,e\ge5`$ divisors of $`k`$. Take $`d\ge e`$. Then $`d<k<3d`$, forcing $`k=2d=2e+4`$, so $`e\mid4`$, impossible.

Each insertion has length $`k`$ and preserves all old offsets. The result uses every class exactly once. Consecutive edge labels overlap in $`k-1`$ positions, including across the final loop. Thus the first symbols of successive edges, read cyclically for $`k`$ steps, reproduce each edge label. Cutting as in §4.1 gives precisely the $`N`$ windows with starts $`0,\ldots,N-1`$. Even the last ends at $`N+k-2`$, within $`T`$. The last window is $`0^k`$.

## 7. Rescuing the short factors

It remains to consider marked leading zeros as in §1. The zero loop was handled there. Returning edges of the main path start with a one, and before entering $`S`$ the outward edges are marked on nonzero letters.

### 7.1. The extra zero h

On $`Z_l`$ the only possible marked zero is at $`h`$. A leading run containing it lies in the pair at 0 and 1. Once the prefix containing the mark is removed, the suffix agrees with the corresponding part of the edge of $`R_l`$ starting at the same index. For $`l<m`$ the protection in §5.3 keeps the mark off both 0 and 1, so it lies in that suffix.

For $`l=m`$, use the edge of $`R_m`$ starting at $`h`$. The walk of $`Z_m`$ enters at $`j+1`$ with $`j=(c+(m-1)sd)\bmod k`$ outside the pair. It inserts the whole group immediately after the step at $`h`$ and before that at $`h+1`$. If $`h=0`$ the only problematic start is 0. If $`h=1`$ the problematic starts are 0 and 1. All occur before the insertion. Thus an exception requires $`w=h`$. This cannot be the first batch, so $`P(d)\not\equiv0\pmod k`$ and $`w'\ne h`$.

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

## Implementation and related results

The enumerator `lyndon` uses the standard prenecklace recursion. Here is a short justification. Keep prefixes of length $`n`$ whose every suffix is lexicographically at least the prefix of the same length. Let $`p`$ be the least linear period, allowing $`n`$ itself. A new symbol must be at least $`x_{n-j}`$ for every tied shift $`j`$ (every period including $`n`$). The largest such threshold is $`x_{n-p}`$. Indeed the comparison at shift $`j-p`$ ties for the first $`n-j`$ symbols by the two periods, so $`x_{n-j}\le x_{n-p}`$. Equality at the largest threshold retains period $`p`$. A larger symbol breaks all ties and sets the least period to $`n+1`$. The first letter is unrestricted. At the final length, keeping only full period gives exactly the strictly least rotations. For a strictly least rotation every suffix comparison is weakly satisfied. A tied proper suffix in a strictly least rotation would force the trailing complementary block to be smaller than the prefix of that block's length, contradicting another rotation. Conversely, strict suffix comparisons directly imply strict rotation comparisons.

`Tree.link` fixes the common vertex, `bridge` changes one column, and `walk` visits the children before their parent step. `core` records offsets only for edges marked on zero. `complete` needs no new zero entries by §6. The zero loop is emitted separately by `tokens`.

* [Whittington, Theorem 29](https://arxiv.org/pdf/2407.15599#page=17) proves the prime-order case and uses left padding by the least symbol. [Mantaci et al., Proposition 41](https://pages.di.unipi.it/rosone/Papers/MRRRS_TCS2021.pdf#page=25) give bounds on linear de Bruijn words. [Cycle joining via rotation classes](https://arxiv.org/pdf/2308.12405#page=5) is an established method.
* The earlier [order-four construction](order-four/README.md) (original commit `51e1f05d2896bdbee6525838331ba2494a0557c7`) works at every cut of its chosen cycle for $`q\ge3`$. The [order-six construction](order-six/README.md) (original commit `9c05438e53bfa78c2b429e1699419acf11f91236`) works at a specified cut for $`q\ge3`$. The present construction uses no fixed-order templates.
* SCOPE2026 covers [binary order four](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/13/complete-attractor-rank-profile-of-binary-order-four-de-bruijn-u--b89f933847cc/RESULT.md), [binary order five](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/12/every-binary-order-five-de-bruijn-unfolding-has-an-optimal-seven--2b87c9462895/RESULT.md) and [ternary order three](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/13/exact-attractor-dichotomy-for-ternary-order-three-de-bruijn-unfo--4d487f87bd40/RESULT.md). The last classification includes cycles with no nine-mark cut. The [negative test](test_verify.py) uses a separately enumerated example. On 27 distinct triples, nine marks must each hit three windows with no overlap in the sets of starts, forcing the grid successively from the left. The test checks all 27 cuts of that single cycle.
