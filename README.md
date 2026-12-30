# Minimum string attractors on de Bruijn unfoldings

[Paper](paper.md) · [中文导读](README.zh-CN.md) · [中文论文](paper.zh-CN.md) · [Lean proof map](lean/README.md) · [Public history](history/README.md)

## Local concentration and stability in near-worst de Bruijn cycles

[English paper](extremal-stability/paper.md) · [中文论文](extremal-stability/paper.zh-CN.md) · [Reproduction guide](extremal-stability/README.md) · [Finite check](extremal-stability/verification/README.md)

**Preprint v1 · 2026-12-30.** Fix an alphabet of size $`q\ge2`$ and a constant $`c\gt 0`$, and write $`N=q^k`$. Consider any de Bruijn cycle of sufficiently large order $`k`$ whose minimum circular attractor needs at least $`\lceil N/k\rceil+cN/k^2`$ marks. Then for some bounded positive integer $`d`$, there are $`\Omega_{q,c}(N/k)`$ distinct words of length $`k-d`$ whose starts cluster on short arcs. Each word has all $`q^d`$ starts on its own arc of length $`O_{q,c}(k)`$, and the arcs can be chosen disjoint. This preprint has not undergone external peer review.

## Equal factor complexity and short-word counts

[English paper](factor-profile-separation/paper.md) · [中文论文](factor-profile-separation/paper.zh-CN.md) · [Reproduction guide](factor-profile-separation/README.md) · [Finite checks](factor-profile-separation/verification/README.md)

**Preprint v1 · 2026-12-30.** Two words can have the same number of distinct factors at every length and the same occurrence count for each word of length at most $`k`$, yet require different numbers of marks. For length $`n\ge14`$ and $`q\ge2`$ available letters, the maximum absolute difference in minimum string attractor size is zero for $`n\le2k`$ and $`\Theta(n/\max\{k,\log_q n\})`$ otherwise. Among de Bruijn unfoldings of order $`k`$, the gap is $`\Theta_q(q^k/k^2)`$ for fixed $`q`$ as $`k\to\infty`$. This preprint has not undergone external peer review.

## Binary order five · A counterexample for grids at all cuts and phases

[English paper](binary-order-five-grid/paper.md) · [中文论文](binary-order-five-grid/paper.zh-CN.md) · [Reproduction guide](binary-order-five-grid/README.md) · [Certificate](binary-order-five-grid/verification/witnesses.tsv)

**Preprint v1 · 2026-12-30.** Every binary de Bruijn cycle of order five has a cut at which the phase-zero grid misses a nonempty factor. The exhaustive proof finds a four-letter witness in 2,032 rotation classes and a three-letter witness in the remaining 16. Thus the assertion that every alphabet size and order admit a single cycle for all cuts and all legal phases is false. This preprint has not undergone external peer review.

## Fixed alphabet, worst cycle and best cut

[English paper](fixed-alphabet-gap/paper.md) · [中文论文](fixed-alphabet-gap/paper.zh-CN.md) · [Reproduction guide](fixed-alphabet-gap/README.md) · [Finite checks](fixed-alphabet-gap/verification/check.py)

**Preprint v1 · 2026-12-29.** For each fixed alphabet size $`q\ge2`$, the worst cycle of order $`k`$ requires $`\Theta_q(q^k/k^2)`$ extra marks beyond $`\lceil q^k/k\rceil`$ even at its best cut, as $`k\to\infty`$. The upper bound holds at every cut of every cycle. For each sufficiently large order, one cycle forces the lower bound at all cuts, even if only lengths $`k-1`$ and $`k`$ have to be hit. This preprint has not undergone external peer review.

## Research draft on all cuts and the worst additive gap

2026-12-29 · [Full proofs in Chinese](all-cuts/paper.zh-CN.md) · [Reproduction guide](all-cuts/README.md) · [Finite checks](all-cuts/check.py) · [Prior work](all-cuts/paper.zh-CN.md#9-文献与结果归属)

For a given de Bruijn cycle, read one turn from the cut and repeat the first $`k-1`$ letters. The best cut attains the circular minimum. Any other cut costs at most one extra mark. A cut $`s`$ attains it exactly when some minimum circular attractor has at least two marks in the cyclic interval $`[s-1,s+k-1]`$.

**One cycle for all cuts and phases.** Put $`N=q^k`$ and $`b=\lceil N/k\rceil`$. For each $`k\ge3`$, suppose $`q\ge k+3`$ or $`q=k+2`$ with $`q`$ odd. The construction gives one cycle on which every cut works for every integer phase $`0\le e\le bk-N`$. In each unfolding the zero-based positions $`ik-1-e`$ for $`1\le i\le b`$ form a minimum full attractor. These alphabet conditions are sufficient. Phase translation already gives all phases for the earlier order-four construction.

**Worst cycle, best cut.** Let $`\gamma(T_s)`$ be the minimum full attractor size after cutting cycle $`C`$ at $`s`$. For $`D(q,k)=\max_C\min_s(\gamma(T_s)-b)`$, the draft proves $`D=\Theta_k(q^{k-1})`$ for fixed $`k\ge3`$ as $`q\to\infty`$. For fixed $`q\ge2`$, the lower bound $`D=\Omega_q(q^k/k^7)`$ gives $`D^{1/k}\to q`$ as $`k\to\infty`$. [Mantaci et al., Proposition 41](https://pages.di.unipi.it/rosone/Papers/MRRRS_TCS2021.pdf#page=25) already implies $`D/b\to0`$. The [fixed-alphabet preprint](fixed-alphabet-gap/README.md) determines the order of this additive gap.

Run `python -B all-cuts/check.py` for the finite examples. The general proofs are in the manuscript. This draft has no Lean formalization and has not been peer reviewed. To cite it, use the manuscript title, `alenlili/de-bruijn-all-orders-attractors`, and a permalink to `all-cuts/paper.zh-CN.md` at the commit you consulted.

## Earlier study · Choosing a cycle and a cut

**For every alphabet size $`q\ge1`$ and order $`k\ge1`$, one can choose a de Bruijn cycle and a cut so that the same $`\lceil q^k/k\rceil`$ marks minimize all three attractors.** They hit every distinct length-$`k`$ word, every word of length at most $`k`$, and every nonempty factor of the unfolding. This resolves the existence question preceding [Whittington's Theorem 29](https://arxiv.org/pdf/2407.15599#page=17).

Read $`N=q^k`$ letters from the cut and continue for $`k-1`$ more. Mark the **zero-based** positions $`k-1,2k-1,\ldots<N+k-1`$, including marks in the copied tail. Every long window is unique. One position meets at most $`k`$ of them, so this grid already meets the lower bound. The proof explains how to hit the shorter words.

| Result | Choice of cycle and cut | Where to read |
|---|---|---|
| Every positive $`q,k`$ | Choose both. The rotation tree for $`q\ge2,k\ge3`$ puts the all-zero window **last**, at linear start $`N-1`$. | [§§1–7](paper.md#1-windows-cuts-and-the-common-lower-bound) |
| Order four, $`q\ge3`$ | **One cycle, every cut.** Apply the grid anew after each rotation. A separate 16-start argument covers the binary template. | [§8](paper.md#8-splicing-by-support-and-an-order-four-cycle-for-every-cut) |
| Order six, $`q\ge3`$ | Cut **before** the unique `000000` window. A finite spacing argument gives an independent streaming construction. | [§9](paper.md#9-order-six-at-the-six-zero-window) |
| A prescribed cycle | The ternary order-three cycle `000222021221012010011121102` needs ten marks for bounded and full coverage at **every** cut. Its sharp minimum is nine. | [§10](paper.md#10-what-each-failure-proves) |

If $`z`$ is the cyclic start of $`0^k`$, the general rotation construction above uses $`s=(z+1)\bmod N`$. The support construction uses $`s=z`$ as its root cut. These are consecutive **starts**, one symbol apart.

A failure of the grid alone can be misleading. At cut 29 of the ternary order-six support cycle the grid misses `22021`. Moving every mark one place earlier succeeds with 122 marks on that very unfolding. [Inspect the certificate](data/six-cut29.txt).

## Construct and verify

Use Python 3.10+ with the standard library from the repository root. The arguments are alphabet size and order. The default method works at all orders. Only the order-four support method accepts a free cut, a left shift of the rooted cycle.

```sh
python -B construct.py 3 3 | python -B verify.py -
python -B construct.py 5 4 --method support --cut 29 | python -B verify.py -
python -B construct.py 3 6 --method support | python -B verify.py -
python -B verify.py data/binary-six.txt data/six-cut29.txt
```

The first command gives `length=29 marks=9 hit=[3, 9, 27]`. Use `-o sample.txt` instead of a pipe to save output. A certificate starts with `q k` followed by decimal letters, each optionally suffixed by `*`. [The verifier](verify.py) accepts arbitrary spacing and rejects invalid certificates with status 1. It also reads the archived order-four JSON and order-six `sigma q` text.

## Reproduce the checks

```sh
python -B check.py
python -B check.py --git --lean
```

The first command runs the Python tests, independent interval counts, template and phase checks, certificate checks and offline reconstruction of all ten historical trees. The second also checks the main baseline and the three original histories in the [Git bundle](history/README.md#signed-history) and compiles all proofs sequentially with Lean 4.24.0 and its standard library. Use `--lean PATH` to select an installed executable. In a source-only download omit `--git`. No downloads are needed with the pinned compiler installed.

| Focus | Command |
|---|---|
| All cuts of both ternary examples and their missed starts | `python -B -m checks.examples --details` |
| Local template witnesses and correspondence to Lean numerals | `python -B -m checks.templates --pairs` |
| Regenerate the six-letter templates | `python -B -m checks.rebuild` |
| Exercise a witness that drops both endpoints, without expanding the cycle | `python -B -m checks.phases 1304 1771` |
| Recover the exact pre-integration tree into a fresh directory | `python -B history/restore.py --extract 401f949 ../baseline` |

[Section 11](paper.md#11-algorithms-cost-and-context) gives the resource model. The general rotation tree stores the cycle's classes, and its size grows exponentially with the order. The fixed-order generator streams at the root cut. Verification still records visited codes. Large phase tests check local witnesses only.

[Study.results](lean/Study.lean) collects the existence theorem, both support theorems and the obstruction. Lean proves the mathematics independently of the Python programs. The [history index](history/README.md) records the original GitHub projects, dates, commit links, restorability and license status.
