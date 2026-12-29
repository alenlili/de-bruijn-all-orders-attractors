# The exact order of the worst-case additive gap for de Bruijn cycles over a fixed alphabet

[English paper](paper.md) · [中文论文](paper.zh-CN.md) · [中文导读](README.zh-CN.md) · [Verification details](verification/README.md)

**Research preprint · v1 · 2026-12-29.** This work has not undergone external peer review. The proofs are in the papers. The Lean development elsewhere in the repository covers earlier results.

## What does the best cut cost?

Read a de Bruijn cycle $`C`$ of order $`k`$ over $`q`$ letters from a cut $`s`$ for one turn, then copy the first $`k-1`$ letters. A string attractor for the resulting word $`T_s`$ marks positions so that each distinct nonempty factor has at least one occurrence containing a mark. Write $`\gamma(T_s)`$ for the smallest number of marks. All $`N=q^k`$ length-$`k`$ windows are distinct, and one mark meets at most $`k`$ of them. This gives the baseline $`b=\lceil N/k\rceil`$.

Choose the cycle adversarially, then take its best cut. For every fixed integer $`q\ge2`$ the paper proves

```math
D(q,k)=\max_C\min_s\bigl(\gamma(T_s)-b\bigr)
=\Theta_q\!\left(\frac{q^k}{k^2}\right)
\qquad (k\to\infty).
```

The [earlier study, Corollary 10](https://github.com/alenlili/de-bruijn-all-orders-attractors/blob/fbf7c168dd7818fdbfbf69093ed95872ccd65b40/all-cuts/paper.zh-CN.md) bounded this gap below by $`\Omega_q(N/k^7)`$ and above by $`O_q(N\log k/k^2)`$. The new bounds match in order. The leading constant remains undetermined.

- **Upper bound, §2.** Sample one occurrence of each short word. Counting the possible initial spacings of the greedy marks gives the bound at every cut of every cycle. The marks can depend on the cut.
- **Lower bound, §§3–8.** A single cycle for each sufficiently large $`k`$ forces the extra marks at every cut. It suffices to hit all words of lengths $`k-1`$ and $`k`$. The proof arranges short words in ordered groups and fits many such segments into an Euler tour.

## Reproduce the checks

Run from the repository root with Python 3.10 or later, using the standard library and keeping assertions enabled.

```sh
python -B fixed-alphabet-gap/verification/check.py
```

The [script](verification/check.py) runs offline and ends with `PASS` on success. The [verification guide](verification/README.md) gives the expected output, the inputs and the digest of the complete cycle. These tests cover finite instances. Sections 1–8 give the asymptotic proof.

| Check | What the program verifies |
|---|---|
| Greedy marks and interval counting | 2,048 samples over eight cuts of a binary order-three cycle and 57,312 pairs of markings and witnesses on four synthetic patterns |
| Addresses and rotations | 672 layouts, two deliberate collisions and four pairs of complete segments with all local windows read back |
| Shifts and probabilities | Three sets of nonzero shifts and nine binomial-tail calculations |
| One complete cycle | All 1,048,576 cyclic length-20 windows and 52 designated length-19 words in a binary example |

**Interpreting 52,430.** In that binary example, the counting baseline is 52,429. A circular dynamic program finds that exactly 52,430 marks suffice and are necessary for all length-20 windows together with the 52 designated length-19 words. This gives a lower bound of 52,430 on the full attractor size at every cut. The full minimum for this cycle is unknown from these checks.

## Citation

Use the [paper title](paper.md), preprint version and date, the repository `alenlili/de-bruijn-all-orders-attractors` and a permanent link to the version consulted. On GitHub, open the paper and press `y` to obtain a commit-specific URL.

[Repository overview](../README.md) · [Earlier study on all cuts](../all-cuts/README.md) · [Public history and license status](../history/README.md)
