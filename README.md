# Minimum string attractors on de Bruijn unfoldings

[Paper](paper.md) · [中文导读](README.zh-CN.md) · [中文论文](paper.zh-CN.md) · [Lean proof map](lean/README.md) · [Public history](history/README.md)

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
