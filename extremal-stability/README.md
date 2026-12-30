# Local concentration of short-word occurrences and phase stability in near-worst-case de Bruijn cycles

[English paper](paper.md) · [中文论文](paper.zh-CN.md) · [中文导读](#中文导读) · [Verification details](verification/README.md)

## English guide

**Research preprint · v1 · 2026-12-30.** This work has not undergone external peer review.

In the binary cycle of Section 9.2, marking every eighth position starting at zero hits every word of length seven or eight. It misses just one shorter word, `000111`. Its four starts are `17, 66, 162, 169`. Each is one or two positions past a mark, so all six letters fit before the next mark. Adding position 17 works. Could a different set of 32 marks hit everything? The 256 distinct eight-letter windows force all gaps between 32 marks to equal eight, and each of the eight possible grids misses a word. The minimum is 33.

A **circular string attractor** hits at least one occurrence of every distinct nonempty circular factor. Write $`\gamma_c(C)`$ for its minimum size, allowing marks anywhere on the cycle. On a de Bruijn cycle of order $`k`$ over $`q`$ letters, the $`N=q^k`$ distinct length-$`k`$ windows force at least $`b=\lceil N/k\rceil`$ marks. For fixed $`q\ge2`$, the [largest excess](../fixed-alphabet-gap/paper.md) $`D(q,k)=\max_C(\gamma_c(C)-b)`$ has order $`N/k^2`$ as $`k\to\infty`$. What must a cycle look like if its excess is of this order?

- **Where words recur.** Fix $`c\gt 0`$. For all sufficiently large $`k`$, every cycle with $`\gamma_c(C)-b\ge cN/k^2`$ has $`\Omega_{q,c}(N/k)`$ distinct words of a common length $`k-d`$, where $`1\le d\le P(q,c)`$. All $`q^d`$ starts of each word lie on a single arc of $`O_{q,c}(k)`$ positions. Measured along that arc, they lie within $`d`$ consecutive residues modulo $`k`$. The arcs remain disjoint even when extended through the last length-$`k`$ window of each group.
- **What survives a change of phase.** Sections 2–6 give a test using only the occurrence table. Start the partition at any origin. A positive fraction of the blocks have the following property. For each adjustment within budget, most choices of the random offsets leave most initial phases missing local words even after marks are added at the joins. The number of short arcs alone cannot certify a large excess. For every sufficiently large prime order, Section 9.1 constructs a cycle with many such arcs and minimum attractor size $`b`$.
- **How far apart near-worst cycles can be.** Section 7 bounds the change in the minimum when long runs of successive windows are preserved. For each fixed $`0\lt\theta\lt 1`$, exponentially many cycles have excess at least $`(1-\theta)D(q,k)`$ and differ pairwise in a positive fraction of window successors. Yet even a small linear-radius neighborhood of this family has exponentially small probability among uniform rotation classes with labeled letters (Section 8).

## 中文导读

**研究预印稿 · v1 · 2026-12-30**　本文尚未经外部同行评议。

第 9.2 节的二元循环有 256 位。从零开始每隔八位标一次，七字词和八字词全都命中，更短的词只漏掉 `000111`。它的四个起点为 `17, 66, 162, 169`，都在前一标之后一两位，六个字恰好能在下一标之前读完。补标位置 17 即可。能否重新安排 32 个标记，命中全部词？256 个八字窗口互不相同，若用 32 标命中它们，相邻标记的间距只能全为八。这样的网格只有八种，每种都漏词。因此最少需要 33 标。

**圆周字符串吸引子**要求每种非空循环因子至少有一次出现包含标记。标记可以自由选位，最小标记数记为 $`\gamma_c(C)`$。在 $`q`$ 元 $`k`$ 阶 de Bruijn 循环上，$`N=q^k`$ 个长 $`k`$ 窗口互异，至少需要 $`b=\lceil N/k\rceil`$ 标。固定 $`q\ge2`$，令 $`k\to\infty`$，[最坏加性差距](../fixed-alphabet-gap/paper.zh-CN.md) $`D(q,k)=\max_C(\gamma_c(C)-b)`$ 的量级是 $`N/k^2`$。达到这一量级的循环有什么共同结构？

- **同一词在哪里重现。** 固定 $`c\gt 0`$。对充分大的 $`k`$，每条满足 $`\gamma_c(C)-b\ge cN/k^2`$ 的循环都有 $`\Omega_{q,c}(N/k)`$ 个不同的长 $`k-d`$ 词，共用一个 $`1\le d\le P(q,c)`$。每词的全部 $`q^d`$ 个起点在一条长 $`O_{q,c}(k)`$ 的弧内，沿弧计位时落在连续 $`d`$ 个模 $`k`$ 余数内。把各弧延长到本组最后一个长 $`k`$ 窗口的末位，仍可两两不交。
- **调相后还会漏掉哪些词。** 第 2 至 6 节给出只用起点表的检验。无论从哪里开始分段，都有正比例的大段，对预算内任一预先指定的调相量，在大多数随机偏移下，大多数初相位即使补过接缝仍会漏掉本地词。只数短弧不足以反推大差距。第 9.1 节在所有充分大的素数阶构造出有大量这类短弧、只需 $`b`$ 标的循环。
- **近最坏循环彼此能相距多远。** 第 7 节估计了保留若干段连续窗口时最优值的变化。固定 $`0\lt\theta\lt 1`$，有指数多条循环的差距至少为 $`(1-\theta)D(q,k)`$，任意两条都有正比例的窗口后继不同。第 8 节证明，固定字母标签并在旋转类中均匀抽取时，落在这类循环的某个小线性半径邻域内的概率仍然指数小。

## Verification · 离线复算

Run from the repository root with Python 3.10 or later and assertions enabled. Only the standard library is needed.

从仓库根目录运行，使用 Python 3.10 或更高版本及其标准库，保持断言开启。

```sh
python -B extremal-stability/verification/check.py
```

The [program](verification/check.py) is identical to the listing in Section 9.2. It checks the example above and verifies that the shortest arc containing all starts of at least one missed word for each grid has 201 positions. The missed word may depend on the grid. The [expected output](verification/README.md#expected-output) is `OK`. Only this finite example uses a computational proof.

[程序](verification/check.py)与第 9.2 节所列代码相同。程序还核对了同一循环中的弧长。若要求对每种网格都能找到一个漏词，使它的全部起点落在同一条公共弧内，最短需要 201 位。不同网格可以选不同的词。[预期输出](verification/README.md#expected-output)为 `OK`。只有这个有限例子依赖计算证明。

## Citation · 引用方式

Please cite the paper title, version, date, repository `alenlili/de-bruijn-all-orders-attractors` and a permalink to the paper at the commit you read. On GitHub, press `y` on the paper page to get that link.

请列出论文题名、预印稿版本及日期、仓库名 `alenlili/de-bruijn-all-orders-attractors` 和所读版本的论文固定链接。在 GitHub 打开论文后按 `y` 可获取含提交号的链接。

[Repository overview](../README.md) · [仓库导读](../README.zh-CN.md) · [Public history and license status](../history/README.md)
