# Minimum string attractors with equal factor complexity and short-word counts

[English paper](paper.md) · [中文论文](paper.zh-CN.md) · [中文导读](#中文导读) · [Verification details](verification/README.md)

## English guide

**Research preprint · v1 · 2026-12-30.** This work has not undergone external peer review.

Consider `001011` and `010011`. Both have `2, 4, 4, 3, 2, 1` distinct factors at lengths one through six. Each letter occurs three times. In each word `01` occurs twice, and `00`, `10` and `11` each occur once. Thus the words are 2-Abelian equivalent.

A string attractor marks positions so that **each distinct nonempty factor has at least one occurrence containing a mark**. Number positions from zero. In `001011` the unique occurrences of `00`, `10` and `11` are disjoint. Three marks are necessary, and `1, 2, 4` work. In `010011` the marks `2, 4` hit both letters, all four pairs and every longer window. Two marks are optimal because both letters must be hit.

How large can this difference be? We compare linear words of length $`n`$ over $`q\ge2`$ available letters. For an integer $`k\ge1`$, we match the number of distinct factors at each length and the occurrence count of each word of length at most $`k`$, counting overlaps. Each word may use its own set of marks.

- **General words.** The maximum absolute gap is zero exactly when $`n\le 2k`$, $`n\le5`$ or $`(n,k)\in\{(7,3),(9,4),(13,6)\}`$. Elsewhere it is $`\Theta(n/\max\{k,\log_q n\})`$ with absolute constants. The same conclusions hold if we also match the counts of all factors that occur at least twice in either word, at any length.
- **de Bruijn unfoldings.** Fix $`q`$ and let $`k\to\infty`$. At length $`q^k+k-1`$ the general gap is $`\Theta_q(q^k/k)`$. Requiring every length-$`k`$ word to occur once reduces it to $`\Theta_q(q^k/k^2)`$. Section 6 derives this from the [earlier bounds on the worst cycle](../fixed-alphabet-gap/paper.md) and a count at the cut. Section 7 treats arbitrary extra length under a prescribed factor complexity curve.

## 中文导读

**研究预印稿 · v1 · 2026-12-30**　本文尚未经外部同行评议。

比较 `001011` 和 `010011`。从长度一到六，两词的不同因子数依次都是 `2, 4, 4, 3, 2, 1`。两个字母各出现三次，`01` 出现两次，`00`、`10`、`11` 各出现一次。因此两词二阶 Abelian 等价。

完整字符串吸引子要求**每种非空因子至少有一次出现包含标记**。位置从零开始编号。`001011` 中，`00`、`10` 和 `11` 各自唯一的出现两两不交，至少要三标，标 `1, 2, 4` 即可。`010011` 中，标 `2, 4` 就能命中两个字母、四种二字词和所有更长的窗口。两个字母都要命中，因此两标最优。

这样的差距最大有多大？给定 $`q\ge2`$ 个可用字母，允许只用其中一部分。比较两个长 $`n`$ 的线性词，要求每个长度上的不同因子数相同，每个长度至多 $`k`$ 的具体词在两边出现的次数也相同，允许重叠，$`k\ge1`$。两词各自选择最优标记。

- **一般线性词。** 最大绝对差恰在 $`n\le2k`$、$`n\le5`$ 或 $`(n,k)\in\{(7,3),(9,4),(13,6)\}`$ 时为零，其余情形为 $`\Theta(n/\max\{k,\log_q n\})`$，常数与三个参数无关。即使再要求任一边出现至少两次的所有因子在两边次数相同，不限长度，结论仍成立。
- **de Bruijn 展开。** 固定 $`q`$，令 $`k\to\infty`$。在长度 $`q^k+k-1`$ 上，一般极差为 $`\Theta_q(q^k/k)`$。限定每个长 $`k`$ 的词恰好出现一次，极差降为 $`\Theta_q(q^k/k^2)`$。第 6 节从[最坏循环的已有界](../fixed-alphabet-gap/paper.zh-CN.md)和切点处的计数推出此结论。第 7 节处理任意补长量下指定因子复杂度曲线的情形。

## Verification · 离线复算

Run from the repository root with Python 3.10 or later and assertions enabled. Only the standard library is needed.

从仓库根目录运行，使用 Python 3.10 或更高版本及其标准库，保持断言开启。

```sh
python -B factor-profile-separation/verification/boundary.py
```

The [program](verification/boundary.py) reproduces the two enumerations in Section 8. Up to renaming, the [expected output](verification/README.md#expected-output) covers all nonempty words of length at most five and all ordered pairs of distinct $`k`$-Abelian equivalent words of length $`2k+1`$ for $`1\le k\le6`$. Sections 2–5 prove the general bounds for $`n\ge14`$ without computation.

[程序](verification/boundary.py)复算第 8 节的两项枚举。[预期输出](verification/README.md#expected-output)覆盖重命名下所有长至多五的非空词，以及 $`1\le k\le6`$ 时长 $`2k+1`$ 的不同 $`k`$-Abelian 等价词有序对。对 $`n\ge14`$ 的一般界，第 2 至 5 节给出不依赖计算的证明。

## Citation · 引用方式

Please cite the paper title, version, date, repository `alenlili/de-bruijn-all-orders-attractors` and a permalink to the paper at the commit you read. On GitHub, press `y` on the paper page to get that link.

请列出论文题名、预印稿版本及日期、仓库名 `alenlili/de-bruijn-all-orders-attractors` 和所读版本的论文固定链接。在 GitHub 打开论文后按 `y` 可获取含提交号的链接。

[Repository overview](../README.md) · [仓库导读](../README.zh-CN.md) · [Public history and license status](../history/README.md)
