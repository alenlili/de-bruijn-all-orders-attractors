# Equally spaced grids on binary de Bruijn cycles of order five

[English paper](paper.md) · [中文论文](paper.zh-CN.md) · [中文导读](#中文导读) · [Certificate](verification/witnesses.tsv) · [Verification details](verification/README.md)

## English guide

**Research preprint · v1 · 2026-12-30.** This work has not undergone external peer review.

Can one choose a de Bruijn cycle for each alphabet size and order so that the equally spaced grid attracts every nonempty factor at **every cut and every legal phase**? The binary case of order five gives a negative answer.

Read 32 letters from a cut and copy the first four. Mark positions `4, 9, 14, 19, 24, 29, 34` in this 36-letter word, starting the index at zero. This is phase zero. The other legal phases move all seven marks earlier by one, two or three positions. Every cycle has a cut at which **phase zero already fails**. Some word occurs, yet every one of its occurrences avoids all seven marks.

Of the 2,048 rotation classes, 2,032 admit a missed four-letter word. In each of the remaining 16 classes, all four-letter words are hit at every cut at phase zero, but some cut misses a three-letter word. For example, in [certificate](verification/witnesses.tsv) row `9A57`, cut 16 gives exactly four occurrences of `011`, starting at 6, 20, 25 and 31. The last occurrence extends into the copied tail and ends at 33, one position before the mark at 34.

The [earlier study, §3](../all-cuts/paper.zh-CN.md) gives a cycle for which a phase can be chosen separately at each cut. The [linear census by SCOPE2026](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/12/every-binary-order-five-de-bruijn-unfolding-has-an-optimal-seven--2b87c9462895/RESULT.md) allows arbitrary sets of seven marks. Section 6 of the paper explains these distinctions and credits the earlier enumeration methods.

## 中文导读

**研究预印稿 · v1 · 2026-12-30**　本文尚未经外部同行评议。

对每种字母表大小和阶数，能否选出一条 de Bruijn 循环，让等距网格在**每个切点、每个合法相位**都能命中每种非空因子？二元五阶给出了否定答案。

从切点读 32 个字母，再补读前四个字母。在这个长 36 的展开上从零编号，标记 `4, 9, 14, 19, 24, 29, 34`，这就是相位零。其余三个合法相位分别将七标一起提前一位、两位或三位。每条循环都至少有一个切点使**相位零的网格漏掉一个词**，也就是这个词在展开中的每次出现都避开七标。

全部 2,048 个旋转类中，2,032 类可以找到四字漏词。余下 16 类在相位零的每个切点都命中全部四字词，却各有一个切点漏掉三字词。例如[证书](verification/witnesses.tsv)中编号为 `9A57` 的一行，切点为 16，`011` 的全部起点为 6、20、25、31。最后一次出现延伸到补尾，结束于位置 33，恰好在标记 34 前一位。

[全切点研究第 3 节](../all-cuts/paper.zh-CN.md)给出了允许逐切点换相位时可行的循环。[SCOPE2026 的线性分类](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/12/every-binary-order-five-de-bruijn-unfolding-has-an-optimal-seven--2b87c9462895/RESULT.md)允许任选七标。论文第 6 节说明量词差别及循环枚举方法的先例。

## Verification · 离线复算

Run from the repository root with Python 3.10 or later. Both commands use only the standard library.

从仓库根目录运行，使用 Python 3.10 或更高版本及其标准库。

```sh
python -B binary-order-five-grid/verification/check.py
python -B binary-order-five-grid/verification/enumerate_masks.py
```

The [checker](verification/check.py) enumerates Euler tours and verifies every occurrence in each certificate row. It reports `Verified 2048 rotation classes and witnesses`. The [generator](verification/enumerate_masks.py) enumerates successor tables, recomputes the certificate and ends with `Certificate reproduced`. Sections 2–4 of the paper prove completeness and include a standalone calculation.

[核验器](verification/check.py)枚举欧拉回路，逐行核对漏词的全部出现，输出 `Verified 2048 rotation classes and witnesses`。[生成器](verification/enumerate_masks.py)通过枚举后继表重算证书，末行输出 `Certificate reproduced`。论文第 2 至 4 节给出完备性证明和可单独运行的计算代码。

## Citation · 引用方式

Cite the paper title, preprint version and date, the repository `alenlili/de-bruijn-all-orders-attractors` and a commit-specific link to the paper. On GitHub, open the paper and press `y` for its permalink.

请列出论文题名、预印稿版本及日期、仓库名 `alenlili/de-bruijn-all-orders-attractors` 和所读版本的论文固定链接。在 GitHub 打开论文后按 `y` 可获取含提交号的链接。

[Repository overview](../README.md) · [仓库导读](../README.zh-CN.md) · [Public history and license status](../history/README.md)
