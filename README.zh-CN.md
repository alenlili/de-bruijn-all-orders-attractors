# de Bruijn 线性展开中的最小字符串吸引子

[中文论文](paper.zh-CN.md) · [English guide](README.md) · [English paper](paper.md) · [Lean 证明导读](lean/README.md) · [公开版本沿革](history/README.md)

## 近最坏 de Bruijn 循环的局部集中与稳定性

[中文论文](extremal-stability/paper.zh-CN.md) · [English paper](extremal-stability/paper.md) · [复现说明](extremal-stability/README.md#中文导读) · [有限核验](extremal-stability/verification/README.md)

**研究预印稿 · v1 · 2026-12-30**　固定字母表大小 $`q\ge2`$ 和常数 $`c\gt 0`$，记 $`N=q^k`$。对充分大的 $`k`$，若一条 $`k`$ 阶 de Bruijn 循环的最小圆周吸引子至少需要 $`\lceil N/k\rceil+cN/k^2`$ 个标记，则存在一个有界正整数 $`d`$，使 $`\Omega_{q,c}(N/k)`$ 个不同的长 $`k-d`$ 词各自的全部 $`q^d`$ 个起点集中在长 $`O_{q,c}(k)`$ 的弧内。各词对应的弧可取为两两不交。本文尚未经外部同行评议。

## 因子复杂度与短词频率相同时的最小吸引子差距

[中文论文](factor-profile-separation/paper.zh-CN.md) · [English paper](factor-profile-separation/paper.md) · [复现说明](factor-profile-separation/README.md#中文导读) · [有限核验](factor-profile-separation/verification/README.md)

**研究预印稿 · v1 · 2026-12-30**　两个词在每个长度上的不同因子数相同，每个长度至多 $`k`$ 的具体词在两边出现的次数也相同，最小完整吸引子仍可能需要不同数量的标记。对长度 $`n\ge14`$、可用字母数 $`q\ge2`$，最大绝对差在 $`n\le2k`$ 时为零，其余情形为 $`\Theta(n/\max\{k,\log_q n\})`$。限定在 $`k`$ 阶 de Bruijn 展开中，固定 $`q`$ 令 $`k\to\infty`$，极差为 $`\Theta_q(q^k/k^2)`$。本文尚未经外部同行评议。

## 二元五阶 · 全切点、全相位等距网格的反例

[中文论文](binary-order-five-grid/paper.zh-CN.md) · [English paper](binary-order-five-grid/paper.md) · [复现说明](binary-order-five-grid/README.md#中文导读) · [逐类证书](binary-order-five-grid/verification/witnesses.tsv)

**研究预印稿 · v1 · 2026-12-30**　每一条二元五阶 de Bruijn 循环都有一个切点，使相位零的网格漏掉非空因子。完备枚举在 2,032 个旋转类中找到四字漏词，在其余 16 类中找到三字漏词。因此，“每对参数都能选出一条对所有切点和所有合法相位均有效的循环”这一命题为假。本文尚未经外部同行评议。

## 固定字母表上最坏循环的最佳切点

[中文论文](fixed-alphabet-gap/paper.zh-CN.md) · [English paper](fixed-alphabet-gap/paper.md) · [复现说明](fixed-alphabet-gap/README.zh-CN.md) · [核验程序](fixed-alphabet-gap/verification/check.py)

**研究预印稿 · v1 · 2026-12-29**　固定字母表大小 $`q\ge2`$，当 $`k\to\infty`$ 时，最坏的 $`k`$ 阶循环即使选到最佳切点，仍需在 $`\lceil q^k/k\rceil`$ 的基线上多标 $`\Theta_q(q^k/k^2)`$ 个位置。上界适用于每条循环的每个切点。对每个充分大的阶数，下界由同一条循环在所有切点上同时达到，只要求命中长度为 $`k-1`$ 和 $`k`$ 的词就足够。这一结果收紧了[全切点研究](all-cuts/README.md)的固定字母表估计。本文尚未经外部同行评议。

## 前期研究 · 同时选择循环与切点

**对任意字母表大小 $`q\ge1`$ 和阶数 $`k\ge1`$，可以选出一条 de Bruijn 循环和一个切点，让同一组 $`\lceil q^k/k\rceil`$ 个标记同时达到三种吸引子的最小基数。** 这组标记分别满足锐 $`k`$-吸引子、普通 $`k`$-吸引子和完整字符串吸引子的要求。由此肯定回答了 [Whittington 定理 29 之前的存在性问题](https://arxiv.org/pdf/2407.15599#page=17)。

从切点读一圈 $`N=q^k`$ 个字母，再补读 $`k-1`$ 个。以**零基下标**标记 $`k-1,2k-1,\ldots<N+k-1`$，补尾也参与计数。每个长 $`k`$ 窗口只出现一次，一个位置至多命中 $`k`$ 个这样的窗口，因此网格的大小已达到下界。证明的关键是安排短词命中的出现。

| 结果 | 循环与切点的选择 | 正文章节 |
|---|---|---|
| 任意正整数 $`q,k`$ | 循环与切点一起选。$`q\ge2,k\ge3`$ 时旋转树将全零窗口放在**最后**，其线性起点为 $`N-1`$。 | [第 1 至 7 节](paper.zh-CN.md#1-窗口切点和共同下界) |
| 四阶，$`q\ge3`$ | **同一条循环，所有切点。** 每次左移后按新位置重排网格。二元模板另有 16 个起点的直接证明。 | [第 8 节](paper.zh-CN.md#8-按支集拼接与四阶同一循环的全切点定理) |
| 六阶，$`q\ge3`$ | 在唯一的 `000000` 窗口**之前**切开。通过有限的间距检查，得到独立的流式构造。 | [第 9 节](paper.zh-CN.md#9-六阶在六个零处的指定切点) |
| 预先指定循环 | 三元三阶循环 `000222021221012010011121102` 的**每个切点**都需要十标才能实现普通和完整覆盖，锐吸引子只需九标。 | [第 10 节](paper.zh-CN.md#10-三种失败各说明什么) |

设 $`z`$ 为 $`0^k`$ 的循环起点。上表中的一般旋转树取 $`s=(z+1)\bmod N`$，支集构造的原点取 $`s=z`$。两种约定相差一个字母。

单个网格失败时要另查其余标法。例如三元六阶支集循环在切点 29 的网格漏掉 `22021`，但全部标记提前一位，就在同一展开上以 122 标达到最优。[查看证书](data/six-cut29.txt)。

## 构造和核验

从仓库根目录运行，只需 Python 3.10 以上及其标准库。前两个参数依次为字母表大小和阶数。默认使用任意阶构造。仅四阶支集构造开放任意切点，数值为相对原点的左移量。

```sh
python -B construct.py 3 3 | python -B verify.py -
python -B construct.py 5 4 --method support --cut 29 | python -B verify.py -
python -B construct.py 3 6 --method support | python -B verify.py -
python -B verify.py data/binary-six.txt data/six-cut29.txt
```

第一条命令输出 `length=29 marks=9 hit=[3, 9, 27]`。可将管道换成 `-o sample.txt` 保存证书。首行是 `q k`，后续为十进制字母编号，紧随的 `*` 表示当前位置有标记。[核验器](verify.py)接受任意间距的标记，证书无效时返回状态 1。也可以直接读取历史四阶 JSON 和六阶 `sigma q` 文本。

## 统一复验

```sh
python -B check.py
python -B check.py --git --lean
```

第一条命令运行 Python 测试、独立区间计数、模板与相位检查、证书核验以及十个历史版本的离线树重建。第二条命令还会核对主线基线和[离线 Git 包](history/README.md#signed-history)中的三条提交父链，并用 Lean 4.24.0 及其标准库依次编译全部证明。可用 `--lean PATH` 指定编译器。若只有源码包，省去 `--git`。安装指定版本后全程可离线复验。

| 内容 | 命令 |
|---|---|
| 列出两条三元三阶循环的失败切点与漏标起点 | `python -B -m checks.examples --details` |
| 输出局部见证，核对 Lean 内的模板编码 | `python -B -m checks.templates --pairs` |
| 重建六阶模板 | `python -B -m checks.rebuild` |
| 检查去掉首尾的备用见证，不展开巨词 | `python -B -m checks.phases 1304 1771` |
| 在全新路径复原合并前版本 | `python -B history/restore.py --extract 401f949 ../baseline` |

[第 11 节](paper.zh-CN.md#11-算法复杂度与文献对照)给出资源模型。一般构造保存旋转类，存储量随阶数指数增长。固定阶构造在原点切开时可流式输出，核验仍要保存已见编码。大参数相位检查只验证局部见证。

[Study.results](lean/Study.lean)汇集任意阶存在性、两条支集构造定理和反例。Lean 独立证明数学命题，未形式化 Python 实现。[历史索引](history/README.md)说明原 GitHub 项目、首发与提交日期、提交链接、恢复方法及许可状态。
