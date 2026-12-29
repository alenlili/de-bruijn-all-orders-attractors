# de Bruijn 循环的全切点最优性与最坏加性差距

**研究稿** · [英文概要](../README.md#research-draft-on-all-cuts-and-the-worst-additive-gap) · [论文全文](paper.zh-CN.md) · [核验入口](check.py) · [复算数据](evidence.json) · [二元十六阶输入](binary16.json)

从一条 $`q`$ 元 $`k`$ 阶 de Bruijn 循环读一圈，补读前 $`k-1`$ 字。以 $`N=q^k`$、$`b=\lceil N/k\rceil`$、$`S=bk-N`$ 记循环长度、最小可能标记数和取整余量。全文下标从零开始。

## 先读哪个结果

| 问题 | 结论 | 正文 |
|---|---|---|
| 给定循环，选切点能省多少标记 | 最佳值等于圆周最小值，最差值至多比它大一。切口附近长 $`k+1`$ 的区间包含某个圆周最优解的两标，就能沿用该最优值 | 第 2 节 |
| 能否只用等距标记 | 固定相位、逐切点换相位、任意达界标记的全切点条件严格不同。允许换相位恰好能消除长度至多 $`S`$ 的连续失败段 | 第 3 节 |
| 同一条循环能否在所有切点、所有合法相位都达界 | 对 $`k\ge3`$，若 $`q\ge k+3`$，或 $`q=k+2`$ 且 $`q`$ 为奇数，则有显式构造 | 第 4 节 |
| 最坏循环允许挑最佳切点后还多几标 | 记差距为 $`D(q,k)`$。固定 $`k\ge3`$ 时为 $`\Theta_k(q^{k-1})`$。固定 $`q\ge2`$ 时 $`D^{1/k}\to q`$，但 $`D/b\to0`$ | 第 5 至 7 节 |
| 哪些已有先例，哪些只做了有限核验 | 逐项列出完整循环、局部计算、既有分类与文献 | 第 8 至 9 节 |

两种看似相反的现象共用一个观察。若某一段让每个长 $`k-1`$ 的词在全部模 $`k`$ 余数上出现，就能保证固定网格在所有切点成功。若一段内能为每个余数各找一个词，其全部出现都限于该段的这一余数，就能迫使至少一个窗口含两标。前者用分层置换构造，后者用互不相交的闭路累积差距。

固定字母表下目前的界为 $`D=\Omega_q(q^k/k^7)`$ 和 $`D=O_q(q^k\log k/k^2)`$。多项式因子尚有差距。全切点定理的字母表条件是充分条件，未覆盖所有固定小字母表的高阶情形。

## 离线复算

在本目录运行。只用 Python 3.10 以上的标准库，单进程、无安装步骤、无网络访问，核验过程不写文件。

```sh
python -B check.py
```

在 Python 3.12.5 上的一次单进程实测约 22 秒，峰值工作集约 51 MiB。核验器会重新生成下列实例并比对 [evidence.json](evidence.json)。不依赖外部仓库或本地工具目录。

* 五个小例逐切点枚举线性标记解，对比圆周解提升及固定相位位集。三元三阶旧例 `000222021221012010011121102` 的全部 27 个切点均需十标。
* 四条分层循环逐个长窗口复查，最大为十元六阶的 100 万字。五元三阶另逐切点、逐相位核对全部线性子串。
* 四条下界循环逐个长窗口和逐段起点复查。二元十六阶的 65536 字循环在任何切点都至少要 4097 标。十二元四阶给出 $`D(12,4)\ge9`$。
* 二元六十四阶只重建两段的来源字典，二元 175 阶只代入定理 9 的整数界。该充分条件随阶数并非单调，不能从 175 阶外推到所有更高阶（见第 8.3 节）。还检查重复边、损坏的余数覆盖和非法相位向量会被拒绝。

在数据文件中，`counts` 的顺序为固定零相位、存在合法相位、存在任意达界标记的切点数。`total_lifts` 是带切点的线性解总数，`spans` 用半开区间。`sha256` 对循环字母各占一个字节顺序拼接的结果计算，不含补尾。二元十六阶的每行输入保留前导零。六十四阶的取词规则固定在 [check.py](check.py) 的 `tagged` 中。

## 单独使用

以下代码可在本目录的 Python 中运行。

```python
from tours import layered, with_insertions
from packing import separated
from structure import census, forced, upper
import audit

c, info = layered(7, 5)
audit.cycle(c, 7, 5)
audit.core(c, 7, 5)
print(info["core_length"])  # 12005

w = tuple(map(int, "00000100011001010011101011011111"))
print(census(w, 2, 5))     # [16, 31, 32]

walks = list(separated(12, 4, 1, 6))
c, spans = with_insertions(12, 4, walks)
audit.cycle(c, 12, 4)
audit.protected(c, 12, 4, spans)
print(forced(12, 4, len(spans)), upper(12, 4)[0])  # 9 432
```

[structure.py](structure.py) 给出小例切点位集及一般界的整数计算。[circles.py](circles.py) 通过圆周间距枚举并提升。[tours.py](tours.py) 实现分层换边和余图遍历。[packing.py](packing.py) 构造两类下界区段。[audit.py](audit.py) 从输出字母重新检查，不导入构造器。使用 `core` 或 `protected` 前须先通过 `cycle`。

## 版本与引用

引用本稿时可写作《同一条 de Bruijn 循环的全切点最优性与最坏加性差距》，研究稿，2026-12-29，GitHub 仓库 `alenlili/de-bruijn-all-orders-attractors`，`all-cuts/paper.zh-CN.md`。请附所读版本的提交号和固定链接。在 GitHub 打开[正文](paper.zh-CN.md)后按 `y` 可得到含提交号的链接。

## 研究范围

[此前的公开全阶研究](https://github.com/alenlili/de-bruijn-all-orders-attractors/tree/663492e02128de0556eaa9346709985692c65e5f)已解决某条循环某个切点的存在性，并给出四阶全切点构造、六阶指定切点构造及三元三阶反例。四阶结论结合相位平移即给出所有合法相位。本文研究一般切口判据、阶数无上限且带字母表条件的构造，以及最坏循环在最佳切点下的差距下界。引用的完整分类见[论文第 9 节](paper.zh-CN.md#9-文献与结果归属)。一般结论由正文证明给出。本文为未经同行评审的研究稿，原仓库的 Lean 证明未覆盖本稿的新结论。
