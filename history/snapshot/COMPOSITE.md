# Optimal attractors at every order · 任意阶最小吸引子

[CompositeTours.lean](CompositeTours.lean) imports [RotationTours.lean](RotationTours.lean), which imports [Attractors.lean](Attractors.lean). This completes the core construction left open in [FORMAL.md](FORMAL.md). All new declarations are in `Attractors.Join`.

[新增源码](CompositeTours.lean)通过 `RotationTours` 导入 `Attractors`，补齐了[前一份说明](FORMAL.md)列为待证的主闭路构造。新增声明均位于 `Attractors.Join`。

## Result

**For all positive q and k**, `all_orders` proves `Solved q k`. The cycle and the cut are chosen together. The claim concerns existence of a suitable cut on a suitable cycle.

The word-level theorem `all_alphabets` accepts any bijective numbering of the alphabet by `Fin q`. It produces a periodic word T of period N = q^k in which every length-k word occurs at exactly one starting position per circuit. Read the first L = N + k − 1 symbols. The grid G consists of one-based positions k, 2k, … up to L, including marks in the repeated part. In Lean the index is one less. For every positive length, every factor has an occurrence containing a mark. Any list covering the length-k factors has at least as many entries as G. Hence the same G is minimum for sharp k, bounded k and full string attractors. The statement `∀ b, G.length ≤ b ↔ N ≤ b*k` characterizes its size as ⌈N/k⌉.

### Proof map

The section numbers refer to the [paper](README.md).

| Theorems | What they establish |
|---|---|
| `Plan.with_rule`, `Ordinary.no_pair`, `Ordinary.no_triple`, `Branch.Uses.identify` | §§3, 5. Lift the restriction on the root edge through every column change. Separate ordinary groups and exceptional connectors, including their rotations. A shared edge determines its divisor. |
| `reservations`, `Ticket.backup`, `Cluster.end_recovery` | §§5.2–5.3, 7.1. Keep the R and B rotations compatible with their prescribed parents. A nonfinal layer has a reserved witness. The last layer uses the actual last edge of its group and handles deletion of both ends. |
| `Branch.load`, `arrange`, `Placed.frame`, `schedule` | §4. Construct each complete branch, sort the proper divisors, select columns, and splice before distinct steps in S and H. Trace actual positions through insertions. The duration of a branch is P(d) modulo k. |
| `Schedule.backups`, `inner`, `outer` | §§4, 7.2. Attach the nonzero constants, insert H in S, and derive both H witnesses from the measured lengths and the primitive-word partition. |
| `upper_tour`, `singles`, `assemble`, `build_core` | §§4–7. Close at the zero vertex. Supply every field of `Core` for k ≥ 3 and any two distinct designated letters. This includes shorter periods, singleton seeds, reservations, and all local recovery cases. |
| `all_orders`, `grid_positions`, `all_alphabets` | Invoke `core_optimal` and hence `tour_optimal`. Use the earlier results for one symbol, order one and order two. Transport the result along a bijection and give the one-based grid. |

The proof uses classical existence arguments. It does not certify the Python implementation or prescribe its exact output. For example, the paths to the other nonzero constants can grow the block of equal letters from the opposite end. Their lengths and rotation classes suffice for the argument.

## 中文结论

**对所有正整数 q、k**，`all_orders` 无附加前提地证明 `Solved q k`。循环词和切点都由存在性结论选取。命题不要求任意给定循环或任意切点都有效。

`all_alphabets` 接受任意由 `Fin q` 双射编号的字母表，给出周期 N = q^k 的词 T。每个长 k 的词在一圈中恰有一个起点。读取前 L = N + k − 1 字，一基标记集 G 为不超过 L 的 k、2k、…，补尾也参与计数。Lean 内部用零基下标。任意正长度的每个因子都存在一次包含标记的出现。任何覆盖全部长 k 因子的标记表都至少有 G 这么长，故 G 同时是最小 sharp k 吸引子、最小 k 吸引子和最小完整字符串吸引子。`∀ b, G.length ≤ b ↔ N ≤ b*k` 精确刻画了基数 ⌈N/k⌉。

### 与[中文原文](README.zh-CN.md)的对应

| 定理 | 证明内容 |
|---|---|
| `Plan.with_rule`、`Ordinary.no_pair`、`Ordinary.no_triple`、`Branch.Uses.identify` | 第 3、5 节。在逐列改字时保留根边限制，排除普通组与特殊路径的旋转冲突。不同因子的分支不能共用边。 |
| `reservations`、`Ticket.backup`、`Cluster.end_recovery` | 第 5.2、5.3、7.1 节。证明 R、B 的预留旋转沿指定父类相容。中间层使用预留见证，末层使用所在组的实际末边，涵盖须去掉首尾的情况。 |
| `Branch.load`、`arrange`、`Placed.frame`、`schedule` | 第 4 节。构造整条分支，排列真因子并选列，在 S、H 的不同步前插入分支，追踪插入后的实际步号。每条分支的长度模 k 等于 P(d) 模 k。 |
| `Schedule.backups`、`inner`、`outer` | 第 4、7.2 节。接入非零常量，将 H 插入 S，由实际长度与本原词计数分拆推出两条备用边的标记条件。 |
| `upper_tour`、`singles`、`assemble`、`build_core` | 第 4 至 7 节。在全零顶点闭合。对 k ≥ 3 和任意两个不同的指定字母，逐项证明 `Core`，含短周期、单非零种子、预留条件和全部局部恢复情形。 |
| `all_orders`、`grid_positions`、`all_alphabets` | 应用 `core_optimal` 和原有的 `tour_optimal`。单字母表、一阶、二阶沿用此前定理。按双射换名，给出一基标记公式。 |

证明使用经典存在性论证。Python 实现及其具体输出未作形式化验证。例如接入其余非零常量时，连续相同字母的块可从另一端生长，证明只用到相应的长度和旋转类。

## Replay · 复验

Use Lean 4.24.0 with its bundled standard library. Put the three sources in one directory and run these commands there, in order. 使用 Lean 4.24.0 和自带标准库，将三份源码放在同一目录，进入该目录后按顺序执行。

**PowerShell**

```powershell
$env:LEAN_PATH = "."
lean -j1 -o Attractors.olean Attractors.lean
lean -j1 -o RotationTours.olean RotationTours.lean
lean -j1 CompositeTours.lean
```

**POSIX shell**

```sh
export LEAN_PATH=.
lean -j1 -o Attractors.olean Attractors.lean
lean -j1 -o RotationTours.olean RotationTours.lean
lean -j1 CompositeTours.lean
```

All three commands exit with status 0. They print 7, 29 and 33 axiom reports respectively. Every dependency is among `propext`, `Classical.choice` and `Quot.sound`. The last four lines follow.

三条命令均返回 0，依次输出 7、29、33 条公理依赖报告。依赖均在上述三项之内。最后四行如下。

```text
'Attractors.Join.build_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attractors.Join.all_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attractors.Join.grid_positions' depends on axioms: [propext, Quot.sound]
'Attractors.Join.all_alphabets' depends on axioms: [propext, Classical.choice, Quot.sound]
```
