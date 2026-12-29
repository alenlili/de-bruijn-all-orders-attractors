# Rotation tours in Lean 4.24.0 · 旋转类闭路的 Lean 验证

[RotationTours.lean](RotationTours.lean) imports [Attractors.lean](Attractors.lean) from [the reference revision](https://github.com/alenlili/de-bruijn-all-orders-attractors/tree/8a029402cc0e8f25829c12731d80c7ef2a5adbb5). Only Lean and its standard library are needed. All new declarations are in `Attractors.Join`.

新增文件仅依赖[固定版本](https://github.com/alenlili/de-bruijn-all-orders-attractors/tree/8a029402cc0e8f25829c12731d80c7ef2a5adbb5)的 `Attractors.lean` 和 Lean 自带标准库。新增声明位于 `Attractors.Join` 命名空间。

## What is proved

**The complete existence statement is proved for every positive alphabet size at prime order, for order one, and for every positive order on one letter.** The file also proves the divisor-group construction and a conditional theorem for general orders. Assembly of a suitable core for every composite order remains open in this formalization.

For the [paper's statement](README.md), `Solved q k` chooses the cycle and the cut together. The alphabet is `Fin q`. Its edge table has exactly `q^k` entries, satisfies `Overlap` and `Exact`, and yields the cyclic output `stream`. Read the first `L = q^k + k - 1` letters. The zero-based grid consists of positions `k-1, 2*k-1, ...` below `L`. It has `L/k` distinct marks by integer division. It covers every positive factor length. Any list covering length `k` has at least that many positions. This gives the same minimum for the sharp, bounded and full versions. The imported `capacity` identifies the count with the ceiling of `q^k / k`.

| Theorem | Relation to the proof |
|---|---|
| `prime_order`, `order_one`, `unary` | Unconditional instances of `Solved`. The prime hypothesis is `1 < k` and every divisor is 1 or k. This includes 2. The prime-order proof builds a main path with a tour on all nonzero letters, then joins remaining classes. |
| `tour_on`, `insert_ring`, `Loop.cut_after` | §2. Rotation classes, common vertices, insertion before a step, modular alignment, and a cut retaining a specified last edge. |
| `group_plan`, `period_group`, `group_at_slot` | §3. For arbitrary `d > 1`, multiplicity `m > 1`, two distinct letters and a permitted mark, construct a tree spanning every primitive d-class. The odd-order restriction on the root edge is part of `Plan`. Lift it to an actual closed walk of order `m*d`. Each marked letter is nonzero. The walk has length `P(d)` modulo `m*d`. |
| `two_moduli`, `bridge_internal`, `groups_disjoint` | §5.1. Identify the exceptional column, separate stages of one bridge, and exclude common rotations between divisor groups. The repair argument works uniformly for all smaller moduli. |
| `barriers_incoming`, `guarded_completion` | §§5.3–6. Obtain insertion choices from local binary obstructions and two gaps. Preserve old offsets, forbid new marked zeros and propagate reservations through chains of deletions. |
| `rescue_cases`, `core_optimal` | §7. Recover every suffix from local cases, including a reserved rotation and the interior of a group-end edge. Complete the partial walk and apply `tour_optimal`. |
| `sizes`, `Sizes.six`, `hub_backups` | §§3, 4, 7.2. Derive the primitive counts by partition, prove divisibility by six for odd periods greater than one, and prove both hub inequalities from the branch sum and total-time equations. |

In `group_at_slot` the root zero is translated to coordinate `d-1`. The group enters at the rotation `j+1` at absolute step `p`. Its condition `(j+1+offset (m*d) p)%d < d-1` excludes exactly that zero column. The last edge is rotation `j`. The proofs use existence and finite maximality. They do not identify the resulting word with a particular run of the Python generator.

**Remaining interface.** For `k > 2`, `core_optimal` needs a partial walk satisfying `Core`. It must be rotation-closed without repeated edges, close at the zero vertex, include the shorter periods, singleton seeds and hub, and satisfy `Barriers`, `Reservations` and `Cases`. These predicates concern the original partial walk. The remaining work includes arranging all groups on S and H, proving separation and reservation conditions for the exceptional connecting paths, and deriving the required times and local cases for that assembled walk. The file does not establish that `Tree.core()` always supplies this interface.

## 中文证明范围

**存在性主命题已无条件覆盖任意正字母表大小的素数阶和一阶，以及单字母表的任意正阶。** 任意阶部分已证明各真因子组的构造和有条件的主闭路补全定理。尚未对每个合数阶证明符合条件的主闭路一定存在。

对照[中文原文](README.zh-CN.md)，`Solved q k` 同时选择循环和切点，字母表取 `Fin q`。边表恰有 `q^k` 项，满足 `Overlap` 和 `Exact`。从循环输出 `stream` 读取前 `L = q^k + k - 1` 字，补尾参与计数。零基标记为小于 `L` 的 `k-1, 2*k-1, ...`，无重复，共有整除下取整的 `L/k` 个。每个正长度的因子都被覆盖，任意覆盖长度 k 的标记表都不能更短，因而同时达到三种最小值。原文件的 `capacity` 给出了与上取整公式的等价性。

| 定理 | 与原文的对应 |
|---|---|
| `prime_order`、`order_one`、`unary` | 直接得到 `Solved`。素数阶按大于 1 且仅有 1 和自身两个正因子表达，包含二阶。素数阶证明在主路径末端接入非零子字母表的完整闭路，再补齐其余类。 |
| `tour_on`、`insert_ring`、`Loop.cut_after` | 第 2 节的旋转类、共同顶点、步前插入、相位对齐和指定末边切开。 |
| `group_plan`、`period_group`、`group_at_slot` | 第 3 节任意 `d > 1`、`m > 1`、两字母不同和允许的标记坐标下，构造覆盖全部本原 d 类的树。包含奇数阶至少为 5 时的根边限制。逐列展开成阶数 `m*d` 的闭路，所有标记均落在非零字母上，长度模 `m*d` 为 `P(d)`。 |
| `two_moduli`、`bridge_internal`、`groups_disjoint` | 第 5.1 节的例外列还原、同一条桥各步的区分、不同周期组之间的旋转类排斥。较小模数的两种整除情形共用同一个还原证明。 |
| `barriers_incoming`、`guarded_completion` | 第 5.3 至 6 节从二元障碍与双间隔推出接入选择，保留旧偏移，新增边不标零，沿指定删除链传递预留位置限制。 |
| `rescue_cases`、`core_optimal` | 第 7 节从局部分类推出每个所需后缀均有见证，包括预留旋转和删去组末边首尾的情形。补齐闭路后调用原有 `tour_optimal`。 |
| `sizes`、`Sizes.six`、`hub_backups` | 第 3、4、7.2 节的本原词数分拆、大于 1 的奇周期组本原词数为 6 的倍数，以及从分组总和与总时序等式推出两条备用边的不等式。 |

`group_at_slot` 把根零列平移到 `d-1`，在绝对步号 `p` 从旋转 `j+1` 进入，要求 `(j+1+offset (m*d) p)%d < d-1`，恰好排除零列，末边为旋转 `j`。证明使用存在性和有限极大性，不要求产出的词与 Python 生成器逐字一致。

**尚待证明的接口**　对 `k > 2`，`core_optimal` 要求一条满足 `Core` 的部分闭路。它须无重边、对旋转封闭、在全零顶点闭合，包含所有短周期、单非零种子和 H 类，并满足 `Barriers`、`Reservations` 和 `Cases`。这些条件只涉及补全前的部分闭路。尚需把各组同时排入 S 和 H，排除特殊连接路径的冲突，证明预留限制，并从实际步序导出所需时序与局部分类。尚未证明 `Tree.core()` 总能满足此接口。

## Replay · 复验

Use Lean 4.24.0 in a directory containing the two Lean files. Set the import search path to this directory. Run both commands in order. 在仅含两个 Lean 源文件的目录中使用 Lean 4.24.0，将导入路径设为当前目录，依次执行两条检查命令。

**POSIX shell**

```sh
export LEAN_PATH=.
lean -j1 -o Attractors.olean Attractors.lean
lean -j1 RotationTours.lean
```

**PowerShell**

```powershell
$env:LEAN_PATH = "."
lean -j1 -o Attractors.olean Attractors.lean
lean -j1 RotationTours.lean
```

Both exit with status 0. The first prints seven `#print axioms` reports, the second 29. The dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. Selected lines are shown below.

两条命令均返回 0，依次输出 7 条和 29 条公理依赖报告。依赖只涉及上述三项，部分定理使用其子集。下方列出部分正常输出。

```text
'Attractors.tour_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attractors.Join.prime_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attractors.Join.core_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attractors.Join.group_at_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
```
