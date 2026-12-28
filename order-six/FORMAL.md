# A Lean proof at the specified cut

[OrderSix.lean](OrderSix.lean) formalizes the theorem in the [English proof](README.md) and [中文证明](README.zh-CN.md) at commit `9c05438e53bfa78c2b429e1699419acf11f91236`. It uses only the standard library shipped with **Lean 4.24.0**.

## Reproduce / 复验

Run the following in the directory containing the file. The file can be checked on its own in an otherwise empty directory.

在包含该文件的目录中运行以下命令。也可只把该文件放入空目录复验，无需 Python、Lake 项目或 mathlib。

```sh
lean -j1 OrderSix.lean
```

The expected exit status is 0. The last command prints the standard foundational dependencies of the main theorem. 正常退出码为 0，末尾输出主定理所依赖的 Lean 基础公理。

```text
'OrderSix.orderSix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope

For every natural number `q ≥ 3`, `OrderSix.orderSix` proves

```lean
(tour q).length = q^6 ∧ Occurs (linear (tour q) 0 6) 0 [0,0,0,0,0,0] ∧
  Optimal q 6 (linear (tour q) 0 6)
```

The alphabet is `0,…,q−1`. The cycle starts at the unique six-zero window. `linear` reads one turn and copies the first five symbols. `marks` takes positions 5, 11, 17, … in this entire zero-based word. `Optimal` proves that each six-letter word occurs exactly once, the number of marks is `(q^6 + 5) / 6` with natural-number division, and the same marks attain all three minima.

The theorem concerns this cut. The failed rotation at cut 29 in §5 of the README is a separate check on the ternary example. It does not rule out other marking sets there. The Lean proof does not address the classification of other cuts or cycles, or the execution and file formats of the Python scripts.

## Where to inspect the argument

| Repository argument | Lean definitions and results |
|---|---|
| §1, linear occurrences | `Occurs` uses a prefix of a suffix. `Hit` tests whether an interval contains a mark. `Attractor` allows a different occurrence of the same word. `Minimum` compares against every duplicate-free list of in-range marks, with no spacing constraint. |
| §1, optimality | `bound` counts at most six candidate windows per mark. `cover_copies`, `cover_constant`, `cover_by_pair` and `atSix` give coverage. The scopes are length 6, lengths 1–6 and all positive lengths. |
| §2, local certificates | `B2` through `B5` encode [tours.txt](tours.txt). Read each decimal numeral from the units digit upwards and pad with zeroes to the edge count plus five. The witness lists have 44, 186, 264 and 120 entries respectively. |
| §3, splicing | `splice_closed` and `Visit.afterSplice` preserve the walk and relocate old visits. `Block.expand_ok` inserts the six-step circuits at 120 hooks. `rotations` checks coverage of all full-support rotations. |
| §§3–4, arbitrary alphabet size | `normalize` relabels any word by its increasing support. `rich_of_binary` locates that support. `period` sums lengths by finite differences. Coverage and exact length give multiplicity one in `deBruijn_of_all`. |
| §4, binary exceptions | `odd_gap` and `binary_witness` handle ordinary visits after step 5 and the four exceptional pairs that straddle it. Their original even distances become odd under the outer insertion. |

The finite checks use kernel reduction. A bit indexes a fixed-length word by its base-`s` value. `avoids_sound`, `full_bit` and `flag_eq` turn the set identities into actual visits. The theorem has no bound on `q` and assumes no output from any external verifier.

## 中文说明

`OrderSix.orderSix` 对每个自然数 `q ≥ 3` 给出一个长度为 `q⁶` 的周期，证明切点零处的六字窗口为 `000000`，且所有六字词各出现一次。按此切点读一圈，复制前五个符号，在整个线性词中标记零基位置 5、11、17、……。同一标记集同时达到锐六阶、普通六阶和完整字符串吸引子的最小值 ⌊(q⁶+5)/6⌋。`Attractor` 允许同一因子的另一次出现被命中，最小性与所有无重复且位置合法的候选表比较。

`B2` 至 `B5` 对应 `tours.txt` 的四个区块，十进制数从个位起读，按边数加五补零。内核核验覆盖集合、614 对短词见证和 120 个挂接点上的六步回路。每一位都有确定的单词含义，通用引理将置位还原为实际出现。`binary_witness` 处理跨第 5 步的四个例外，`period` 用有限差分求出周期长度，再由覆盖性推出无重复。

定理仅对指定切点作出结论。原文第 5 节三元样例左移 29 位后的失败属于独立实例检查，未排除该切点的其他标记方案。Lean 证明未形式化其他切点的分类、Python 解释执行或文件编解码。
