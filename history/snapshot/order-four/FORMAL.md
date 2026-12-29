# A Lean proof for every cut

[OrderFour.lean](OrderFour.lean) proves the theorem in the [English proof](README.md) and [中文证明](README.zh-CN.md) at commit `51e1f05d2896bdbee6525838331ba2494a0557c7`. The file uses only the standard library shipped with **Lean 4.24.0**.

## Reproduce / 复验

Run the following from the directory containing the file. The Lean file also works on its own in an otherwise empty directory.

在包含该文件的目录中运行以下命令。也可只把该文件放入空目录复验，无需 Python、Lake 项目或 mathlib。

```sh
lean -j1 OrderFour.lean
```

The expected exit status is 0. The last command prints the standard foundational dependencies of the main theorem. 正常退出码为 0，末尾输出主定理所依赖的 Lean 基础公理。

```text
'OrderFour.orderFour' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Statement and proof map

For each natural number `q ≥ 3`, `OrderFour.orderFour` proves

```lean
(tour q).length = q^4 ∧ ∀ a, a < q^4 → Optimal q 4 (linear (tour q) a 4)
```

The alphabet is `0,…,q−1`. The same `tour q` is used for every cut `a`. The linear word is one left rotation by `a` positions followed by its first three symbols. Positions are zero based, including in the appended part.

| Repository argument | Lean definitions and results |
|---|---|
| §1, factors and minima | `Occurs` uses a prefix of a suffix. `Hit` requires a mark in the half-open interval starting at that occurrence. `Attractor` allows a different occurrence of the same word. `bound` counts at most four candidate windows per mark. |
| §1, changing the cut | `Visit.linear_at` moves both visits into the actual linear word. `atFour` uses the ordered difference 2 or 3 modulo 4, including when only one visit wraps. |
| §§2–3, construction | `B2` and `B3` are P and Q from [construct.py](construct.py). Read the decimal digits from right to left, padding to 17 and 39 symbols respectively. `splice_closed`, `Visit.afterSplice` and `Block.expand_ok` verify insertion and preservation of visits. `rotations` checks the six hooks and their four-step circuits. |
| §§3–4, all alphabets | `normalize` relabels any word by its increasing support. `rich_of_binary` locates that support. `period` sums the lengths by finite differences. Coverage and exact length imply multiplicity one in `deBruijn_of_all`. |
| §4, special pairs | `outerLate`, `inner011` and `final011` handle the nonlocal binary witnesses. The last proof uses step 22 of Q in the preceding block. |

`Optimal` includes the de Bruijn property, the mark count `(q^4 + 3) / 4` with natural-number division, and the three minima. Each `Minimum` compares the same marks at positions 3, 7, 11, … with every duplicate-free list of in-range marks for that scope. The scopes are length 4, lengths 1–4, and all nonempty factors.

The finite checks use kernel reduction. A bit denotes the base-`s` number of a fixed-length word. `avoids_sound`, `full_bit` and `flag_eq` turn the set identities into actual visits with the required letters. The proof does not assume the Python verifier, a particular JSON example or a bound on `q`. Python execution and serialization are outside the Lean theorem. It makes no claim about arbitrary cycles.

## 中文说明

`OrderFour.orderFour` 对每个自然数 `q ≥ 3` 给出一个长度为 `q⁴` 的固定周期 `tour q`，再对每个零基切点 `0 ≤ a < q⁴` 证明结论。字母为 `0,…,q−1`。旋转后复制前三个符号，标记整段线性词中零基位置 3、7、11、……，包括复制部分。

`Optimal` 证明每个四字词恰出现一次，标记数为 ⌊(q⁴+3)/4⌋，同一组标记同时达到锐四阶、普通四阶和完整字符串吸引子的最小值。`Attractor` 允许同一因子的另一次出现命中标记。`Minimum` 与所有位置合法且无重复的候选标记表比较，候选表没有间距限制。

`B2`、`B3` 对应构造程序中的 P、Q。十进制数从个位起读，按固定长度补零至 17、39 个符号。有限证书的每一位代表一个定长单词，内核验证集合等式，通用引理再从置位推回真实窗口和见证位置。`period` 用有限差分求出周期长度，配合覆盖性推出无重复。`inner011` 与 `final011` 处理跨块的见证，`atFour` 处理切点跨过其中一次出现的情形。

证明对字母表大小没有上限。Lean 验证的是文件内的数学构造与定理，未形式化 Python 解释执行、JSON 编解码或任意其他周期的分类。
