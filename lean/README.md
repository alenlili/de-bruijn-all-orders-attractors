# Formal statements and dependencies · 形式化证明导读

[Study.lean](Study.lean) is the common entry point. Run `python -B check.py --lean` from the repository root with **Lean 4.24.0** and Python 3.10+. An explicit executable is accepted after `--lean`. The [driver](../check.py) uses a fresh local directory for compiled objects and sets `LEAN_PATH` only in the compiler processes. It builds sequentially with `-j1 -M 2000`. Only Lean's standard library is required.

```text
Attractors ── RotationTours ── CompositeTours ──┐
     └─────── SupportTours ─┬─ OrderFour ───────┤
                           ├─ OrderSix ────────┼─ Study
                           └─ Obstruction ─────┘
```

## What is quantified

[`Study.results`](Study.lean) is a conjunction. The first component uses a cyclic edge family. The others use lists and the same definition of a linear turn. Both representations use `Attractors.Hit` and `Attractors.grid`. A position belongs to an occurrence if it is at least its start and strictly below its end.

| Public theorem | Exact scope |
|---|---|
| `Attractors.Join.all_orders` | Given `0 < q` and `0 < k`, produces `Solved q k` with exact, overlapping length-`k` edges and an origin. Coverage holds at every positive length. The lower bound compares with any list covering length `k`. |
| `Attractors.Join.all_alphabets` | Transports the word to any alphabet bijectively labelled by `Fin q`. Each length-`k` word has a unique start per turn. The size formula is `∀ b, G.length ≤ b ↔ q^k ≤ b*k`. The position formula uses `i+1` for a zero-based index `i`. |
| `OrderFour.orderFour` | For `3 ≤ q`, `tour q` has length `q^4`. For **every** `s < q^4`, `Optimal q 4 (linear (tour q) s 4)`. The tour does not depend on `s`. |
| `OrderSix.orderSix` | For `3 ≤ q`, `tour q` has length `q^6` and its unfolding at zero starts with six zeros and satisfies `Optimal` there. |
| `Obstruction.ternary` | For **every** `s < 27`, `linear cycle s 3` is de Bruijn over three letters and no list of length at most nine attracts all lengths one through three. This excludes full attractors of that size as well. |

`Optimal` includes `DeBruijn`, the mark count and `Minimum` for each of the three scopes. Each competing list there may be any duplicate-free list of in-range positions. `Solved` directly gives coverage of all lengths together with the lower bound for the weakest requirement. The word-level theorem is printed separately in [Study.lean](Study.lean).

## Proof map

| Paper | Module and main steps |
|---|---|
| §§1–2 | [Attractors](Attractors.lean) proves `grid_spec`, `capacity`, `read_edge` and `tour_optimal`. The reduction assumes edge overlap, exactness and a local suffix condition `Rescue`. `BinarySix.optimal` checks the 64-edge binary example separately. |
| §§2–6 | [RotationTours](RotationTours.lean) constructs rings and divisor groups (`group_plan`, `group_at_slot`), separates moduli (`two_moduli`), proves `guarded_completion` and the conditional theorem `core_optimal`. It also retains independent proofs for prime order, unary alphabets and order one. |
| §§3–7 | [CompositeTours](CompositeTours.lean) discharges the core hypotheses. `Plan.with_rule` and `Branch.Uses.identify` control collisions. `reservations`, `Ticket.backup` and `Cluster.end_recovery` supply protected and final-edge witnesses. `schedule`, `Schedule.backups` and `build_core` assemble the tour. `all_orders` needs no core assumption. |
| §§1, 8–9 | [SupportTours](SupportTours.lean) supplies `Visit.afterSplice`, `Block.expand_ok`, `normalize`, `deBruijn_of_all`, `bound`, `finish`, `atFour` and `atSix`. It transports actual visits to linear intervals, then separately handles an arbitrary cut and the root cut. |
| §8 | [OrderFour](OrderFour.lean) instantiates the two blocks, six hooks and cross-block witnesses. See `outerLate`, `inner011` and `final011`. |
| §9 | [OrderSix](OrderSix.lean) uses four blocks, 614 local pairs and 120 hooks. `odd_gap` and `binary_witness` handle the step-five insertion. The block digits are read from the units place with zero padding. [The independent checker](../checks/templates.py) compares the literals with the text files. |
| §10 | [Obstruction](Obstruction.lean) uses `all_windows` to pass from factor coverage to individual intervals. `rigid` forces every mark into residue `k-1` at exact capacity. `table` checks every rotation of the literal word by kernel reduction. |

The eight modules print 75 axiom reports in total. The driver checks each report against `propext`, `Classical.choice` and `Quot.sound`. All finite proof computations use the Lean kernel. The choices in the existence argument permit different tours. Python execution, serialization, complexity bounds, the binary order-four table in §8.4, the cut-29 repair and the ten-mark upper bound in §10 are outside these Lean statements. The elementary arguments and runnable checks for those examples are in the [paper](../paper.md) and [checks](../checks/).

## 中文说明

在仓库根目录运行 `python -B check.py --lean`。编译器固定为 Lean 4.24.0，仅依赖自带标准库，在新的临时目录中单线程逐个编译。八个模块共输出 75 条公理报告，逐条核对是否仅依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集。

[Study.results](Study.lean) 的四项依次是任意正参数的存在性、四阶同一循环的全切点结论、六阶指定全零窗口切点的结论、三元三阶固定循环所有切点的九标不可能性。另有 `all_alphabets` 将第一项沿双射搬到任意有限字母表。公共网格和区间命中定义在 [Attractors](Attractors.lean)，支集拼接、前缀见证搬移与最小性归约在 [SupportTours](SupportTours.lean)。[RotationTours](RotationTours.lean) 的 `core_optimal` 有主闭路前提，[CompositeTours](CompositeTours.lean) 的 `build_core` 解除该前提，所得 `all_orders` 只要求两个参数为正。

两条支集定理均假设 `q ≥ 3`。[Obstruction](Obstruction.lean) 对给定循环逐切点验证，并借一般余数引理排除任意至多九标的普通吸引子。二元四阶补充、六阶切点 29 的移位证书、反例的十标上界由[中文论文](../paper.zh-CN.md)和程序复核。Lean 未验证 Python 执行、文件读写、复杂度估计或程序选择的具体代表元。
