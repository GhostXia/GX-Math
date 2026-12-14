# 条件证明接口目录（`if/`）—— 接续 OpenAI 有效 `abc` 与高维锐化 `abc` 的 P364 推演

[English](README.md) · 简体中文 · [Erdős 364 总目录](../README.zh-CN.md)

> [!IMPORTANT]
> **条件声明。** 与 `../lean/` 中 100% 无条件的 `001`–`040` 项不同，本 `if/` 目录下的所有主定理均**显式以 `openai/math`（`OAI.NumberTheory.ABC.Effective.Main` 与 `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`，2026 年 12 月，未经同行评审）作为前提假设**。本目录**不声称**已无条件证明 Erdős 第 364 题，也**不声称** OpenAI 的符号门槛 `oaiThreshold 1 3`（四层指数塔）在物理上可直接穷举完毕。

## 已完成模块（零依赖纯 Lean 4.36.0）

| 模块 | 方向 | 对接 OAI 上游定理 | 核心机器认证结论 |
|---|---|---|---|
| [`ConditionalP364FromEffectiveABC.lean`](ConditionalP364FromEffectiveABC.lean) | 核心门槛与搜索闭环桥 | `OAI.NumberTheory.ABC.Effective`（`strict_cutoff (1/3)`、`explicit_abc_bound`） | [`p364_strict_cutoff_bound`](ConditionalP364FromEffectiveABC.lean#L631)（`(x+1)^2 < N`）、[`p364_explicit_abc_bound`](ConditionalP364FromEffectiveABC.lean#L659)、[`p364_finiteness_from_openai_abc`](ConditionalP364FromEffectiveABC.lean#L706)、[`p364_complete_nonexistence_from_cutoff_and_search`](ConditionalP364FromEffectiveABC.lean#L716)、[`p364_arith_prog_gap_bound`](ConditionalP364FromEffectiveABC.lean#L726) |
| [`P364DecidabilityFromOAI.lean`](P364DecidabilityFromOAI.lean) | **方向 A**：可判定性、完整解集列表与 `CubePairSolution` 双有界 | `OAI.NumberTheory.ABC.Effective.threshold 1 3`（[`oaiThreshold`](P364DecidabilityFromOAI.lean#L43-L48)） | [`p364_decidable_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L840-L848)、[`p364_decidable_prop_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L853-L858)、[`p364_complete_solution_list_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L863-L873)、[`p364_cubePair_disc_and_coords_bounded`](P364DecidabilityFromOAI.lean#L909-L956)（`a^3 < N`、`b^3 < N`、`(ab)^3 < N^2`、`s^2 < N`、`t^2 < N`）、[`p364_oai_threshold_instantiation`](P364DecidabilityFromOAI.lean#L961-L977) |
| [`P364ChebyshevIndexBoundFromOAI.lean`](P364ChebyshevIndexBoundFromOAI.lean) | **方向 B**：$k \ge 3$ 强幂 Chebyshev-Pell 中项统一指标与基点上界 | `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`（$n=2, P=1, F=\mathbb{Q}, E=\mathbb{Q}(\sqrt{d}), b=2$） | [`powerful_chebT_general_bound`](P364ChebyshevIndexBoundFromOAI.lean#L659-L706)、[`powerful_chebT_ge3_explicit_bound`](P364ChebyshevIndexBoundFromOAI.lean#L712-L721)（$\varepsilon = 1/7$ 下 `y^(6k-16) ≤ C^2 * 16^8`）、[`powerful_chebT_ge3_base_and_index_bounds`](P364ChebyshevIndexBoundFromOAI.lean#L729-L755)（`y ≤ C * 65536`、`d ≤ (C * 65536)^2`、`2^(6k-16) ≤ C^2 * 16^8`）、[`p364_triple_chebT_ge3_bounded`](P364ChebyshevIndexBoundFromOAI.lean#L762-L768) |

### 方向 B 核心亮点（`P364ChebyshevIndexBoundFromOAI.lean`）
将 OAI 的 `sharp_higher_abc`（$n = 2, P = 1$，变二次域 $E = \mathbb{Q}(\sqrt{d})$，相对分歧代价 $\le \frac{1}{2}\log(4d)$）直接作用在 Pell 单位零和三元组 $\eta^k + \eta^{-k} - 2 T_k(y) = 0$ 上，在 $\varepsilon = 1/7$ 处证明：**甚至无需用到端点 $T_k(y) \pm 1$ 强幂**，仅凭中项 $T_k(y)$ 强幂本身，对**全部 $k \ge 3$** 即强制给出
$$y^{6k - 16} \le C^2 \cdot 16^8.$$
该不等式同时统一封顶了基点 $y$、变判别式 $d \le y^2$ 以及 Chebyshev 步数指标 $k$——不仅精确解释了为何 [032 项](../notes/032.zh-CN.md) 中强幂 $W_3(y) = 4y^2 - 3$ 的无穷族在大 $y$ 下不可能同时令 $y$ 强幂，还将所有 $k \ge 3$ 统一压缩到有界区域，把问题孤立到 $k = 1$（基本 Pell 步）与有限小指标。

---

## 后续路线图 — 方向 C（已提上日程）

- **方向 C：联立「端点方程 + $W_3 / W_5$ 中项」一般型曲面上的强 Bombieri–Lang 与有效 Zilber–Pink**
  - 在 [032 项](../notes/032.zh-CN.md) 中，我们已无条件证明单独要求 $W_3(y) = 4y^2 - 3$ 强幂存在无穷多偶 $y$ 解（单曲线亏格过低）。
  - 一旦将 $W_3(y)$（或 $W_5(y)$）与端点方程 $b^3 t^2 = a^3 s^2 + 2$ 及 [037 项](../notes/037.zh-CN.md) 的联立整除格约束耦合，解集提升为对数一般型簇 / 混合志村簇相交问题。
  - **计划形式化内容**：对接 OAI 的 `TruncatedVojta.lean`（强 Bombieri–Lang / 几何例外轨外的有限整截面）与 `Effective Zilber–Pink`，刻画并排除联立曲面上的非退化无穷参数族，与方向 B 的 $k \ge 3$ 统一上界以及本仓无条件小指标 Thue 引擎（[031、035、038、039、040 项](../README.zh-CN.md)）形成闭环互补。

---

## 机械验证结果

`erdos-364/if/` 下全部三个模块均已在本地 Lean 4.36.0 下编译通过（退出码 `0`，零警告、零 Mathlib、零 `Real`、零 `sorry`、零 `native_decide`），所有主定理的公理足迹均严格为 `[propext, Classical.choice, Quot.sound]`。
