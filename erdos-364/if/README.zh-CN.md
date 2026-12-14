# 条件证明接口目录（`if/`）—— 接续 OpenAI 有效 `abc`、高维锐化 `abc` 与截断 Vojta 的 P364 推演

[English](README.md) · 简体中文 · [Erdős 364 总目录](../README.zh-CN.md)

> [!IMPORTANT]
> **条件声明。** 与 `../lean/` 中 100% 无条件的 `001`–`040` 项不同，本 `if/` 目录下的条件定理均**显式以 `openai/math`（`OAI.NumberTheory.ABC.Effective.Main`、`OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` 与 `OAI.NumberTheory.Vojta.height_bound_on_open` / `strong_bombieri_lang`，2026 年 12 月，未经同行评审）作为前提假设**。本目录**不声称**已无条件证明 Erdős 第 364 题，也**不声称** OpenAI 的符号门槛 `oaiThreshold 1 3`（四层指数塔）在物理上可直接穷举完毕。

## 已完成模块（零依赖纯 Lean 4.36.0）

| 模块 | 方向 | 对接 OAI 上游定理 | 核心机器认证结论 |
|---|---|---|---|
| [`ConditionalP364FromEffectiveABC.lean`](ConditionalP364FromEffectiveABC.lean) | 核心门槛与搜索闭环桥 | `OAI.NumberTheory.ABC.Effective`（`strict_cutoff (1/3)`、`explicit_abc_bound`） | [`p364_strict_cutoff_bound`](ConditionalP364FromEffectiveABC.lean#L631)（`(x+1)^2 < N`）、[`p364_explicit_abc_bound`](ConditionalP364FromEffectiveABC.lean#L659)、[`p364_finiteness_from_openai_abc`](ConditionalP364FromEffectiveABC.lean#L706)、[`p364_complete_nonexistence_from_cutoff_and_search`](ConditionalP364FromEffectiveABC.lean#L716)、[`p364_arith_prog_gap_bound`](ConditionalP364FromEffectiveABC.lean#L726) |
| [`P364DecidabilityFromOAI.lean`](P364DecidabilityFromOAI.lean) | **方向 A**：可判定性、完整解集列表与 `CubePairSolution` 双有界 | `OAI.NumberTheory.ABC.Effective.threshold 1 3`（[`oaiThreshold`](P364DecidabilityFromOAI.lean#L43-L48)） | [`p364_decidable_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L840-L848)、[`p364_decidable_prop_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L853-L858)、[`p364_complete_solution_list_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L863-L873)、[`p364_cubePair_disc_and_coords_bounded`](P364DecidabilityFromOAI.lean#L909-L956)（`a^3 < N`、`b^3 < N`、`(ab)^3 < N^2`、`s^2 < N`、`t^2 < N`）、[`p364_oai_threshold_instantiation`](P364DecidabilityFromOAI.lean#L961-L977) |
| [`P364ChebyshevIndexBoundFromOAI.lean`](P364ChebyshevIndexBoundFromOAI.lean) | **方向 B**：$k \ge 3$ 强幂 Chebyshev-Pell 中项统一指标与基点上界 | `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`（$n=2, P=1, F=\mathbb{Q}, E=\mathbb{Q}(\sqrt{d}), b=2$） | [`powerful_chebT_general_bound`](P364ChebyshevIndexBoundFromOAI.lean#L659-L706)、[`powerful_chebT_ge3_explicit_bound`](P364ChebyshevIndexBoundFromOAI.lean#L712-L721)（$\varepsilon = 1/7$ 下 `y^(6k-16) ≤ C^2 * 16^8`）、[`powerful_chebT_ge3_base_and_index_bounds`](P364ChebyshevIndexBoundFromOAI.lean#L729-L755)（`y ≤ C * 65536`、`d ≤ (C * 65536)^2`、`2^(6k-16) ≤ C^2 * 16^8`）、[`p364_triple_chebT_ge3_bounded`](P364ChebyshevIndexBoundFromOAI.lean#L762-L768) |
| [`P364BombieriLangCoupledSurface.lean`](P364BombieriLangCoupledSurface.lean) | **方向 C**：联立 $F_3 / F_5$ 对数一般型高度界与无穷参数族排除 | `OAI.NumberTheory.Vojta.height_bound_on_open` 与 `strong_bombieri_lang`（`TruncatedVojta.lean`） | 无条件证得 [`chebT3_triple_F3_rad_sq_le`](P364BombieriLangCoupledSurface.lean#L816)（`rad(F3 y)^2 ≤ 3 * F3 y`）与 [`chebT5_triple_F5_rad_sq_le`](P364BombieriLangCoupledSurface.lean#L917)（`rad(F5 y)^2 ≤ 5 * F5 y`）；条件证得 [`p364_coupled_F3_vojta_height_bound`](P364BombieriLangCoupledSurface.lean#L1016)（`y < 144 * C`）、[`p364_coupled_F5_vojta_height_bound`](P364BombieriLangCoupledSurface.lean#L1056)（`y < 80 * C^2`）、[`p364_coupled_F3_no_infinite_family`](P364BombieriLangCoupledSurface.lean#L1105)、[`p364_coupled_F5_no_infinite_family`](P364BombieriLangCoupledSurface.lean#L1119) 及 [`p364_coupled_base_triple_abc_bound`](P364BombieriLangCoupledSurface.lean#L1134)（`y < 27 * C`） |

### 结构亮点
- **方向 B**：将 OAI 的 `sharp_higher_abc`（$n = 2, P = 1$，变二次域 $E = \mathbb{Q}(\sqrt{d})$）作用在 $\eta^k + \eta^{-k} - 2 T_k(y) = 0$ 上，在 $\varepsilon = 1/7$ 下**甚至不依赖端点强幂**，仅凭 $T_k(y)$ 强幂即可对全部 $k \ge 3$ 推出 $y^{6k-16} \le C^2 \cdot 16^8$，一次性封顶 $y, d, k$。
- **方向 C**：[032 项](../notes/032.zh-CN.md) 曾无条件证明孤立的 $W_3(y) = 4y^2 - 3$ 有无穷多偶强幂解；一旦与端点 $T_3(y) \pm 1$（或 $T_5(y) \pm 1$）联立，即无条件强制五次多项式 $F_3(y) = y(y-1)(y+1)W_3(y)$ 与七次多项式 $F_5(y) = y(y-1)(y+1)W_5(y)$ 满足 $\operatorname{rad}(F_3)^2 \le 3 F_3$ 与 $\operatorname{rad}(F_5)^2 \le 5 F_5$，从而把解轨抬升为对数一般型簇，在 `height_bound_on_open` 下直接给出线性高度界（`y < 144 * C`、`y < 80 * C^2`）并彻底排除一切无穷参数族。

## 机械验证结果

`erdos-364/if/` 下全部四个模块均已在本地 Lean 4.36.0 下编译通过（退出码 `0`，零警告、零 Mathlib、零 `Real`、零 `sorry`、零 `native_decide`），所有主定理的公理足迹均严格为 `[propext, Classical.choice, Quot.sound]`。
