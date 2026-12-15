# 条件证明接口目录（`if/`）—— Erdős 第 364 题的双轨外部桥接与验证流程

[English](README.md) · 简体中文 · [Erdős 364 总目录](../README.zh-CN.md)

> [!IMPORTANT]
> **条件声明与诚实边界。** 与 `../lean/` 中 100% 无条件的 `001`–`059` 项不同，本 `if/` 目录下的所有条件定理均**显式以两条外部解析轨道之一作为前提**：
> 1. **轨道 1（MIT 独立复核 + Formal Conjectures 桥接）**：Levent Alpöge、Anonymous 与 Claude 发布的显式有理数 `abc` 陈述（`AbcInequalityRationals.Statement`，2026 年 12 月 7 日发布于 [`statements_only.tar.gz`](https://alpo.ge/statements_only.tar.gz)；2026 年 12 月 14 日由 MIT 的 Andrew Sutherland 独立完成 41/41 Lean 内核复核，见 [math.mit.edu/~drew/alpoge-anon-claude/](https://math.mit.edu/~drew/alpoge-anon-claude/index.html)，并通过 [`ABCBridge.lean`](https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.lean) 严格桥接至 Formal Conjectures）。
> 2. **轨道 2（`openai/math`，未经同行评审）**：对接 `OAI.NumberTheory.ABC.Effective.Main`、`OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`、`TruncatedVojta.lean`、`MinimalFourTermException.lean` 与 `EffectiveZilberPink.lean`（2026 年 12 月，未经同行评审）。
>
> 本目录**不声称**已无条件证明 Erdős 第 364 题，也**不声称**指数塔门槛（`tower 3 126` 或 `oaiThreshold 1 3`）在物理上可直接穷举完毕。

## 端到端验证流程展示（Erdős #364 的潜在验证方向之一）

```mermaid
flowchart TD
    A["猜想：不存在三个连续强幂数 (x, x+1, x+2)"]
    B["阶段 1 · 无条件正规形归约 (lean/ 001–013, 048)\nCubePairSolution: b^3 t^2 = a^3 s^2 + 2，且 b ≡ 1, 5 (mod 8)\n中项落于 Pell-Chebyshev 轨道 X = T_n(y)"]
    C1["阶段 2A · MIT 复核 Alpöge–Claude abc (if/ 方向 I)\nx + 1 < (tower 3 126)^8 · 形式可判定 · (ab)^2 < (tower 3 114)^3"]
    C2["阶段 2B · openai/math 接口群 (if/ Core + A–G)\n显式门槛、k >= 3 一致 Chebyshev 界、奇素数 F_p Vojta 界、强间距"]
    D["阶段 3 · 无条件筛法、分支清空与屏障 (lean/ 016–059)\n93 属障碍 + 338 局部障碍 · (1,1), (1,7), (5,1) 已清空\nW_3/W_5 立方排除 · 奇 W_n 非平方 (n <= 33) · b=1 认证至 10^13"]
    E["阶段 4 · 闭环验证桥 (if/ 方向 H & I)\n显式门槛 + 筛法覆盖 / 有限搜索 => ∀ x, ¬ IsPowerfulTriple x"]
    F["当前剩余缺口：将指数塔门槛压低至可枚举区间\n或在所有幸存分支上建立统一的无条件结构下降"]

    A --> B
    B --> C1
    B --> C2
    C1 --> E
    C2 --> E
    D --> E
    E -.-> F
```

| 阶段 | 当前状态 | 对应模块 | 已机械验证的输出 |
|---|---|---|---|
| **1. 正规形归约** | **100% 无条件** | [`001`](../lean/pell-index-divisibility/PellIndex.lean)–[`013`](../notes/013.zh-CN.md)、[`048`](../notes/048.zh-CN.md) | 将任意三连强幂数归约至 $b^3 t^2 = a^3 s^2 + 2$（`CubePairSolution`，$b \equiv 1, 5 \pmod 8$）及 Pell-Chebyshev 中项 $T_n(y)$ |
| **2A. 显式门槛（轨道 1）** | **条件于 MIT 复核 `abc`** | [`P364FromAlpogeClaudeABC.lean`](P364FromAlpogeClaudeABC.lean) | `x + 1 < (tower 3 126)^8`、有限性、形式可判定性 `Decidable (∃ x, IsPowerfulTriple x)` 及临界 `(ab)^2 < (tower 3 114)^3` |
| **2B. 解析上界（轨道 2）** | **条件于 `openai/math`** | Core + 方向 A–G（7 个模块） | 显式门槛、$k \ge 3$ 一致 Chebyshev 界、奇素数 $F_p$ Vojta 高度界、临界 `(ab)^2 < C`、Erdős 1976 强间距 |
| **3. 无条件筛与清空** | **100% 无条件** | [`022`](../notes/022.zh-CN.md)、[`030`](../notes/030.zh-CN.md)、[`038`](../notes/038.zh-CN.md)–[`046`](../notes/046.zh-CN.md)、[`052`](../notes/052.zh-CN.md)、[`056`](../notes/056.zh-CN.md)–[`059`](../notes/059.zh-CN.md) | 93 组属障碍 + 338 组局部障碍无界排除；`(1,1)`、`(1,7)`、`(5,1)` 清空；$W_3/W_5$ 立方与奇 $W_n$ 平方（$n \le 33$）排除；$b=1$ 认证至 $10^{13}$ |
| **4. 闭环验证桥** | **模板已证（缺口开放）** | [`P364SieveClosureBridge.lean`](P364SieveClosureBridge.lean)、[`P364FromAlpogeClaudeABC.lean`](P364FromAlpogeClaudeABC.lean) | 一旦门槛被筛法或有限搜索覆盖即推出全局无解；如何将指数塔常数压低至可枚举范围仍开放 |

## 轨道 1：MIT 独立复核的 Alpöge–Anonymous–Claude `abc`（1 个模块）

| 模块 | 方向 | 上游引用来源 | 核心机器认证结论 |
|---|---|---|---|
| [`P364FromAlpogeClaudeABC.lean`](P364FromAlpogeClaudeABC.lean) | **方向 I**：显式有理数 `abc` 门槛、可判定性与 `CubePairSolution` 界 | [`AbcInequalityRationals.Statement`](https://alpo.ge/statements_only.tar.gz)（$\varepsilon = 1/(n+1)$ 时 `tower 3 (12*n + 90)`）；[MIT 独立核验页](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) 与 [`ABCBridge.lean`](https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.lean) | [`p364_alpoge_explicit_cutoff`](P364FromAlpogeClaudeABC.lean#L800)（`x + 1 < (tower 3 126)^8`）、[`p364_alpoge_general_cutoff`](P364FromAlpogeClaudeABC.lean#L756)、[`p364_alpoge_finiteness`](P364FromAlpogeClaudeABC.lean#L812)、[`p364_alpoge_nonexistence_of_search`](P364FromAlpogeClaudeABC.lean#L820)、[`p364_alpoge_cubePair_critical_disc_bound`](P364FromAlpogeClaudeABC.lean#L894)（$n=2$ 时 `(ab)^2 < (tower 3 114)^3`）、[`p364_alpoge_cubePair_sharpened_bound`](P364FromAlpogeClaudeABC.lean#L919) 与形式可判定性 [`p364_alpoge_decidable`](P364FromAlpogeClaudeABC.lean#L969) |

## 轨道 2：`openai/math` 条件接口（8 个模块，上游未经同行评审）

| 模块 | 方向 | 对接 OAI 上游定理 | 核心机器认证结论 |
|---|---|---|---|
| [`ConditionalP364FromEffectiveABC.lean`](ConditionalP364FromEffectiveABC.lean) | **Core**：门槛与搜索闭环桥 | `OAI.NumberTheory.ABC.Effective`（`strict_cutoff (1/3)`、`explicit_abc_bound`） | [`p364_strict_cutoff_bound`](ConditionalP364FromEffectiveABC.lean#L631)（`(x+1)^2 < N`）、[`p364_explicit_abc_bound`](ConditionalP364FromEffectiveABC.lean#L659)、[`p364_finiteness_from_openai_abc`](ConditionalP364FromEffectiveABC.lean#L706)、[`p364_complete_nonexistence_from_cutoff_and_search`](ConditionalP364FromEffectiveABC.lean#L716)、[`p364_arith_prog_gap_bound`](ConditionalP364FromEffectiveABC.lean#L726) |
| [`P364DecidabilityFromOAI.lean`](P364DecidabilityFromOAI.lean) | **方向 A**：可判定性、解集列表与 `CubePairSolution` 界 | `OAI.NumberTheory.ABC.Effective.threshold 1 3`（[`oaiThreshold`](P364DecidabilityFromOAI.lean#L43-L48)） | [`p364_decidable_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L840-L848)、[`p364_decidable_prop_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L853-L858)、[`p364_complete_solution_list_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L863-L873)、[`p364_cubePair_disc_and_coords_bounded`](P364DecidabilityFromOAI.lean#L909-L956)、[`p364_oai_threshold_instantiation`](P364DecidabilityFromOAI.lean#L961-L977) |
| [`P364ChebyshevIndexBoundFromOAI.lean`](P364ChebyshevIndexBoundFromOAI.lean) | **方向 B**：$k \ge 3$ 强幂 Chebyshev-Pell 一致指标与基点界 | `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`（$n=2, P=1, F=\mathbb{Q}, E=\mathbb{Q}(\sqrt{d}), b=2$） | [`powerful_chebT_general_bound`](P364ChebyshevIndexBoundFromOAI.lean#L659-L706)、[`powerful_chebT_ge3_explicit_bound`](P364ChebyshevIndexBoundFromOAI.lean#L712-L721)（`y^(6k-16) ≤ C^2 * 16^8`）、[`powerful_chebT_ge3_base_and_index_bounds`](P364ChebyshevIndexBoundFromOAI.lean#L729-L755)、[`p364_triple_chebT_ge3_bounded`](P364ChebyshevIndexBoundFromOAI.lean#L762-L768) |
| [`P364BombieriLangCoupledSurface.lean`](P364BombieriLangCoupledSurface.lean) | **方向 C + F**：联立 $F_3 / F_5$ 与任意奇素数 $F_p$ 高度界 | `OAI.NumberTheory.Vojta.height_bound_on_open` 与 `strong_bombieri_lang`（`TruncatedVojta.lean`） | 无条件 [`chebT3_triple_F3_rad_sq_le`](P364BombieriLangCoupledSurface.lean#L816)、[`chebT5_triple_F5_rad_sq_le`](P364BombieriLangCoupledSurface.lean#L917)、[`chebTp_triple_Fp_rad_sq_le`](P364BombieriLangCoupledSurface.lean#L1774)；条件 [`p364_coupled_F3_vojta_height_bound`](P364BombieriLangCoupledSurface.lean#L1016)、[`p364_coupled_F5_vojta_height_bound`](P364BombieriLangCoupledSurface.lean#L1056)、[`p364_coupled_Fp_vojta_height_bound`](P364BombieriLangCoupledSurface.lean#L2011)、[`p364_coupled_Fp_vojta_height_bound_of_one`](P364BombieriLangCoupledSurface.lean#L2025) 与无穷族排除 [`p364_coupled_Fp_no_infinite_family`](P364BombieriLangCoupledSurface.lean#L2063) / [`p364_coupled_Fp_no_infinite_family_of_one`](P364BombieriLangCoupledSurface.lean#L2073) |
| [`P364EndpointCubePairFromOAI.lean`](P364EndpointCubePairFromOAI.lean) | **方向 D**：`CubePairSolution` 额外 $1/(ab)$ 判别式节省 | `OAI.NumberTheory.ABC.Effective`（$\delta = 1/3, 1/4, 1/5$ 及一般 $3p \le q$） | 无条件 [`cubePair_rad_sq_mul_disc_lt`](P364EndpointCubePairFromOAI.lean#L633-L689)；条件 [`p364_cubePair_critical_exponent_disc_bound`](P364EndpointCubePairFromOAI.lean#L698-L746)（`(ab)^2 < C`）、[`p364_cubePair_sharpened_delta_1_5_bound`](P364EndpointCubePairFromOAI.lean#L752-L804)、[`p364_cubePair_general_exponent_bound`](P364EndpointCubePairFromOAI.lean#L809-L872)、[`endpoint_only_fixed_st_bound`](P364EndpointCubePairFromOAI.lean#L879-L969) |
| [`P364StrongPowerGapFromOAI.lean`](P364StrongPowerGapFromOAI.lean) | **方向 E**：Erdős 1976 强三点幂间距与固定间距有限性 | `OAI.NumberTheory.ABC.Effective` 一致四次多项式根基界 | 无条件 [`three_powerful_rad_sq_le`](P364StrongPowerGapFromOAI.lean#L575-L613)；条件 [`p364_strong_gap_linear_bound`](P364StrongPowerGapFromOAI.lean#L619-L668)、[`p364_strong_power_gap_explicit_exponent`](P364StrongPowerGapFromOAI.lean#L674-L697)、[`p364_fixed_gap_finiteness`](P364StrongPowerGapFromOAI.lean#L704-L713)、[`p364_consecutive_finiteness`](P364StrongPowerGapFromOAI.lean#L716-L721)、[`p364_gap3_finiteness`](P364StrongPowerGapFromOAI.lean#L724-L730) |
| [`P364OAIZilberPinkInterface.lean`](P364OAIZilberPinkInterface.lean) | **方向 G**：四项和例外轨与 Effective Zilber–Pink 接口 | `MinimalFourTermException.lean` 与 `EffectiveZilberPink.lean`（上游仅为陈述） | 抽象接口 `OAI_MinimalFourTermException` 与 `OAI_EffectiveZilberPink`；桥接模板 [`P364_four_term_finite_reduction`](P364OAIZilberPinkInterface.lean#L219)、[`P364_four_term_and_zilber_pink_template`](P364OAIZilberPinkInterface.lean#L323) |
| [`P364SieveClosureBridge.lean`](P364SieveClosureBridge.lean) | **方向 H**：临界上界 + 无条件筛法闭环模板 | `OAI.NumberTheory.ABC.Effective`（$\delta = 1/3$） | 文件内方向 D 界、Entry 030/041 证书、Entry 043 排除与 Entry 040 内核证明 [`entry040NoMordell_proved`](P364SieveClosureBridge.lean#L6066)；闭环模板 [`no_powerfulMiddle_cubePair_of_coverage2`](P364SieveClosureBridge.lean#L6106) 与 [`no_powerful_triple_of_coverage2`](P364SieveClosureBridge.lean#L6128) |

## 本地可复现一键验证

`erdos-364/if/` 中全部 **9 个模块**均为零依赖纯 Lean 4.36.0 文件（无 Mathlib、无 `Real`、无 `sorry`、无 `native_decide`；仅依赖 `[propext, Classical.choice, Quot.sound]`）。可在本地一键复核：

```powershell
Get-ChildItem erdos-364/if/*.lean | ForEach-Object {
  lean $_.FullName
  if ($LASTEXITCODE -ne 0) { throw "Failed: $($_.Name)" }
}
```
