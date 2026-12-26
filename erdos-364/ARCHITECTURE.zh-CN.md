# Erdős 第 364 题 — 机器认证体系架构总览（条目 001–072 + 12 个 `if/` 模块）

[English](ARCHITECTURE.md) · 简体中文 · [Erdős 364 总目录](README.zh-CN.md) · [仓库总目录](../README.zh-CN.md)

本文档将仓库中全部 **72 条无条件 Lean 4 条目**（`001`–`072`）与 **12 个条件接口模块**（`if/`）整合为一套**三大支柱体系**，标明已闭合的完整推理链与 [Erdős 第 364 题](https://www.erdosproblems.com/364) 精确剩余的三道最小开放缺口。

## 全局体系架构图

```mermaid
flowchart TD
    Q["Erdős #364：不存在三个连续强幂数 (n-1, n, n+1)"]

    subgraph PA["支柱 A · 无条件代数下降与双理想格体系 (001–015, 022, 030, 040–043, 048, 059–063, 065, 067, 069–072)"]
        A1["正规形与奇偶强制 (001–013, 048)\nCubePairSolution: b^3 t^2 = a^3 s^2 + 2，且 b ≡ 1, 5 (mod 8)"]
        A2["无界筛法 (030, 041)\n93 组属障碍 + 338 组局部障碍无高度上界排除"]
        A3["端点闭合与立方缩放 (040, 043, 059–063, 065, 067, 069, 071)\n1 ≤ b, s ≤ 30 压缩至 19 个开放对；无穷族 (b, s_0 k^3)"]
        A4["与类数无关的双理想格总定理 (070–072)\n立方正规形 n = b^3 r^2 + Lemma 16.2/16.3 + Prop 16.1 有限搜索完备性\n纯内核认证 n ≤ 2047（步长 1/2）；b = 1 认证至 10^13 (022)"]
        A1 --> A2 --> A3
        A1 --> A4
    end

    subgraph PB["支柱 B · 无条件 Chebyshev-Pell 轨道障碍体系 (016–018, 024, 031–039, 042, 044–046, 052, 056–057, 061, 064, 066, 068)"]
        B1["小次数排除 (024, 031, 038–039, 045)\nW_3 与 W_5/Q_5 永不为立方；奇 W_n 非平方 (3 ≤ n ≤ 33, 046/052/057)"]
        B2["统一素数与合数律 (061, 064, 066)\nq ≡ ±1 (mod 4p)、素数幂塔强幂耦合、合数指标无限平方屏障"]
        B3["模 p^2 刚性 (068)\nT_p(x + pk) ≡ T_p(x) (mod p^2)、非 Wieferich Pell 轨道、分裂提升类下界"]
        B1 --> B2 --> B3
    end

    subgraph PC["支柱 C · 严格隔离的条件证明接口 (if/，12 个模块)"]
        C1["轨道 1 · MIT 41/41（方向 I & J）\n有理 abc（tower 3 126，有 FC 桥）· Fields abc · Mordell · Siegel（亏格 1）· Superelliptic"]
        C2["轨道 2 · openai/math（Core, A–G, L）\n门槛、Vojta、Zilber-Pink、Family 385 EMW（61 对内核全清）"]
        C3["方向 H · SieveCoverage6 等价于有界排除目标"]
        CK["阶段 2C · 方向 K 的数值校准\nNitaj 反例已否定列出的小常数全局 abc 前提"]
    end

    G["三道精确最小开放缺口\n1. 可落地的无条件有效解析高度界（如 Section 15 超几何 Padé）\n2. 1 ≤ b, s ≤ 30 剩余 19 个开放对（含亏格 1 的 (1,17)、(1,23)）\n3. 奇素数 p 不整除 y 时 W_p(y) 的一致强幂排除"]

    Q --> PA
    Q --> PB
    PA --> C3
    C1 --> C3
    C2 --> C3
    PA -.-> G
    PB -.-> G
    C3 -.-> G
```

## 三大核心支柱

### 支柱 A — 无条件代数下降、端点分类与双理想格总引擎

| 层级 | 条目 | 核心总定理锚点 | 已闭合范围 |
|---|---|---|---|
| **正规形** | `001`–`015`、`048` | [`triple_iff_cubePairMiddle`](lean/pell-descent/PellDescent.lean#L2738-L2775)、[`no_forcedResidue_of_b_eq_three`](lean/pure/B3Sqrt6Descent.lean#L283) | 精确等价于 $b^3 t^2 = a^3 s^2 + 2$，$b \equiv 1, 5 \pmod 8$。 |
| **无界筛法** | `030`、`041` | [`small_kernel_batch_338`](lean/pure/SmallKernelLocalSieve.lean#L609) | 93 组属障碍（$ab \le 1000$）+ 338 组局部障碍（$1 \le b, s \le 30$）无高度上界排除。 |
| **端点闭合与立方缩放** | `040`、`043`、`059`–`063`、`065`、`067`、`069`、`071` | [`legal_small_endpoint_mem_openKernelsLe30`](lean/pure/SmallEndpointsLe30Complete.lean#L9238)、[`endpoint_cube_scaling`](lean/pure/TwoLatticeProp16Bridge.lean#L880) | 无条件闭合 $(1,1)$、$(1,7)$、$(5,1)$、$(17,1)$、$(37,1)$、$(61,1)$、$(157,1)$、$(337,1)$、$(29,3/9/19/21)$、$(101,3)$，并通过无穷立方缩放 $(b, s_0 k^3)$ 闭合 $(5,27)$ 与 $(17,27)$（$1 \le b, s \le 30$ 仅剩 **19 个开放对**）。 |
| **双理想格总引擎** | `070`、`071`、`072` | [`powerful_triple_two_lattice_finite_search_master`](lean/pure/TwoLatticeMasterTheorem.lean#L4825)、[`two_lattice_factorization`](lean/pure/TwoLatticeIdealDescent.lean#L3594)、[`step2_I_Jbar2_iff_even_norm`](lean/pure/TwoLatticeIdealDescent.lean#L1426) | 与类数无关的端到端归约：从步长 1/2 强幂三元组（$n \le X$）一步推到立方正规形 $t^2 s^3 = d a^6 (d + \sigma b r \omega)$ 及完备有限列表 `allReducedQuadParams` / `shortQElems`；附带 $n \le 2047$ 纯内核认证（`071`）与 $b = 1$ 至 $10^{13}$ 认证（`022`）。 |

### 支柱 B — 无条件 Chebyshev–Pell 轨道障碍体系

| 层级 | 条目 | 核心总定理锚点 | 已闭合范围 |
|---|---|---|---|
| **统一屏障综合** | `024`、`031`、`038`–`039`、`045`、`046`、`052`、`056`、`057`、`061`、`064`、`066` | [`chebW_square_barrier_infinite`](lean/pure/ChebyshevBarrierUnified.lean#L13317)、[`chebT_prime_power_tower_strong_barrier`](lean/pure/ChebyshevBarrierUnified.lean#L13696)、[`T5_cofactor_no_cube`](lean/pure/W5EndToEnd.lean#L4166) | $W_3/W_5$ 立方全解、奇数 $3 \le n \le 33$ 的 $W_n$ 非平方、合数指标无限平方屏障、通用 $W_p$ 素因子律 $q \equiv \pm 1 \pmod{4p}$ 与素数幂塔强幂耦合。 |
| **模 $p^2$ 刚性** | `068` | [`chebT_shift_mod_sq`](lean/pure/ChebyshevFrobeniusNonWieferich.lean#L2469)、[`p364_split_lift_classes_unified`](lean/pure/ChebyshevFrobeniusNonWieferich.lean#L3857) | 模 $p^2$ Chebyshev–Frobenius 刚性、沿 $n = p \pm 1$ 的非 Wieferich Pell 轨道界与分裂提升类下界。 |

### 支柱 C — 条件证明接口与闭环桥（`if/`，12 个模块，严格隔离）

- **轨道 1（MIT 41/41，方向 I & J）**：[`P364FromAlpogeClaudeABC.lean`](if/P364FromAlpogeClaudeABC.lean)（`AbcInequalityRationals`，有 FC 桥接）与 [`P364FromAlpogeMordellAndFields.lean`](if/P364FromAlpogeMordellAndFields.lean)（`AbcInequalityFields`、`MordellPlaneCurves` 与 `EffectiveMordellSharp` 的 `Siegel` + `Superelliptic`——均无 FC 桥接，且受限于有限算力暂无法枚举）。
- **轨道 2（`openai/math`，Core + A–G、L）**：解析门槛、Vojta/Bombieri–Lang、Zilber–Pink 以及方向 L [`P364FromOpenAIEMW.lean`](if/P364FromOpenAIEMW.lean)（纯 `Nat` Lucas–Pratt 内核无条件证伪全部 46 对步长 1 与 15 对步长 2 候选）。
- **方向 H。** `SieveCoverage6 C` 等价于排除 $(ab)^2<C$ 内同时满足 `CubePairData` 与 `PowerfulMiddle` 的对象。八个排除引理已证，范围内的覆盖仍须独立证明。 [`sieveCoverage6_iff_bounded_exclusion`](if/P364SieveClosureBridge.lean#L11847)
- **方向 K。** 全局 `ExplicitAbcAt 1 q K` 在 $q=3,4,5$ 时分别对 $K\le131,1134,4129$ 为假。所列小常数蕴含均为空真。 [`not_explicitAbcAt_one_third`](if/P364ExplicitABCNonexistence.lean#L2778)

## 精确剩余的三道最小开放缺口

1. **有效解析高度界**：需要可与有限搜索对接的无条件解析界（如 EMW 第 15 节的超几何 Padé 逼近）；MIT 给出的 `tower 3 126` / `tower 3 422` 仍远超物理算力。
2. **$1 \le b, s \le 30$ 剩余 19 个开放端点对**：Entry 071 探测确认这 19 对均免疫局部同余筛，需要三次 Thue 求解（如类数 1 的 $A_{23}$）或 Mordell 曲线 2-下降秩 0 认证。
3. **Chebyshev $p \nmid y$ 强幂分类**：判定奇素数 $p \ge 7$ 且 $p \nmid y$ 时 $W_p(y)$ 能否为强幂数。
