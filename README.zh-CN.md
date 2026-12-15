# GX 的数学仓库

[English](README.md) · 简体中文

## 概述

这是一个持续推进的 Lean 4 机器可核验数学研究大仓库。每个顶层目录对应一个独立的数学问题或研究专题，包含各自的总目录、双语研究笔记、Lean 4 形式化证明以及本地可复现计算脚本。

所有已发布的定理均在 Lean 4 下通过类型检查、零 `sorry`，公理足迹仅包含标准公理（`propext`、`Classical.choice`、`Quot.sound`）。

## 专题目录

| 目录 | 问题 | 条目 | 形式化证明 | 状态 |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.zh-CN.md) | [Erdős 第 364 题](https://www.erdosproblems.com/364) — 是否存在三个连续的强幂数 | 001–059（+ 9 项 `if/`） | 无条件：Mathlib（`001`–`015`）+ 纯 Lean 4.36.0（`016`–`059`）；条件接口：[`if/`](erdos-364/if/README.zh-CN.md)（Core + A–I） | 进行中 |

## 阶段性核心成果

| 日期 | 条目 / 轨道 | 阶段性成果 | 核心证明 |
|---|---|---|---|
| 2026-12-15 | `if/` 方向 I | **对接 MIT 独立核验的 Alpöge–Anonymous–Claude `abc`**：直接对齐 `AbcInequalityRationals.Statement`（`tower 3 (12*n+90)`，[MIT 复核页](https://math.mit.edu/~drew/alpoge-anon-claude/index.html)与 `ABCBridge.lean`），导出 `x + 1 < (tower 3 126)^8`、有限性、形式可判定性与 `(ab)^2 < (tower 3 114)^3` | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L800) |
| 2026-12-15 | `059` | **首个无条件 $b = 5$ 端点分支清空（$(5, 1)$）**：用零理想乘法的纯整数 $\mathbb{Z}[\sqrt{10}]$ 类数 2 下降，无条件证得对任意整数 $a, t$ 均有 $125 t^2 \neq a^3 + 2$（等价于 $X^2 - 10 \neq 5 a^3$） | [059](erdos-364/notes/059.zh-CN.md) · [B5S1Unconditional.lean](erdos-364/lean/pure/B5S1Unconditional.lean#L1179) |
| 2026-12-14 | `044`、`046`、`052`、`056`–`057` | **奇次 Chebyshev 平方与立方核屏障**：证得全部奇数 $3 \le n \le 33$ 在 $\lvert y \rvert \ge 2$ 时 $W_n(y)$ 永不为平方数、合数奇指标平方降维，以及 $W_7$ 素因子律 $p \equiv \pm 1 \pmod{28}$ 与立方核下界 $v \ge 113$ | [044](erdos-364/notes/044.zh-CN.md) · [056](erdos-364/notes/056.zh-CN.md) · [057](erdos-364/notes/057.zh-CN.md) |
| 2026-12-14 | `040`、`043` | **无条件清空两条 $b = 1$ 端点分支（$(1, 1)$ 与 $(1, 7)$）**：用纯整数 $\mathbb{Z}[\alpha]$ 单位群下降完整求解 Mordell 方程 $t^2 - 2 = a^3$（$\iff a = -1, t = \pm 1$），并证得对全体整数 $t^2 - 2 \neq 49 a^3$ | [040](erdos-364/notes/040.zh-CN.md) · [043](erdos-364/notes/043.zh-CN.md) |
| 2026-12-14 | `024`、`031`、`038`–`039`、`045` | **三次与五次 Chebyshev 立方分支全解**：用纯整数 $\mathbb{Z}[\theta]$ Cholesky 单位下降与 Skolem $3$-进法，无条件证得 $W_3(y)$ 与 $T_5(y)$ 的 5-分支余因子（含 $5 \nmid y$ 与 $5 \mid y$）永不为立方数 | [038](erdos-364/notes/038.zh-CN.md) · [039](erdos-364/notes/039.zh-CN.md) · [045](erdos-364/notes/045.zh-CN.md) |
| 2026-12-14 | `030`、`041`、`048` | **无高度上界的内核认证筛法**：无条件排除 **93** 组属障碍对（$d = ab \le 1000$）与 **338** 组局部障碍核对（$1 \le b, s \le 30$）；强制剩余类锁定 $b \equiv 1, 5 \pmod 8$ 将 $\le 30$ 剩余候选压至 29 组 | [030](erdos-364/notes/030.zh-CN.md) · [041](erdos-364/notes/041.zh-CN.md) · [048](erdos-364/notes/048.zh-CN.md) |
| 2026-12-14 | `if/`（Core + A–H） | **条件证明接口套件（8 个模块）**：与无条件主线严格隔离，将 `openai/math` 假设桥接至 P364 显式门槛、可判定性、$k \ge 3$ 一致 Chebyshev 界、奇素数 $F_p$ 高度界、$(ab)^2 < C$ 临界节省、Erdős 1976 强间距与筛法闭环模板 | [`erdos-364/if/`](erdos-364/if/README.zh-CN.md) |
| 2026-12-14 | `012`–`013`、`022`–`023` | **单一方程归约与 $10^{13}$ 内核认证**：将 Erdős 第 364 题打包为单一端点方程 $b^3 t^2 = a^3 s^2 + 2$（`CubePairSolution`），并在纯 Lean 4 内核中认证 $b = 1$ 分支在 $X \le 10^{13}$ 下无解 | [013](erdos-364/notes/013.zh-CN.md) · [022](erdos-364/notes/022.zh-CN.md) · [023](erdos-364/notes/023.zh-CN.md) |
| 2026-12-13 | `001`–`007` | **Pell 下降与正规形底座**：在 Lean 4 + Mathlib 中形式化 Pell 步数整除、两步与跨曲线 Pell 下降、有界高度提升与判别式整除定理 | [001](erdos-364/lean/pell-index-divisibility/README.zh-CN.md) · [002–003](erdos-364/lean/pell-descent/README.zh-CN.md) · [004](erdos-364/notes/004.zh-CN.md) |

## Erdős #364 完整验证流程展示（潜在验证方向之一）

> [!NOTE]
> 以下流程基于本仓库当前已通过 Lean 4 内核验证的模块整理，展示 **Erdős 第 364 题的潜在验证方向之一**。图中严格区分了 **100% 无条件定理**（`erdos-364/lean/`）、**外部条件门槛接口**（`erdos-364/if/`）以及**尚未闭合的剩余缺口**。

```mermaid
flowchart TD
    A["Erdős #364：是否存在三个连续强幂数 (x, x+1, x+2)？"]
    B["阶段 1 · 无条件正规形归约 (lean/ 001–013, 048)\nCubePairSolution: b^3 t^2 = a^3 s^2 + 2，且 b ≡ 1, 5 (mod 8)\n中项落于 Pell-Chebyshev 轨道 X = T_n(y)"]
    C1["阶段 2A · MIT 复核 Alpöge–Claude abc (if/ 方向 I)\nx + 1 < (tower 3 126)^8 · 形式可判定 · (ab)^2 < (tower 3 114)^3"]
    C2["阶段 2B · openai/math 接口群 (if/ Core + A–G)\n显式门槛、k >= 3 一致 Chebyshev 界、奇素数 F_p Vojta 界、强间距"]
    D["阶段 3 · 无条件筛法、分支清空与屏障 (lean/ 016–059)\n93 属障碍 + 338 局部障碍 · (1,1), (1,7), (5,1) 已清空\nW_3/W_5 立方排除 · 奇 W_n 非平方 (n <= 33) · b=1 认证至 10^13"]
    E["阶段 4 · 闭环验证桥 (if/ 方向 H & I)\n解析门槛 + 筛法覆盖 / 有限搜索 => 全局不存在"]
    F["当前剩余缺口\n将指数塔常数压低至可枚举范围，或建立覆盖幸存分支的统一结构下降"]

    A --> B
    B --> C1
    B --> C2
    C1 --> E
    C2 --> E
    D --> E
    E -.-> F
```

| 阶段 | 验证状态 | 仓库对应产物 |
|---|---|---|
| **1. 正规形归约** | 100% 无条件（`001`–`013`、`048`） | [013](erdos-364/notes/013.zh-CN.md) · [048](erdos-364/notes/048.zh-CN.md) |
| **2A. 显式门槛（MIT 复核 `abc`）** | 条件于 [`AbcInequalityRationals.Statement`](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L800) |
| **2B. 解析上界（`openai/math`）** | 条件于未审 `openai/math` | [`erdos-364/if/`](erdos-364/if/README.zh-CN.md)（Core + A–G） |
| **3. 筛法、分支清空与屏障** | 100% 无条件（`022`、`030`、`038`–`046`、`052`、`056`–`059`） | [030](erdos-364/notes/030.zh-CN.md) · [040](erdos-364/notes/040.zh-CN.md) · [043](erdos-364/notes/043.zh-CN.md) · [045](erdos-364/notes/045.zh-CN.md) · [057](erdos-364/notes/057.zh-CN.md) · [059](erdos-364/notes/059.zh-CN.md) |
| **4. 闭环验证桥** | 模板已证；指数塔缺口仍开放 | [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean#L6128) · [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L820) |

## 最新进展时间线（近 10 条）

| 日期 | 专题 | 编号 | 进展 | 证明 |
|---|---|---|---|---|
| 2026-12-15 | `erdos-364` | 059 | [基于纯整数 $\mathbb{Z}[\sqrt{10}]$ 类数 2 下降的 $(b, s) = (5, 1)$ 端点分支（$125 t^2 \neq a^3 + 2$）无条件完整求解](erdos-364/notes/059.zh-CN.md) | [B5S1Unconditional.lean](erdos-364/lean/pure/B5S1Unconditional.lean) |
| 2026-12-14 | `erdos-364` | 058 | [备用条件路线：$125 t^2 = a^3 + 2$ 的 $\mathbb{Z}[\sqrt{10}]$ 下降与无条件模 9 障碍](erdos-364/notes/058.zh-CN.md) | [B5S1Alternate.lean](erdos-364/lean/pure/B5S1Alternate.lean) |
| 2026-12-14 | `erdos-364` | 057 | [奇次 Chebyshev 商的 Runge 型平方夹逼：$W_{23}, W_{25}, W_{27}, W_{29}, W_{31}, W_{33}$ 在 $\lvert y \rvert \ge 2$ 时永不为平方数](erdos-364/notes/057.zh-CN.md) | [ChebyshevOddSquareGeneral2.lean](erdos-364/lean/pure/ChebyshevOddSquareGeneral2.lean) |
| 2026-12-14 | `erdos-364` | 056 | [奇次 Chebyshev 商平方值的合数指标降维：分解、gcd 控制与模 8/16 下降](erdos-364/notes/056.zh-CN.md) | [ChebyshevCompositeSquareReduction.lean](erdos-364/lean/pure/ChebyshevCompositeSquareReduction.lean) |
| 2026-12-14 | `erdos-364` | 055 | [端点分支 $(b, s) = (5, 1)$ 的 $125 t^2 = a^3 + 2$：Mordell 变换、同余、显式 $\mathbb{Z}[\sqrt[3]{2}]$ 下降与平方提取缺口](erdos-364/notes/055.zh-CN.md) | [B5S1Complete.lean](erdos-364/lean/pure/B5S1Complete.lean) |
| 2026-12-14 | `erdos-364` | 054 | [端点分支 $(b, s) = (1, 23)$ 方程 $t^2 - 2 = 529 a^3$ 的自包含下降、三次域范数重述与剩余 Thue 缺口](erdos-364/notes/054.zh-CN.md) | [B1S23Complete.lean](erdos-364/lean/pure/B1S23Complete.lean) |
| 2026-12-14 | `erdos-364` | 053 | [端点分支 $(b, s) = (1, 17)$ 的部分结构归约：自包含下降、三次环范数恒等式与两个剩余 Thue 方程](erdos-364/notes/053.zh-CN.md) | [B1S17Complete.lean](erdos-364/lean/pure/B1S17Complete.lean) |
| 2026-12-14 | `erdos-364` | 052 | [更高次奇 Chebyshev 商的 Runge 型平方夹逼：$W_{15}, W_{17}, W_{19}, W_{21}$ 在 $\lvert y \rvert \ge 2$ 时永不为平方数](erdos-364/notes/052.zh-CN.md) | [ChebyshevOddSquareGeneral.lean](erdos-364/lean/pure/ChebyshevOddSquareGeneral.lean) |
| 2026-12-14 | `erdos-364` | 051 | [纯整数 Thue 引擎的可复用三次整环 / 范数 / Cholesky 证书模板](erdos-364/notes/051.zh-CN.md) | [CubicThueEngine.lean](erdos-364/lean/pure/CubicThueEngine.lean) |
| 2026-12-14 | `erdos-364` | 050 | [一般分裂素数下降模板，以及为何整个 `b = 1, 7 ∣ s` 族不可能为空](erdos-364/notes/050.zh-CN.md) | [B1SevenDividedFamily.lean](erdos-364/lean/pure/B1SevenDividedFamily.lean) |


## 条件证明接口进展（`erdos-364/if/`）

与 100% 无条件的 `001`–`059` 项严格隔离，[`erdos-364/if/`](erdos-364/if/README.zh-CN.md) 现已包含 **9 个零依赖纯 Lean 4.36.0 模块**，显式以 `openai/math`（有效 `abc`、高维锐化 `abc`、截断 Vojta / 强 Bombieri–Lang、四项和例外轨与有效 Zilber–Pink；未经同行评审）及 MIT 独立复核的 **Alpöge–Anonymous–Claude** `AbcInequalityRationals.Statement` 作为条件前提展开推演：

| 方向 | 涵盖内容 | 状态 | 模块 |
|---|---|---|---|
| Core | 显式门槛 `(x+1)^2 < N`、有限性、有限搜索闭环桥与互素三项等差强幂数上界 | 已验证 | [ConditionalP364FromEffectiveABC.lean](erdos-364/if/ConditionalP364FromEffectiveABC.lean) |
| **方向 A** | P364 可判定性、完整解集列表 `allTriplesBelow N` 与 `CubePairSolution` 判别式/坐标双有界（对齐 `oaiThreshold 1 3`） | 已验证 | [P364DecidabilityFromOAI.lean](erdos-364/if/P364DecidabilityFromOAI.lean) |
| **方向 B** | 基于 `sharp_higher_abc` 的 $k \ge 3$ 强幂 Chebyshev-Pell 中项统一上界（`y^(6k-16) ≤ C^2 * 16^8`） | 已验证 | [P364ChebyshevIndexBoundFromOAI.lean](erdos-364/if/P364ChebyshevIndexBoundFromOAI.lean) |
| **方向 C + F** | 联立 $F_3 / F_5$ 与任意奇素数 $F_p$ 的对数一般型 Vojta/Bombieri–Lang 高度界及无穷参数族排除 | 已验证 | [P364BombieriLangCoupledSurface.lean](erdos-364/if/P364BombieriLangCoupledSurface.lean) |
| **方向 D** | `CubePairSolution` 额外 $1/(ab)$ 判别式节省（临界 $\delta = 1/3$ 得 `(ab)^2 < C`，$\delta = 1/5$ 得 `(ab)^3 X < C`） | 已验证 | [P364EndpointCubePairFromOAI.lean](erdos-364/if/P364EndpointCubePairFromOAI.lean) |
| **方向 E** | Erdős 1976 强三点幂间距猜想（`x < (z - x)^(2e)`）与任意固定间距 $g \ge 2$ 有限性 | 已验证 | [P364StrongPowerGapFromOAI.lean](erdos-364/if/P364StrongPowerGapFromOAI.lean) |
| **方向 G** | `openai/math` 的四项和例外轨与 Effective Zilber–Pink 陈述接口（`OAI_MinimalFourTermException`、`OAI_EffectiveZilberPink`）及纯 Lean 的 P364 桥接模板 | 接口已验证 | [P364OAIZilberPinkInterface.lean](erdos-364/if/P364OAIZilberPinkInterface.lean) |
| **方向 H** | OAI 临界界 `(ab)^2 < C` + 无条件 Entry 030/040/041/043 筛法闭环模板；Entry 040 与 043 的证明已并入文件，新 `SieveCoverage2 C` 模板去掉了原先的 `Entry040NoMordell` 假设 | 已验证 | [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean) |
| **方向 I** | 直接对接 Alpöge–Anonymous–Claude 显式有理数 `abc`（`tower 3 (12*n + 90)`，[MIT 独立核验](https://math.mit.edu/~drew/alpoge-anon-claude/index.html)并通过 `ABCBridge.lean` 桥接至 Formal Conjectures）：`x + 1 < (tower 3 126)^8`、有限性、形式可判定性与 `(ab)^2 < (tower 3 114)^3` | 已验证 | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean) |

## 仓库结构约定

每个专题目录统一采用以下分层结构：

- `README.md` / `README.zh-CN.md` — 问题描述、相关工作与完整条目索引
- `notes/` — 双语研究笔记（`NNN.md` 与 `NNN.zh-CN.md`）
- `lean/` — 无条件 Lean 4 形式化代码，区分 Lake/Mathlib 工程与零依赖独立 `pure/` 模块
- `if/` — 条件证明接口目录，显式假设外部未审定理（与 `lean/` 严格隔离）
- `tools/` — 本地计算探测与验证脚本（不被 Lean 内核信任，仅用于探索与交叉核验）
