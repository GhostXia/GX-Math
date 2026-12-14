# GX 的数学仓库

[English](README.md) · 简体中文

## 概述

这是一个持续推进的 Lean 4 机器可核验数学研究大仓库。每个顶层目录对应一个独立的数学问题或研究专题，包含各自的总目录、双语研究笔记、Lean 4 形式化证明以及本地可复现计算脚本。

所有已发布的定理均在 Lean 4 下通过类型检查、零 `sorry`，公理足迹仅包含标准公理（`propext`、`Classical.choice`、`Quot.sound`）。

## 专题目录

| 目录 | 问题 | 条目 | 形式化证明 | 状态 |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.zh-CN.md) | [Erdős 第 364 题](https://www.erdosproblems.com/364) — 是否存在三个连续的强幂数 | 001–052（+ 8 项 `if/`） | 无条件：Mathlib（`001`–`015`）+ 纯 Lean 4.36.0（`016`–`052`）；条件接口：[`if/`](erdos-364/if/README.zh-CN.md)（Core + A–H） | 进行中 |

## 最新进展时间线（近 10 条）

| 日期 | 专题 | 编号 | 进展 | 证明 |
|---|---|---|---|---|
| 2026-12-14 | `erdos-364` | 052 | [更高次奇 Chebyshev 商的 Runge 型平方夹逼：$W_{15}, W_{17}, W_{19}, W_{21}$ 在 $\lvert y \rvert \ge 2$ 时永不为平方数](erdos-364/notes/052.zh-CN.md) | [ChebyshevOddSquareGeneral.lean](erdos-364/lean/pure/ChebyshevOddSquareGeneral.lean) |
| 2026-12-14 | `erdos-364` | 051 | [纯整数 Thue 引擎的可复用三次整环 / 范数 / Cholesky 证书模板](erdos-364/notes/051.zh-CN.md) | [CubicThueEngine.lean](erdos-364/lean/pure/CubicThueEngine.lean) |
| 2026-12-14 | `erdos-364` | 050 | [一般分裂素数下降模板，以及为何整个 `b = 1, 7 ∣ s` 族不可能为空](erdos-364/notes/050.zh-CN.md) | [B1SevenDividedFamily.lean](erdos-364/lean/pure/B1SevenDividedFamily.lean) |
| 2026-12-14 | `erdos-364` | 049 | [基于 $\mathbb{Z}[\sqrt{14}]$ 的 $(b, s) = (7, 11)$ 与 $(7, 25)$ 分支部分下降：固定素数分解、八个三次 Thue 局部障碍与四个剩余方程](erdos-364/notes/049.zh-CN.md) | [B7Sqrt14Descent.lean](erdos-364/lean/pure/B7Sqrt14Descent.lean) |
| 2026-12-14 | `erdos-364` | 048 | [$(b, s) = (3, 5)$ 与 $(3, 23)$ 核分支：强制剩余类障碍、一个显式解，以及 $\mathbb{Z}[\sqrt{6}]$ 下降到剩余三次 Thue 方程的条件归约](erdos-364/notes/048.zh-CN.md) | [B3Sqrt6Descent.lean](erdos-364/lean/pure/B3Sqrt6Descent.lean) |
| 2026-12-14 | `erdos-364` | 047 | [端点分支 $(b, s) = (1, 17)$ 与 $(1, 23)$ 的 $\mathbb{Z}[\sqrt{2}]$ 下降：完整归约到每支两个未解三次 Thue 方程](erdos-364/notes/047.zh-CN.md) | [B1S17S23Complete.lean](erdos-364/lean/pure/B1S17S23Complete.lean) |
| 2026-12-14 | `erdos-364` | 046 | [奇次 Chebyshev 商的 Runge 连续平方夹逼：$\lvert y \rvert \ge 2$ 时 $W_3, W_5, W_7, W_9, W_{11}, W_{13}$ 永不为完全平方](erdos-364/notes/046.zh-CN.md) | [ChebyshevOddSquareRunge.lean](erdos-364/lean/pure/ChebyshevOddSquareRunge.lean) |
| 2026-12-14 | `erdos-364` | 045 | [五次 Chebyshev 立方分支的单文件端到端汇总：$T_5(y)$ 的 5-分支余因子永不为立方数](erdos-364/notes/045.zh-CN.md) | [W5EndToEnd.lean](erdos-364/lean/pure/W5EndToEnd.lean) |
| 2026-12-14 | `erdos-364` | 044 | [七次 Chebyshev 商 $W_7(y)$ 的素因子律 $p \equiv \pm 1 \pmod{28}$、$\lvert y \rvert \ge 2$ 时的立方核界 $v \ge 113$ 与 Runge 平方夹逼](erdos-364/notes/044.zh-CN.md) | [ChebyshevW7PrimeLaw.lean](erdos-364/lean/pure/ChebyshevW7PrimeLaw.lean) |
| 2026-12-14 | `erdos-364` | 043 | [基于 $\mathbb{Z}[\sqrt{2}]$ 唯一分解与六个三次 Thue 方程局部障碍的 $(b, s) = (1, 7)$ 端点分支 $t^2 - 2 = 49 a^3$ 完整求解](erdos-364/notes/043.zh-CN.md) | [B1S7Complete.lean](erdos-364/lean/pure/B1S7Complete.lean) |

## 条件证明接口进展（`erdos-364/if/`）

与 100% 无条件的 `001`–`052` 项严格隔离，[`erdos-364/if/`](erdos-364/if/README.zh-CN.md) 现已包含 **8 个零依赖纯 Lean 4.36.0 模块**，显式以 `openai/math`（有效 `abc`、高维锐化 `abc`、截断 Vojta / 强 Bombieri–Lang、四项和例外轨与有效 Zilber–Pink；未经同行评审）作为条件前提展开推演：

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

## 仓库结构约定

每个专题目录统一采用以下分层结构：

- `README.md` / `README.zh-CN.md` — 问题描述、相关工作与完整条目索引
- `notes/` — 双语研究笔记（`NNN.md` 与 `NNN.zh-CN.md`）
- `lean/` — 无条件 Lean 4 形式化代码，区分 Lake/Mathlib 工程与零依赖独立 `pure/` 模块
- `if/` — 条件证明接口目录，显式假设外部未审定理（与 `lean/` 严格隔离）
- `tools/` — 本地计算探测与验证脚本（不被 Lean 内核信任，仅用于探索与交叉核验）
