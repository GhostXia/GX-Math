# GX 的数学仓库

[English](README.md) · 简体中文

## 概述

这是一个持续推进的 Lean 4 机器可核验数学研究大仓库。每个顶层目录对应一个独立的数学问题或研究专题，包含各自的总目录、双语研究笔记、Lean 4 形式化证明以及本地可复现计算脚本。

所有已发布的定理均在 Lean 4 下通过类型检查、零 `sorry`，公理足迹仅包含标准公理（`propext`、`Classical.choice`、`Quot.sound`）。

## 专题目录

| 目录 | 问题 | 条目 | 形式化证明 | 状态 |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.zh-CN.md) | [Erdős 第 364 题](https://www.erdosproblems.com/364) — 是否存在三个连续的强幂数 | 001–040 | Mathlib Lake 工程（`001`–`015`）+ 零依赖纯 Lean 4.36.0（`016`–`040`） | 进行中 |

## 最新进展时间线（近 10 条）

| 日期 | 专题 | 编号 | 进展 | 证明 |
|---|---|---|---|---|
| 2026-12-14 | `erdos-364` | 040 | [基于 $\mathbb{Z}[\sqrt{2}]$ 唯一分解与纯整数 $\mathbb{Z}[\alpha]$ 单位群下降的 Mordell 方程 $t^2 - 2 = a^3$（$b = 1, s = 1$ 分支）完整求解](erdos-364/notes/040.zh-CN.md) | [MordellB1S1Complete.lean](erdos-364/lean/pure/MordellB1S1Complete.lean) |
| 2026-12-14 | `erdos-364` | 039 | [基于 $\mathbb{Z}[\phi]$ 唯一分解与 $\mathbb{Z}[\theta]$ 上 Skolem $3$-进法的 $5 \mid y$ 分支 $Q_5(z) = 2000 z^4 - 100 z^2 + 1 = v^3$ 完整求解](erdos-364/notes/039.zh-CN.md) | [Q5CubicThueComplete.lean](erdos-364/lean/pure/Q5CubicThueComplete.lean) |
| 2026-12-14 | `erdos-364` | 038 | [基于纯整数 $\mathbb{Z}[\theta]$ 单位群下降与 Skolem $3$-进法的 $W_5$ 三次 Thue 方程完整求解](erdos-364/notes/038.zh-CN.md) | [W5CubicThueComplete.lean](erdos-364/lean/pure/W5CubicThueComplete.lean) |
| 2026-12-14 | `erdos-364` | 037 | [端点与中项联立的 Chebyshev 三连强幂整除格定理](erdos-364/notes/037.zh-CN.md) | [ChebyshevCoupledLattice.lean](erdos-364/lean/pure/ChebyshevCoupledLattice.lean) |
| 2026-12-14 | `erdos-364` | 036 | [强幂 Chebyshev 中项的整除格投影与素数幂塔全层下降定理](erdos-364/notes/036.zh-CN.md) | [ChebyshevPrimeTreeDescent.lean](erdos-364/lean/pure/ChebyshevPrimeTreeDescent.lean) |
| 2026-12-14 | `erdos-364` | 035 | [黄金比例环 $\mathbb{Z}[\phi]$ 欧几里得整环与 $W_5(y) = v^3$ 的精确三次 Thue 归约](erdos-364/notes/035.zh-CN.md) | [ZPhiW5CubicReduction.lean](erdos-364/lean/pure/ZPhiW5CubicReduction.lean) |
| 2026-12-14 | `erdos-364` | 034 | [任意奇素数 Chebyshev 强幂互素拆分与合数指标递归下降定理](erdos-364/notes/034.zh-CN.md) | [ChebyshevOddPrimeSplitting.lean](erdos-364/lean/pure/ChebyshevOddPrimeSplitting.lean) |
| 2026-12-14 | `erdos-364` | 033 | [五次 Chebyshev 商 $W_5(y)$ 结构分解、$5$ 的二次互反律与立方核下界 $v \ge 29$](erdos-364/notes/033.zh-CN.md) | [ChebyshevW5Structure.lean](erdos-364/lean/pure/ChebyshevW5Structure.lean) |
| 2026-12-14 | `erdos-364` | 032 | [强幂 $W_3(y) = 4y^2 - 3$ 的结构分类、紧致立方核下界（$v \ge 13, 23$）与无穷族方法障碍](erdos-364/notes/032.zh-CN.md) | [ChebyshevW3PowerfulStructure.lean](erdos-364/lean/pure/ChebyshevW3PowerfulStructure.lean) |
| 2026-12-14 | `erdos-364` | 031 | [$\mathbb{Z}[\sqrt{3}]$ 欧几里得整环与完整立方排除 $4x^2 \neq 3y^3 + 3$](erdos-364/notes/031.zh-CN.md) | [ChebyshevCubicComplete.lean](erdos-364/lean/pure/ChebyshevCubicComplete.lean) |

## 仓库结构约定

每个专题目录统一采用以下分层结构：

- `README.md` / `README.zh-CN.md` — 问题描述、相关工作与完整条目索引
- `notes/` — 双语研究笔记（`NNN.md` 与 `NNN.zh-CN.md`）
- `lean/` — Lean 4 形式化代码，区分 Lake/Mathlib 工程与零依赖独立 `pure/` 模块
- `tools/` — 本地计算探测与验证脚本（不被 Lean 内核信任，仅用于探索与交叉核验）
