# GX 的数学仓库

[English](README.md) · 简体中文

## 概述

这是一个持续推进的 Lean 4 机器可核验数学研究大仓库。每个顶层目录对应一个独立的数学问题或研究专题，包含各自的总目录、双语研究笔记、Lean 4 形式化证明以及本地可复现计算脚本。

所有已发布的定理均在 Lean 4 下通过类型检查、零 `sorry`，公理足迹仅包含标准公理（`propext`、`Classical.choice`、`Quot.sound`）。

## 专题目录

| 目录 | 问题 | 条目 | 形式化证明 | 状态 |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.zh-CN.md) | [Erdős 第 364 题](https://www.erdosproblems.com/364) — 是否存在三个连续的强幂数 | 001–033 | Mathlib Lake 工程（`001`–`015`）+ 零依赖纯 Lean 4.36.0（`016`–`033`） | 进行中 |

## 最新进展时间线（近 10 条）

| 日期 | 专题 | 编号 | 进展 | 证明 |
|---|---|---|---|---|
| 2026-12-14 | `erdos-364` | 033 | [五次 Chebyshev 商 $W_5(y)$ 结构分解、$5$ 的二次互反律与立方核下界 $v \ge 29$](erdos-364/notes/033.zh-CN.md) | [ChebyshevW5Structure.lean](erdos-364/lean/pure/ChebyshevW5Structure.lean) |
| 2026-12-14 | `erdos-364` | 032 | [强幂 $W_3(y) = 4y^2 - 3$ 的结构分类、紧致立方核下界（$v \ge 13, 23$）与无穷族方法障碍](erdos-364/notes/032.zh-CN.md) | [ChebyshevW3PowerfulStructure.lean](erdos-364/lean/pure/ChebyshevW3PowerfulStructure.lean) |
| 2026-12-14 | `erdos-364` | 031 | [$\mathbb{Z}[\sqrt{3}]$ 欧几里得整环与完整立方排除 $4x^2 \neq 3y^3 + 3$](erdos-364/notes/031.zh-CN.md) | [ChebyshevCubicComplete.lean](erdos-364/lean/pure/ChebyshevCubicComplete.lean) |
| 2026-12-14 | `erdos-364` | 030 | [统一可计算属论筛与 $d = ab \le 1000$ 全部 93 组判别式的无上界内核认证排除](erdos-364/notes/030.zh-CN.md) | [UnifiedGenusSieve.lean](erdos-364/lean/pure/UnifiedGenusSieve.lean) |
| 2026-12-14 | `erdos-364` | 029 | [端点方程 $b^3 t^2 = a^3 s^2 + 2$ 的完整 Euler-Legendre 属论障碍与合数 $d = pq$ 整族排除](erdos-364/notes/029.zh-CN.md) | [CompositeLegendreObstruction.lean](erdos-364/lean/pure/CompositeLegendreObstruction.lean) |
| 2026-12-14 | `erdos-364` | 028 | [Norm-2 Pell 轨道到 Chebyshev 的精确桥接与 $a = 7, 23, 47$ 无上界指标强制整除](erdos-364/notes/028.zh-CN.md) | [Norm2ChebyshevBridge.lean](erdos-364/lean/pure/Norm2ChebyshevBridge.lean) |
| 2026-12-14 | `erdos-364` | 027 | [Pell-Chebyshev 轨道的一般奇指标素数传播律与精确 2-进刚性](erdos-364/notes/027.zh-CN.md) | [ChebyshevPrimePropagation.lean](erdos-364/lean/pure/ChebyshevPrimePropagation.lean) |
| 2026-12-14 | `erdos-364` | 026 | [$\mathbb{Z}[\sqrt{2}]$ 欧几里得整环与 $b = 1$ 分支的无条件分解定理](erdos-364/notes/026.zh-CN.md) | [ZSqrt2UFD.lean](erdos-364/lean/pure/ZSqrt2UFD.lean) |
| 2026-12-14 | `erdos-364` | 025 | [$\mathbb{Z}[\sqrt{2}]$ 单位群约化与 Norm-2 Pell 轨道不变量](erdos-364/notes/025.zh-CN.md) | [ZSqrt2UnitReduction.lean](erdos-364/lean/pure/ZSqrt2UnitReduction.lean) |
| 2026-12-14 | `erdos-364` | 024 | [二次互反律第二补充、偶 $a_0$ 下 $W_3(a_0) = 4a_0^2 - 3$ 的立方排除与 Chebyshev 复合律](erdos-364/notes/024.zh-CN.md) | [ChebyshevCubicExclusion.lean](erdos-364/lean/pure/ChebyshevCubicExclusion.lean) |

## 仓库结构约定

每个专题目录统一采用以下分层结构：

- `README.md` / `README.zh-CN.md` — 问题描述、相关工作与完整条目索引
- `notes/` — 双语研究笔记（`NNN.md` 与 `NNN.zh-CN.md`）
- `lean/` — Lean 4 形式化代码，区分 Lake/Mathlib 工程与零依赖独立 `pure/` 模块
- `tools/` — 本地计算探测与验证脚本（不被 Lean 内核信任，仅用于探索与交叉核验）
