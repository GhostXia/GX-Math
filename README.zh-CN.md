# GX 的数学仓库

[English](README.md) · 简体中文

## 概述

这是一个持续推进的 Lean 4 机器可核验数学研究大仓库。每个顶层目录对应一个独立的数学问题或研究专题，包含各自的总目录、双语研究笔记、Lean 4 形式化证明以及本地可复现计算脚本。

所有已发布的定理均在 Lean 4 下通过类型检查、零 `sorry`，公理足迹仅包含标准公理（`propext`、`Classical.choice`、`Quot.sound`）。

## 专题目录

| 目录 | 问题 | 条目 | 形式化证明 | 状态 |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.zh-CN.md) | [Erdős 第 364 题](https://www.erdosproblems.com/364) — 是否存在三个连续的强幂数 | 001–023 | Mathlib Lake 工程（`001`–`015`）+ 零依赖纯 Lean 4.36.0（`016`–`023`） | 进行中 |

## 最新进展时间线（近 10 条）

| 日期 | 专题 | 编号 | 进展 | 证明 |
|---|---|---|---|---|
| 2026-12-14 | `erdos-364` | 023 | [从 `CubePairSolution` 到属论障碍与 $b = 1$ 至 $10^{13}$ 内核认证的端到端桥接](erdos-364/notes/023.zh-CN.md) | [CertifiedB1.lean](erdos-364/lean/pure/CertifiedB1.lean#L1063-L1088) |
| 2026-12-14 | `erdos-364` | 022 | [$b = 1$ 分支至 $X \le 10^{13}$ 的纯 Lean 4 内核认证定理](erdos-364/notes/022.zh-CN.md) | [CertifiedB1.lean](erdos-364/lean/pure/CertifiedB1.lean) |
| 2026-12-14 | `erdos-364` | 021 | [$t + \sqrt{2} = \alpha^3 \beta^2$ 的完整统一模 8 二分律](erdos-364/notes/021.zh-CN.md) | [ZSqrt2UnifiedMod8.lean](erdos-364/lean/pure/ZSqrt2UnifiedMod8.lean) |
| 2026-12-14 | `erdos-364` | 020 | [$\mathbb{Z}[\sqrt{2}]$ 与 $t \pm 1$ 耦合、偶虚部模 8 锁定及 $b = 1$ 验证至 $4\times 10^{20}$](erdos-364/notes/020.zh-CN.md) | [ZSqrt2Coupling.lean](erdos-364/lean/pure/ZSqrt2Coupling.lean) |
| 2026-12-14 | `erdos-364` | 019 | [属论免疫分支 $b = 1$ 的二次高度下降与 $\mathbb{Z}[\sqrt{2}]$ 奇偶锁定](erdos-364/notes/019.zh-CN.md) | [SquareUpperSplit.lean](erdos-364/lean/pure/SquareUpperSplit.lean) |
| 2026-12-14 | `erdos-364` | 018 | [中项精确素数赋值传递与模 3 属论整族排除](erdos-364/notes/018.zh-CN.md) | [ChebyshevValuation.lean](erdos-364/lean/pure/ChebyshevValuation.lean) |
| 2026-12-14 | `erdos-364` | 017 | [中项通用模 8 非平方律与端点辅助因子同余定理](erdos-364/notes/017.zh-CN.md) | [ChebyshevTier1.lean](erdos-364/lean/pure/ChebyshevTier1.lean) |
| 2026-12-14 | `erdos-364` | 016 | [奇次 Chebyshev-Pell 端点平方分解、中项同余与属论障碍](erdos-364/notes/016.zh-CN.md) | [ChebyshevGenus.lean](erdos-364/lean/pure/ChebyshevGenus.lean) |
| 2026-12-14 | `erdos-364` | 015 | [负 Pell 下降叶归结为一条互素性陈述](erdos-364/notes/015.zh-CN.md) | [PellDescent.lean](erdos-364/lean/pell-descent/PellDescent.lean#L3001-L3004) |
| 2026-12-14 | `erdos-364` | 014 | [缺陷算子：正定性就是猜想本身](erdos-364/notes/014.zh-CN.md) | [PellDescent.lean](erdos-364/lean/pell-descent/PellDescent.lean#L2834-L2888) |

## 仓库结构约定

每个专题目录统一采用以下分层结构：

- `README.md` / `README.zh-CN.md` — 问题描述、相关工作与完整条目索引
- `notes/` — 双语研究笔记（`NNN.md` 与 `NNN.zh-CN.md`）
- `lean/` — Lean 4 形式化代码，区分 Lake/Mathlib 工程与零依赖独立 `pure/` 模块
- `tools/` — 本地计算探测与验证脚本（不被 Lean 内核信任，仅用于探索与交叉核验）
