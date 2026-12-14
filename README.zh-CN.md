# GX 的数学仓库

[English](README.md) · 简体中文

## 概述

这是一个持续推进的 Lean 4 机器可核验数学研究大仓库。每个顶层目录对应一个独立的数学问题或研究专题，包含各自的总目录、双语研究笔记、Lean 4 形式化证明以及本地可复现计算脚本。

所有已发布的定理均在 Lean 4 下通过类型检查、零 `sorry`，公理足迹仅包含标准公理（`propext`、`Classical.choice`、`Quot.sound`）。

## 专题目录

| 目录 | 问题 | 条目 | 形式化证明 | 状态 |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.zh-CN.md) | [Erdős 第 364 题](https://www.erdosproblems.com/364) — 是否存在三个连续的强幂数 | 001–023 | Mathlib Lake 工程（`001`–`015`）+ 零依赖纯 Lean 4.36.0（`016`–`023`） | 进行中 |

## 仓库结构约定

每个专题目录统一采用以下分层结构：

- `README.md` / `README.zh-CN.md` — 问题描述、相关工作与完整条目索引
- `notes/` — 双语研究笔记（`NNN.md` 与 `NNN.zh-CN.md`）
- `lean/` — Lean 4 形式化代码，区分 Lake/Mathlib 工程与零依赖独立 `pure/` 模块
- `tools/` — 本地计算探测与验证脚本（不被 Lean 内核信任，仅用于探索与交叉核验）
