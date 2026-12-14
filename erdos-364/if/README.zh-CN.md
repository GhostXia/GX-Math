# 条件证明接口目录（`if/`）—— 假设 OpenAI 有效 `abc` 成立

[English](README.md) · 简体中文 · [Erdős 364 总目录](../README.zh-CN.md)

> [!IMPORTANT]
> **条件声明。** 与 `../lean/` 中 100% 无条件的 `001`–`040` 项不同，本 `if/` 目录下的所有主定理均**显式以 OpenAI 2026 年 12 月发布的 `OAI.NumberTheory.ABC.Effective.Main`（未经同行评审）作为前提假设**。本目录**不声称**已无条件证明 Erdős 第 364 题，也**不声称** OpenAI 的门槛常数 $N = \operatorname{cutoff}(1/3)$ 小于现有有限搜索界。

## 定位与作用

如果未来 `OAI.NumberTheory.ABC.Effective`（`strict_cutoff` / `explicit_abc_bound`）通过同行评审与独立验证，本目录提供了一套**零依赖、纯 Lean 4.36.0 内核认证的即时对接桥梁**，将显式 $abc$ 门槛直接转化为 Erdős 第 364 题的精确上界与闭环接口：

1. **三连强幂数的精确门槛界**（[`p364_strict_cutoff_bound`](ConditionalP364FromEffectiveABC.lean#L631)）：
   假设 [`OpenAIStrictCutoffThird N`](ConditionalP364FromEffectiveABC.lean#L559)（即 `OAI.NumberTheory.ABC.Effective.strict_cutoff (1/3)` 的精确有理幂形式：$c \ge N \implies c^3 < \operatorname{rad}(abc)^4$），对三元组 $1 + x(x+2) = (x+1)^2$ 直接证得任意三连强幂数 $(x, x+1, x+2)$ 必满足
   $$(x + 1)^2 < N.$$
2. **显式乘子界**（[`p364_explicit_abc_bound`](ConditionalP364FromEffectiveABC.lean#L659)）：
   假设 [`OpenAIExplicitABCBound p q C`](ConditionalP364FromEffectiveABC.lean#L566) 且 $3p < q$（$\delta = p/q < 1/3$），则必有
   $$(x + 1)^{q - 3p} < C^2.$$
3. **显式有限性**（[`p364_finiteness_from_openai_abc`](ConditionalP364FromEffectiveABC.lean#L706)）：
   所有三连强幂数均满足 $x < N$。
4. **完整无解闭环桥梁**（[`p364_complete_nonexistence_from_cutoff_and_search`](ConditionalP364FromEffectiveABC.lean#L716)）：
   将 `OpenAIStrictCutoffThird N` 与 $\sqrt{N}$ 以下的可核验有限排除（如 `arXiv:2609.25011` 到 $10^{14}$ 或本仓 `CertifiedB1.lean` 在 $b = 1$ 分支到 $10^{13}$）拼接，即可直接得到**全局无解** $\forall x,\; \neg \mathrm{IsPowerfulTriple}(x)$。
5. **互素三项等差强幂数上界**（[`p364_arith_prog_gap_bound`](ConditionalP364FromEffectiveABC.lean#L726)）：
   在 `OpenAIExplicitABCBound 1 5 C`（$\delta = 1/5$）下，任意互素三项等差强幂数 $(x, x+d, x+2d)$ 满足 $x + d < C d^6$。

## 机械验证结果

使用本地 Lean 4.36.0 直接编译 `erdos-364/if/ConditionalP364FromEffectiveABC.lean`（826 行，退出码 `0`，零警告、零 Mathlib、零 `Real`、零 `sorry`、零 `native_decide`）：
- 全部 5 条主定理的公理足迹均为 `[propext, Classical.choice, Quot.sound]`。
