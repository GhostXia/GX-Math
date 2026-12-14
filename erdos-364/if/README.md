# Conditional Proof Interfaces (`if/`) — Assuming OpenAI Effective `abc`

English · [简体中文](README.zh-CN.md) · [Erdős 364 Index](../README.md)

> [!IMPORTANT]
> **Conditional Status.** Unlike the 100% unconditional entries `001`–`040` in `../lean/`, every main theorem in this `if/` directory is **explicitly conditional** on an external effective-$abc$ hypothesis matching `OAI.NumberTheory.ABC.Effective.Main` (OpenAI, December 2026, unreviewed). This directory does **not** claim an unconditional proof of Erdős Problem #364, and does **not** claim that OpenAI's cutoff `N = cutoff (1/3)` is below existing finite search bounds.

## Purpose

If `OAI.NumberTheory.ABC.Effective` (`strict_cutoff` / `explicit_abc_bound`) is validated and peer-reviewed, this directory provides a **zero-dependency, kernel-checked Lean 4.36.0 bridge** turning its explicit cutoff directly into:

1. **Exact Cutoff for Consecutive Powerful Triples** ([`p364_strict_cutoff_bound`](ConditionalP364FromEffectiveABC.lean#L631)):
   Assuming [`OpenAIStrictCutoffThird N`](ConditionalP364FromEffectiveABC.lean#L559) (the exact rational-power form of `OAI.NumberTheory.ABC.Effective.strict_cutoff (1/3)`: $c \ge N \implies c^3 < \operatorname{rad}(abc)^4$), applying $1 + x(x+2) = (x+1)^2$ proves that every consecutive powerful triple $(x, x+1, x+2)$ satisfies
   $$(x + 1)^2 < N.$$
2. **Explicit Multiplier Bound** ([`p364_explicit_abc_bound`](ConditionalP364FromEffectiveABC.lean#L659)):
   Assuming [`OpenAIExplicitABCBound p q C`](ConditionalP364FromEffectiveABC.lean#L566) with $3p < q$ ($\delta = p/q < 1/3$), every consecutive powerful triple satisfies
   $$(x + 1)^{q - 3p} < C^2.$$
3. **Explicit Finiteness** ([`p364_finiteness_from_openai_abc`](ConditionalP364FromEffectiveABC.lean#L706)):
   Every consecutive powerful triple satisfies $x < N$.
4. **Complete Non-Existence Closing Bridge** ([`p364_complete_nonexistence_from_cutoff_and_search`](ConditionalP364FromEffectiveABC.lean#L716)):
   Combining `OpenAIStrictCutoffThird N` with a certified finite exclusion below $\sqrt{N}$ (e.g. `arXiv:2609.25011` up to $10^{14}$, or our `CertifiedB1.lean` up to $10^{13}$ for $b = 1$) yields **complete non-existence** $\forall x,\; \neg \mathrm{IsPowerfulTriple}(x)$.
5. **Coprime 3-Term Powerful Arithmetic Progression Bound** ([`p364_arith_prog_gap_bound`](ConditionalP364FromEffectiveABC.lean#L726)):
   Under `OpenAIExplicitABCBound 1 5 C` ($\delta = 1/5$), any coprime powerful triple $(x, x+d, x+2d)$ satisfies $x + d < C d^6$.

## Verification

Compiled locally with Lean 4.36.0 (`lean erdos-364/if/ConditionalP364FromEffectiveABC.lean`, 826 lines, exit code `0`, zero warnings, zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`):
- All 5 main theorems depend only on `[propext, Classical.choice, Quot.sound]`.
