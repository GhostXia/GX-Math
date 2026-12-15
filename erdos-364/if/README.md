# Conditional Proof Interfaces (`if/`) — Two-Track External Bridges for Erdős Problem #364

English · [简体中文](README.zh-CN.md) · [Erdős 364 Index](../README.md)

> [!IMPORTANT]
> **Conditional Status & Honest Boundary.** Unlike the 100% unconditional entries `001`–`059` in `../lean/`, every conditional theorem in this `if/` directory is **explicitly conditional** on an external analytic hypothesis from one of two tracks:
> 1. **Track 1 (MIT-Verified & Formal-Conjectures Bridged)**: Levent Alpöge, Anonymous, and Claude's explicit rational `abc` statement (`AbcInequalityRationals.Statement`, published 7 Dec 2026 in [`statements_only.tar.gz`](https://alpo.ge/statements_only.tar.gz); independently Lean-kernel verified 41/41 by Andrew Sutherland at MIT on 14 Dec 2026 at [math.mit.edu/~drew/alpoge-anon-claude/](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) and bridged to Formal Conjectures via [`ABCBridge.lean`](https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.lean)).
> 2. **Track 2 (`openai/math`, Unreviewed)**: External statements matching `OAI.NumberTheory.ABC.Effective.Main`, `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`, `TruncatedVojta.lean`, `MinimalFourTermException.lean`, and `EffectiveZilberPink.lean` (December 2026, unreviewed).
>
> This directory does **not** claim an unconditional proof of Erdős Problem #364, and does **not** claim that exponential-tower cutoffs (`tower 3 126` or `oaiThreshold 1 3`) are physically enumerable.

## End-to-End Verification Pipeline (One Potential Verification Direction for Erdős #364)

```mermaid
flowchart TD
    A["Conjecture: No 3 consecutive powerful numbers (x, x+1, x+2)"]
    B["Stage 1 · Unconditional Reduction (lean/ 001–013, 048)\nCubePairSolution: b^3 t^2 = a^3 s^2 + 2, b ≡ 1, 5 (mod 8)\nMiddle term X = T_n(y) on Pell-Chebyshev orbit"]
    C1["Stage 2A · MIT-Verified Alpöge–Claude abc (if/ Direction I)\nx + 1 < (tower 3 126)^8 · Decidable · (ab)^2 < (tower 3 114)^3"]
    C2["Stage 2B · openai/math Interfaces (if/ Core + A–G)\nCutoffs, uniform k >= 3 Chebyshev bounds, odd-prime F_p Vojta, power-gap"]
    D["Stage 3 · Unconditional Sieves & Closures (lean/ 016–059)\n93 genus + 338 local pairs · (1,1), (1,7), (5,1) closed\nW_3/W_5 cubes · W_n non-square (n <= 33) · b=1 to 10^13"]
    E["Stage 4 · Closed-Loop Bridge (if/ Direction H & I)\nCutoff + Coverage / Finite Search => ∀ x, ¬ IsPowerfulTriple x"]
    F["Open Gap: Bridge exponential-tower cutoff down to enumerable range\nor prove uniform structural descent across all surviving branches"]

    A --> B
    B --> C1
    B --> C2
    C1 --> E
    C2 --> E
    D --> E
    E -.-> F
```

| Stage | Status | Modules | Verified Output |
|---|---|---|---|
| **1. Normal-Form Reduction** | **Unconditional** | [`001`](../lean/pell-index-divisibility/PellIndex.lean)–[`013`](../notes/013.md), [`048`](../notes/048.md) | Reduces any triple to $b^3 t^2 = a^3 s^2 + 2$ (`CubePairSolution`, $b \equiv 1, 5 \pmod 8$) and Pell-Chebyshev middle terms $T_n(y)$ |
| **2A. Explicit Cutoff (Track 1)** | **Conditional on MIT-verified `abc`** | [`P364FromAlpogeClaudeABC.lean`](P364FromAlpogeClaudeABC.lean) | `x + 1 < (tower 3 126)^8`, finiteness, formal `Decidable (∃ x, IsPowerfulTriple x)`, and critical `(ab)^2 < (tower 3 114)^3` |
| **2B. Analytic Bounds (Track 2)** | **Conditional on `openai/math`** | Core + Directions A–G (7 modules) | Explicit cutoffs, uniform $k \ge 3$ Chebyshev bounds, odd-prime $F_p$ Vojta height bounds, critical `(ab)^2 < C`, Erdős 1976 power-gap |
| **3. Unconditional Eliminations** | **Unconditional** | [`022`](../notes/022.md), [`030`](../notes/030.md), [`038`](../notes/038.md)–[`046`](../notes/046.md), [`052`](../notes/052.md), [`056`](../notes/056.md)–[`059`](../notes/059.md) | 93 genus + 338 local pairs eliminated; `(1,1)`, `(1,7)`, `(5,1)` closed; $W_3/W_5$ cubes & odd $W_n$ squares ($n \le 33$) eliminated; $b=1$ certified to $10^{13}$ |
| **4. Closed-Loop Bridge** | **Verified template (gap open)** | [`P364SieveClosureBridge.lean`](P364SieveClosureBridge.lean), [`P364FromAlpogeClaudeABC.lean`](P364FromAlpogeClaudeABC.lean) | Proves nonexistence once the cutoff is covered by sieves/search; shrinking the exponential-tower constant remains open |

## Track 1: MIT-Verified Alpöge–Anonymous–Claude `abc` (1 Module)

| Module | Direction | Upstream Source | Core Machine-Checked Results |
|---|---|---|---|
| [`P364FromAlpogeClaudeABC.lean`](P364FromAlpogeClaudeABC.lean) | **Direction I**: Explicit rational `abc` cutoff, decidability & `CubePairSolution` bounds | [`AbcInequalityRationals.Statement`](https://alpo.ge/statements_only.tar.gz) (`tower 3 (12*n + 90)` at $\varepsilon = 1/(n+1)$); verified at [MIT](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) & bridged via [`ABCBridge.lean`](https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.lean) | [`p364_alpoge_explicit_cutoff`](P364FromAlpogeClaudeABC.lean#L800) (`x + 1 < (tower 3 126)^8`), [`p364_alpoge_general_cutoff`](P364FromAlpogeClaudeABC.lean#L756), [`p364_alpoge_finiteness`](P364FromAlpogeClaudeABC.lean#L812), [`p364_alpoge_nonexistence_of_search`](P364FromAlpogeClaudeABC.lean#L820), [`p364_alpoge_cubePair_critical_disc_bound`](P364FromAlpogeClaudeABC.lean#L894) (`(ab)^2 < (tower 3 114)^3` at $n=2$), [`p364_alpoge_cubePair_sharpened_bound`](P364FromAlpogeClaudeABC.lean#L919), and formal decidability [`p364_alpoge_decidable`](P364FromAlpogeClaudeABC.lean#L969) |

## Track 2: `openai/math` Conditional Interfaces (8 Modules, Unreviewed Upstream)

| Module | Direction | Upstream OAI Interface | Core Machine-Checked Results |
|---|---|---|---|
| [`ConditionalP364FromEffectiveABC.lean`](ConditionalP364FromEffectiveABC.lean) | **Core**: Cutoff & Search Bridge | `OAI.NumberTheory.ABC.Effective` (`strict_cutoff (1/3)`, `explicit_abc_bound`) | [`p364_strict_cutoff_bound`](ConditionalP364FromEffectiveABC.lean#L631) (`(x+1)^2 < N`), [`p364_explicit_abc_bound`](ConditionalP364FromEffectiveABC.lean#L659), [`p364_finiteness_from_openai_abc`](ConditionalP364FromEffectiveABC.lean#L706), [`p364_complete_nonexistence_from_cutoff_and_search`](ConditionalP364FromEffectiveABC.lean#L716), [`p364_arith_prog_gap_bound`](ConditionalP364FromEffectiveABC.lean#L726) |
| [`P364DecidabilityFromOAI.lean`](P364DecidabilityFromOAI.lean) | **Direction A**: Decidability, Solution List & `CubePairSolution` Bounds | `OAI.NumberTheory.ABC.Effective.threshold 1 3` ([`oaiThreshold`](P364DecidabilityFromOAI.lean#L43-L48)) | [`p364_decidable_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L840-L848), [`p364_decidable_prop_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L853-L858), [`p364_complete_solution_list_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L863-L873), [`p364_cubePair_disc_and_coords_bounded`](P364DecidabilityFromOAI.lean#L909-L956), [`p364_oai_threshold_instantiation`](P364DecidabilityFromOAI.lean#L961-L977) |
| [`P364ChebyshevIndexBoundFromOAI.lean`](P364ChebyshevIndexBoundFromOAI.lean) | **Direction B**: Uniform Chebyshev-Pell Index & Base Bounds ($k \ge 3$) | `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` ($n=2, P=1, F=\mathbb{Q}, E=\mathbb{Q}(\sqrt{d}), b=2$) | [`powerful_chebT_general_bound`](P364ChebyshevIndexBoundFromOAI.lean#L659-L706), [`powerful_chebT_ge3_explicit_bound`](P364ChebyshevIndexBoundFromOAI.lean#L712-L721) (`y^(6k-16) ≤ C^2 * 16^8`), [`powerful_chebT_ge3_base_and_index_bounds`](P364ChebyshevIndexBoundFromOAI.lean#L729-L755), [`p364_triple_chebT_ge3_bounded`](P364ChebyshevIndexBoundFromOAI.lean#L762-L768) |
| [`P364BombieriLangCoupledSurface.lean`](P364BombieriLangCoupledSurface.lean) | **Direction C + F**: Coupled $F_3 / F_5$ & General Odd-Prime $F_p$ Height Bounds | `OAI.NumberTheory.Vojta.height_bound_on_open` & `strong_bombieri_lang` (`TruncatedVojta.lean`) | Unconditional [`chebT3_triple_F3_rad_sq_le`](P364BombieriLangCoupledSurface.lean#L816), [`chebT5_triple_F5_rad_sq_le`](P364BombieriLangCoupledSurface.lean#L917), [`chebTp_triple_Fp_rad_sq_le`](P364BombieriLangCoupledSurface.lean#L1774); conditional [`p364_coupled_F3_vojta_height_bound`](P364BombieriLangCoupledSurface.lean#L1016), [`p364_coupled_F5_vojta_height_bound`](P364BombieriLangCoupledSurface.lean#L1056), [`p364_coupled_Fp_vojta_height_bound`](P364BombieriLangCoupledSurface.lean#L2011), [`p364_coupled_Fp_vojta_height_bound_of_one`](P364BombieriLangCoupledSurface.lean#L2025), and infinite-family exclusions [`p364_coupled_Fp_no_infinite_family`](P364BombieriLangCoupledSurface.lean#L2063) / [`p364_coupled_Fp_no_infinite_family_of_one`](P364BombieriLangCoupledSurface.lean#L2073) |
| [`P364EndpointCubePairFromOAI.lean`](P364EndpointCubePairFromOAI.lean) | **Direction D**: `CubePairSolution` Extra $1/(ab)$ Discriminant Savings | `OAI.NumberTheory.ABC.Effective` (`explicit_abc_bound` at $\delta = 1/3, 1/4, 1/5$, general $3p \le q$) | Unconditional [`cubePair_rad_sq_mul_disc_lt`](P364EndpointCubePairFromOAI.lean#L633-L689); conditional [`p364_cubePair_critical_exponent_disc_bound`](P364EndpointCubePairFromOAI.lean#L698-L746) (`(ab)^2 < C`), [`p364_cubePair_sharpened_delta_1_5_bound`](P364EndpointCubePairFromOAI.lean#L752-L804), [`p364_cubePair_general_exponent_bound`](P364EndpointCubePairFromOAI.lean#L809-L872), [`endpoint_only_fixed_st_bound`](P364EndpointCubePairFromOAI.lean#L879-L969) |
| [`P364StrongPowerGapFromOAI.lean`](P364StrongPowerGapFromOAI.lean) | **Direction E**: Erdős 1976 Strong Three-Point Power-Gap & Fixed-Gap Finiteness | `OAI.NumberTheory.ABC.Effective` uniform binary quartic radical bound | Unconditional [`three_powerful_rad_sq_le`](P364StrongPowerGapFromOAI.lean#L575-L613); conditional [`p364_strong_gap_linear_bound`](P364StrongPowerGapFromOAI.lean#L619-L668), [`p364_strong_power_gap_explicit_exponent`](P364StrongPowerGapFromOAI.lean#L674-L697), [`p364_fixed_gap_finiteness`](P364StrongPowerGapFromOAI.lean#L704-L713), [`p364_consecutive_finiteness`](P364StrongPowerGapFromOAI.lean#L716-L721), [`p364_gap3_finiteness`](P364StrongPowerGapFromOAI.lean#L724-L730) |
| [`P364OAIZilberPinkInterface.lean`](P364OAIZilberPinkInterface.lean) | **Direction G**: Four-Term Exception & Effective Zilber–Pink Interface | `MinimalFourTermException.lean` & `EffectiveZilberPink.lean` (statement-only upstream) | Abstract interfaces `OAI_MinimalFourTermException` and `OAI_EffectiveZilberPink`; bridge templates [`P364_four_term_finite_reduction`](P364OAIZilberPinkInterface.lean#L219), [`P364_four_term_and_zilber_pink_template`](P364OAIZilberPinkInterface.lean#L323) |
| [`P364SieveClosureBridge.lean`](P364SieveClosureBridge.lean) | **Direction H**: Critical Bound + Unconditional Sieve Closed-Loop Template | `OAI.NumberTheory.ABC.Effective` ($\delta = 1/3$) | In-file Direction D bound, Entry 030/041 certificates, Entry 043 exclusion & Entry 040 proof [`entry040NoMordell_proved`](P364SieveClosureBridge.lean#L6066); closed-loop templates [`no_powerfulMiddle_cubePair_of_coverage2`](P364SieveClosureBridge.lean#L6106) and [`no_powerful_triple_of_coverage2`](P364SieveClosureBridge.lean#L6128) |

## Reproducible Local Verification

All **9 modules** in `erdos-364/if/` are 100% standalone zero-dependency Lean 4.36.0 files (no Mathlib, no `Real`, no `sorry`, no `native_decide`; standard axioms `[propext, Classical.choice, Quot.sound]` only). To re-verify every module locally:

```powershell
Get-ChildItem erdos-364/if/*.lean | ForEach-Object {
  lean $_.FullName
  if ($LASTEXITCODE -ne 0) { throw "Failed: $($_.Name)" }
}
```
