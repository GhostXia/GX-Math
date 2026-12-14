# GX’s Mathematics Repository

English · [简体中文](README.zh-CN.md)

## Overview

A monorepo of ongoing, machine-checked mathematics research in Lean 4. Each top-level directory corresponds to a distinct mathematical problem or research line, with its own index, notes, Lean 4 formalizations, and reproducible local verification scripts.

All published theorems are type-checked in Lean 4 with zero `sorry` and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Problems

| Directory | Problem | Entries | Formalization | Status |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.md) | [Erdős problem 364](https://www.erdosproblems.com/364) — Three consecutive powerful numbers | 001–052 (+ 8 `if/`) | Unconditional: Mathlib (`001`–`015`) + pure Lean 4.36.0 (`016`–`052`); Conditional: [`if/`](erdos-364/if/README.md) (Core + A–H) | Active |

## Recent Timeline (Latest 10 Entries)

| Date | Problem | # | Milestone | Proof |
|---|---|---|---|---|
| 2026-12-14 | `erdos-364` | 052 | [Runge-Type Square Squeezes for Higher Odd Chebyshev Quotients: $W_{15}, W_{17}, W_{19}, W_{21}$ Are Never Squares for $\lvert y \rvert \ge 2$](erdos-364/notes/052.md) | [ChebyshevOddSquareGeneral.lean](erdos-364/lean/pure/ChebyshevOddSquareGeneral.lean) |
| 2026-12-14 | `erdos-364` | 051 | [A Reusable Cubic-Ring / Norm / Cholesky-Certificate Template for the Pure-Integer Thue Engine](erdos-364/notes/051.md) | [CubicThueEngine.lean](erdos-364/lean/pure/CubicThueEngine.lean) |
| 2026-12-14 | `erdos-364` | 050 | [General Split-Prime Descent Template, and Why the Whole `b = 1, 7 ∣ s` Family Cannot Be Empty](erdos-364/notes/050.md) | [B1SevenDividedFamily.lean](erdos-364/lean/pure/B1SevenDividedFamily.lean) |
| 2026-12-14 | `erdos-364` | 049 | [Partial Descent for the $(b, s) = (7, 11)$ and $(7, 25)$ Branches over $\mathbb{Z}[\sqrt{14}]$: Fixed-Prime Factorisations, Eight Local Cubic Obstructions, and Four Remaining Thue Equations](erdos-364/notes/049.md) | [B7Sqrt14Descent.lean](erdos-364/lean/pure/B7Sqrt14Descent.lean) |
| 2026-12-14 | `erdos-364` | 048 | [The $(b, s) = (3, 5)$ and $(3, 23)$ Kernel Pairs: Forced-Residue Obstruction, an Explicit Solution, and a Conditional $\mathbb{Z}[\sqrt{6}]$ Descent to Residual Cubic Thue Equations](erdos-364/notes/048.md) | [B3Sqrt6Descent.lean](erdos-364/lean/pure/B3Sqrt6Descent.lean) |
| 2026-12-14 | `erdos-364` | 047 | [$\mathbb{Z}[\sqrt{2}]$ Descent for the $(b, s) = (1, 17)$ and $(1, 23)$ Endpoint Branches: Complete Reduction to Two Open Cubic Thue Equations per Branch](erdos-364/notes/047.md) | [B1S17S23Complete.lean](erdos-364/lean/pure/B1S17S23Complete.lean) |
| 2026-12-14 | `erdos-364` | 046 | [Runge-Type Consecutive-Square Squeezes for Odd Chebyshev Quotients: $W_3, W_5, W_7, W_9, W_{11}, W_{13}$ Are Never Squares for $\lvert y \rvert \ge 2$](erdos-364/notes/046.md) | [ChebyshevOddSquareRunge.lean](erdos-364/lean/pure/ChebyshevOddSquareRunge.lean) |
| 2026-12-14 | `erdos-364` | 045 | [Single-File End-to-End Synthesis of the Degree-5 Chebyshev Cube Branches: the 5-Branch Cofactor of $T_5(y)$ Is Never a Cube](erdos-364/notes/045.md) | [W5EndToEnd.lean](erdos-364/lean/pure/W5EndToEnd.lean) |
| 2026-12-14 | `erdos-364` | 044 | [Prime-Factor Law $p \equiv \pm 1 \pmod{28}$ for the Degree-7 Chebyshev Quotient $W_7(y)$, the Cube-Kernel Bound $v \ge 113$ for $\lvert y \rvert \ge 2$, and the Runge Square Squeeze](erdos-364/notes/044.md) | [ChebyshevW7PrimeLaw.lean](erdos-364/lean/pure/ChebyshevW7PrimeLaw.lean) |
| 2026-12-14 | `erdos-364` | 043 | [Complete Solution of the $(b, s) = (1, 7)$ Endpoint Branch $t^2 - 2 = 49 a^3$ via $\mathbb{Z}[\sqrt{2}]$ UFD and Local Obstructions on Six Cubic Thue Forms](erdos-364/notes/043.md) | [B1S7Complete.lean](erdos-364/lean/pure/B1S7Complete.lean) |

## Conditional Proof Interfaces (`erdos-364/if/`)

Strictly separated from the 100% unconditional entries `001`–`052`, [`erdos-364/if/`](erdos-364/if/README.md) hosts **8 zero-dependency pure Lean 4.36.0 modules** building conditionally on external hypotheses matching `openai/math` (Effective `abc`, Sharp Higher `abc`, Truncated Vojta / Strong Bombieri–Lang, Minimal Four-Term Exception, and Effective Zilber–Pink; unreviewed):

| Track | Scope | Status | Module |
|---|---|---|---|
| Core | Explicit cutoff `(x+1)^2 < N`, finiteness, search-closing bridge, and 3-term AP gap bound | Verified | [ConditionalP364FromEffectiveABC.lean](erdos-364/if/ConditionalP364FromEffectiveABC.lean) |
| **Direction A** | Decidability, complete solution list `allTriplesBelow N`, and `CubePairSolution` discriminant/coordinate bounds (`oaiThreshold 1 3`) | Verified | [P364DecidabilityFromOAI.lean](erdos-364/if/P364DecidabilityFromOAI.lean) |
| **Direction B** | Uniform $k \ge 3$ Chebyshev-Pell middle-term bounds (`y^(6k-16) ≤ C^2 * 16^8`) via `sharp_higher_abc` | Verified | [P364ChebyshevIndexBoundFromOAI.lean](erdos-364/if/P364ChebyshevIndexBoundFromOAI.lean) |
| **Direction C + F** | Coupled $F_3 / F_5$ and general odd-prime $F_p$ log-general-type Vojta/Bombieri–Lang height bounds & infinite-family exclusion | Verified | [P364BombieriLangCoupledSurface.lean](erdos-364/if/P364BombieriLangCoupledSurface.lean) |
| **Direction D** | `CubePairSolution` extra $1/(ab)$ discriminant savings (`(ab)^2 < C` at critical $\delta = 1/3$, `(ab)^3 X < C` at $\delta = 1/5$) | Verified | [P364EndpointCubePairFromOAI.lean](erdos-364/if/P364EndpointCubePairFromOAI.lean) |
| **Direction E** | Erdős 1976 strong three-point power-gap (`x < (z - x)^(2e)`) & fixed-gap finiteness for all $g \ge 2$ | Verified | [P364StrongPowerGapFromOAI.lean](erdos-364/if/P364StrongPowerGapFromOAI.lean) |
| **Direction G** | `openai/math` four-term exception and Effective Zilber–Pink statement interfaces (`OAI_MinimalFourTermException`, `OAI_EffectiveZilberPink`) with pure-Lean P364 bridge templates | Verified interface | [P364OAIZilberPinkInterface.lean](erdos-364/if/P364OAIZilberPinkInterface.lean) |
| **Direction H** | OAI critical-bound `(ab)^2 < C` + unconditional Entry 030/040/041/043 sieve closed-loop template; Entry 040 and 043 proofs are embedded, and the new `SieveCoverage2 C` template removes the former `Entry040NoMordell` hypothesis | Verified | [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean) |

## Repository Conventions

Each problem folder follows the same layout:

- `README.md` / `README.zh-CN.md` — problem statement, related work, and full entry index
- `notes/` — bilingual research notes (`NNN.md` and `NNN.zh-CN.md`)
- `lean/` — unconditional Lean 4 formalizations, separating Lake/Mathlib projects from zero-dependency standalone `pure/` modules
- `if/` — conditional Lean 4 proof interfaces assuming external unreviewed theorems (strictly isolated from `lean/`)
- `tools/` — local computational probes and sanity-check scripts (never trusted by Lean kernels)
