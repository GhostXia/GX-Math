# GX’s Mathematics Repository

English · [简体中文](README.zh-CN.md)

## Overview

A monorepo of ongoing, machine-checked mathematics research in Lean 4. Each top-level directory corresponds to a distinct mathematical problem or research line, with its own index, notes, Lean 4 formalizations, and reproducible local verification scripts.

All published theorems are type-checked in Lean 4 with zero `sorry` and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Problems

| Directory | Problem | Entries | Formalization | Status |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.md) | [Erdős problem 364](https://www.erdosproblems.com/364) — Three consecutive powerful numbers | 001–042 (+ 6 `if/`) | Unconditional: Mathlib (`001`–`015`) + pure Lean 4.36.0 (`016`–`042`); Conditional: [`if/`](erdos-364/if/README.md) (Core + A–E) | Active |

## Recent Timeline (Latest 10 Entries)

| Date | Problem | # | Milestone | Proof |
|---|---|---|---|---|
| 2026-12-14 | `erdos-364` | 042 | [Structure of the degree-7 Chebyshev quotient $W_7(y)$: discriminant-7 identity, exact 7-adic valuation, cube-kernel lock and the quadratic-residue precursor](erdos-364/notes/042.md) | [ChebyshevW7Structure.lean](erdos-364/lean/pure/ChebyshevW7Structure.lean) |
| 2026-12-14 | `erdos-364` | 041 | [Local-obstruction sieve for squarefree kernels of the endpoint equation: 338 certified pairs and the vacuous $(b,s)=(1,3),(3,1),(1,5)$ branches](erdos-364/notes/041.md) | [SmallKernelLocalSieve.lean](erdos-364/lean/pure/SmallKernelLocalSieve.lean) |
| 2026-12-14 | `erdos-364` | 040 | [Complete solution of Mordell's equation $t^2 - 2 = a^3$ ($b = 1, s = 1$ branch) via $\mathbb{Z}[\sqrt{2}]$ UFD & pure-integer $\mathbb{Z}[\alpha]$ unit descent](erdos-364/notes/040.md) | [MordellB1S1Complete.lean](erdos-364/lean/pure/MordellB1S1Complete.lean) |
| 2026-12-14 | `erdos-364` | 039 | [Complete solution of the $5 \mid y$ branch $Q_5(z) = 2000 z^4 - 100 z^2 + 1 = v^3$ via $\mathbb{Z}[\phi]$ UFD & $\mathbb{Z}[\theta]$ Skolem $3$-adic descent](erdos-364/notes/039.md) | [Q5CubicThueComplete.lean](erdos-364/lean/pure/Q5CubicThueComplete.lean) |
| 2026-12-14 | `erdos-364` | 038 | [Complete solution of the $W_5$ cubic Thue equation via pure-integer $\mathbb{Z}[\theta]$ unit descent & Skolem's $3$-adic method](erdos-364/notes/038.md) | [W5CubicThueComplete.lean](erdos-364/lean/pure/W5CubicThueComplete.lean) |
| 2026-12-14 | `erdos-364` | 037 | [Unified endpoint + middle-term coupled divisor-lattice theorem for powerful triples](erdos-364/notes/037.md) | [ChebyshevCoupledLattice.lean](erdos-364/lean/pure/ChebyshevCoupledLattice.lean) |
| 2026-12-14 | `erdos-364` | 036 | [Divisor-lattice & prime-power tower descent for powerful Chebyshev middle terms](erdos-364/notes/036.md) | [ChebyshevPrimeTreeDescent.lean](erdos-364/lean/pure/ChebyshevPrimeTreeDescent.lean) |
| 2026-12-14 | `erdos-364` | 035 | [Euclidean domain $\mathbb{Z}[\phi]$ & exact cubic Thue reduction for $W_5(y) = v^3$](erdos-364/notes/035.md) | [ZPhiW5CubicReduction.lean](erdos-364/lean/pure/ZPhiW5CubicReduction.lean) |
| 2026-12-14 | `erdos-364` | 034 | [Universal odd-prime Chebyshev powerful splitting & composite index step-down](erdos-364/notes/034.md) | [ChebyshevOddPrimeSplitting.lean](erdos-364/lean/pure/ChebyshevOddPrimeSplitting.lean) |
| 2026-12-14 | `erdos-364` | 033 | [Degree-5 Chebyshev quotient $W_5(y)$, Quadratic Reciprocity for $5$, and cube-kernel bound $v \ge 29$](erdos-364/notes/033.md) | [ChebyshevW5Structure.lean](erdos-364/lean/pure/ChebyshevW5Structure.lean) |

## Conditional Proof Interfaces (`erdos-364/if/`)

Strictly separated from the 100% unconditional entries `001`–`042`, [`erdos-364/if/`](erdos-364/if/README.md) hosts **6 zero-dependency pure Lean 4.36.0 modules** building conditionally on external hypotheses matching `openai/math` (Effective `abc`, Sharp Higher `abc`, and Truncated Vojta / Strong Bombieri–Lang; unreviewed):

| Track | Scope | Status | Module |
|---|---|---|---|
| Core | Explicit cutoff `(x+1)^2 < N`, finiteness, search-closing bridge, and 3-term AP gap bound | Verified | [ConditionalP364FromEffectiveABC.lean](erdos-364/if/ConditionalP364FromEffectiveABC.lean) |
| **Direction A** | Decidability, complete solution list `allTriplesBelow N`, and `CubePairSolution` discriminant/coordinate bounds (`oaiThreshold 1 3`) | Verified | [P364DecidabilityFromOAI.lean](erdos-364/if/P364DecidabilityFromOAI.lean) |
| **Direction B** | Uniform $k \ge 3$ Chebyshev-Pell middle-term bounds (`y^(6k-16) ≤ C^2 * 16^8`) via `sharp_higher_abc` | Verified | [P364ChebyshevIndexBoundFromOAI.lean](erdos-364/if/P364ChebyshevIndexBoundFromOAI.lean) |
| **Direction C** | Coupled $F_3 / F_5$ log-general-type Vojta/Bombieri–Lang height bounds (`y < 144 C`, `y < 80 C^2`) & infinite-family exclusion | Verified | [P364BombieriLangCoupledSurface.lean](erdos-364/if/P364BombieriLangCoupledSurface.lean) |
| **Direction D** | `CubePairSolution` extra $1/(ab)$ discriminant savings (`(ab)^2 < C` at critical $\delta = 1/3$, `(ab)^3 X < C` at $\delta = 1/5$) | Verified | [P364EndpointCubePairFromOAI.lean](erdos-364/if/P364EndpointCubePairFromOAI.lean) |
| **Direction E** | Erdős 1976 strong three-point power-gap (`x < (z - x)^(2e)`) & fixed-gap finiteness for all $g \ge 2$ | Verified | [P364StrongPowerGapFromOAI.lean](erdos-364/if/P364StrongPowerGapFromOAI.lean) |

## Repository Conventions

Each problem folder follows the same layout:

- `README.md` / `README.zh-CN.md` — problem statement, related work, and full entry index
- `notes/` — bilingual research notes (`NNN.md` and `NNN.zh-CN.md`)
- `lean/` — unconditional Lean 4 formalizations, separating Lake/Mathlib projects from zero-dependency standalone `pure/` modules
- `if/` — conditional Lean 4 proof interfaces assuming external unreviewed theorems (strictly isolated from `lean/`)
- `tools/` — local computational probes and sanity-check scripts (never trusted by Lean kernels)
