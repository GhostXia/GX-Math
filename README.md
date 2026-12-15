# GX’s Mathematics Repository

English · [简体中文](README.zh-CN.md)

## Overview

A monorepo of ongoing, machine-checked mathematics research in Lean 4. Each top-level directory corresponds to a distinct mathematical problem or research line, with its own index, notes, Lean 4 formalizations, and reproducible local verification scripts.

All published theorems are type-checked in Lean 4 with zero `sorry` and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Problems

| Directory | Problem | Entries | Formalization | Status |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.md) | [Erdős problem 364](https://www.erdosproblems.com/364) — Three consecutive powerful numbers | 001–059 (+ 9 `if/`) | Unconditional: Mathlib (`001`–`015`) + pure Lean 4.36.0 (`016`–`059`); Conditional: [`if/`](erdos-364/if/README.md) (Core + A–I) | Active |

## Key Milestones

| Date | Entries / Track | Milestone | Core Proofs |
|---|---|---|---|
| 2026-12-15 | `if/` Direction I | **MIT-verified Alpöge–Anonymous–Claude `abc` bridge**: aligned `erdos-364/if/` directly with `AbcInequalityRationals.Statement` (`tower 3 (12*n+90)`, verified at [MIT](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) & bridged to Formal Conjectures via `ABCBridge.lean`), proving `x + 1 < (tower 3 126)^8`, finiteness, formal decidability, and `(ab)^2 < (tower 3 114)^3` | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L800) |
| 2026-12-15 | `059` | **First unconditional $b = 5$ endpoint closure ($(5, 1)$)**: proved $125 t^2 \neq a^3 + 2$ ($X^2 - 10 \neq 5 a^3$) for all integers $a, t$ via elementary pure-integer $\mathbb{Z}[\sqrt{10}]$ class-number-2 descent (zero ideal multiplication) | [059](erdos-364/notes/059.md) · [B5S1Unconditional.lean](erdos-364/lean/pure/B5S1Unconditional.lean#L1179) |
| 2026-12-14 | `044`, `046`, `052`, `056`–`057` | **Odd Chebyshev square & cube-kernel barriers**: proved $W_n(y)$ is never a square for all odd $3 \le n \le 33$ ($\lvert y \rvert \ge 2$), composite odd-index square reduction, and $W_7$ prime law $p \equiv \pm 1 \pmod{28}$ with cube-kernel bound $v \ge 113$ | [044](erdos-364/notes/044.md) · [056](erdos-364/notes/056.md) · [057](erdos-364/notes/057.md) |
| 2026-12-14 | `040`, `043` | **Unconditional $b = 1$ endpoint closures ($(1, 1)$ & $(1, 7)$)**: solved Mordell's equation $t^2 - 2 = a^3$ ($\iff a = -1, t = \pm 1$) via pure-integer $\mathbb{Z}[\alpha]$ unit descent, and proved $t^2 - 2 \neq 49 a^3$ for all integers $a, t$ | [040](erdos-364/notes/040.md) · [043](erdos-364/notes/043.md) |
| 2026-12-14 | `024`, `031`, `038`–`039`, `045` | **Complete degree-3 & degree-5 Chebyshev cube exclusions**: proved via pure-integer $\mathbb{Z}[\theta]$ Cholesky unit descent & Skolem's $3$-adic method that neither $W_3(y)$ nor the $5$-branch cofactor of $T_5(y)$ (both $5 \nmid y$ and $5 \mid y$) is ever a cube | [038](erdos-364/notes/038.md) · [039](erdos-364/notes/039.md) · [045](erdos-364/notes/045.md) |
| 2026-12-14 | `030`, `041`, `048` | **Unbounded kernel-certified sieves**: eliminated **93** genus-obstructed pairs ($d = ab \le 1000$) and **338** local-obstruction kernel pairs ($1 \le b, s \le 30$) with no height bound; forced-residue lock $b \equiv 1, 5 \pmod 8$ cuts the remaining $\le 30$ candidates to 29 | [030](erdos-364/notes/030.md) · [041](erdos-364/notes/041.md) · [048](erdos-364/notes/048.md) |
| 2026-12-14 | `if/` (Core + A–H) | **Conditional proof interface suite (8 modules)**: strictly isolated pure Lean 4 bridge from `openai/math` hypotheses to explicit P364 cutoffs, decidability, uniform $k \ge 3$ Chebyshev bounds, odd-prime $F_p$ Vojta bounds, $(ab)^2 < C$ critical savings, Erdős 1976 power-gap, and sieve closure | [`erdos-364/if/`](erdos-364/if/README.md) |
| 2026-12-14 | `012`–`013`, `022`–`023` | **Endpoint-equation packaging & $10^{13}$ $b = 1$ certification**: reduced Erdős #364 to $b^3 t^2 = a^3 s^2 + 2$ (`CubePairSolution`) and kernel-certified no $b = 1$ triple up to $X \le 10^{13}$ | [013](erdos-364/notes/013.md) · [022](erdos-364/notes/022.md) · [023](erdos-364/notes/023.md) |
| 2026-12-13 | `001`–`007` | **Pell descent & normal-form foundation**: formalized Pell index divisibility, two-step & cross-curve Pell descent, bounded-height lifting, and discriminant divisibility in Lean 4 + Mathlib | [001](erdos-364/lean/pell-index-divisibility/README.md) · [002–003](erdos-364/lean/pell-descent/README.md) · [004](erdos-364/notes/004.md) |

## Verification Pipeline Showcase (One Potential Verification Direction for Erdős #364)

> [!NOTE]
> The workflow below illustrates **one potential verification direction for Erdős Problem #364** built strictly from the machine-checked modules currently in this repository. It separates **100% unconditional Lean 4 theorems** (`erdos-364/lean/`), **conditional analytic cutoffs** (`erdos-364/if/`), and the **remaining open gap**.

```mermaid
flowchart TD
    A["Erdős #364: Do 3 consecutive powerful numbers (x, x+1, x+2) exist?"]
    B["Stage 1 · Unconditional Normal Form (lean/ 001–013, 048)\nCubePairSolution: b^3 t^2 = a^3 s^2 + 2, b ≡ 1, 5 (mod 8)\nPell-Chebyshev middle term X = T_n(y)"]
    C1["Stage 2A · MIT-Verified Alpöge–Claude abc (if/ Direction I)\nx + 1 < (tower 3 126)^8 · Decidable · (ab)^2 < (tower 3 114)^3"]
    C2["Stage 2B · openai/math Interfaces (if/ Core + A–G)\nExplicit cutoffs, uniform k >= 3 Chebyshev bounds, F_p Vojta, power-gap"]
    D["Stage 3 · Unconditional Eliminations (lean/ 016–059)\n93 genus + 338 local pairs · (1,1), (1,7), (5,1) closed\nW_3/W_5 cubes · W_n non-square (n <= 33) · b=1 certified to 10^13"]
    E["Stage 4 · Closed-Loop Bridge (if/ Direction H & I)\nAnalytic Cutoff + Sieve Coverage / Finite Search => Nonexistence"]
    F["Remaining Open Gap\nShrink exponential-tower cutoff to enumerable range, or prove uniform descent"]

    A --> B
    B --> C1
    B --> C2
    C1 --> E
    C2 --> E
    D --> E
    E -.-> F
```

| Stage | Verification Status | Repository Artifacts |
|---|---|---|
| **1. Normal-Form Reduction** | Unconditional (`001`–`013`, `048`) | [013](erdos-364/notes/013.md) · [048](erdos-364/notes/048.md) |
| **2A. Explicit Cutoff (MIT-Verified `abc`)** | Conditional on [`AbcInequalityRationals.Statement`](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L800) |
| **2B. Analytic Bounds (`openai/math`)** | Conditional on unreviewed `openai/math` | [`erdos-364/if/`](erdos-364/if/README.md) (Core + A–G) |
| **3. Sieves, Closures & Barriers** | Unconditional (`022`, `030`, `038`–`046`, `052`, `056`–`059`) | [030](erdos-364/notes/030.md) · [040](erdos-364/notes/040.md) · [043](erdos-364/notes/043.md) · [045](erdos-364/notes/045.md) · [057](erdos-364/notes/057.md) · [059](erdos-364/notes/059.md) |
| **4. Closed-Loop Bridge** | Verified template; exponential-tower gap open | [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean#L6128) · [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L820) |

## Recent Timeline (Latest 10 Entries)

| Date | Problem | # | Milestone | Proof |
|---|---|---|---|---|
| 2026-12-15 | `erdos-364` | 059 | [Unconditional Complete Solution of the $(b, s) = (5, 1)$ Endpoint Branch ($125 t^2 \neq a^3 + 2$) via Pure-Integer $\mathbb{Z}[\sqrt{10}]$ Class-Number-2 Descent](erdos-364/notes/059.md) | [B5S1Unconditional.lean](erdos-364/lean/pure/B5S1Unconditional.lean) |
| 2026-12-14 | `erdos-364` | 058 | [Alternate Conditional Route: $\mathbb{Z}[\sqrt{10}]$ Descent for $125t^2 = a^3 + 2$ with Unconditional Mod-9 Obstruction](erdos-364/notes/058.md) | [B5S1Alternate.lean](erdos-364/lean/pure/B5S1Alternate.lean) |
| 2026-12-14 | `erdos-364` | 057 | [Runge-Type Square Squeezes for Odd Chebyshev Quotients: $W_{23}, W_{25}, W_{27}, W_{29}, W_{31}, W_{33}$ Are Never Squares for $\lvert y \rvert \ge 2$](erdos-364/notes/057.md) | [ChebyshevOddSquareGeneral2.lean](erdos-364/lean/pure/ChebyshevOddSquareGeneral2.lean) |
| 2026-12-14 | `erdos-364` | 056 | [Composite Odd-Index Reduction for Odd Chebyshev Square Values: Decomposition, gcd Control, and Mod-8/16 Descent](erdos-364/notes/056.md) | [ChebyshevCompositeSquareReduction.lean](erdos-364/lean/pure/ChebyshevCompositeSquareReduction.lean) |
| 2026-12-14 | `erdos-364` | 055 | [The $(b, s) = (5, 1)$ Endpoint Branch $125 t^2 = a^3 + 2$: Mordell Transform, Congruences, Explicit $\mathbb{Z}[\sqrt[3]{2}]$ Descent, and the Square-Extraction Gap](erdos-364/notes/055.md) | [B5S1Complete.lean](erdos-364/lean/pure/B5S1Complete.lean) |
| 2026-12-14 | `erdos-364` | 054 | [The $(b, s) = (1, 23)$ Branch $t^2 - 2 = 529 a^3$: Self-Contained Descent, Cubic-Field Norm Reformulation, and the Remaining Thue Gap](erdos-364/notes/054.md) | [B1S23Complete.lean](erdos-364/lean/pure/B1S23Complete.lean) |
| 2026-12-14 | `erdos-364` | 053 | [Partial Structural Reduction for the $(b, s) = (1, 17)$ Branch: Self-Contained Descent, Cubic-Ring Norm Identities, and the Two Remaining Thue Equations](erdos-364/notes/053.md) | [B1S17Complete.lean](erdos-364/lean/pure/B1S17Complete.lean) |
| 2026-12-14 | `erdos-364` | 052 | [Runge-Type Square Squeezes for Higher Odd Chebyshev Quotients: $W_{15}, W_{17}, W_{19}, W_{21}$ Are Never Squares for $\lvert y \rvert \ge 2$](erdos-364/notes/052.md) | [ChebyshevOddSquareGeneral.lean](erdos-364/lean/pure/ChebyshevOddSquareGeneral.lean) |
| 2026-12-14 | `erdos-364` | 051 | [A Reusable Cubic-Ring / Norm / Cholesky-Certificate Template for the Pure-Integer Thue Engine](erdos-364/notes/051.md) | [CubicThueEngine.lean](erdos-364/lean/pure/CubicThueEngine.lean) |
| 2026-12-14 | `erdos-364` | 050 | [General Split-Prime Descent Template, and Why the Whole `b = 1, 7 ∣ s` Family Cannot Be Empty](erdos-364/notes/050.md) | [B1SevenDividedFamily.lean](erdos-364/lean/pure/B1SevenDividedFamily.lean) |


## Conditional Proof Interfaces (`erdos-364/if/`)

Strictly separated from the 100% unconditional entries `001`–`059`, [`erdos-364/if/`](erdos-364/if/README.md) hosts **9 zero-dependency pure Lean 4.36.0 modules** building conditionally on external hypotheses matching `openai/math` (Effective `abc`, Sharp Higher `abc`, Truncated Vojta / Strong Bombieri–Lang, Minimal Four-Term Exception, and Effective Zilber–Pink; unreviewed) and the MIT-verified **Alpöge–Anonymous–Claude** `AbcInequalityRationals.Statement`:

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
| **Direction I** | Direct alignment with Alpöge–Anonymous–Claude explicit rational `abc` (`tower 3 (12*n + 90)`, independently verified at [MIT](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) & bridged to Formal Conjectures via `ABCBridge.lean`): `x + 1 < (tower 3 126)^8`, finiteness, formal decidability, and `(ab)^2 < (tower 3 114)^3` | Verified | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean) |

## Repository Conventions

Each problem folder follows the same layout:

- `README.md` / `README.zh-CN.md` — problem statement, related work, and full entry index
- `notes/` — bilingual research notes (`NNN.md` and `NNN.zh-CN.md`)
- `lean/` — unconditional Lean 4 formalizations, separating Lake/Mathlib projects from zero-dependency standalone `pure/` modules
- `if/` — conditional Lean 4 proof interfaces assuming external unreviewed theorems (strictly isolated from `lean/`)
- `tools/` — local computational probes and sanity-check scripts (never trusted by Lean kernels)
