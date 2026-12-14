# GX’s Mathematics Repository

English · [简体中文](README.zh-CN.md)

## Overview

A monorepo of ongoing, machine-checked mathematics research in Lean 4. Each top-level directory corresponds to a distinct mathematical problem or research line, with its own index, notes, Lean 4 formalizations, and reproducible local verification scripts.

All published theorems are type-checked in Lean 4 with zero `sorry` and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Problems

| Directory | Problem | Entries | Formalization | Status |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.md) | [Erdős problem 364](https://www.erdosproblems.com/364) — Three consecutive powerful numbers | 001–033 | Mathlib Lake projects (`001`–`015`) + zero-dependency pure Lean 4.36.0 (`016`–`033`) | Active |

## Recent Timeline (Latest 10 Entries)

| Date | Problem | # | Milestone | Proof |
|---|---|---|---|---|
| 2026-12-14 | `erdos-364` | 033 | [Degree-5 Chebyshev quotient $W_5(y)$, Quadratic Reciprocity for $5$, and cube-kernel bound $v \ge 29$](erdos-364/notes/033.md) | [ChebyshevW5Structure.lean](erdos-364/lean/pure/ChebyshevW5Structure.lean) |
| 2026-12-14 | `erdos-364` | 032 | [Structural classification, sharp cube-kernel bounds ($v \ge 13, 23$), and infinite-family obstruction for powerful $W_3(y) = 4y^2 - 3$](erdos-364/notes/032.md) | [ChebyshevW3PowerfulStructure.lean](erdos-364/lean/pure/ChebyshevW3PowerfulStructure.lean) |
| 2026-12-14 | `erdos-364` | 031 | [Euclidean domain $\mathbb{Z}[\sqrt{3}]$ & complete cubic exclusion $4x^2 \neq 3y^3 + 3$](erdos-364/notes/031.md) | [ChebyshevCubicComplete.lean](erdos-364/lean/pure/ChebyshevCubicComplete.lean) |
| 2026-12-14 | `erdos-364` | 030 | [Unified computable genus sieve & unbounded kernel-certified elimination of 93 pairs ($d = ab \le 1000$)](erdos-364/notes/030.md) | [UnifiedGenusSieve.lean](erdos-364/lean/pure/UnifiedGenusSieve.lean) |
| 2026-12-14 | `erdos-364` | 029 | [Complete Euler-Legendre genus obstructions for $b^3 t^2 = a^3 s^2 + 2$ & composite $d = pq$ elimination](erdos-364/notes/029.md) | [CompositeLegendreObstruction.lean](erdos-364/lean/pure/CompositeLegendreObstruction.lean) |
| 2026-12-14 | `erdos-364` | 028 | [Norm-2 Pell orbit to Chebyshev bridge & unbounded forced index divisibility ($a = 7, 23, 47$)](erdos-364/notes/028.md) | [Norm2ChebyshevBridge.lean](erdos-364/lean/pure/Norm2ChebyshevBridge.lean) |
| 2026-12-14 | `erdos-364` | 027 | [General odd-index prime propagation & exact 2-adic rigidity on Pell-Chebyshev orbits](erdos-364/notes/027.md) | [ChebyshevPrimePropagation.lean](erdos-364/lean/pure/ChebyshevPrimePropagation.lean) |
| 2026-12-14 | `erdos-364` | 026 | [Euclidean domain & unconditional $\mathbb{Z}[\sqrt{2}]$ factorization for $b = 1$](erdos-364/notes/026.md) | [ZSqrt2UFD.lean](erdos-364/lean/pure/ZSqrt2UFD.lean) |
| 2026-12-14 | `erdos-364` | 025 | [$\mathbb{Z}[\sqrt{2}]$ unit reduction and Norm-2 Pell orbit invariants](erdos-364/notes/025.md) | [ZSqrt2UnitReduction.lean](erdos-364/lean/pure/ZSqrt2UnitReduction.lean) |
| 2026-12-14 | `erdos-364` | 024 | [Second supplement to quadratic reciprocity, cubic exclusion for $W_3(a_0) = 4a_0^2 - 3$, and Chebyshev composition](erdos-364/notes/024.md) | [ChebyshevCubicExclusion.lean](erdos-364/lean/pure/ChebyshevCubicExclusion.lean) |

## Repository Conventions

Each problem folder follows the same layout:

- `README.md` / `README.zh-CN.md` — problem statement, related work, and full entry index
- `notes/` — bilingual research notes (`NNN.md` and `NNN.zh-CN.md`)
- `lean/` — Lean 4 formalizations, separating Lake/Mathlib projects from zero-dependency standalone `pure/` modules
- `tools/` — local computational probes and sanity-check scripts (never trusted by Lean kernels)
