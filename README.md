# GX’s Mathematics Repository

English · [简体中文](README.zh-CN.md)

## Overview

A monorepo of ongoing, machine-checked mathematics research in Lean 4. Each top-level directory corresponds to a distinct mathematical problem or research line, with its own index, notes, Lean 4 formalizations, and reproducible local verification scripts.

All published theorems are type-checked in Lean 4 with zero `sorry` and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Problems

| Directory | Problem | Entries | Formalization | Status |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.md) | [Erdős problem 364](https://www.erdosproblems.com/364) — Three consecutive powerful numbers | 001–067 (+ 11 `if/`) | Unconditional: Mathlib (`001`–`015`) + pure Lean 4.36.0 (`016`–`067`); Conditional: [`if/`](erdos-364/if/README.md) (Track 1 MIT: Directions I–J; Track 2 `openai/math`: Core + A–H; standalone Direction K calibration) | Active |

## Key Milestones

| Date | Entries / Track | Milestone | Core Proofs |
|---|---|---|---|
| 2026-12-15 | `067` | **Class-number-4 three-branch descent & unconditional closure of $(337,1)$**: in $\mathbb{Z}[\sqrt{674}]$ ($\mathrm{Cl}\cong C_4$, branches $L\in\{1,5,7\}$) extends ideal reduction to three branches, excludes the principal-genus order-$2$ class by a norm-$+1$ unit-multiplication descent (threshold $14$), and proves $337^3t^2\ne a^3+2$; other $h=4$ primes need their own certificates | [067](erdos-364/notes/067.md) · [B337ClassNumber4Unconditional.lean](erdos-364/lean/pure/B337ClassNumber4Unconditional.lean#L3064) |
| 2026-12-15 | `066` | **Unified Chebyshev barrier & prime-power tower coupling**: single zero-import synthesis combining Entries 024/031/034/036/045/046/052/056/057/064 into an infinite composite square barrier (`chebW_square_barrier_infinite`), two-branch strong-power dichotomy (`StrongPowerCompositeBarrier`), prime-power tower barrier (`chebT_prime_power_tower_strong_barrier`), and small-index $W_3/W_5$ exclusions | [066](erdos-364/notes/066.md) · [ChebyshevBarrierUnified.lean](erdos-364/lean/pure/ChebyshevBarrierUnified.lean#L13618) |
| 2026-12-15 | `065` + `if/` H | **Unified small-endpoint classification ($1 \le b, s \le 30$) & `SieveCoverage5`**: merges Entry 041 (338 local obstructions), Entry 048 ($b \equiv 1, 5 \pmod 8$), and all 8 closed branches `(1,1)`, `(1,7)`, `(5,1)`, `(17,1)`, `(29,3/9/19/21)` into one unconditional theorem reducing $1 \le b, s \le 30$ to **21 explicit open pairs**; embeds Entry 062 `(17,1)` into `P364SieveClosureBridge.lean` (`SieveCoverage5`) | [065](erdos-364/notes/065.md) · [SmallEndpointsLe30Complete.lean](erdos-364/lean/pure/SmallEndpointsLe30Complete.lean#L9238) · [coverage5](erdos-364/if/P364SieveClosureBridge.lean#L11691) |
| 2026-12-15 | `064` | **Composite-index Chebyshev quotient law and strong-power middle-term coupling**: extends Entry 061's uniform $W_p$ laws to the odd composite outer index via $W_{pm}(y)=W_p(T_m(y))W_m(y)$; proves the outer prime-factor law $q\equiv\pm1\pmod{4p}$, exact $p$-adic valuation $1$, the even-$y$ mod-$8$ lock, and the cube-kernel bound $v\equiv5\pmod8$, $v\ge4p-1$; when $T_p(y)$ is powerful and $p\nmid y$, $W_p(y)$ is powerful with cube-kernel locks $v\equiv1\pmod{8p}$, $v=1\lor v\ge8p+1$ ($p\equiv1,7\pmod8$), and $v\equiv5\pmod8$, $v\ge4p-1$ ($p\equiv3,5\pmod8$, even $y$); when $p\mid y$, $v_p(T_p(y))=v_p(y)+1$; no endpoint closure | [064](erdos-364/notes/064.md) · [ChebyshevCompositeWpTheory.lean](erdos-364/lean/pure/ChebyshevCompositeWpTheory.lean#L2418) |
| 2026-12-15 | `063` | **Unconditional closures of the $(37,1)$, $(61,1)$, and $(157,1)$ endpoint branches by class-number-2 quadratic descent**: independent second proofs for $37^3t^2\ne a^3+2$ ($D=74$, $\varepsilon=43+5\sqrt{74}$) and $61^3t^2\ne a^3+2$ ($D=122$, $\varepsilon=11+\sqrt{122}$), and the new closure for $157^3t^2\ne a^3+2$ ($D=314$, $\varepsilon=443+25\sqrt{314}$); a shared $\mathbb{Z}[\sqrt{D}]$ engine reduces the endpoint to $4(X+\sqrt{D})=K\gamma^3$, and all unit cosets are excluded modulo $9$; the $b=29$, $3\mid s$ family is not claimed | [063](erdos-364/notes/063.md) · [B37B61B157Unconditional.lean](erdos-364/lean/pure/B37B61B157Unconditional.lean#L1998) |
| 2026-12-15 | `062` | **Unified infinite-family $(b, 1)$ closure criterion & unconditional closures of $(17, 1)$, $(37, 1)$, $(61, 1)$**: generalized pure-`Int` class-number-2 descent (`inIdeal_gen_L`, supporting both $L = 2$ and $L = 3$), universal $j = 0$ positivity elimination ($3m^2 n + 2bn^3 \ne b$ for all $b \ge 1$), and symbolic mod-$9$ criteria covering $48/108$ residue classes ($N(\varepsilon) = \pm 1$); **first unconditional $b \equiv 1 \pmod 8$ ($b > 1$) endpoint closure** `(17, 1)` (previously marked locally blocked in `PAIRS29`), plus unconditional `(37, 1)`, `(61, 1)`, and recovery of `(5, 1)` | [062](erdos-364/notes/062.md) · [B1InfiniteFamily.lean](erdos-364/lean/pure/B1InfiniteFamily.lean#L1693) |
| 2026-12-15 | `061` | **Uniform prime-factor law and cube-kernel locks for prime-index Chebyshev quotients $W_p(y)$**: for every odd prime $p$, every prime $q \ne p$ dividing $W_p(y)$ satisfies $q \equiv \pm 1 \pmod{4p}$; exact $p$-adic valuation $1$ when $p \mid y$ (non-square, non-cube, non-powerful), mod-$8$ dichotomy and even-$y$ non-square for $p \equiv 3,5 \pmod 8$; conditional cube-kernel prime law, $v \equiv 1 \pmod{8p}$ with $v=1 \lor v\ge8p+1$ for $p\equiv1,7\pmod8$, and $v\equiv5\pmod8$ with $v\ge4p-1$ for even $y$, $p\equiv3,5\pmod8$; at $p=7$ recovers Entry 044's $28/56$ congruences (its stronger $v\ge113$ is not reproved); no endpoint closure | [061](erdos-364/notes/061.md) · [ChebyshevWpPrimeLaw.lean](erdos-364/lean/pure/ChebyshevWpPrimeLaw.lean#L1512) |
| 2026-12-15 | `060` | **Unconditional closure of four $b = 29$ endpoint branches $(29,3),(29,9),(29,19),(29,21)$**: generalized pure-integer $\mathbb{Z}[\sqrt{58}]$ class-number-2 descent (engine + self-contained branch module); descent forms excluded modulo $9$; other $b = 29$ branches and $b = 5, 13, 17$ remain blocked; $b = 17$ has no $D = 34$ engine | [060](erdos-364/notes/060.md) · [B29DescentBranches.lean](erdos-364/lean/pure/B29DescentBranches.lean#L1823) |
| 2026-12-15 | `if/` Directions I + H | **Entry 013 forward reduction inside `if/` and closed-loop coverage 3/4**: pure-`Int` reduction from `IsPowerfulTriple` to `CubePairSolution` (plus $(ab)^2 < (\mathrm{alpogeK}\,2)^3$); the bridge embeds Entries 059 and 060 and proves `no_powerful_triple_of_coverage3`/`no_powerful_triple_of_coverage4` with no `h013`/`Entry040NoMordell` hypothesis | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L1186) · [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean#L7666) · [coverage4](erdos-364/if/P364SieveClosureBridge.lean#L11610) |
| 2026-12-15 | `if/` Direction J | **MIT Fields-`abc` and plane-curve Mordell bridges (both unbridged to FC)**: degree-2 `AbcInequalityFields` yields the Direction B-style bound `y^(6k-16) ≤ C^2 * 16^8`; `MordellPlaneCurves` gives explicit height bounds and finite-list finiteness for $W_n(y)=u^2$ (odd $n\ge7$) and $W_n(y)=v^3$ (odd $n\ge5$), under explicit `MITMordellRationalHeight`/`HasMordellPlaneData` interface hypotheses; the genus-1 $(1,17)/(1,23)$ Thue/endpoint curves are explicitly out of Mordell scope | [P364FromAlpogeMordellAndFields.lean](erdos-364/if/P364FromAlpogeMordellAndFields.lean#L885) |
| 2026-12-15 | `if/` Direction K | **Standalone explicit small-constant `abc` calibration (not MIT/OAI)**: `K ≤ 56` at $\varepsilon=1/4$ ⇒ $x+1<10^{14}$, `K ≤ 42` ⇒ $x+1<10^{13}$; `K ≤ 630`/`398` at $\varepsilon=1/5$; `K ≤ 9` at $\varepsilon=1/3$ ⇒ $(ab)^2<729$; `ExplicitAbcAt 1 4 8` or `1 5 7` alone ⇒ no triple; finite-search and `DiscSieveCoverage` templates keep hypotheses explicit, with the honest caveat that 030/041/040/043 do **not** cover $(ab)^2\le900$ (genuine non-powerful-middle solutions `(7,1,617,11427)` and `(3,5,715893,332717)`) | [P364ExplicitABCNonexistence.lean](erdos-364/if/P364ExplicitABCNonexistence.lean#L1346) |
| 2026-12-15 | `057` postscript / probe | **Uniform single-shift Runge NO-GO (boundary result)**: exact closed forms $K(n)\approx(n-1)/2$ and forced shift $c_n$, exponential $y_0(n)$, and $y=2$ shift failure for 42 of the 50 tested odd $n\le101$; no numbered entry is claimed | [057](erdos-364/notes/057.md) · [probe](erdos-364/tools/chebyshev_odd_runge_uniform_probe.py) |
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
    C1["Stage 2A · MIT-Verified Statements (if/ Track 1: Directions I & J)\nRational abc & Entry 013 reduction · Fields abc Chebyshev-Pell bounds\nMordell heights/finiteness (genus >= 2; only #2/#20 FC-bridged)"]
    C2["Stage 2B · openai/math Interfaces (if/ Core + A–G)\nExplicit cutoffs, uniform k >= 3 Chebyshev bounds, F_p Vojta, power-gap"]
    C3["Stage 2C · Standalone Explicit-abc Calibration (if/ Direction K; not MIT/OAI)\nK <= 8 at eps=1/4 or K <= 7 at eps=1/5 => no triple (small-K abc unproved)\nK <= 56 at eps=1/4 => X <= 1e14 · finite search / coverage hypotheses explicit"]
    D["Stage 3 · Unconditional Eliminations (lean/ 016–067)\n93 genus + 338 local pairs · (1,1), (1,7), (5,1), (17,1), (37,1), (61,1), (157,1), (29,3/9/19/21), (337,1) closed\nW_3/W_5 cubes · W_n non-square (n <= 33) · b=1 certified to 10^13 · W_p prime/composite law"]
    E["Stage 4 · Closed-Loop Bridge (if/ Directions H & I)\nEntry 013 forward reduction + SieveCoverage5 (030/041/040/043/059/060/062) => Nonexistence"]
    F["Remaining Open Gap\nShrink exponential-tower cutoff to enumerable range, or prove uniform descent"]

    A --> B
    B --> C1
    B --> C2
    B --> C3
    C1 --> E
    C2 --> E
    C3 --> E
    D --> E
    E -.-> F
```

| Stage | Verification Status | Repository Artifacts |
|---|---|---|
| **1. Normal-Form Reduction** | Unconditional (`001`–`013`, `048`) | [013](erdos-364/notes/013.md) · [048](erdos-364/notes/048.md) |
| **2A. MIT-Verified Statements (`if/` Track 1)** | Conditional on MIT-verified statements (only #2/#20 FC-bridged) | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L800) · [P364FromAlpogeMordellAndFields.lean](erdos-364/if/P364FromAlpogeMordellAndFields.lean#L885) |
| **2B. Analytic Bounds (`openai/math`)** | Conditional on unreviewed `openai/math` | [`erdos-364/if/`](erdos-364/if/README.md) (Core + A–G) |
| **2C. Explicit-`abc` Calibration (Direction K)** | Conditional on small-$K$ `abc` (not MIT-verified, not `openai/math`; finite search not proved) | [P364ExplicitABCNonexistence.lean](erdos-364/if/P364ExplicitABCNonexistence.lean) |
| **3. Sieves, Closures & Barriers** | Unconditional (`022`, `030`, `038`–`046`, `052`, `056`–`067`) | [030](erdos-364/notes/030.md) · [040](erdos-364/notes/040.md) · [043](erdos-364/notes/043.md) · [045](erdos-364/notes/045.md) · [057](erdos-364/notes/057.md) · [059](erdos-364/notes/059.md) · [060](erdos-364/notes/060.md) · [061](erdos-364/notes/061.md) · [062](erdos-364/notes/062.md) · [063](erdos-364/notes/063.md) · [064](erdos-364/notes/064.md) · [065](erdos-364/notes/065.md) · [066](erdos-364/notes/066.md) · [067](erdos-364/notes/067.md) |
| **4. Closed-Loop Bridge** | Verified template (coverage 3, 4 and 5); exponential-tower gap open | [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean#L11691) · [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L1186) |

## Recent Timeline (Latest 10 Entries)

| Date | Problem | # | Milestone | Proof |
|---|---|---|---|---|
| 2026-12-15 | `erdos-364` | 067 | [Class-Number-4 Three-Branch Descent and Unconditional Closure of $(337,1)$](erdos-364/notes/067.md) | [B337ClassNumber4Unconditional.lean](erdos-364/lean/pure/B337ClassNumber4Unconditional.lean#L3064) |
| 2026-12-15 | `erdos-364` | 066 | [Unified Chebyshev Barrier and Prime-Power Tower Coupling](erdos-364/notes/066.md) | [ChebyshevBarrierUnified.lean](erdos-364/lean/pure/ChebyshevBarrierUnified.lean) |
| 2026-12-15 | `erdos-364` | 065 | [Unified Small-Endpoint Kernel Classification ($b,s \le 30$): 21 Open Pairs and Eight Unconditionally Closed Branches](erdos-364/notes/065.md) | [SmallEndpointsLe30Complete.lean](erdos-364/lean/pure/SmallEndpointsLe30Complete.lean) |
| 2026-12-15 | `erdos-364` | 064 | [Composite-Index Chebyshev Quotient Law and Strong-Power Middle-Term Coupling](erdos-364/notes/064.md) | [ChebyshevCompositeWpTheory.lean](erdos-364/lean/pure/ChebyshevCompositeWpTheory.lean) |
| 2026-12-15 | `erdos-364` | 063 | [Unconditional Closures of the $(37,1)$, $(61,1)$, and $(157,1)$ Endpoint Branches via Class-Number-2 Descent](erdos-364/notes/063.md) | [B37B61B157Unconditional.lean](erdos-364/lean/pure/B37B61B157Unconditional.lean) |
| 2026-12-15 | `erdos-364` | 062 | [Unified Infinite-Family Closure Criterion for Endpoint $(b, 1)$ and Unconditional Closures of $(17, 1)$, $(37, 1)$, $(61, 1)$](erdos-364/notes/062.md) | [B1InfiniteFamily.lean](erdos-364/lean/pure/B1InfiniteFamily.lean) |
| 2026-12-15 | `erdos-364` | 061 | [A Uniform Prime-Factor Law and Cube-Kernel Locks for the Prime-Index Chebyshev Quotient $W_p(y)$](erdos-364/notes/061.md) | [ChebyshevWpPrimeLaw.lean](erdos-364/lean/pure/ChebyshevWpPrimeLaw.lean) |
| 2026-12-15 | `erdos-364` | 060 | [Generalized Class-Number-2 Quadratic Descent Engine and Unconditional Closure of Four $b = 29$ Endpoint Branches ($(29,3),(29,9),(29,19),(29,21)$)](erdos-364/notes/060.md) | [B29DescentBranches.lean](erdos-364/lean/pure/B29DescentBranches.lean) |
| 2026-12-15 | `erdos-364` | 059 | [Unconditional Complete Solution of the $(b, s) = (5, 1)$ Endpoint Branch ($125 t^2 \neq a^3 + 2$) via Pure-Integer $\mathbb{Z}[\sqrt{10}]$ Class-Number-2 Descent](erdos-364/notes/059.md) | [B5S1Unconditional.lean](erdos-364/lean/pure/B5S1Unconditional.lean) |
| 2026-12-14 | `erdos-364` | 058 | [Alternate Conditional Route: $\mathbb{Z}[\sqrt{10}]$ Descent for $125t^2 = a^3 + 2$ with Unconditional Mod-9 Obstruction](erdos-364/notes/058.md) | [B5S1Alternate.lean](erdos-364/lean/pure/B5S1Alternate.lean) |


## Conditional Proof Interfaces (`erdos-364/if/`)

Strictly separated from the 100% unconditional entries `001`–`067`, [`erdos-364/if/`](erdos-364/if/README.md) hosts **11 zero-dependency pure Lean 4.36.0 modules**: two external bridge tracks — MIT-verified **Alpöge–Anonymous–Claude** published statements (Directions I & J; only `AbcInequalityRationals` and `ExtendedRiemannHypothesis` are FC-bridged) and unreviewed `openai/math` hypotheses (Core + Directions A–H) — plus a standalone explicit small-constant `abc` calibration interface (Direction K; neither MIT-verified nor `openai/math`):

| Track | Scope | Status | Module |
|---|---|---|---|
| Core | Explicit cutoff `(x+1)^2 < N`, finiteness, search-closing bridge, and 3-term AP gap bound | Verified | [ConditionalP364FromEffectiveABC.lean](erdos-364/if/ConditionalP364FromEffectiveABC.lean) |
| **Direction A** | Decidability, complete solution list `allTriplesBelow N`, and `CubePairSolution` discriminant/coordinate bounds (`oaiThreshold 1 3`) | Verified | [P364DecidabilityFromOAI.lean](erdos-364/if/P364DecidabilityFromOAI.lean) |
| **Direction B** | Uniform $k \ge 3$ Chebyshev-Pell middle-term bounds (`y^(6k-16) ≤ C^2 * 16^8`) via `sharp_higher_abc` | Verified | [P364ChebyshevIndexBoundFromOAI.lean](erdos-364/if/P364ChebyshevIndexBoundFromOAI.lean) |
| **Direction C + F** | Coupled $F_3 / F_5$ and general odd-prime $F_p$ log-general-type Vojta/Bombieri–Lang height bounds & infinite-family exclusion | Verified | [P364BombieriLangCoupledSurface.lean](erdos-364/if/P364BombieriLangCoupledSurface.lean) |
| **Direction D** | `CubePairSolution` extra $1/(ab)$ discriminant savings (`(ab)^2 < C` at critical $\delta = 1/3$, `(ab)^3 X < C` at $\delta = 1/5$) | Verified | [P364EndpointCubePairFromOAI.lean](erdos-364/if/P364EndpointCubePairFromOAI.lean) |
| **Direction E** | Erdős 1976 strong three-point power-gap (`x < (z - x)^(2e)`) & fixed-gap finiteness for all $g \ge 2$ | Verified | [P364StrongPowerGapFromOAI.lean](erdos-364/if/P364StrongPowerGapFromOAI.lean) |
| **Direction G** | `openai/math` four-term exception and Effective Zilber–Pink statement interfaces (`OAI_MinimalFourTermException`, `OAI_EffectiveZilberPink`) with pure-Lean P364 bridge templates | Verified interface | [P364OAIZilberPinkInterface.lean](erdos-364/if/P364OAIZilberPinkInterface.lean) |
| **Direction H** | OAI critical-bound `(ab)^2 < C` + unconditional Entry 030/040/041/043/059/060 sieve closed-loop template; Entry 040, 043, 059 and 060 proofs are embedded, `SieveCoverage2 C` removes the former `Entry040NoMordell` hypothesis, `SieveCoverage3 C` (adding Entry 059) proves `no_powerful_triple_of_coverage3`, and `SieveCoverage4 C` (adding Entry 060) proves `no_powerful_triple_of_coverage4`; both triple loops use the in-file Entry 013 reduction with no `h013` or `Entry040NoMordell` hypothesis | Verified | [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean) |
| **Direction I** | Direct alignment with Alpöge–Anonymous–Claude explicit rational `abc` (`tower 3 (12*n + 90)`, independently verified at [MIT](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) & bridged to Formal Conjectures via `ABCBridge.lean`): `x + 1 < (tower 3 126)^8`, finiteness, formal decidability, `(ab)^2 < (tower 3 114)^3`, and the pure-`Int` Entry 013 forward reduction inside `if/` (`IsPowerfulTriple → CubePairSolution`, `(ab)^2 < (alpogeK 2)^3`) | Verified | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean) |
| **Direction J** | MIT-verified `AbcInequalityFields.Statement` and `MordellPlaneCurves.Statement` (both **not** FC-bridged): degree-2 Fields `abc` → Direction B-style Chebyshev-Pell bounds (`y^(6k-16) ≤ C^2 * 16^8`); `K = ℚ` Mordell heights → explicit height bounds and finite-list finiteness for $W_n(y)=u^2$ (odd $n\ge7$) and $W_n(y)=v^3$ (odd $n\ge5$), **under explicit `MITMordellRationalHeight` and `HasMordellPlaneData` interface hypotheses (not standalone)**; the genus-1 $(1,17)/(1,23)$ curves are explicitly out of Mordell scope | Verified | [P364FromAlpogeMordellAndFields.lean](erdos-364/if/P364FromAlpogeMordellAndFields.lean) |
| **Direction K** | Standalone explicit small-constant `abc` calibration (not MIT-verified, not `openai/math`): `ExplicitAbcAt p q K` gives `K ≤ 56`/`42` at $\varepsilon=1/4$ ⇒ $x+1<10^{14}$/$10^{13}$, `K ≤ 630`/`398` at $\varepsilon=1/5$, `K ≤ 9` at $\varepsilon=1/3$ ⇒ $(ab)^2<729$; `ExplicitAbcAt 1 4 8` and `1 5 7` alone ⇒ no triple; finite-search and `DiscSieveCoverage` templates keep their hypotheses explicit; coverage caveat: 030/041/040/043 do **not** cover $(ab)^2\le900$ (genuine non-powerful-middle solutions `(7,1,617,11427)` and `(3,5,715893,332717)`) | Conditional (small-$K$ `abc` unproved) | [P364ExplicitABCNonexistence.lean](erdos-364/if/P364ExplicitABCNonexistence.lean) |

## Repository Conventions

Each problem folder follows the same layout:

- `README.md` / `README.zh-CN.md` — problem statement, related work, and full entry index
- `notes/` — bilingual research notes (`NNN.md` and `NNN.zh-CN.md`)
- `lean/` — unconditional Lean 4 formalizations, separating Lake/Mathlib projects from zero-dependency standalone `pure/` modules
- `if/` — conditional Lean 4 proof interfaces (Track 1 MIT-verified Alpöge–Claude statements, Track 2 unreviewed `openai/math` hypotheses, and standalone explicit-`abc` calibration; strictly isolated from `lean/`)
- `tools/` — local computational probes and sanity-check scripts (never trusted by Lean kernels)
