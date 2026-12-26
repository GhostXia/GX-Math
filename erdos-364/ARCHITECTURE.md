# Erdős Problem 364 — Machine-Checked System Architecture (Entries 001–072 + 12 `if/` Modules)

English · [简体中文](ARCHITECTURE.zh-CN.md) · [Erdős 364 Index](README.md) · [Repository Root](../README.md)

This document organizes all **72 unconditional Lean 4 entries** (`001`–`072`) and **12 conditional interface modules** (`if/`) into one coherent three-pillar mathematical architecture, showing every closed chain and the exact three minimal open gaps remaining for [Erdős Problem 364](https://www.erdosproblems.com/364).

## Global Architecture Map

```mermaid
flowchart TD
    Q["Erdős #364: No 3 consecutive powerful numbers (n-1, n, n+1)"]

    subgraph PA["Pillar A · Unconditional Algebraic Descent & Two-Lattice Engine (001–015, 022, 030, 040–043, 048, 059–063, 065, 067, 069–072)"]
        A1["Normal Form & Parity (001–013, 048)\nCubePairSolution: b^3 t^2 = a^3 s^2 + 2, b ≡ 1, 5 (mod 8)"]
        A2["Unbounded Sieves (030, 041)\n93 genus pairs + 338 local pairs eliminated"]
        A3["Endpoint Closures & Cube-Scaling (040, 043, 059–063, 065, 067, 069, 071)\n1 ≤ b, s ≤ 30 reduced to 19 open pairs; infinite (b, s_0 k^3) families"]
        A4["Class-Number-Independent Two-Lattice Master Theorem (070–072)\nCube-normal n = b^3 r^2 + Lemmas 16.2/16.3 + Prop 16.1 finite-search completeness\nPure-kernel certification n ≤ 2047 (steps 1 & 2); b = 1 to 10^13 (022)"]
        A1 --> A2 --> A3
        A1 --> A4
    end

    subgraph PB["Pillar B · Unconditional Chebyshev-Pell Orbit Barriers (016–018, 024, 031–039, 042, 044–046, 052, 056–057, 061, 064, 066, 068)"]
        B1["Small-Degree Exclusions (024, 031, 038–039, 045)\nW_3 and W_5/Q_5 never cubes; odd W_n non-square for 3 ≤ n ≤ 33 (046, 052, 057)"]
        B2["Uniform Prime & Composite Laws (061, 064, 066)\nq ≡ ±1 (mod 4p), prime-power tower coupling, infinite composite square barrier"]
        B3["Modulo-p^2 Rigidity (068)\nT_p(x + pk) ≡ T_p(x) (mod p^2), non-Wieferich Pell orbits, split-lift lower bound"]
        B1 --> B2 --> B3
    end

    subgraph PC["Pillar C · Strictly Isolated Conditional Interfaces (if/, 12 Modules)"]
        C1["Track 1 · MIT 41/41 (Directions I & J)\nRational abc (tower 3 126, FC-bridged) · Fields abc · Mordell · Siegel (g=1) · Superelliptic"]
        C2["Track 2 · openai/math (Core, A–G, L)\nCutoffs, Vojta, Zilber-Pink, Family 385 EMW (61 pairs kernel-killed)"]
        C3["Direction H · SieveCoverage6 is equivalent to bounded exclusion"]
        CK["Stage 2C · Direction K calibration\nNitaj counterexample refutes the listed small global abc constants"]
    end

    G["Three Minimal Open Gaps\n1. Effective analytic height bound (e.g. Section 15 hypergeometric Padé)\n2. Remaining 19 small endpoints (incl. genus-1 (1,17), (1,23))\n3. Uniform powerfulness exclusion for W_p(y) when p does not divide y"]

    Q --> PA
    Q --> PB
    PA --> C3
    C1 --> C3
    C2 --> C3
    PA -.-> G
    PB -.-> G
    C3 -.-> G
```

## The Three Pillars

### Pillar A — Unconditional Algebraic Descent, Endpoint Classification & Two-Lattice Master Engine

| Layer | Entries | Key Master Anchors | What Is Closed |
|---|---|---|---|
| **Normal Form** | `001`–`015`, `048` | [`triple_iff_cubePairMiddle`](lean/pell-descent/PellDescent.lean#L2738-L2775), [`no_forcedResidue_of_b_eq_three`](lean/pure/B3Sqrt6Descent.lean#L283) | Exact equivalence with $b^3 t^2 = a^3 s^2 + 2$, $b \equiv 1, 5 \pmod 8$. |
| **Unbounded Sieves** | `030`, `041` | [`small_kernel_batch_338`](lean/pure/SmallKernelLocalSieve.lean#L609) | 93 genus-obstructed pairs ($ab \le 1000$) + 338 local pairs ($1 \le b, s \le 30$) eliminated with no height bound. |
| **Endpoint Closures & Cube-Scaling** | `040`, `043`, `059`–`063`, `065`, `067`, `069`, `071` | [`legal_small_endpoint_mem_openKernelsLe30`](lean/pure/SmallEndpointsLe30Complete.lean#L9238), [`endpoint_cube_scaling`](lean/pure/TwoLatticeProp16Bridge.lean#L880) | Unconditional closures of $(1,1)$, $(1,7)$, $(5,1)$, $(17,1)$, $(37,1)$, $(61,1)$, $(157,1)$, $(337,1)$, $(29,3/9/19/21)$, $(101,3)$, plus infinite cube-scaling $(b, s_0 k^3)$ closing $(5,27)$ and $(17,27)$ (**19 open pairs** left in $1 \le b, s \le 30$). |
| **Two-Lattice Master Engine** | `070`, `071`, `072` | [`powerful_triple_two_lattice_finite_search_master`](lean/pure/TwoLatticeMasterTheorem.lean#L4825), [`two_lattice_factorization`](lean/pure/TwoLatticeIdealDescent.lean#L3594), [`step2_I_Jbar2_iff_even_norm`](lean/pure/TwoLatticeIdealDescent.lean#L1426) | Class-number-independent end-to-end reduction from Step-1/Step-2 powerful triples ($n \le X$) to cube-normal $t^2 s^3 = d a^6 (d + \sigma b r \omega)$ and computable finite lists `allReducedQuadParams` & `shortQElems`; plus pure-kernel certification $n \le 2047$ (`071`) and $b = 1$ to $10^{13}$ (`022`). |

### Pillar B — Unconditional Chebyshev–Pell Orbit Barriers

| Layer | Entries | Key Master Anchors | What Is Closed |
|---|---|---|---|
| **Unified Barrier Synthesis** | `024`, `031`, `038`–`039`, `045`, `046`, `052`, `056`, `057`, `061`, `064`, `066` | [`chebW_square_barrier_infinite`](lean/pure/ChebyshevBarrierUnified.lean#L13317), [`chebT_prime_power_tower_strong_barrier`](lean/pure/ChebyshevBarrierUnified.lean#L13696), [`T5_cofactor_no_cube`](lean/pure/W5EndToEnd.lean#L4166) | Complete $W_3/W_5$ cube exclusions, odd $W_n$ non-square for $3 \le n \le 33$, infinite composite square barrier, uniform $W_p$ prime-factor law $q \equiv \pm 1 \pmod{4p}$, and prime-power tower strong-power coupling. |
| **Mod-$p^2$ Rigidity** | `068` | [`chebT_shift_mod_sq`](lean/pure/ChebyshevFrobeniusNonWieferich.lean#L2469), [`p364_split_lift_classes_unified`](lean/pure/ChebyshevFrobeniusNonWieferich.lean#L3857) | Chebyshev–Frobenius mod-$p^2$ rigidity, non-Wieferich Pell-orbit bounds along $n = p \pm 1$, and split-lift class lower bound. |

### Pillar C — Conditional Proof Interfaces (`if/`, 12 Modules, Strictly Isolated)

- **Track 1 (MIT 41/41, Directions I & J)**: [`P364FromAlpogeClaudeABC.lean`](if/P364FromAlpogeClaudeABC.lean) (`AbcInequalityRationals`, FC-bridged) and [`P364FromAlpogeMordellAndFields.lean`](if/P364FromAlpogeMordellAndFields.lean) (`AbcInequalityFields`, `MordellPlaneCurves`, and `EffectiveMordellSharp` `Siegel` + `Superelliptic` — none FC-bridged; bounds remain far beyond physical compute).
- **Track 2 (`openai/math`, Core + A–G, L)**: Analytic cutoffs, Vojta/Bombieri–Lang, Zilber–Pink, and Direction L [`P364FromOpenAIEMW.lean`](if/P364FromOpenAIEMW.lean) (unconditional pure-`Nat` Lucas–Pratt kernel elimination of all 46 step-1 and 15 step-2 pairs).
- **Direction H.** `SieveCoverage6 C` is equivalent to excluding all instances of `CubePairData` with `PowerfulMiddle` and $(ab)^2<C$. The eight exclusion lemmas are proved. Coverage in this range still requires a separate proof. [`sieveCoverage6_iff_bounded_exclusion`](if/P364SieveClosureBridge.lean#L11847)
- **Direction K.** Global `ExplicitAbcAt 1 q K` is false for $K\le131,1134,4129$ at $q=3,4,5$ respectively. The listed small-constant implications are vacuous. [`not_explicitAbcAt_one_third`](if/P364ExplicitABCNonexistence.lean#L2778)

## Exact Three Minimal Open Gaps

1. **Analytic Height Bound**: An unconditional effective bound (e.g., hypergeometric Padé approximation as in EMW Section 15) small enough to meet a certified finite search; MIT's `tower 3 126` / `tower 3 422` are far beyond physical compute.
2. **Remaining 19 Small Endpoints ($1 \le b, s \le 30$)**: All 19 survive local congruence sieves (verified up to mod 37 in Entry 071's exploratory probe) and require cubic-Thue solvers (starting with class-number-1 $A_{23}$) or Mordell-curve 2-descent rank-0 certification.
3. **Chebyshev $p \nmid y$ Strong-Power Classification**: Deciding whether $W_p(y)$ can be powerful for odd primes $p \ge 7$ when $p \nmid y$.
