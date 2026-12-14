# Erdős Problem 364 — Three Consecutive Powerful Numbers

English · [简体中文](README.zh-CN.md) · [Repository Index](../README.md)

## Goal

This directory contains an ongoing, machine-checked investigation of [Erdős problem 364](https://www.erdosproblems.com/364): **does there exist a triple of consecutive powerful numbers?** A positive integer is *powerful* if every prime dividing it divides it to at least the second power. Erdős, and independently Mollin and Walsh, conjectured that no such triple exists; the conjecture is still open, and the $abc$ conjecture implies that at most finitely many exist.

Every entry below is a Lean 4 theorem with no `sorry` and standard axiom footprint (`propext`, `Classical.choice`, `Quot.sound`):
- Entries **001–015** live in Lake projects pinned to Mathlib under [`lean/pell-index-divisibility/`](lean/pell-index-divisibility/README.md) and [`lean/pell-descent/`](lean/pell-descent/README.md).
- Entries **016–059** live under [`lean/pure/`](lean/pure/) as zero-dependency pure Lean 4.36.0 modules that type-check directly via `lean <file>.lean` without Mathlib.

The entries are partial results toward the conjecture — reductions, normal forms, obstructions, and certified bounds — and not a proof of it. Each note records candidate original results, and priority is unverified.

## Directory Layout

- `notes/` — bilingual notes (`004`–`059`)
- `lean/pell-index-divisibility/` — Lake/Mathlib project for entry `001`
- `lean/pell-descent/` — Lake/Mathlib project for entries `002`–`015`
- `lean/pure/` — standalone zero-dependency Lean 4.36.0 files for entries `016`–`059`
- `if/` — conditional Lean 4.36.0 proof interfaces assuming external effective `abc` ([`if/README.md`](if/README.md); strictly separated from unconditional entries `001`–`059`)
- `tools/` — Python exploratory probes and cross-check scripts

### Related work

A kernel-certified verification of the conjecture below $10^{14}$ is given in [arXiv:2609.25011](https://arxiv.org/abs/2609.25011): Lean 4 theorems with no `sorry` and no trusted external computation, obtained by enumerating odd powerful numbers and eliminating the surviving distance-2 pairs with explicit non-powerfulness witnesses. The two approaches meet in [entry 012](notes/012.md), which formalizes the interface in both directions: a center is a distance-2 pair of powerful numbers whose middle term is powerful, one prime dividing the middle term exactly once kills it, and the normal form of [entry 009](notes/009.md) bounds the discriminant of a center by the center itself. [Entry 013](notes/013.md) goes one step further and packages the problem as a single equation, $b^3t^2=a^3s^2+2$ with a coprime squarefree pair in two residue classes, stating the exact hypothesis a deeper theorem would have to supply: every such solution has a middle term that is not powerful.

A second line of work is public: the ProofMesh task [`L-erdos-p364`](https://proofmesh.goldbach.tech/workbench/L-erdos-p364) decomposes the same problem, and one of its branches studies the negative Pell equation. [Entry 015](notes/015.md) records that lead with its sources, formalizes its reduction to a single coprimality statement about the fundamental solution, reports an independent recomputation, and shows why the statement does not transfer to the positive Pell branch used here.

A third line, recorded here without independent checking: the repository [`xingmengqaq/erdos-powerful-numbers`](https://github.com/xingmengqaq/erdos-powerful-numbers) states a Lean 4 proof of Erdős's 1976 power-gap conjecture (`erdos_364.variants.strong` in Formal Conjectures): there is an absolute $c > 0$ such that any three positive powerful integers $x < y < z$ satisfy $z - x > x^c$. Taking $z - x = 2$ gives $x^c < 2$, so if that proof holds, consecutive powerful triples are finite unconditionally, without assuming $abc$. The proof depends on upstream joint-radical and effective $abc$-type bounds from `openai/math` (about 750 modules), which we have not built or audited. It gives no usable value of $c$, so it does not decide whether a triple exists and does not replace the structural reductions below.

## Index

| # | Theorem | Topic | Proof |
|---|---|---|---|
| 001 | [Index divisibility in Pell recurrences](lean/pell-index-divisibility/README.md) | Number theory · Powerful numbers | [Lean 4](lean/pell-index-divisibility/PellIndex.lean) |
| 002 | [Pell descent for three consecutive powerful numbers](lean/pell-descent/README.md) | Number theory · Powerful numbers | [Lean 4](lean/pell-descent/PellDescent.lean) |
| 003 | [Descent of a fundamental solution across Pell curves](lean/pell-descent/README.md#theorem-3-descent-of-a-fundamental-solution-across-pell-curves) | Number theory · Powerful numbers | [Lean 4 · crossCube](lean/pell-descent/PellDescent.lean#L540-L571) |
| 004 | [Local obstructions and a bounded-height lifting theorem for powerful triples](notes/004.md) | Number theory · Powerful numbers | [Lean 4 · heightBridge](lean/pell-descent/PellDescent.lean#L891-L911) |
| 005 | [Bounded lattice projections for powerful triples](notes/005.md) | Number theory · Powerful numbers | [Lean 4 · tiltedRoot](lean/pell-descent/PellDescent.lean#L1235-L1290) |
| 006 | [Four-ball contact and energy descent for powerful triples](notes/006.md) | Number theory · Powerful numbers | [Lean 4 · binaryDeltaTwo](lean/pell-descent/PellDescent.lean#L1757-L1764) |
| 007 | [Discriminant divisibility of the second Pell coordinate](notes/007.md) | Number theory · Powerful numbers | [Lean 4 · squarefreeDiscDividesY](lean/pell-descent/PellDescent.lean#L1997-L2061) |
| 008 | [The extremal set of the energy functional](notes/008.md) | Number theory · Powerful numbers | [Lean 4 · energyTwo](lean/pell-descent/PellDescent.lean#L2244-L2255) |
| 009 | [The contact normal form without minimality](notes/009.md) | Number theory · Powerful numbers | [Lean 4 · contactNormalForm](lean/pell-descent/PellDescent.lean#L2359-L2370) |
| 010 | [The contact triple lies on the Pell orbit](notes/010.md) | Number theory · Powerful numbers | [Lean 4 · contactOrbit](lean/pell-descent/PellDescent.lean#L2423-L2466) |
| 011 | [The spectrum of the energy functional](notes/011.md) | Number theory · Powerful numbers | [Lean 4 · energySpectrum](lean/pell-descent/PellDescent.lean#L2540-L2565) |
| 012 | [Interfacing with a certified finite search](notes/012.md) | Number theory · Powerful numbers | [Lean 4 · contactSearchSpace](lean/pell-descent/PellDescent.lean#L2683-L2693) |
| 013 | [Reduction to the endpoint equation](notes/013.md) | Number theory · Powerful numbers | [Lean 4 · triple_iff_cubePairMiddle](lean/pell-descent/PellDescent.lean#L2738-L2775) |
| 014 | [The defect operator: positivity is the conjecture](notes/014.md) | Number theory · Powerful numbers | [Lean 4 · defectOperator_pos_iff](lean/pell-descent/PellDescent.lean#L2834-L2888) |
| 015 | [The negative Pell descent leaf reduces to one coprimality statement](notes/015.md) | Number theory · Powerful numbers | [Lean 4 · negPellDescent_iff_fundamental_coprime](lean/pell-descent/PellDescent.lean#L3001-L3004) |
| 016 | [Odd Chebyshev-Pell factorizations, middle-term congruences, and genus obstructions](notes/016.md) | Number theory · Powerful numbers | [Lean 4 · pell_odd_endpoint_squares](lean/pure/ChebyshevGenus.lean) |
| 017 | [Universal middle-term non-square law and endpoint-factor congruences](notes/017.md) | Number theory · Powerful numbers | [Lean 4 · chebW_mod_eight_not_square](lean/pure/ChebyshevTier1.lean) |
| 018 | [Exact prime-valuation transfer on the middle quotient and mod-3 genus elimination](notes/018.md) | Number theory · Powerful numbers | [Lean 4 · chebW_exact_div](lean/pure/ChebyshevValuation.lean) |
| 019 | [Quadratic middle-term descent and $\mathbb{Z}[\sqrt{2}]$ parity lock for $b = 1$](notes/019.md) | Number theory · Powerful numbers | [Lean 4 · squareUpper_middle_dichotomy](lean/pure/SquareUpperSplit.lean) |
| 020 | [$\mathbb{Z}[\sqrt{2}]$ coupling with $t \pm 1$, even-imaginary mod-8 lock, and $b = 1$ to $4\times 10^{20}$](notes/020.md) | Number theory · Powerful numbers | [Lean 4 · zsqrt2_t_mod8_of_even_im](lean/pure/ZSqrt2Coupling.lean) |
| 021 | [Complete unified mod-8 dichotomy law for $t + \sqrt{2} = \alpha^3 \beta^2$](notes/021.md) | Number theory · Powerful numbers | [Lean 4 · zsqrt2_unified_dichotomy](lean/pure/ZSqrt2UnifiedMod8.lean) |
| 022 | [Pure Lean 4 kernel-certified bound for the $b = 1$ branch up to $X \le 10^{13}$](notes/022.md) | Number theory · Powerful numbers | [Lean 4 · no_b1_triple_up_to_1e13](lean/pure/CertifiedB1.lean) |
| 023 | [End-to-end bridge from `CubePairSolution` to genus obstructions and the $10^{13}$ $b = 1$ certification](notes/023.md) | Number theory · Powerful numbers | [Lean 4 · cubePair_b1_no_middle_up_to_1e13](lean/pure/CertifiedB1.lean#L1063-L1088) |
| 024 | [Second supplement to quadratic reciprocity, cubic exclusion for $W_3(a_0) = 4a_0^2 - 3$, and Chebyshev composition](notes/024.md) | Number theory · Powerful numbers | [Lean 4 · four_sq_ne_cube_add_three](lean/pure/ChebyshevCubicExclusion.lean) |
| 025 | [$\mathbb{Z}[\sqrt{2}]$ unit reduction and Norm-2 Pell orbit invariants](notes/025.md) | Number theory · Powerful numbers | [Lean 4 · zsqrt2_unit_reduce](lean/pure/ZSqrt2UnitReduction.lean) |
| 026 | [Euclidean domain & unconditional $\mathbb{Z}[\sqrt{2}]$ factorization for $b = 1$](notes/026.md) | Number theory · Powerful numbers | [Lean 4 · zsqrt2_b1_unconditional_factorization](lean/pure/ZSqrt2UFD.lean) |
| 027 | [General odd-index prime propagation & exact 2-adic rigidity on Pell-Chebyshev orbits](notes/027.md) | Number theory · Powerful numbers | [Lean 4 · chebT_powerful_prime_propagation](lean/pure/ChebyshevPrimePropagation.lean) |
| 028 | [Norm-2 Pell orbit to Chebyshev bridge & unbounded forced index divisibility ($a = 7, 23, 47$)](notes/028.md) | Number theory · Powerful numbers | [Lean 4 · a7_b1_forced_index_divisibility](lean/pure/Norm2ChebyshevBridge.lean) |
| 029 | [Complete Euler-Legendre genus obstructions for $b^3 t^2 = a^3 s^2 + 2$ & composite $d = pq$ elimination](notes/029.md) | Number theory · Powerful numbers | [Lean 4 · cubePair_pq_composite_elim](lean/pure/CompositeLegendreObstruction.lean) |
| 030 | [Unified computable genus sieve & unbounded kernel-certified elimination of 93 pairs ($d = ab \le 1000$)](notes/030.md) | Number theory · Powerful numbers | [Lean 4 · certified_93_genus_eliminations](lean/pure/UnifiedGenusSieve.lean) |
| 031 | [Euclidean domain $\mathbb{Z}[\sqrt{3}]$ & complete cubic exclusion $4x^2 \neq 3y^3 + 3$](notes/031.md) | Number theory · Powerful numbers | [Lean 4 · four_sq_ne_three_cube_add_three](lean/pure/ChebyshevCubicComplete.lean) |
| 032 | [Structural classification, sharp cube-kernel bounds ($v \ge 13, 23$), and infinite-family obstruction for powerful $W_3(y) = 4y^2 - 3$](notes/032.md) | Number theory · Powerful numbers | [Lean 4 · W3_even_powerful_infinitely_many](lean/pure/ChebyshevW3PowerfulStructure.lean) |
| 033 | [Degree-5 Chebyshev quotient $W_5(y)$, Quadratic Reciprocity for $5$, and cube-kernel bound $v \ge 29$](notes/033.md) | Number theory · Powerful numbers | [Lean 4 · W5_even_cube_kernel_ge_29](lean/pure/ChebyshevW5Structure.lean) |
| 034 | [Universal odd-prime Chebyshev powerful splitting & composite index step-down](notes/034.md) | Number theory · Powerful numbers | [Lean 4 · powerful_chebT_composite_step_down](lean/pure/ChebyshevOddPrimeSplitting.lean) |
| 035 | [Euclidean domain $\mathbb{Z}[\phi]$ & exact cubic Thue reduction for $W_5(y) = v^3$](notes/035.md) | Number theory · Powerful numbers | [Lean 4 · W5_cube_implies_thue](lean/pure/ZPhiW5CubicReduction.lean) |
| 036 | [Divisor-lattice & prime-power tower descent for powerful Chebyshev middle terms](notes/036.md) | Number theory · Powerful numbers | [Lean 4 · powerful_chebT_prime_power_tower](lean/pure/ChebyshevPrimeTreeDescent.lean) |
| 037 | [Unified endpoint + middle-term coupled divisor-lattice theorem for powerful triples](notes/037.md) | Number theory · Powerful numbers | [Lean 4 · powerful_triple_divisor_projection](lean/pure/ChebyshevCoupledLattice.lean) |
| 038 | [Complete solution of the $W_5$ cubic Thue equation via pure-integer $\mathbb{Z}[\theta]$ unit descent & Skolem's $3$-adic method](notes/038.md) | Number theory · Powerful numbers | [Lean 4 · thue_W5_all_solutions](lean/pure/W5CubicThueComplete.lean) |
| 039 | [Complete solution of the $5 \mid y$ branch $Q_5(z) = 2000 z^4 - 100 z^2 + 1 = v^3$ via $\mathbb{Z}[\phi]$ UFD & $\mathbb{Z}[\theta]$ Skolem $3$-adic descent](notes/039.md) | Number theory · Powerful numbers | [Lean 4 · Q5_cube_no_nonzero_z](lean/pure/Q5CubicThueComplete.lean) |
| 040 | [Complete solution of Mordell's equation $t^2 - 2 = a^3$ ($b = 1, s = 1$ branch) via $\mathbb{Z}[\sqrt{2}]$ UFD & pure-integer $\mathbb{Z}[\alpha]$ unit descent](notes/040.md) | Number theory · Powerful numbers | [Lean 4 · mordell_t2_sub_2_eq_a3_iff](lean/pure/MordellB1S1Complete.lean) |
| 041 | [Local-obstruction sieve for squarefree kernels of the endpoint equation: 338 certified pairs and the vacuous $(b,s)=(1,3),(3,1),(1,5)$ branches](notes/041.md) | Number theory · Powerful numbers | [Lean 4 · small_kernel_batch_338](lean/pure/SmallKernelLocalSieve.lean#L609) |
| 042 | [Structure of the degree-7 Chebyshev quotient $W_7(y)$: discriminant-7 identity, exact 7-adic valuation, cube-kernel lock and the quadratic-residue precursor](notes/042.md) | Number theory · Powerful numbers | [Lean 4 · W7_discriminant_identity](lean/pure/ChebyshevW7Structure.lean#L101) |
| 043 | [Complete solution of the $(b, s) = (1, 7)$ endpoint branch $t^2 - 2 = 49 a^3$ via $\mathbb{Z}[\sqrt{2}]$ UFD and local obstructions on six cubic Thue forms](notes/043.md) | Number theory · Powerful numbers | [Lean 4 · b1_s7_no_solution](lean/pure/B1S7Complete.lean#L1501) |
| 044 | [Prime-factor law $p \equiv \pm 1 \pmod{28}$ for the degree-7 Chebyshev quotient $W_7(y)$, the Runge square squeeze, and the cube-kernel bound $v \ge 113$ for $\lvert y \rvert \ge 2$](notes/044.md) | Number theory · Powerful numbers | [Lean 4 · W7_prime_factor_mod28](lean/pure/ChebyshevW7PrimeLaw.lean#L1070) |
| 045 | [Single-file end-to-end synthesis of the degree-5 Chebyshev cube branches: the 5-branch cofactor of $T_5(y)$ is never a cube](notes/045.md) | Number theory · Powerful numbers | [Lean 4 · T5_cofactor_no_cube](lean/pure/W5EndToEnd.lean#L4166) |
| 046 | [Runge-type consecutive-square squeezes for odd Chebyshev quotients: $W_3, W_5, W_7, W_9, W_{11}, W_{13}$ are never squares for $\lvert y \rvert \ge 2$](notes/046.md) | Number theory · Powerful numbers | [Lean 4 · chebW13_not_square](lean/pure/ChebyshevOddSquareRunge.lean#L524) |
| 047 | [$\mathbb{Z}[\sqrt{2}]$ descent for the $(b,s)=(1,17)$ and $(1,23)$ endpoint branches: complete reduction to two open cubic Thue equations per branch](notes/047.md) | Number theory · Powerful numbers | [Lean 4 · b1_s17_iff_openThue](lean/pure/B1S17S23Complete.lean#L1883) |
| 048 | [The $(b,s)=(3,5)$ and $(3,23)$ kernel pairs: forced-residue obstruction, an explicit solution, and a conditional $\mathbb{Z}[\sqrt{6}]$ descent to residual cubic Thue equations](notes/048.md) | Number theory · Powerful numbers | [Lean 4 · no_forcedResidue_of_b_eq_three](lean/pure/B3Sqrt6Descent.lean#L283) |
| 049 | [Partial descent for the $(b,s)=(7,11)$ and $(7,25)$ branches over $\mathbb{Z}[\sqrt{14}]$: fixed-prime factorisations, eight local cubic obstructions, and four remaining Thue equations](notes/049.md) | Number theory · Powerful numbers | [Lean 4 · b7_reduction_to_four_thue](lean/pure/B7Sqrt14Descent.lean#L1106) |
| 050 | [General split-prime descent template, and why the whole $b=1$, $7 \mid s$ family cannot be empty](notes/050.md) | Number theory · Powerful numbers | [Lean 4 · seven_family_counterexample](lean/pure/B1SevenDividedFamily.lean#L1298) |
| 051 | [A reusable cubic-ring, norm and Cholesky-certificate template for the pure-integer cubic Thue engine (exploratory)](notes/051.md) | Number theory · Powerful numbers | [Lean 4 · WeightedSos3.nonneg](lean/pure/CubicThueEngine.lean#L266) |
| 052 | [Runge-type square squeezes for higher odd Chebyshev quotients: $W_{15}, W_{17}, W_{19}, W_{21}$ are never squares for $\lvert y \rvert \ge 2$](notes/052.md) | Number theory · Powerful numbers | [Lean 4 · chebW21_not_square](lean/pure/ChebyshevOddSquareGeneral.lean#L438) |
| 053 | [Partial Structural Reduction for the $(b, s) = (1, 17)$ Branch: Self-Contained Descent, Cubic-Ring Norm Identities, and the Two Remaining Thue Equations](notes/053.md) | Number theory · Powerful numbers | [Lean 4 · b1_s17_no_solution_iff_openS17](lean/pure/B1S17Complete.lean#L2021) |
| 054 | [The $(b, s) = (1, 23)$ Branch $t^2 - 2 = 529 a^3$: Self-Contained Descent, Cubic-Field Norm Reformulation, and the Remaining Thue Gap](notes/054.md) | Number theory · Powerful numbers | [Lean 4 · b1_s23_no_solution_iff_openNorm23](lean/pure/B1S23Complete.lean#L2087) |
| 055 | [The $(b, s) = (5, 1)$ Endpoint Branch $125 t^2 = a^3 + 2$: Mordell Transform, Congruences, Explicit $\mathbb{Z}[\sqrt[3]{2}]$ Descent, and the Square-Extraction Gap](notes/055.md) | Number theory · Powerful numbers | [Lean 4 · b5_s1_no_solution_of_squareExtraction](lean/pure/B5S1Complete.lean#L495) |
| 056 | [Composite Odd-Index Reduction for Odd Chebyshev Square Values: Decomposition, gcd Control, and Mod-8/16 Descent](notes/056.md) | Number theory · Powerful numbers | [Lean 4 · chebW_composite_square_structure](lean/pure/ChebyshevCompositeSquareReduction.lean#L513) |
| 057 | [Runge-Type Square Squeezes for Odd Chebyshev Quotients: $W_{23}, W_{25}, W_{27}, W_{29}, W_{31}, W_{33}$ Are Never Squares for $\lvert y \rvert \ge 2$](notes/057.md) | Number theory · Powerful numbers | [Lean 4 · chebW33_not_square](lean/pure/ChebyshevOddSquareGeneral2.lean#L1401) |
| 058 | [Alternate Conditional Route: $\mathbb{Z}[\sqrt{10}]$ Descent for $125t^2 = a^3 + 2$ with Unconditional Mod-9 Obstruction](notes/058.md) | Number theory · Powerful numbers | [Lean 4 · b5_s1_no_solution_of_cubeDescent](lean/pure/B5S1Alternate.lean#L406) |
| 059 | [Unconditional Complete Solution of the $(b, s) = (5, 1)$ Endpoint Branch ($125 t^2 \neq a^3 + 2$) via Pure-Integer $\mathbb{Z}[\sqrt{10}]$ Class-Number-2 Descent](notes/059.md) | Number theory · Powerful numbers | [Lean 4 · b5_s1_no_solution](lean/pure/B5S1Unconditional.lean#L1179) |
