# GX’s Mathematics Repository

English · [简体中文](README.zh-CN.md)

## Goal

This repository is an ongoing, machine-checked investigation of [Erdős problem 364](https://www.erdosproblems.com/364): **does there exist a triple of consecutive powerful numbers?** A positive integer is *powerful* if every prime dividing it divides it to at least the second power. Erdős, and independently Mollin and Walsh, conjectured that no such triple exists; the conjecture is still open, and the $abc$ conjecture implies that at most finitely many exist.

Every entry below is a Lean 4 theorem, type-checked against the pinned Mathlib revision with no `sorry`; the axiom footprint of the published statements is `propext`, `Classical.choice` and `Quot.sound`. The entries are partial results toward the conjecture — reductions, normal forms, obstructions and equivalences — and not a proof of it. The repository grows entry by entry; each note records candidate original results, and priority is unverified.

### Related work

A kernel-certified verification of the conjecture below $10^{14}$ is given in [arXiv:2609.25011](https://arxiv.org/abs/2609.25011): Lean 4 theorems with no `sorry` and no trusted external computation, obtained by enumerating odd powerful numbers and eliminating the surviving distance-2 pairs with explicit non-powerfulness witnesses. The two approaches meet in [entry 012](pell-descent/012.md), which formalizes the interface in both directions: a center is a distance-2 pair of powerful numbers whose middle term is powerful, one prime dividing the middle term exactly once kills it, and the normal form of [entry 009](pell-descent/009.md) bounds the discriminant of a center by the center itself. [Entry 013](pell-descent/013.md) goes one step further and packages the problem as a single equation, $b^3t^2=a^3s^2+2$ with a coprime squarefree pair in two residue classes, stating the exact hypothesis a deeper theorem would have to supply: every such solution has a middle term that is not powerful.

A second line of work is public: the ProofMesh task [`L-erdos-p364`](https://proofmesh.goldbach.tech/workbench/L-erdos-p364) decomposes the same problem, and one of its branches studies the negative Pell equation. [Entry 015](pell-descent/015.md) records that lead with its sources, formalizes its reduction to a single coprimality statement about the fundamental solution, reports an independent recomputation, and shows why the statement does not transfer to the positive Pell branch used here.

## Index

| # | Theorem | Topic | Proof |
|---|---|---|---|
| 001 | [Index divisibility in Pell recurrences](pell-index-divisibility/README.md) | Number theory · Powerful numbers | [Lean 4](pell-index-divisibility/PellIndex.lean) |
| 002 | [Pell descent for three consecutive powerful numbers](pell-descent/README.md) | Number theory · Powerful numbers | [Lean 4](pell-descent/PellDescent.lean) |
| 003 | [Descent of a fundamental solution across Pell curves](pell-descent/README.md#theorem-3-descent-of-a-fundamental-solution-across-pell-curves) | Number theory · Powerful numbers | [Lean 4 · crossCube](pell-descent/PellDescent.lean#L540-L571) |
| 004 | [Local obstructions and a bounded-height lifting theorem for powerful triples](pell-descent/004.md) | Number theory · Powerful numbers | [Lean 4 · heightBridge](pell-descent/PellDescent.lean#L891-L911) |
| 005 | [Bounded lattice projections for powerful triples](pell-descent/005.md) | Number theory · Powerful numbers | [Lean 4 · tiltedRoot](pell-descent/PellDescent.lean#L1235-L1290) |
| 006 | [Four-ball contact and energy descent for powerful triples](pell-descent/006.md) | Number theory · Powerful numbers | [Lean 4 · binaryDeltaTwo](pell-descent/PellDescent.lean#L1757-L1764) |
| 007 | [Discriminant divisibility of the second Pell coordinate](pell-descent/007.md) | Number theory · Powerful numbers | [Lean 4 · squarefreeDiscDividesY](pell-descent/PellDescent.lean#L1997-L2061) |
| 008 | [The extremal set of the energy functional](pell-descent/008.md) | Number theory · Powerful numbers | [Lean 4 · energyTwo](pell-descent/PellDescent.lean#L2244-L2255) |
| 009 | [The contact normal form without minimality](pell-descent/009.md) | Number theory · Powerful numbers | [Lean 4 · contactNormalForm](pell-descent/PellDescent.lean#L2359-L2370) |
| 010 | [The contact triple lies on the Pell orbit](pell-descent/010.md) | Number theory · Powerful numbers | [Lean 4 · contactOrbit](pell-descent/PellDescent.lean#L2423-L2466) |
| 011 | [The spectrum of the energy functional](pell-descent/011.md) | Number theory · Powerful numbers | [Lean 4 · energySpectrum](pell-descent/PellDescent.lean#L2540-L2565) |
| 012 | [Interfacing with a certified finite search](pell-descent/012.md) | Number theory · Powerful numbers | [Lean 4 · contactSearchSpace](pell-descent/PellDescent.lean#L2683-L2693) |
| 013 | [Reduction to the endpoint equation](pell-descent/013.md) | Number theory · Powerful numbers | [Lean 4 · triple_iff_cubePairMiddle](pell-descent/PellDescent.lean#L2738-L2775) |
| 014 | [The defect operator: positivity is the conjecture](pell-descent/014.md) | Number theory · Powerful numbers | [Lean 4 · defectOperator_pos_iff](pell-descent/PellDescent.lean#L2834-L2888) |
| 015 | [The negative Pell descent leaf reduces to one coprimality statement](pell-descent/015.md) | Number theory · Powerful numbers | [Lean 4 · negPellDescent_iff_fundamental_coprime](pell-descent/PellDescent.lean#L3001-L3004) |
| 016 | [Odd Chebyshev-Pell factorizations, middle-term congruences, and genus obstructions](pell-descent/016.md) | Number theory · Powerful numbers | [Lean 4 · pell_odd_endpoint_squares](pell-descent/ChebyshevGenus.lean) |
| 017 | [Universal middle-term non-square law and endpoint-factor congruences](pell-descent/017.md) | Number theory · Powerful numbers | [Lean 4 · chebW_mod_eight_not_square](pell-descent/ChebyshevTier1.lean) |
| 018 | [Exact prime-valuation transfer on the middle quotient and mod-3 genus elimination](pell-descent/018.md) | Number theory · Powerful numbers | [Lean 4 · chebW_exact_div](pell-descent/ChebyshevValuation.lean) |
| 019 | [Quadratic middle-term descent and $\mathbb{Z}[\sqrt{2}]$ parity lock for $b = 1$](pell-descent/019.md) | Number theory · Powerful numbers | [Lean 4 · squareUpper_middle_dichotomy](pell-descent/SquareUpperSplit.lean) |
| 020 | [$\mathbb{Z}[\sqrt{2}]$ coupling with $t \pm 1$, even-imaginary mod-8 lock, and $b = 1$ to $4\times 10^{20}$](pell-descent/020.md) | Number theory · Powerful numbers | [Lean 4 · zsqrt2_t_mod8_of_even_im](pell-descent/ZSqrt2Coupling.lean) |
| 021 | [Complete unified mod-8 dichotomy law for $t + \sqrt{2} = \alpha^3 \beta^2$](pell-descent/021.md) | Number theory · Powerful numbers | [Lean 4 · zsqrt2_unified_dichotomy](pell-descent/ZSqrt2UnifiedMod8.lean) |
| 022 | [Pure Lean 4 kernel-certified bound for the $b = 1$ branch up to $X \le 10^{13}$](pell-descent/022.md) | Number theory · Powerful numbers | [Lean 4 · no_b1_triple_up_to_1e13](pell-descent/CertifiedB1.lean) |
| 023 | [End-to-end bridge from `CubePairSolution` to genus obstructions and the $10^{13}$ $b = 1$ certification](pell-descent/023.md) | Number theory · Powerful numbers | [Lean 4 · cubePair_b1_no_middle_up_to_1e13](pell-descent/CertifiedB1.lean#L1063-L1088) |
