# GX’s Mathematics Repository

English · [简体中文](README.zh-CN.md)

## Goal

This repository is an ongoing, machine-checked investigation of [Erdős problem 364](https://www.erdosproblems.com/364): **does there exist a triple of consecutive powerful numbers?** A positive integer is *powerful* if every prime dividing it divides it to at least the second power. Erdős, and independently Mollin and Walsh, conjectured that no such triple exists; the conjecture is still open, and the $abc$ conjecture implies that at most finitely many exist.

Every entry below is a Lean 4 theorem, type-checked against the pinned Mathlib revision with no `sorry`; the axiom footprint of the published statements is `propext`, `Classical.choice` and `Quot.sound`. The entries are partial results toward the conjecture — reductions, normal forms, obstructions and equivalences — and not a proof of it. The repository grows entry by entry; each note records candidate original results, and priority is unverified.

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
