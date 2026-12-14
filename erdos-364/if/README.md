# Conditional Proof Interfaces (`if/`) — Building on OpenAI Effective `abc` & Sharp Higher `abc`

English · [简体中文](README.zh-CN.md) · [Erdős 364 Index](../README.md)

> [!IMPORTANT]
> **Conditional Status.** Unlike the 100% unconditional entries `001`–`040` in `../lean/`, every main theorem in this `if/` directory is **explicitly conditional** on external hypotheses matching `openai/math` (`OAI.NumberTheory.ABC.Effective.Main` and `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`, December 2026, unreviewed). This directory does **not** claim an unconditional proof of Erdős Problem #364, and does **not** claim that OpenAI's symbolic cutoff `oaiThreshold 1 3` (a 4-story exponential tower) is practically enumerable.

## Modules (Zero-Dependency Pure Lean 4.36.0)

| Module | Direction | Upstream OAI Interface | Core Machine-Checked Results |
|---|---|---|---|
| [`ConditionalP364FromEffectiveABC.lean`](ConditionalP364FromEffectiveABC.lean) | Core Cutoff & Search Bridge | `OAI.NumberTheory.ABC.Effective` (`strict_cutoff (1/3)`, `explicit_abc_bound`) | [`p364_strict_cutoff_bound`](ConditionalP364FromEffectiveABC.lean#L631) (`(x+1)^2 < N`), [`p364_explicit_abc_bound`](ConditionalP364FromEffectiveABC.lean#L659), [`p364_finiteness_from_openai_abc`](ConditionalP364FromEffectiveABC.lean#L706), [`p364_complete_nonexistence_from_cutoff_and_search`](ConditionalP364FromEffectiveABC.lean#L716), [`p364_arith_prog_gap_bound`](ConditionalP364FromEffectiveABC.lean#L726) |
| [`P364DecidabilityFromOAI.lean`](P364DecidabilityFromOAI.lean) | **Direction A**: Decidability, Complete Solution List & `CubePairSolution` Bounds | `OAI.NumberTheory.ABC.Effective.threshold 1 3` ([`oaiThreshold`](P364DecidabilityFromOAI.lean#L43-L48)) | [`p364_decidable_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L840-L848), [`p364_decidable_prop_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L853-L858), [`p364_complete_solution_list_from_openai_cutoff`](P364DecidabilityFromOAI.lean#L863-L873), [`p364_cubePair_disc_and_coords_bounded`](P364DecidabilityFromOAI.lean#L909-L956) (`a^3 < N`, `b^3 < N`, `(ab)^3 < N^2`, `s^2 < N`, `t^2 < N`), [`p364_oai_threshold_instantiation`](P364DecidabilityFromOAI.lean#L961-L977) |
| [`P364ChebyshevIndexBoundFromOAI.lean`](P364ChebyshevIndexBoundFromOAI.lean) | **Direction B**: Uniform Chebyshev-Pell Index & Base Bounds ($k \ge 3$) | `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` ($n=2, P=1, F=\mathbb{Q}, E=\mathbb{Q}(\sqrt{d}), b=2$) | [`powerful_chebT_general_bound`](P364ChebyshevIndexBoundFromOAI.lean#L659-L706), [`powerful_chebT_ge3_explicit_bound`](P364ChebyshevIndexBoundFromOAI.lean#L712-L721) (`y^(6k-16) ≤ C^2 * 16^8` at $\varepsilon = 1/7$), [`powerful_chebT_ge3_base_and_index_bounds`](P364ChebyshevIndexBoundFromOAI.lean#L729-L755) (`y ≤ C * 65536`, `d ≤ (C * 65536)^2`, `2^(6k-16) ≤ C^2 * 16^8`), [`p364_triple_chebT_ge3_bounded`](P364ChebyshevIndexBoundFromOAI.lean#L762-L768) |

### Highlight of Direction B (`P364ChebyshevIndexBoundFromOAI.lean`)
Applying OAI's `sharp_higher_abc` ($n = 2, P = 1$, varying quadratic field $E = \mathbb{Q}(\sqrt{d})$ with ramification charge $\le \frac{1}{2}\log(4d)$) to the Pell-unit zero-sum triple $\eta^k + \eta^{-k} - 2 T_k(y) = 0$ at $\varepsilon = 1/7$ proves that **even without using the endpoints $T_k(y) \pm 1$**, powerfulness of the middle term $T_k(y)$ alone forces
$$y^{6k - 16} \le C^2 \cdot 16^8 \qquad (\forall k \ge 3).$$
This uniformly bounds the base $y$, the varying discriminant $d \le y^2$, and the Chebyshev index $k$ simultaneously for all $k \ge 3$ — explaining why [entry 032](../notes/032.md)'s infinite family of powerful $W_3(y) = 4y^2 - 3$ cannot have $y$ powerful simultaneously for large $y$, and isolating $k = 1$ as the sole index unconstrained by $T_k$ alone.

---

## Roadmap — Direction C (Scheduled Next)

- **Direction C: Strong Bombieri–Lang & Effective Zilber–Pink on Coupled Endpoint + $W_3 / W_5$ General-Type Surfaces**
  - In [entry 032](../notes/032.md), we proved unconditionally that the isolated degree-3 middle-term factor $W_3(y) = 4y^2 - 3$ is powerful for infinitely many even $y$ (because the single-factor locus has low geometric genus).
  - Coupling $W_3(y)$ (or $W_5(y)$) with the endpoint equation $b^3 t^2 = a^3 s^2 + 2$ and [entry 037](../notes/037.md)'s coupled divisor-lattice constraints lifts the solution locus to a log-general-type variety / mixed Shimura intersection.
  - **Planned formalization**: interface OAI's `TruncatedVojta.lean` (strong Bombieri–Lang / finite integral sections outside the geometric exceptional locus) and `Effective Zilber–Pink` to classify and exclude non-degenerate infinite parametric families on the coupled endpoint + middle-term surface, complementing Direction B's $k \ge 3$ bound and our unconditional small-index Thue engine ([entries 031, 035, 038, 039, 040](../README.md)).

---

## Verification

All three modules in `erdos-364/if/` compile locally with Lean 4.36.0 with exit code `0`, zero warnings, zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
