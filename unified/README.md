# `unified/` · Grand Unification: Prime-Power Valuation Dynamics & Arithmetic Observability

English · [简体中文](README.zh-CN.md) · [Card 1: Exact Dynamics & Valuation Rigidity](UnifiedObservabilityDynamics.lean) · [Cards 2+3: Dual-Error Robust Observability](RobustObservability.lean)

This top-level directory fuses all three independent research lines of `GX-Math` into a single zero-dependency pure Lean 4.36.0 theory:
- [`erdos-364/`](../erdos-364/README.md): powerful numbers (`IsPowerful n`: $\forall p \mid n,\; p^2 \mid n$);
- [`divisor-dynamics/`](../divisor-dynamics/README.md): LCM divisibility orbits $x_{t+1} = \operatorname{lcm}(x_t, D(x_t))$, multiplicity caps $v_p(x_k) \le m - 1$, and distinct prime-factor count $\omega(x_k)$;
- [`parity-tools/`](../parity-tools/README.zh-CN.md): $m$-truncated $p$-adic valuation equivalence `SameMTruncVal m`, observability aliasing kernels, and the bilinear divisor-count observable $\tau = \zeta * \zeta$.

## Four Unconditional Main Theorems ([UnifiedObservabilityDynamics.lean](UnifiedObservabilityDynamics.lean))

1. **Dynamical Observability Invariance (`mFree_orbit_preserves_trunc_equiv`)** (`[propext, Quot.sound]` only):
   If a positive divisibility rule $D$ is $m$-free observable (`SameMTruncVal m x y → D x = D y`), then for any two $m$-truncated equivalent starting points $x_0, y_0$, their entire LCM orbits satisfy $D(x_t) = D(y_t)$ and `SameMTruncVal m x_t y_t` for all $t \ge 0$.
2. **Powerful-vs-Radical Dynamical Aliasing + Bilinear $\tau$-Separation (`powerful_orbit_aliased_but_tau_separated`)**:
   Any powerful number $n > 1$ and its squarefree radical $r$ yield identical rule outputs $D(x_t) = D(y_t)$ at every step of every squarefree-observable LCM dynamical system, yet the single bilinear convolution observable $\tau = \zeta * \zeta$ strictly separates them: $\tau(r) < \tau(n)$.
3. **Strict Divisibility-Orbit $\tau$-Growth (`strict_div_orbit_tau_growth`)**:
   Along any strictly growing divisibility chain $x_0 \mid x_1 \mid \cdots \mid x_k$ ($x_t < x_{t+1}$), $\tau(x_0) + k \le \tau(x_k)$.
4. **Unified Cross-Repository Master Inequality (`divCount_le_pow_omega` & `mFree_orbit_omega_lower_bound`)**:
   Proves $\tau(n) \le m^{\omega(n)}$ for every $m$-free $n$ ($m \ge 2$), locking orbit length $k$, multiplicity cap $m - 1$, and distinct prime-factor count $\omega(x_k)$ into:
   $$\tau(x_0) + k \le \tau(x_k) \le m^{\omega(x_k)}.$$

## Cards 2 & 3: Dual-Error Robust Observability ([RobustObservability.lean](RobustObservability.lean))

Upgrades Card 1's exact zero-noise rigidity to quantitative robustness under simultaneous dual perturbations $Y = Z + G + L$ ($G \in \ker \mathcal{O}$ arbitrarily large divisibility/kernel noise; $L$ bounded in $L^2$):
1. **Quantitative Dual-Error Separation (`robust_dual_error_separation` & `robust_dual_error_pos`)**: for any dual witness $y$ with $\langle y, G \rangle = 0$ and $\|y\|_2^2 E^2 < (\langle y, Y \rangle - M)^2$, proves $M < \langle y, Z \rangle$ unconditionally;
2. **Short-Box Periodic Cancellation (`box_periodic_cancellation_bound`)**: for any $q$-periodic bounded kernel $P$, proves $\bigl|\sum_{i<H} P(n_0+i) - \lfloor H/q \rfloor S\bigr| \le B (H \bmod q)$;
3. **Dual-Error $2k$-th Moment Exceptional-Set Bound (`robust_dual_error_exceptional_bound`)**: proves arbitrarily large kernel noise $G$ has zero effect on the $2k$-th moment exceptional set once annihilated by the projection.

## Quick Verification

```bash
lean unified/UnifiedObservabilityDynamics.lean
lean unified/RobustObservability.lean
```
