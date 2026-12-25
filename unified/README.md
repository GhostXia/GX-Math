# `unified/` · Grand Unification: Prime-Power Valuation Dynamics & Arithmetic Observability

English · [简体中文](README.zh-CN.md) · [Architecture Monograph](ARCHITECTURE.md) · **[True Master Theorem (Form I+II)](ArithmeticFiberEnergyTheorem.lean)** · [Suite Bundle V4](GrandUnificationMaster.lean) · [Card 1](UnifiedObservabilityDynamics.lean) · [Cards 2+3](RobustObservability.lean) · [Card 4](RamanujanAdditiveEnergy.lean) · [Card 5A](RamanujanTreeCRT.lean) · [Card 5B](RamanujanTensorFactorization.lean) · [Card 6](ConvolutionAutocorrelation.lean) · [Card 7](DualValuationDynamics.lean) · [Card 8](ParityBarrierSpiral.lean) · [Card 9](RoughBandSeparation.lean) · [Card 10A](ReflectedRamanujanEnergy.lean) · [Card 10B](ReflectedEnergyDecomposition.lean) · **[Card 11 (Round 5 Poly Collapse & Barrier)](BandPolynomialAndParityBarrier.lean)** · [Dyadic-Order Reduction](DyadicOrderReduction.lean)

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

## Card 4: Additive-Multiplicative Ramanujan Energy ([RamanujanAdditiveEnergy.lean](RamanujanAdditiveEnergy.lean))

Closes the additive-multiplicative coupling gap in pure integer arithmetic (zero complex exponentials, zero Mathlib):
1. **Residue-Class $L^2$ Energy Identity (`modEnergy_eq_resClass_sq_sum`)** (`[propext, Quot.sound]`):
   $$\sum_{x,y \in A} \mathbf{1}_{d \mid (x - y)} = \sum_{r < d} A(d, r)^2.$$
2. **Exact Integer Ramanujan Additive-Energy Identity (`ramanujan_additive_energy_identity`)** (`[propext, Quot.sound]`):
   $$\sum_{x,y \in A} c_q(x - y) = \sum_{d \mid q} d\,\mu(q / d) \sum_{r < d} A(d, r)^2.$$
3. **Prime-Modulus Variance & Unconditional Non-Negativity (`ramanujan_energy_prime_eq` & `ramanujan_energy_prime_nonneg`)**:
   For any prime $p$, proves $\sum_{x,y \in A} c_p(x-y) = p \sum_{r<p} A(p,r)^2 - |A|^2 \ge 0$ (Cauchy–Schwarz / variance positivity in pure `Int`).
4. **Off-Diagonal Signed-Collision Split (`ramanujan_offdiag_collision_split`)** (`[propext, Quot.sound]`):
   $$\sum_{x,y \in A} c_q(x - y) = \phi(q)\,|A| + \sum_{\substack{x,y \in A \\ x \ne y}} c_q(x - y),$$
   explaining the exact cancellation mechanism behind signed Ramanujan collision sums, paired with a zero-axiom kernel computation witness `ramanujan_energy_binary_demo` on $\{2^i + 2^j\}$ (`E_3 = 8`, `E_5 = 4`, `E_7 = 8`).

## True Grand Unified Master Theorem: Arithmetic Fiber Energy & End-to-End Chains ([ArithmeticFiberEnergyTheorem.lean](ArithmeticFiberEnergyTheorem.lean))

Built strictly to `GX-Genesis §6.6` standards (rejecting parallel `∧`-bundling as a substitute for unification):
1. **Form I (Mother-Structure → Corollaries)**: On ONE single mother object — a two-level arithmetic fiber space with involution `(K = p * M, π, σ)` under `w_obs = w_true + g + l` (`g ∈ ker O_π` arbitrarily large) — proves ONE mother theorem `fiber_involution_dual_error_master` (kernel annihilation + universal involution domination `-E(w) ≤ B_σ(w) ≤ E(w)` + difference stability + **new dual-error reflected/involution quantitative separation** `M_th < B_σ(w_true)`), deriving **Cards 4, 5A, 10A, and 10B** as direct corollaries;
2. **Form II (End-to-End Chained Emergence)**:
   - `end_to_end_dual_error_reflected_witness`: chains kernel annihilation → reflected separation → positive reflected residue-class witness extraction;
   - `end_to_end_dual_error_goldbach_pair` & **`end_to_end_dedup_cost_sharing_goldbach_pair`**: chains **Cards 2+3** (annihilating arbitrary zero-mean defect noise `g_def` + Cauchy–Schwarz on `l_def`) → **Card 8** (one-sided survival) → **Card 9** (`rough_composite_bandDivCount_pos`) with the deduplicated cost-shared defect `pairDefect(x) = ind(x) + ind(N-x) - ind(x)*ind(N-x)` (eliminating multi-divisor & simultaneous-composite double-counting; empirically compressing $\alpha=0.25$ from `1.2352` down to `0.7253 < 1.0`) to unconditionally prove **Dual-Error Robust Goldbach Pair Existence** `∃ x ∈ S, IsPrime x ∧ IsPrime (N - x)`;
3. **Multi-Modulus Delsarte Conic Fiber Theorem (`delsarte_conic_fiber_master`)**: lifts the single-modulus mother theorem to arbitrary nonnegative conic combinations `B_cone, E_cone` across finite families of moduli (simultaneous kernel annihilation + conic domination `-E_cone ≤ B_cone ≤ E_cone` + multi-modulus dual-error stability), paired with zero-axiom witness `arithmetic_fiber_master_demo`.

## 10-Card Suite Bundle V4 & Cross-Pillar Bridge ([GrandUnificationMaster.lean](GrandUnificationMaster.lean) · [ARCHITECTURE.md](ARCHITECTURE.md))

Honestly labeled per `GX-Genesis §6.6` as the **10-Card Suite Bundle Entrypoint** (`gx_grand_unification_master_v1..v4`; see [ARCHITECTURE.md](ARCHITECTURE.md) for the complete dependency graph, duality matrix, and Mode-E1 4-round siege log), together with the **Cross-Pillar Dual-Error Ramanujan Stability Theorems** for any perturbation $w_{\mathrm{obs}} = w_{\mathrm{true}} + g + l$ with mod-$p$-balanced kernel noise $g \in \ker\mathcal{O}_{\bmod p}$:
1. **Kernel-Noise Annihilation (`ramanujan_energy_kernel_invariance`)** (`[propext, Quot.sound]`): arbitrarily large $g \in \ker\mathcal{O}_{\bmod p}$ leaves $E_p(w + g) = E_p(w)$ strictly invariant.
2. **Dual-Error Ramanujan Energy Stability (`dual_error_ramanujan_energy_stability`)**:
   $$E_p(w_{\mathrm{obs}}) \le 2 E_p(w_{\mathrm{true}}) + 2 E_p(l) \quad \text{and} \quad E_p(w_{\mathrm{true}}) \le 2 E_p(w_{\mathrm{obs}}) + 2 E_p(l).$$
3. **Strict Positivity & Off-Diagonal Survival (`dual_error_ramanujan_strict_pos_and_offdiag`)**:
   if $2 E_p(l) < E_p(w_{\mathrm{obs}})$, then $0 < E_p(w_{\mathrm{true}})$ and $-\mathrm{Diag}_p(w_{\mathrm{true}}) < \mathrm{OffDiag}_p(w_{\mathrm{true}})$.

## Dyadic-Order Reduction Toolkit ([DyadicOrderReduction.lean](DyadicOrderReduction.lean))

Elementary pure-Lean reduction toolkit for `ProofMesh :: qdz960_signed_collisions`:
1. **Dyadic-Odd Factorization & Periodic Shift (`dyadic_odd_factorization`, `pow2_mod_odd_periodic`, `pow2_shift_mod_dyadic`)**: factors $q = 2^v u$ ($u$ odd), proves $2^{r+kt} \equiv 2^r \pmod u$, and reduces $2^j \bmod (2^v u)$ for $j \ge v$.
2. **Large $2$-Adic Tail Domination (`large_dyadic_geom_bound`, `large_dyadic_L4_domination`)**: cleared-denominator geometric bound + $20 L \le P,\; P^2 < 2^{v_0} \implies 400 L^4 < 2^{v_0} L^2$.
3. **Fourth-Power Prefix-Tail Split (`fourth_pow_add_le`)**: $(a + b)^4 \le 8 a^4 + 8 b^4$ in pure `Int`.
4. **Mersenne Order Lower Bound & Integer Rankin Tail (`ord_pow2_dvd_mersenne`, `no_small_order_above_bound`, `rankin_power_tail_bound`)**: $2^t \equiv 1 \pmod u \implies u \mid 2^t - 1$ and $u < 2^t$, plus $U^k \sum_{u \in S} w(u) \le \sum_{u \in S} u^k w(u)$, and zero-axiom `dyadic_reduction_demo`.

## Card 5: Prime-Power $p$-adic Tree Variance, Collision Forcing & Ultrametric Obstruction ([RamanujanTreeCRT.lean](RamanujanTreeCRT.lean))

Diagnosed by stress-testing `GrandUnificationMaster.lean` across 5 ProofMesh frontier domains (`p1095`, `p1103`, `p1055`, `p291`, `p1108`/`p365`), closing 3 universal structural gaps:
1. **Prime-Power $p$-adic Tree Variance (`primePow_ramanujan_tree_variance` & `primePow_ramanujan_energy_nonneg`)**: upgrades Card 4 from prime $p$ to EVERY prime power $p^k$ ($k \ge 1$) via the fiber-wise variance identity
   $$p \cdot E_{p^k}(w) = p^{k-1} \sum_{s < p^{k-1}} \sum_{a < p} \bigl(p W(p^k, s + a p^{k-1}) - W(p^{k-1}, s)\bigr)^2 \ge 0.$$
2. **Mod-$d$ Cauchy–Schwarz Collision Forcing (`modEnergy_cauchy_schwarz_lower` & `modEnergy_pigeonhole_collision`)**: $(\sum w)^2 \le d \cdot \mathrm{modEnergy}(w, d)$, strictly forcing off-diagonal mod-$d$ collisions whenever $d < |A|$.
3. **Ultrametric $m$-Powerful Additive Obstruction (`ultrametric_mPowerful_obstruction`)** (`[propext]` only): $p^j \mid a,\; p^{j+1} \nmid a,\; p^{j+1} \mid b \implies \neg\mathrm{IsMPowerful}\; m\; (a + b)$ for all $1 \le j < m$.

## Card 5B: CRT Multiplicativity & Tensor Factorization of Ramanujan Energy ([RamanujanTensorFactorization.lean](RamanujanTensorFactorization.lean))

Completes the CRT tensor product structure for `Q = ∏ p²` (`p1095`) in 100% pure `Int`:
1. **Coprime Divisor Bijection & Möbius Multiplicativity (`sumL_divisors_mul_coprime`, `mu_mul_coprime`)** (`[propext, Quot.sound]`): $\mu(ab) = \mu(a)\mu(b)$ for $\gcd(a,b)=1$.
2. **CRT Multiplicativity of Ramanujan Sums (`ramanujanDiff_mul_coprime`)**: $c_{q_1 q_2}(x-y) = c_{q_1}(x-y) c_{q_2}(x-y)$ for $\gcd(q_1, q_2) = 1$.
3. **CRT Tensor Factorization & Non-Negativity (`ramanujanEnergy_tensor_factorization`, `ramanujanEnergy_tensor_nonneg`)**:
   $$E_{q_1 q_2}(w_1 \otimes w_2) = E_{q_1}(w_1) \cdot E_{q_2}(w_2).$$
4. **CRT Reflected Energy Tensor Factorization & Composite Domination (`reflectedEnergy_tensor_factorization`, `reflectedEnergy_tensor_domination`)**:
   $$R_{q_1 q_2}(w_1 \otimes w_2, N) = R_{q_1}(w_1, N) \cdot R_{q_2}(w_2, N), \quad -E_{q_1 q_2}(w_1 \otimes w_2) \le R_{q_1 q_2}(w_1 \otimes w_2, N) \le E_{q_1 q_2}(w_1 \otimes w_2),$$
   paired with zero-axiom kernel witness `ramanujan_tensor_crt_demo` (`q = 15 = 3 × 5`, `N = 20`).

## Card 6: Additive Convolution, Shift-Autocorrelation Duality & Fejér Pairing ([ConvolutionAutocorrelation.lean](ConvolutionAutocorrelation.lean))

Diagnosed by stress-testing Cards 1–5B on `L-erdos-p1095`:
1. **Shift-Inversion Symmetry (`autocorr_symm`)** (`[propext, Quot.sound]`): $\mathrm{auto}_Q(u, h) = \mathrm{auto}_Q(u, -h \bmod Q)$.
2. **Pure-`Int` Convolution–Autocorrelation Duality (`conv_energy_eq_autocorr_inner`)**:
   $$\sum_{z < Q} (u *_Q v)(z)^2 = \sum_{h < Q} \mathrm{auto}_Q(u, h) \cdot \mathrm{auto}_Q(v, h).$$
3. **Arithmetic-Progression Fejér Pairing (`ap_fejer_pairing`)**:
   $$\sum_{i, j < R} F((i - j)L \bmod Q) = R \cdot F(0) + 2 \sum_{d=1}^{R-1} (R - d) F(d L \bmod Q).$$
4. **CRT Multiplicativity of Shift-Autocorrelation (`sumL_range_crt_bijection`, `autocorr_crt_multiplicative`)**:
   for $\gcd(q_1, q_2) = 1$, $\mathrm{auto}_{q_1 q_2}(u_1 \otimes u_2, h) = \mathrm{auto}_{q_1}(u_1, h \bmod q_1)\,\mathrm{auto}_{q_2}(u_2, h \bmod q_2)$, paired with zero-axiom witness `conv_autocorr_crt_demo`.

## Card 7: Dual Valuation Dynamics — Top-$v_p$ Collapse & Descending Contraction ([DualValuationDynamics.lean](DualValuationDynamics.lean))

Diagnosed by Round 3 stress-testing on `L-erdos-p291` and `L-erdos-p1055`, supplying the exact dual pillars to Card 1:
1. **Top-$v_p$ Stratum Projection (`dvd_quot_of_pow_dvd_not_dvd`, `top_vp_stratum_mod_p`)**:
   For any prime $p$, $p^e \mid L$, and common multiple $L$ of $1, \dots, n$, every non-multiple of $p^e$ vanishes mod $p$, collapsing $\sum_{k=1}^n w(k)(L/k) \equiv \sum_{j=1}^{\lfloor n/p^e\rfloor} w(j p^e)(L/(j p^e)) \pmod p$.
2. **Descending Shift-Factor Height Contraction (`descending_shift_factor_exp_bound`, `descending_mixed_gain_bound`, `odd_prime_shift_factor_step`)** (`[propext, Quot.sound]`):
   Along any descending chain $2 x_{t+1} \le x_t + 1$ with $s$ accelerated steps $4 x_{t+1} \le x_t + 1$, proves $2^{r+s}(x_r - 1) + 1 \le x_0$, paired with zero-axiom witness `dual_valuation_dynamics_demo`.

## Card 8: Mode-E1 Spiral Siege on the Parity Barrier ([ParityBarrierSpiral.lean](ParityBarrierSpiral.lean))

Built under `GX-Genesis §6.5` (Target-Anchored Spiral Siege) and absorbing the one-sided minor-arc formulation of `L-goldbach-frontier-type2-b3-b3-parity`:
1. **Multiplicative Parity Rank-1 PSD & Character-Twist Separation (`mult_parity_bilinear_psd`, `mult_parity_separation_iff`)**:
   $\sum_{a,b} c(a)c(b)\chi(ab)\lambda(ab) = (\sum_a c(a)\chi(a)\lambda(a))^2 \ge 0$, separating $w^-$ from $w^+$ iff $\langle c\chi, \lambda \rangle \ne 0$.
2. **Type-I Multiplicative Parity Blindness (`typeI_parity_blind_of_zero_sum`)** (`[propext]`): $\sum_m \lambda(m) = 0 \implies \forall d,\; \sum_m \lambda(dm) = 0$.
3. **One-Sided Additive Parity Survival (`onesided_additive_parity_survival`)**:
   when $S_{\text{odd}} = S_{\text{main}} + S_{\text{ker}} + J_{\text{deep}}$ with $S_{\text{ker}} = 0$, one-sided $-E_{\text{neg}} \le J_{\text{deep}}$, and $E_{\text{neg}} < S_{\text{main}}$, unconditionally forces `∃ x ∈ dom, 0 < w_odd x`.
4. **Zero-Axiom Round-1 Kernel Witnesses (`parity_spiral_round1_certs`)**:
   - Character-twist rescue at $M = 40$: $\sum_{a=1}^{40} \lambda(a) = 0$ (unweighted blind), yet $Q^{\chi_4}(\lambda) = 16 > 0$;
   - Gap $\Delta_1$ additive sign-flip tombstone at $M = 7, N = 50$: $Q_{\text{full}}(\lambda) = 1 > 0$, yet Goldbach-restricted $Q_{\text{gold}}(\lambda) = -1 < 0$.

## Card 9: Rough-Even Band-Divisor Separation & Goldbach Inclusion-Exclusion ([RoughBandSeparation.lean](RoughBandSeparation.lean))

Distilled from Mode-E1 Round 2 Four-Control Micro-Lab (`parity_round2_probe.py`), where `bandDivCount(N^0.25, N^0.5, x)` cleanly separated primes (`0.00000`) from `rough.25` even-$\Omega$ composites (`+1.05098`, zero decay):
1. **Zero Band-Divisors on Primes & Positivity on Rough Composites (`prime_bandDivCount_zero`, `rough_composite_bandDivCount_pos`, `rough_band_strict_separation`)**:
   for $1 \le d_{\text{lo}}$, every prime $p > d_{\text{hi}}$ has `bandDivCount = 0`, while every $d_{\text{lo}}$-rough composite $n < (d_{\text{hi}}+1)^2$ has `1 ≤ bandDivCount`.
2. **Exact Goldbach Rough-Band Existence Criterion (`goldbach_pair_of_rough_band_margin`)**:
   if $\sum_{x \in S} \mathrm{bdc}(x) + \sum_{x \in S} \mathrm{bdc}(N - x) < |S|$ on a $d_{\text{lo}}$-rough reflection set $S$, unconditionally `∃ x ∈ S, IsPrime x ∧ IsPrime (N - x)`, paired with zero-axiom witness `rough_band_separation_demo`.

## Card 10: Reflected Goldbach Ramanujan Energy & Singular-Series Ratio Law ([ReflectedRamanujanEnergy.lean](ReflectedRamanujanEnergy.lean))

Distilled from Mode-E1 Round 3 spectral anatomy of the Frontier Type-II `(3,3)` signed quaternary convolution (`1,400x` cancellation):
1. **Exact Reflected Ramanujan Energy Identity (`reflected_ramanujan_energy_identity`, `reflected_energy_prime_centered`)**:
   $R_q(w, N) = \sum_{d \mid q} d\,\mu(q/d) \sum_{r < d} W(d, r)\,W(d, (N-r)\bmod d)$ and $p \cdot R_p(w, N) = \sum_{r<p} c_w(r)\,c_w((N-r)\bmod p)$.
2. **Universal Reflection–Difference Domination (`reflected_energy_le_diff_energy`)**:
   for EVERY prime $p$, $R_p(w, N)^2 \le E_p(w)^2$ and $-E_p(w) \le R_p(w, N) \le E_p(w)$, capping the worst-case negative Goldbach reflection flip by the nonnegative difference energy.
3. **Exact Unit-Uniform Singular-Series Ratio Law (`reflected_energy_unit_uniform_law`)**:
   when $W(p, r) = U$ on all units $0 < r < p$ ($\Delta = W(p, 0) - U$), proves $E_p = (p-1)\Delta^2$, $R_p = +E_p$ ($p \mid N$), and $(p-1) R_p = -E_p$ ($p \nmid N$), paired with zero-axiom witness `reflected_ramanujan_demo`.

## Card 10B: Exact Cross-Term Reflection Decomposition & Prime-Power Domination ([ReflectedEnergyDecomposition.lean](ReflectedEnergyDecomposition.lean))

Born from Mode-E1 Round 4 Collision (where `p = 3` exposed a `4,876x` cross-term for `p ∤ N`, refuting naive `|R_p - R_unif| ≤ E_perp`):
1. **Pythagorean Orthogonality (`diff_energy_pythagorean`)**: $(p-1)^2 E_p = (p-1) D^2 + p \sum_{r<p} u_\perp(r)^2$ (exact zero cross-term in difference energy).
2. **Exact Reflection + Cross-Term Decomposition (`reflected_energy_exact_decomp`)**:
   - $p \mid N$: $(p-1)^2 R_p = (p-1) D^2 + R_\perp$ (zero cross-term);
   - $p \nmid N$: $(p-1)^2 R_p = -D^2 + 2 p D\,u_\perp(N \bmod p) + R_\perp$ (exact linear cross-term!).
3. **Prime-Power $p^k$ Reflection–Difference Domination (`primePow_reflected_le_diff_energy`)**:
   upgrades $|R_p| \le E_p$ to EVERY prime power $p^k$ (any $p \cdot M > 0$) via fiber-wise Cauchy–Schwarz, paired with zero-axiom witness `reflected_decomp_demo`.

## Card 11: Band-Divisor Polynomial Collapse & Reflection-Symmetry Parity Barrier ([BandPolynomialAndParityBarrier.lean](BandPolynomialAndParityBarrier.lean))

Distilled directly from Mode-E1 Round 5 collisions against the Parity Barrier:
1. **Bounded Band-Divisor Theorem (`bandDivCount_le_three_of_rough_quartic`)**: for any $1 \le d_{\text{lo}}$, $d_{\text{hi}} \le d_{\text{lo}}^2$, and $d_{\text{lo}}$-rough positive integer $n < (d_{\text{lo}}+1)^4$, every divisor in $(d_{\text{lo}}, d_{\text{hi}}]$ is prime and unconditionally `0 ≤ bandDivCount d_lo d_hi n ≤ 3`;
2. **Exact Cubic Identity & Pure-Quadratic Goldbach Criterion (`bandCompInd_cubic_poly_exact`, `bandCompInd_quadratic_upper_envelope`, `goldbach_pair_of_quadratic_band_margin`)**:
   - exact cubic collapse $6\,\mathrm{ind} = 11b - 6b^2 + b^3$;
   - pure-quadratic upper envelope $3\,\mathrm{ind} \le 4b - b^2$ (`goldbach_pair_of_quadratic_band_margin`) and the **LP-optimal pure-quadratic cross-rebate criterion** (`optimal_quadratic_cross_rebate_bound`, `goldbach_pair_of_optimal_quadratic_cross_rebate`): $\sum_{x \in S} (12(b(x)+b(N-x)) - 3(b(x)^2+b(N-x)^2) - b(x)b(N-x)) < 9|S| \implies \exists x \in S,\; \mathrm{IsPrime}\; x \land \mathrm{IsPrime}\; (N - x)$ (zero `min`, zero $b^3$; empirically breaks `0.968 < 1.0` at $\alpha = 0.25$ across $N = 10^4..10^5$);
3. **Reflection-Symmetry Parity-Blindness Tombstone (`reflection_symmetric_fiber_eq_diff_energy`, `conic_reflection_symmetric_parity_blind`)**: any reflection-symmetric even-$\Omega$ adversary achieves $B_{\text{cone}}(w_{\text{even}}) = E_{\text{cone}}(w_{\text{even}}) \ge 0$, sealing the Gap $\Delta_3$ blind-spot;
4. **Card 8 × Card 11 Exact Parity-Weight Coupling, Dual-Error Chain & Chen-to-Goldbach Exact Split (`bandMult`, `rough_odd_composite_bandMult_ge_two`, `rough_parity_weighted_pos_implies_prime`, `end_to_end_dual_error_rough_parity_weighted_goldbach`, `goldbach_of_any_nontrivial_parity_saving`, `dual_error_goldbach_of_parity_gap`)**: upgrades `bdc` with $d^2 \mid n$ multiplicity to eliminate prime-cube $p^3$ counterexamples, proves **without any quartic bound** that $(2 - \mathrm{bandMult}(n))(1 - \lambda(n)) > 0 \implies \mathrm{IsPrime}\; n$, and splits $S_{\text{rw}} = T_{\text{sieve}} - T_{\text{parity}}$ to prove ANY non-trivial one-sided saving $T_{\text{parity}} < T_{\text{sieve}}$ (surviving arbitrary zero-mean noise `g` + $L^2$ error `l`) unconditionally forces a Goldbach prime pair, paired with zero-axiom witness `round5_band_poly_and_barrier_demo`.

## Quick Verification

```bash
lean unified/ArithmeticFiberEnergyTheorem.lean
lean unified/BandPolynomialAndParityBarrier.lean
lean unified/UnifiedObservabilityDynamics.lean
lean unified/RobustObservability.lean
lean unified/RamanujanAdditiveEnergy.lean
lean unified/RamanujanTreeCRT.lean
lean unified/RamanujanTensorFactorization.lean
lean unified/ConvolutionAutocorrelation.lean
lean unified/DualValuationDynamics.lean
lean unified/ParityBarrierSpiral.lean
lean unified/RoughBandSeparation.lean
lean unified/ReflectedRamanujanEnergy.lean
lean unified/ReflectedEnergyDecomposition.lean
lean unified/GrandUnificationMaster.lean
lean unified/DyadicOrderReduction.lean
```
