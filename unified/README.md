# `unified/` · Grand Unification: Prime-Power Valuation Dynamics & Arithmetic Observability

English · [简体中文](README.zh-CN.md) · [Architecture Monograph](ARCHITECTURE.md) · **[True Master Theorem (Form I+II)](ArithmeticFiberEnergyTheorem.lean)** · [Suite Bundle V4](GrandUnificationMaster.lean) · [Card 1](UnifiedObservabilityDynamics.lean) · [Cards 2+3](RobustObservability.lean) · [Card 4](RamanujanAdditiveEnergy.lean) · [Card 5A](RamanujanTreeCRT.lean) · [Card 5B](RamanujanTensorFactorization.lean) · [Card 6](ConvolutionAutocorrelation.lean) · [Card 7](DualValuationDynamics.lean) · [Card 8](ParityBarrierSpiral.lean) · [Card 9](RoughBandSeparation.lean) · [Card 10A](ReflectedRamanujanEnergy.lean) · [Card 10B](ReflectedEnergyDecomposition.lean) · **[Card 11 (Round 5 Poly Collapse & Barrier)](BandPolynomialAndParityBarrier.lean)** · [Dyadic-Order Reduction](DyadicOrderReduction.lean) · [Cards 12–55](#cards-1255)

**[Unified theorem](fusion/Unified.lean)** · [Mathematical statement in Chinese](Unified.zh-CN.md) · [Open projects and module map in Chinese](Bridges.zh-CN.md)

`Unified.unified_master` characterizes when every instance compatible with a reference observation admits a successful seed within the switching bound. For each instance and each closed set containing all its seeds, the Hamming distance plus $(t+1)$ times the sum of positive incoming excesses $(3\Psi_N(p)-N)_+$ must exceed the tolerance $t$. The theorem and the sharp example at $6142$ together reference 17 local modules. The criterion gives no uniform construction of short certificates.

This directory connects three research lines of `GX-Math` in pure Lean 4.36.0 without external dependencies (62 standalone modules + 13 cross-module files, 75 modules built by `check_unified.py`, completing all seven bridge projects A–G: `fusion/Choice*.lean`, `fusion/Reachability*.lean`, `fusion/SignedEnergy*.lean`, and `fusion/Transfer*.lean`).
- [`erdos-364/`](../erdos-364/README.md): powerful numbers (`IsPowerful n`: $\forall p \mid n,\; p^2 \mid n$);
- [`divisor-dynamics/`](../divisor-dynamics/README.md): LCM divisibility orbits $x_{t+1} = \mathrm{lcm}(x_t, D(x_t))$, multiplicity caps $v_p(x_k) \le m - 1$, and distinct prime-factor count $\omega(x_k)$;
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
4. **Card 8 × Card 11 Parity-Weight Coupling, Chen-to-Goldbach Split & Zero-Roughness `primeBandMult` (`bandMult`, `primeBandMult`, `zero_roughness_prime_detector`, `goldbach_of_any_nontrivial_parity_saving`, `dual_error_zero_roughness_goldbach_of_parity_gap`)**: eliminates $p^3$ counterexamples via `bandMult`, then upgrades to primes-only `primeBandMult` to remove composite-divisor pollution (Gap $\Delta_6$; swings `d_lo = 1` from `-7,446` to `+2,224` and drops asymptotic roughness exponent to $\alpha > \frac{1}{2e^2} \approx 0.0677$), **completely eliminating `IsRough`** so ANY non-trivial one-sided saving $T_{\text{parity}} < T_{\text{sieve}}$ (surviving arbitrary zero-mean noise `g` + $L^2$ error `l`) unconditionally forces a Goldbach prime pair, paired with zero-axiom witness `round5_band_poly_and_barrier_demo`.

## Cards 12–55

The directory has 62 standalone Lean modules, including the three synthesis modules below, and five cross-module files on [cyclic factors](CyclicFactorTest.lean), [reflection](fusion/CycleReflection.lean), [finite switching](fusion/FiniteSwitching.lean), [reseeding](fusion/Reseeding.lean) and the [unified criterion](fusion/Unified.lean). The earlier V4 bundle covers the first ten cards.

| Card | Module | Scope |
|---|---|---|
| 12 | [NonErgodicParityDynamics](NonErgodicParityDynamics.lean) | Positive cone and a doubling obstruction |
| 13 | [RamanujanLorentzEscape](RamanujanLorentzEscape.lean) | Ramanujan energies and a bilinear cone criterion |
| 14 | [DelsarteBinaryCollapseEscape](DelsarteBinaryCollapseEscape.lean) | Binary grouping, weighted cones and dilution under equidistribution |
| 12–14, 34–35 | [NonErgodicMasterClosure](NonErgodicMasterClosure.lean) | Conditional prime-pair criterion + antipodal / mod-$d$ parity Lorentz escape |
| 15 | [AsymmetricNonErgodicWindow](AsymmetricNonErgodicWindow.lean) | Asymmetric windows and band counts |
| 16 | [ShortProductTruncatedWindow](ShortProductTruncatedWindow.lean) | Truncation by divisor products |
| 17 | [ReflectionDescentDynamics](ReflectionDescentDynamics.lean) | Reflection descent and cycles |
| 18 | [FunctionFieldStickelbergerParity](FunctionFieldStickelbergerParity.lean) | Quadratic discriminants over odd prime fields and a residue lemma over the integers |
| 19 | [GlobalValuationTowerObstruction](GlobalValuationTowerObstruction.lean) | Valuation bounds for products of complements |
| 20 | [MultiOrbitSiphonDynamics](MultiOrbitSiphonDynamics.lean) | Closed sets of prime-factor transitions |
| 21 | [IrreversibleCollapseCore](IrreversibleCollapseCore.lean) | Removal of vertices of indegree zero |
| 22 | [LargePrimeFluxConservation](LargePrimeFluxConservation.lean) | Counting edges to large primes |
| 23 | [CoreColliderRigidity](CoreColliderRigidity.lean) | Constraints on the remaining vertices |
| 24 | [SiphonConfinementAndFreeQuarks](SiphonConfinementAndFreeQuarks.lean) | Every nonempty closed set under the hypotheses meets the small-prime range |
| 25 | [ChiralSiphonProjection](ChiralSiphonProjection.lean) | Forced outgoing edges between residue classes |
| 26 | [CoprimeSiphonDiophantineRigidity](CoprimeSiphonDiophantineRigidity.lean) | Diophantine constraints on coprime closed sets |
| 27 | [MultiRegimeCoveringMaster](MultiRegimeCoveringMaster.lean) | Two sufficient conditions and their contrapositive |
| 28 | [TinyBandLinearFluxDetector](TinyBandLinearFluxDetector.lean) | Linear flux on a short band |
| 29 | [MultiplicativeEnergyC4Obstruction](MultiplicativeEnergyC4Obstruction.lean) | Multiplicative energy, four-cycles and a counting criterion |
| 30 | [SpectralGapAndKnockoutCollapse](SpectralGapAndKnockoutCollapse.lean) | Graph potentials and rank descent |
| 31 | [LegendreIsotopeTomography](LegendreIsotopeTomography.lean) | Modular power mismatches |
| Synthesis | [NonErgodicCoveringGrandMaster](NonErgodicCoveringGrandMaster.lean) | Three Form-I mother theorems (rank, bipartite second-moment, $\mathbb{F}_2^r$ syndrome hyperplane) + seven sufficient conditions (including Card 37/40 2-core cavity) |
| 32 | [ChiralPolarizationC4Amplification](ChiralPolarizationC4Amplification.lean) | Bipartite four-cycle counts under polarization |
| 33 | [DifferentialRamificationABC](DifferentialRamificationABC.lean) | Wronskians, ramification transfer and conditional degree inequalities |
| 34 | [BipartiteIncidenceAndModDParity](BipartiteIncidenceAndModDParity.lean) | $K_{2,t+1}$-free Reiman bipartite bound and mod-$d$ completely additive renormalization |
| 35 | [SidonAntipodalEnergyObstruction](SidonAntipodalEnergyObstruction.lean) | Antipodal sum-avoidance energy amplification, Sidon packing and forced mod-$q$ pair sums |
| 36 | [PellChebyshevPowerfulABC](PellChebyshevPowerfulABC.lean) | Infinite consecutive powerful Pell orbits, Chebyshev differential Wronskian collapse and ABC tightness |
| 37 | [EulerBettiCavityAndMooreLattice](EulerBettiCavityAndMooreLattice.lean) | Bipartite Moore volume expansion, rooted-forest / Euler–Betti linear edge cap and cavity criterion |
| 38 | [EgyptianFractionCoveringObstruction](EgyptianFractionCoveringObstruction.lean) | Erdős–Straus Type-I/II & shifted-divisor engines, mod-24 covering collapse and $(\mathbb{Z}/24\mathbb{Z})^\times$ four-subgroup dichotomy |
| 39 | [QuantumCSSSyndromeHyperplane](QuantumCSSSyndromeHyperplane.lean) | Quantum CSS stabilizer codes, symplectic commutativity and the $\mathbb{F}_2^r$ syndrome separating-hyperplane mother theorem |
| 40 | [PercolationTwoCoreAndMolloyReed](PercolationTwoCoreAndMolloyReed.lean) | Bipartite 2-core peeling threshold, zero-witness acyclicity certificate and Molloy–Reed criticality $\sum d(d-2)$ |
| 41 | [QuasicrystalSturmianAndBeattyTiling](QuasicrystalSturmianAndBeattyTiling.lean) | Sturmian cut-and-project 1-balance, finite Rayleigh–Beatty complementary tiling and Fibonacci quasicrystals |
| 42 | [ChebyshevLogMassAndSmoothLeakage](ChebyshevLogMassAndSmoothLeakage.lean) | Zero-sieve Chebyshev multiplicative-mass conservation, smooth–rough splitting and mixed-leakage thin-shell criterion |
| 43 | [VaughanBilinearDecomposition](VaughanBilinearDecomposition.lean) | Pure-`Int` Dirichlet convolution ring, abstract Vaughan identity and Type-II bilinear dispersion bound |
| 44 | [CharacterSumDispersionAndSqrtCancellation](CharacterSumDispersionAndSqrtCancellation.lean) | Quadratic character orthogonality, Paley–Jacobsthal `-1` shifted cancellation and Type-II square-root saving |
| 45 | [BurgessL4AmplificationAndWeylDiff](BurgessL4AmplificationAndWeylDiff.lean) | Weyl shift-averaging, pure-`Int` `L⁴` Hölder amplification and Burgess quadruple moment bound |
| 46 | [TrilinearL3CircleMinorArcs](TrilinearL3CircleMinorArcs.lean) | Trilinear `L∞ × L²` minor-arc domination and exact `k = 3` vs. `k = 2` horizon separation |
| 47 | [RouteBTrilinearBilinearMaster](RouteBTrilinearBilinearMaster.lean) | Form-II end-to-end Route-B trilinear master theorems chaining Cards 43–46 (with `QuadCharMod 7` witness) |
| 48 | [ParityHorizonObstructionMaster](ParityHorizonObstructionMaster.lean) | Route-A Parity-Horizon Obstruction Master Theorem (0-axiom mother principle + CSS/mod-$Q$, Selberg/$\Delta_{21}$ thin-shell, and $k=2$ vs $k=3$ horizon dichotomy) |
| 49 | [ParallelCellOsmosisExceptionalSet](ParallelCellOsmosisExceptionalSet.lean) | Multi-cell parallel dialysis: $L^4$ bath cap, Chebyshev exceptional-set bound and single-cell horizon breakthrough |
| 50 | [QuantumInterferenceTraceAndBell](QuantumInterferenceTraceAndBell.lean) | Quantum unitary interference, discrete spectral trace formula and Bell/CHSH LHV boundary |
| 51 | [QuantumChaosRepulsionBathCompression](QuantumChaosRepulsionBathCompression.lean) | GUE spectral repulsion, negative off-diagonal covariance and bath compression beating Card 49 |
| 52 | [PureSemiprimeUniverseObstruction](PureSemiprimeUniverseObstruction.lean) | Pure-semiprime universe flux conservation, quartic–cubic impossibility (`d_lo⁴ < D² ≤ H ≤ d_lo³`) and beyond-BV corridor |
| 53 | [SubBandParityTaxLedger](SubBandParityTaxLedger.lean) | Black-box sub-band weighted parity-tax ledger, heavy-core immunity theorem and classical `2×` sieve blockade |
| Synthesis III (54) | [HorizonAndPrecipitationGrandMaster](HorizonAndPrecipitationGrandMaster.lean) | 60th-module milestone: Form-I dual mother theorems (precipitation + 0-axiom horizon invariance) & Form-II four-pathway escape master fusing Cards 46–53 |
| 55 | [AbcToErdos364Bridge](AbcToErdos364Bridge.lean) | Pure-`Nat` integer ABC (`ε = 1/6`) to Erdős #364 bridge: computable `rad`, `rad(n)² ∣ n` for powerful `n`, and `n + 1 < K⁴` finiteness bound |

### What the hypotheses establish

- **Binary grouping.** `Delta11Input` requires the prime and range checks, two observation identities, vanishing fiber sums, an error budget and $4(A_{\rm obs}+B_{\rm obs})^2+12E_{\rm err}<(A_{\rm obs}-B_{\rm obs})^2$. `delta11_at_48` constructs the entire input with $P=[3,43]$, cutoff $6$, $q=3$ and observed pair $(3,-2)$, giving $16<25$. The separate amplification lemma assumes $A>0$. At $N=12$, $P=[3]$ and cutoff $q=3$, divisibility holds but $A=0$.
- **Closed sets.** At $N=2200$, $\{3,13,1471\}$ is closed and contains a large vertex. Card 24 guarantees intersection with the small primes. Forced edges in Card 25 allow reverse edges, as $3\leftrightarrow5$ at $N=128$ shows.
- **Card 27.** Given the list and coverage hypotheses, either a flux deficit or a window score below twice the window size suffices. Each composite complement must score at least two. A mod-four violation is impossible. With $B\ne0$, the old premise that failure forces $B=0$ is classically equivalent to success.
- **Seven conditions & three Form-I mother theorems.** Under `SharedTargetContext N`, `NonErgodicCoveringGrandMaster` proves three Form-I mother theorems — `universal_siphon_exclusion_mother` (Cards 24/25/30), `bipartite_second_moment_cherry_mother` (Cards 32/34), and `f2_syndrome_avoidance_hyperplane_mother` (Card 39, deriving BOTH Card 25's $r=1$ mod-4 chirality `cor_chiral_mod4_from_f2_mother` and Card 38's $r=3$ mod-24 four-subgroup confinement `cor_mod24_four_subgroup_from_f2_mother`) — together with a seven-regime disjunction adding `Regime6_ReimanFactorCofactorOverflow` (Card 29 × Card 34) and `Regime7_EulerBettiLinearCavity` (Card 37 × Card 40, accepting EITHER a `RootedForestOrientation` OR zero-witness computable 2-core evaporation `twoCoreIter k E_forest = []`). `seven_conditions_at_14` realizes all seven jointly at $N=14$, `regime6_beats_regime5_at_140` proves `¬ Regime5 ∧ Regime6` at $N=140$, and `regime7_beats_regime5_and_regime6_at_110` proves `¬ Regime5 ∧ ¬ Regime6 ∧ Regime7` at $N=110$ directly via `twoCoreIter 2 [(3,3),(3,7)] = []`. Universal coverage of all even integers remains open. In `NonErgodicMasterClosure`, Section 7 chains Card 34's `IsCompletelyAdditive d f` and Card 35's antipodal amplification into `[propext, Quot.sound]` Lorentz-cone escape (`antipodal_sum_avoidance_lorentz_escape`, `chiral_mod3_lorentz_escape`, `liouville_product_avoidance_impossible`).
- **Card 33.** The abstract Wronskian identity and transfer product law are proved, with $A,B\ne0$ required for cancellation in the latter. Degree conservation requires additional degree equations. The Mason–Stothers lemmas finish inequalities on six natural numbers. Deriving the radical degree, divisibility, nonvanishing and degree bounds from polynomials remains open here. `differential_abc_and_p931_demo` and `function_field_stickelberger_demo` use standard axioms.
- **Card 34.** Under `C.Nodup` and pair codegree at most $t$ in $B$, `reiman_k2t_bipartite_bound` proves $R^2 \le |B|(R + t|C|(|C|-1))$ (using standard axioms), giving `reiman_c4_free_bound` at $t=1$. For `IsCompletelyAdditive d f`, the mod-$d$ power annihilation and shift renormalization lemmas use `[propext, Quot.sound]`. `reiman_and_modd_parity_demo` checks Fano-plane equality $21^2 = 7(21+42)$ and a mod-$3$ shift witness with zero axioms.
- **Card 35.** Under pairwise sum avoidance $(x+y) \bmod q \ne 0$ ($q \ge 1$), `antipodal_modEnergy_lower_bound` and `antipodal_nontrivial_energy_amplification` prove $|A|^2 \le \lfloor(q-1)/2\rfloor \cdot \mathrm{modEnergyN}(A,q)$ and $(q+1)|A|^2 \le (q-1)(q \cdot \mathrm{modEnergyN}(A,q) - |A|^2)$ using `[propext, Quot.sound]`. For `Nodup` Sidon subsets $A \subseteq [0,M]$, `sidon_interval_packing_bound` proves $|A|(|A|-1) \le 2M$ (`[propext, Quot.sound]`), while `sidon_modEnergy_upper_bound` and the chained bounds $|A|^2 \le \lfloor(q-1)/2\rfloor(|A| + 2\lfloor M/q \rfloor)$, $|A|(|A|-1) \le 2\lfloor M/4 \rfloor$ ($q=4$), and `sidon_forces_divisible_pair_sum` use standard axioms. This provides a finite obstruction at fixed $(M, q)$ rather than the open asymptotic superpolynomial growth conjecture of `L-erdos-p1103`. `sidon_antipodal_energy_demo` verifies all four sharpness and forced-$3^2$ collision witnesses with zero axioms.
- **Card 36.** Proves Gauss's constructive Euclid lemma (`prime_dvd_mul`), `powerful_mul_sq`, and `pell_infinite_consecutive_powerful_pairs` (`[propext, Quot.sound]`): every Pell base solution $x_0^2 = D y_0^2 + 1$ with `IsPowerful D` generates infinitely many strictly growing consecutive powerful pairs $(D y_k^2, x_k^2)$ (`L-erdos-p365`). Over Card 33's `DiffDomain R` with $x^2 = d + 1$, proves `chebyshev_pell_identity` (0 axioms), `chebyshev_deriv_law` (`[propext]`), and `chebyshev_powerful_wronskian` (`[propext]`), plus zero-slack Mason–Stothers degree equality (`chebyshev_abc_degree_tightness`) and 0-axiom kernel verification of `(8,9), (288,289), (9800,9801), (332928,332929)`.
- **Card 37.** Distilled from the hydrogen-bond open-lattice phase-transition probe (where $3\nmid N$ chiral polarization suppresses $C_4$ by `21×` and $C_6$ by `148×` at $N\approx 60{,}000$, and $N=100{,}004$ exhibits a 100% acyclic forest regime for $\alpha \in [0.55, 0.72]$), proves bipartite $C_4$-free Moore volume expansion (`moore_bipartite_volume_expansion_B`, `moore_bipartite_total_volume`, `moore_volume_deficiency_forces_cavity`), rooted-forest orientation charging (`rooted_forest_edge_cap`: $|E|+1 \le |B|+|R|$), the linear Euler–Betti edge cap (`euler_betti_edge_bound`: $|E|+1 \le |B|+|R|+\beta_1$), and the conditional Goldbach cavity criterion (`euler_betti_cavity_forces_goldbach`: $|B_{\text{tiny}}| + |R_{\text{cof}}| + \beta_1 \le |W_{\text{win}}| \implies \exists p \in W_{\text{win}},\; \mathrm{IsPrime}(N-p)$), all using standard axioms, plus 0-axiom kernel witness `moore_and_euler_betti_cavity_demo`. Bounding $\beta_1$ analytically in the large-$N$ / $H \approx N^{0.75}$ regime remains open.
- **Card 38.** Forged from `ProofMesh :: L-erdos-p242` (`p242_paired_sieve_core`), proves cleared-denominator Erdős–Straus multiplicative lifting (`erdosStraus_mul_lift`, `[propext]`), Mordell–Elsholtz–Tao Type-I (`erdosStraus_typeI`, `[propext, Quot.sound]`) and Type-II (`erdosStraus_typeII`, standard axioms) distinct-denominator parametrizations, the shifted-divisor engine `erdosStraus_shifted_divisor_rule` (`[propext, Quot.sound]`, for any $c\mid n$ and $q\mid 4ncp+1$ with $q\equiv 4n-1\pmod{4n}$), and the complete mod-24 covering collapse `erdosStraus_of_not_mod24_eq1` (`[propext, Quot.sound]`, closing 23 of 24 residue classes for all $n\ge 3$). Chains this with the $(\mathbb{Z}/24\mathbb{Z})^\times \cong (\mathbb{Z}/2\mathbb{Z})^3$ four-subgroup dichotomy (`mod24_avoid_neg1_iff_in_four_subgroups`, `erdosStraus_or_four_subgroup_confinement`, standard axioms) to derive the exact maximal-subgroup confinement hypothesis of `p242_paired_sieve_core`, plus 0-axiom kernel witness `egyptian_fraction_covering_demo`. Resolving the remaining $p \equiv 1 \pmod{24}$ square-residue classes remains open.
- **Card 39.** Forged from Quantum Error Correction (CSS stabilizer codes), proves bitwise $\mathbb{F}_2$ inner-product bilinearity (`f2Dot_xor_left`, `f2Dot_xor_right`, `f2Dot_two_pow`) and the dimension-independent **$\mathbb{F}_2^r$ Syndrome Separating-Hyperplane Mother Theorem** (`f2_syndrome_avoidance_hyperplane_mother`: $\neg\mathrm{InF2Span}\; G\; t \iff \exists h < 2^r,\; \langle h, t\rangle_2 = 1 \land \forall g \in G,\; \langle h, g\rangle_2 = 0$, by bit-dimension Gaussian elimination), deriving Card 38's four-subgroup confinement as a direct $r=3$ corollary (`cor_mod24_four_subgroup_from_f2_mother`). Also proves CSS stabilizer commutativity (`css_stabilizer_commute`), error detection below minimum distance (`css_detects_error_below_distance`), and logical-operator / kernel-adversary duality (`css_logical_evades_checks`), all using standard axioms, plus kernel witness `css_syndrome_hyperplane_demo` (`[propext]`) verifying the 64-pair $(\mathbb{Z}/24\mathbb{Z})^\times \simeq \mathbb{F}_2^3$ isomorphism and the Steane `[[7, 1, 3]]` quantum CSS code.
- **Card 40.** Forged from Statistical Physics (bootstrap / 2-core percolation & Molloy–Reed criticality), extends Card 37 by proving exact bipartite handshaking (`sum_degB_eq_edges`, `sum_degR_eq_edges`), 2-core invariance under parallel leaf peeling (`twoCore_preserves_every_subgraph`), and the exact converse of Card 37's Euler–Forest bound (`edges_ge_vertices_forces_nonempty_twoCore`: $|B|+|R|\le |E| \implies \exists$ nonempty 2-core subgraph $K \subseteq E$), whose contrapositive (`twoCore_empty_implies_edges_lt_vertices`) upgrades Card 37 to a zero-witness computable acyclicity certificate (`twoCoreIter k E = []` $\implies |E|+1 \le |B|+|R|$, chaining to `twoCore_empty_forces_goldbach`). Also proves the exact `Int` Molloy–Reed variance identity `molloy_reed_variance_identity` (`[propext, Quot.sound]`), 0-axiom criticality on 2-regular cycles (`molloy_reed_zero_of_two_regular`), and supercriticality `molloy_reed_ge_three_of_hub` (`[propext, Quot.sound]`), plus `percolation_twoCore_and_molloy_reed_demo` verifying subcritical (`Q_MR = -2`), critical (`Q_MR = 0`), and supercritical (`Q_MR = +6`) phases.
- **Card 41.** Forged from Condensed-Matter Physics (1D Penrose / Fibonacci quasicrystals & cut-and-project schemes), proves exact Sturmian prefix telescoping (`sturmian_prefix_sum_eq_floor`), the uniform window sandwich (`sturmian_window_sandwich`), sub-unit discrepancy `|q(S(a+L)-S(a)) - Lp| < q` (`sturmian_discrepancy_lt_q`, all `[propext, Quot.sound]`), and 1-balance (`sturmian_balance_bound`). For any coprime $a, b$ ($M = a+b$), proves `coprime_floor_sum_eq_sub_one`, `inBeattyLattice_iff_floor_jump` (`[propext, Quot.sound]`), and the exact zero-overlap zero-gap complementary Beatty partition of $\{1, \dots, a+b-2\}$ (`coprime_beatty_exact_partition`), chaining with `fib_coprime_succ` (`[propext, Quot.sound]`) to prove `fibonacci_quasicrystal_tiling`, plus 0-axiom kernel witness `quasicrystal_sturmian_beatty_demo` on $(F_6, F_7, F_8) = (8, 13, 21)$.
- **Card 42.** Distilled from the Round-38 non-sieve thin-shell probe ($H = 4 d_{\text{lo}}^2$), proves exact smooth–rough splitting (`smoothRoughSplit_mul`, `smoothRoughSplit_rough_not_dvd`), exact window multiplicative-mass conservation (`window_smooth_rough_mass_conservation`), zero-sieve large-prime-factor existence (`chebyshev_mass_forces_large_prime_factor`), exact mixed-leakage decomposition (`window_mixed_leakage_decomposition`, `chebyshev_mass_beats_mixed_forces_pure_rough`), fixed-modulus pre-sift union bound (`presift_union_bound_forces_rough`), and the chained thin-shell Goldbach criterion (`thin_shell_chebyshev_forces_goldbach`), all using standard axioms, plus 0-axiom witness `chebyshev_mass_and_smooth_leakage_demo`. Bounding `mixedRoughLeakage` asymptotically as $N \to \infty$ remains open.
- **Card 43.** Route B (bilinear/dispersion pillar beyond 1D linear sieves): proves pure-`Int` Dirichlet convolution commutativity, associativity, and identity (`dirConv_comm`, `dirConv_assoc`, `dirConv_delta1_left`), the exact abstract Vaughan identity (`abstract_vaughan_identity`: $\Lambda = G + F*L - (F*G)*\zeta + F_{\text{hi}}*(\zeta * G_{\text{hi}})$ for any Möbius-invertible pair), exact Type-II support separation (`vaughan_typeII_zero_le_mul`: vanishing for all $1 \le n \le UV$), and Type-II bilinear Cauchy–Schwarz + diagonal/off-diagonal dispersion split (`typeII_bilinear_cauchy_schwarz`, `typeII_dispersion_split`), all using standard axioms, plus witness `vaughan_bilinear_demo` on $1..30$.
- **Card 44.** Route B Pillar 2 (connecting directly to Card 43's Type-II dispersion): over an axiomatic non-trivial quadratic character `QuadCharMod p`, proves complete character-sum vanishing (`quadChar_complete_sum_zero`), diagonal correlation `p - 1` (`quadChar_shifted_corr_zero`, `[propext, Quot.sound]`), exact Paley–Jacobsthal off-diagonal `-1` cancellation (`quadChar_shifted_corr_nonzero`: $\sum_{x<p}\chi(x)\chi(x+h) = -1$ for $p\nmid h$), exact weighted dispersion `quadChar_bilinear_dispersion_exact` ($p\|\beta\|_2^2 - (\sum \beta)^2$), Paley–Jacobsthal variance `|K|(p - |K|)` (`paley_jacobsthal_variance_exact`), and Type-II bilinear square-root cancellation `typeII_quadChar_sqrt_saving` ($B^2 \le p \|\alpha\|_2^2 \|\beta\|_2^2$), all using standard axioms, plus witness `char_sum_dispersion_demo` at $p = 7, 11, 13$.
- **Card 45.** Route B Pillar 3 (Weyl differencing & Burgess $L^4$ amplification): proves Weyl shift-averaging Cauchy–Schwarz (`weyl_shift_cauchy_schwarz`), pure-`Int` $L^4$ Hölder amplification (`holder_L4_sumI`: $(\sum F)^4 \le |M|^3 \sum F^4$), exact 4-fold moment expansion (`burgess_L4_quad_expansion`, `[propext, Quot.sound]`), and the conditional Burgess $L^4$ bound (`burgess_L4_conditional_bound`: $\sum_{x<p}(\sum_{k\in K}\chi(x+k))^4 \le 3 p |K|^2 + |K|^4 W_{\text{weil}}$), plus witness `burgess_L4_weyl_demo`.
- **Card 46.** Route B Pillar 4 (Trilinear $L^3$ circle-method minor-arc domination): proves `trilinear_L3_minor_arc_bound` ($|\sum F^3| \le M \sum F^2$), asymmetric `trilinear_uvw_Linf_L2_bound` ($2|\sum uvw| \le M \sum(v^2+w^2)$), `trilinear_L3_major_arc_survival` ($M E_2 < R_{\text{major}} \implies 0 < R_3$), and exact `k = 3` vs. `k = 2` horizon separation `trilinear_beats_bilinear_horizon` (`[propext, Quot.sound]`), plus witness `trilinear_L3_circle_demo`.
- **Card 47.** Route B Form-II End-to-End Master Theorem (`RouteBTrilinearBilinearMaster`): genuinely chains Cards 43–46 without assuming `|F(a)| ≤ M` as a hypothesis. Proves pure-`Int` root extraction `abs_le_of_sq_le` and `abs_le_of_pow4_le` (`[propext, Quot.sound]`), `routeB_end_to_end_trilinear_master` (deriving `|F(a)| ≤ M_I + M_II` from Card 44's `typeII_quadChar_sqrt_saving` and feeding it into Card 46's `trilinear_L3_minor_arc_bound` to conclude `0 < R_3`), and `routeB_L4_burgess_trilinear_master` (parallel $L^4$-amplified chain via Card 45's `holder_L4_sumI`), plus certified `quadChar7 : QuadCharMod 7` and `routeB_end_to_end_witness_at_p7` directly invoking `routeB_end_to_end_trilinear_master` (`R_major = 103 > 102`), all using standard axioms.
- **Card 48.** Route A Parity-Horizon Obstruction Master Theorem (`ParityHorizonObstructionMaster`, dual to Card 47): anchored by the 0-axiom Form-I Mother Principle `horizon_detector_blindness_mother`, formalizes three exact parity horizons: (I) `css_logical_operator_horizon_blind` ($\delta \in \ker(H_Z)$ preserves all $\mathbb{F}_2^r$ CSS checks) and `linear_modQ_horizon_blind` / `bilinear_modQ_horizon_blind` (mod-$Q$ residue equinumerosity blinds every $Q$-periodic linear and bilinear/Ramanujan/Delsarte detector); (II) `selberg_parity_involution_horizon` (`[propext, Quot.sound]`: parity-balanced linear sieves satisfy `L(w_odd + w_even) = L(2 * w_even)`, accepting a 100% prime-free adversary) and `thin_shell_rough_all_semiprimes` (every $d_{\text{lo}}$-rough composite $< (d_{\text{lo}}+1)^3$ is an exact semiprime $p q$ with $\Omega = 2$, explaining Gap $\Delta_{21}$); (III) `k2_parseval_horizon_adversary` (`[propext, Quot.sound]`) and `horizon_dichotomy_k2_blocked_k3_escapes` (on the exact same minor-arc spectrum with $M E_2 < S R_{\text{major}} \le S E_2$, bilinear $k=2$ admits a unit-phase adversary with $R_2 \le 0$ while trilinear $k=3$ strictly escapes with $0 < R_3$), plus witness `parity_horizon_master_demo`.
- **Card 49.** Multi-Cell Parallel Dialysis & Short-Interval Exceptional-Set Precipitation (`ParallelCellOsmosisExceptionalSet`, bridging Cards 47 & 48): proves `minor_arc_L4_bath_cap` (`[propext, Quot.sound]`: $\sum F^4 \le M^2 E_2$), `excCount_add_precipCount` (`[propext, Quot.sound]`), the exact Chebyshev/Markov exceptional-set cap `parallel_osmosis_exceptional_count_bound` ($\mathrm{excCount} \cdot R_{\min}^2 \le \sum E_{\text{minor}}^2$), and the Form-II end-to-end breakthrough theorems `end_to_end_parallel_cell_precipitation` and `parallel_osmosis_breaks_single_cell_horizon` (proving that even when every single cell is blocked by Card 48's `R_min ≤ E_2` horizon, coupling `|𝒩|` cells in parallel with Bessel bath $C M^2 E_2 < K R_{\min}^2$ unconditionally precipitates at least $|\mathcal{N}| - (K - 1)$ cells with $0 < R_2(N)$), plus witness `parallel_cell_osmosis_demo` (`R_min = 5 ≤ 16`, 5 cells, `64 < 75` forcing ≥ 3 precipitating cells).
- **Card 50.** Quantum Unitary Interference, Discrete Spectral Trace Formula & Bell–CHSH Boundary (`QuantumInterferenceTraceAndBell`): proves `classical_nonneg_two_step_pos` (`[propext, Quot.sound]`: non-negative kernels cannot destructively cancel), `quantum_hadamard_destructive_interference` (`[propext, Quot.sound]`: ±1 Hadamard achieves exact cancellation `0` and constructive `2`), `orthogonal_norm_conservation`, the Selberg/Kuznetsov-style `discrete_spectral_trace_formula` ($\mathrm{Tr}(A) = \sum \lambda_r$) and `discrete_trace_sq_eq_eigenvalue_sq` ($\mathrm{Tr}(A^2) = \sum \lambda_r^2$), `chsh_deterministic_bound` & `chsh_lhv_mixture_bound` ($|\sum w S_{\text{CHSH}}| \le 2\sum w$), and `tsirelson_beats_classical_chsh_sq` (`[propext, Quot.sound]`: $8 W^2 > 4 W^2$), plus witness `quantum_interference_trace_bell_demo`.
- **Card 51.** Quantum Chaos / GUE Spectral Repulsion & Bath Compression (`QuantumChaosRepulsionBathCompression`, upgrading Card 49): motivated by real Goldbach residual anti-bunching on `[50000, 51998]` (`Var(∑ E)/(H·Var(E)) = 0.1156` at `H = 32`, `8.65×` compression), proves `block_sq_eq_diag_add_offdiag`, `block_sq_le_diag_of_neg_cov`, `repulsion_compressed_block_precipitates`, `neg_cov_block_precipitates`, and `repulsion_beats_card49_incoherent_bath` (even when Card 49's incoherent bath fails with $|B|R_{\min}^2 \le D$, rational spectral repulsion $q(\sum E)^2 \le r D$ with $r D < q(|B|R_{\min})^2$ still unconditionally precipitates `∃ N ∈ B, 0 < R_2 N`), plus witness `quantum_chaos_repulsion_demo` (`D = 122 ≥ 100`, `offDiagCov = -118 < 0`).
- **Card 52.** Inverted Goldbach / Pure-Semiprime Universe Obstruction (`PureSemiprimeUniverseObstruction`): proves `pure_semiprime_has_tiny_band_prime_factor`, `pure_semiprime_universe_forces_flux_ge_window` (if Goldbach fails on a $d_{\text{lo}}$-rough cubic shell, `|W| ≤ totalTinyFlux`), and `pure_semiprime_flux_deficit_forces_goldbach`. Constructively (`[propext, Quot.sound]`) proves the exact **quartic–cubic sieve impossibility** `quartic_cubic_sieve_impossibility` (`d_lo² < D ∧ D² ≤ H ∧ H ≤ d_lo³ → False` for all `d_lo ≥ 1`), `linear_sieve_forces_cubic_overflow`, and `beyond_bv_corridor_nonempty` (there exist integer parameters `d_lo² < D < H ≤ d_lo³` with `H < D²` for each `d_lo ≥ 2`). The flux theorem gives a prime complement. A prime pair additionally requires prime sources. See `pure_semiprime_universe_demo`.
- **Card 53.** Black-Box Sub-Band Weighted Parity-Tax Ledger & Heavy-Core Immunity (`SubBandParityTaxLedger`): distilled from the `N = 300,000` (`d_lo = floor(N^0.10)`) black-box semiprime mass-spectrometry audit (`70.4%` in light+middle bands `α ∈ [0.10, 0.35]`, `29.6%` in heavy symmetric core `α ∈ [0.35, 0.50]`). Proves `subband_elimination_quantitative_margin`, `subband_elimination_forces_prime_pos`, `critical_ctrl_tax_savings_iff`, and `classical_two_x_sieve_blocked_when_B_ge_A` constructively (`[propext, Quot.sound]`), plus `heavy_core_immunity_breakthrough` (leaving `B_heavy` 100% untouched at full `2×` tax still forces `0 < A` whenever controllable-band savings exceed `2B - M_lower`) and certified `N = 300,000` witness `subband_parity_tax_demo_N300000`.
- **Card 54 (60th-Module Milestone / Synthesis Master III).** Goldbach Horizon & Precipitation Grand Master (`HorizonAndPrecipitationGrandMaster`): unifies Cards 46–53 under two Form-I Mother Theorems — `universal_energy_precipitation_mother` (`[propext, Quot.sound]`, deriving Card 46/47 trilinear escape, Card 49 parallel osmosis, Card 51 GUE repulsion, and Card 53 heavy-core immunity as direct corollaries) and `universal_horizon_invariance_mother` (0 axioms, paired with Card 48's `k = 2` Parseval blockade and Card 52's quartic–cubic impossibility) — plus the Form-II `horizon_escape_four_pathway_master` over `SharedHorizonEscapeContext` and strict separation witness `horizon_precipitation_grand_demo`.
- **Card 55.** Integer ABC to Erdős #364 Bridge (`AbcToErdos364Bridge`): connects cleared-power integer ABC at `ε = 1/6` (`AbcIntegerSixth K`: `c^6 ≤ K^6 * rad(abc)^7`) to `erdos-364/` and Cards 33 & 36. Proves constructive Gauss Euclid's lemma (`prime_dvd_mul`, `[propext, Quot.sound]`), defines computable `rad`, and proves `powerful_rad_sq_dvd`, `powerful_rad_sq_le`, `rad_triple_prod_le`, `abc_implies_erdos364_triple_bound` (any three consecutive powerful numbers satisfy `n + 1 < K^4`), and `abc_effective_closes_erdos364` (reducing Erdős #364 to finite verification below `K^4`), plus certified Pell-pair witness `abc_erdos364_bridge_demo` (`rad 8 = 2`, `rad 9 = 3`, `rad 288 = 6`, `rad 289 = 17`, `rad(1·80·81) = 30 ≤ 2·3·10`), all using standard axioms.

## A fixed-target proof across six modules

[CycleReflection.lean](fusion/CycleReflection.lean) imports `ParityCycles` and Cards 12, 17, 21, 28 and 48. Given opposite sign paths, `cycle_reflection_pair` forces a row with two negative Liouville signs and a composite larger summand. Its three largest prime factors, counted with multiplicity, seed the orbits of $\Psi_N(p)=\operatorname{gpf}(N-p)$. At any step, flux below three over a band containing all primes up to $\sqrt N$ suffices for a prime pair.

For even $N$ and roughness $z\ge2$, `two_step_iff` gives an exact test on these orbits. At a current point $p$, the complement $N-p$ is prime exactly when $3\max(p,\Psi_N(p))>N$. The second certificate at $65536$ hits at step 8, one step before flux drops below three. At $47156$ all three orbits enter an eight-cycle without a hit. Choosing the factor 7 instead of 29 from $47156-263$ gives $7+47149$. General certificate construction and the choice of branches remain open.

## Finite switching and local branch selection

[FiniteSwitching.lean](fusion/FiniteSwitching.lean) charges one switch for choosing a prime factor other than the greatest. `select_exit` strips factors of a specified set by repeated gcd and extracts an outside factor when one exists. For a reachable goal, `finite_switching` bounds the minimum cost by the number of odd primes $q\ne p_0$ with $(q+1)^2+2\le N$. The rank in `ranked_switching` need only decrease between designated starting points of orbit segments.

The three sources at $47156$ each need exactly one switch. Starting from 3 at $94$ requires two. At $6142$ the first certificate forces sources in a set closed under every prime-factor edge. No switching strategy can reach a pair from them. Changing the forward path permits a fresh start at 23 and a switch to 29. Section 10 of the [research note](ParityCycles.zh-CN.md) gives the hypotheses and witnesses.

## Rebuilding a sign path

[Reseeding.lean](fusion/Reseeding.lean) proves that at $128$ one fixed closed set without a hit contains every seed from either side of every admissible double-negative row with a composite summand. The example uses auxiliary rows with repeated factors. At $6142$, splitting just one row through $\gcd(319,341)=11$ places an outside prime in the larger summand of the new double-negative row. Section 11 of the [research note](ParityCycles.zh-CN.md) gives the local sign criterion and the limits of the bounded construction.

## Research notes

[Sign implications at a fixed even target](ParityCycles.zh-CN.md) (Chinese). [ParityCycles.lean](ParityCycles.lean) proves that opposite paths with freely assigned cofactor signs force a negative pair whose larger summand is composite. Run `python unified/check_parity_cycles.py` to verify seven squarefree certificates, the local replacement, branch choices, closed sets and the rational slopes used in the first construction.

Two further arguments are on paper. Yu's valuation bound rules out polynomial path length in $m$ at $N=16^m$ for a fixed set of coefficient primes. Green–Tao progressions yield infinitely many other targets with two shortest three-step paths and coefficients of order $\sqrt N$. Neither result gives prime pairs.

## Quick Verification

Run from the repository root with Lean 4.36.0.

`python unified/check_unified.py` builds the standalone modules and cross-module proofs in a temporary directory, imports them together and checks every declaration for transitive dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Set `LEAN` to select the executable. Totals include generated declarations. This check does not establish external estimates or empirical counts.

For Card 53, the recount at $N=300000$ used prime sources $p<N$ with $N-p>1$ coprime to 6. The prime and semiprime counts were 7830 and 12054, with 6111 further entries having at least three factors counted with multiplicity. The semiprime split at least prime factor $\le82$ gives 8489 and 3565. The ledger uses only the first two classes. The multiplier 1.50 is an input to the example.

```sh
python unified/check_unified.py
python unified/check_parity_cycles.py
```
