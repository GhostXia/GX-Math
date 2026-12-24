# `unified/` · 跨专题大融合：素幂赋值动力与算术可观测性

[English](README.md) · 简体中文 · [卡 1：精确动力与赋值刚性](UnifiedObservabilityDynamics.lean) · [卡 2+3：双误差稳健可观测性](RobustObservability.lean)

本目录将 `GX-Math` 三个独立专题熔炼为统一的零依赖纯 Lean 4.36.0 理论：
- [`erdos-364/`](../erdos-364/README.zh-CN.md)：强幂数（`IsPowerful n`：$\forall p \mid n,\; p^2 \mid n$）；
- [`divisor-dynamics/`](../divisor-dynamics/README.zh-CN.md)：最小公倍数整除轨道 $x_{t+1} = \operatorname{lcm}(x_t, D(x_t))$、终值重数上界 $v_p(x_k) \le m - 1$ 与不同素因子个数 $\omega(x_k)$；
- [`parity-tools/`](../parity-tools/README.zh-CN.md)：$m$-截断 $p$-adic 赋值等价 `SameMTruncVal m`、可观测性别名核与双线性约数观测量 $\tau = \zeta * \zeta$。

## 四条无条件统一主定理（[UnifiedObservabilityDynamics.lean](UnifiedObservabilityDynamics.lean)）

1. **动力可观测性不变性（`mFree_orbit_preserves_trunc_equiv`）**（仅 `[propext, Quot.sound]`）：
   若整除动力规则 $D$ 是 $m$-无幂可观测的（`SameMTruncVal m x y → D x = D y`），则从任意两个 $m$-截断赋值等价的起点 $x_0, y_0$ 出发的轨道对**一切步数 $t \ge 0$** 保持 $D(x_t) = D(y_t)$ 且 `SameMTruncVal m x_t y_t`。
2. **强幂—根式动力别名与双线性严格分离（`powerful_orbit_aliased_but_tau_separated`）**：
   任意强幂数 $n > 1$ 与其无平方因子根式 $r$ 在一切无平方因子整除动力规则下沿整条轨道产生完全相同的规则输出 $D(x_t) = D(y_t)$，但单一双线性卷积观测量 $\tau = \zeta * \zeta$ 严格将其分离：$\tau(r) < \tau(n)$。
3. **严格整除轨道 $\tau$-增长定理（`strict_div_orbit_tau_growth`）**：
   沿任意严格增长的整除链 $x_0 \mid x_1 \mid \cdots \mid x_k$（$x_t < x_{t+1}$），均有 $\tau(x_0) + k \le \tau(x_k)$。
4. **跨专题主不等式（`divCount_le_pow_omega` & `mFree_orbit_omega_lower_bound`）**：
   对任意 $m \ge 2$ 与任意 $m$-无幂终值 $x_k$，无条件证明 $\tau(n) \le m^{\omega(n)}$，从而把轨道长度 $k$、重数上限 $m-1$ 与不同素因子数 $\omega(x_k)$ 锁死为统一不等式：
   $$\tau(x_0) + k \le \tau(x_k) \le m^{\omega(x_k)}。$$

## 卡 2 + 卡 3：双误差稳健可观测性主定理（[RobustObservability.lean](RobustObservability.lean)）

将卡 1 的零噪声精确刚性升级为**抗双重扰动 $Y = Z + G + L$ 的定量稳健理论**（$G \in \ker \mathcal{O}$ 为任意大整除盲区误差，$L$ 为 $L^2$ 能量误差）：
1. **双误差稳健分离下界（`robust_dual_error_separation` & `robust_dual_error_pos`）**：对任意正交于盲区核的对偶见证 $y$（$\langle y, G \rangle = 0$），只要 $\|y\|_2^2 E^2 < (\langle y, Y \rangle - M)^2$，则无条件保证 $M < \langle y, Z \rangle$；
2. **短箱子周期对消与余项剥离（`box_periodic_cancellation_bound`）**：对任意 $q$-周期有界核 $P$，证明 $\bigl|\sum_{i<H} P(n_0+i) - \lfloor H/q \rfloor S\bigr| \le B (H \bmod q)$；
3. **抗双误差的筛权 $2k$-阶矩例外集界（`robust_dual_error_exceptional_bound`）**：当投影消去盲区误差 $G$ 后，任意大的 $G$ 对例外集筛权零影响，仅受 $L$ 的 $2k$-阶矩控制。

## 快速复核

```bash
lean unified/UnifiedObservabilityDynamics.lean
lean unified/RobustObservability.lean
```
