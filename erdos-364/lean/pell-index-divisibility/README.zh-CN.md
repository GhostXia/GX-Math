# Pell 递推步数整除定理

[← 返回目录](../../README.zh-CN.md) · [English](README.md) · 简体中文

## 定理与证明

设 D > 1 为整数，(A,B) 是 A² − DB² = 1 的正整数解，且 B 最小。对任意非负整数解 x² − Dy² = 1，存在整数 k ≥ 0，使得

    x + y√D = (A + B√D)^k,     gcd(D,y) ∣ kB.

这里 k 是从 (1,0) 出发的递推步数。存在性由 Pell 下降法得到，附带的 Lean 证明也验证了这一步。

当 k = 0 时结论显然。当 k ≥ 1 时，展开右边，√D 的系数中只有一次项不一定含因子 D，故

    y ≡ kB A^(k−1)  (mod D).

因为 A² ≡ 1 (mod D)，可以消去 A 的幂。因此实际上 gcd(D,y) = gcd(D,kB)。Lean 中的 `forcedPell` 通过递推保持同余式 Ay ≡ kBx (mod D)，形式化了上面定理所需的整除方向。

## 强幂数应用

记 rad(r) 为 r 的不同素因子之积。设正整数 m、n 满足 m = rad(m)² a 和 n = rad(n)² b，取 D = ab > 1，基本解如上。若非负整数 X、t 满足 X² = mnt² + 1，则取 x = X，y = rad(m)rad(n)t 即得到 Pell 解。

对任意素数 p，若 p ∣ ab，则 p 整除 m 或 n，从而 p ∣ y。由定理得 p ∣ kB。于是 **若 p ∣ ab 且 p ∤ B，则 p ∣ k**。这就是 `pairIndex`。

## 与已有结果的关系

**强幂数应用中的步数限制至少可追溯到 1976 年。** David T. Walker 在 [Consecutive Integer Pairs of Powerful Numbers and Related Diophantine Equations，第 112–113 页](https://fq.math.ca/Scanned/14-2/walker.pdf#page=2) 中，把 D 的每个素因子都整除解的第二坐标这一条件称为性质 Q。上面的 y = rad(m)rad(n)t 自动满足这一条件。

Walker 在第 2 节假设 D 无平方因子。公式 (3) 给出了上面的二项式展开。对正 Pell 方程，定理 2.2 和 2.5 合起来说明，满足性质 Q 的正解恰好出现在下列整数的正倍数步上。

    ∏ { p 素数 | p ∣ D 且 p ∤ B }

这里使用正 Pell 方程的基本解。Walker 的乘积只列奇素数，因为当 D 无平方因子且为偶数时，模 4 即知 B 必为偶数。

`pairIndex` 允许 D = ab 含平方因子，也允许任意满足方程的 t。Walker 公式 (3) 中的展开对这样的 D 仍成立，所以相同的步数限制直接成立。

具体可取 D = 8、基本解 (3,1)。第 1 步的第二坐标是 1，第 2 步为 (17,6)。此时 2 也必须计入乘积。取 m = 32、n = 1、t = 3、X = 17 就得到这个例子。

上述素数判据可由经典 Lucas 序列理论推出。令 U₀ = 0，U₁ = 1，Uₖ₊₂ = 2A Uₖ₊₁ − Uₖ，则 y = B Uₖ，判别式为 4DB²。若 p ∣ D，则 p 的首次出现指标为 p，故对正整数 k，p ∣ Uₖ 当且仅当 p ∣ k。参见 Carlo Sanna (2016), [The p-adic valuation of Lucas sequences, Lemma 2.1 (iv)–(v)](https://www.fq.math.ca/Papers1/54-2/Sanna02242016.pdf#page=3)。本文记录这一应用及 Lean 实现，不主张首创。

## 复核 Lean 证明

仓库固定了 Lean 4.36.0 和 [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。安装 elan 后，在仓库根目录运行

```sh
cd erdos-364/lean/pell-index-divisibility
lake update
lake exe cache get
lake env lean PellIndex.lean
```

[证明文件](PellIndex.lean) 末尾列出两条定理的公理依赖。最初的[公开 Gist](https://gist.github.com/GhostXia/97277d5d288f91a55d5d0c810c161462) 保留了查到 Walker 论文前的版本。
