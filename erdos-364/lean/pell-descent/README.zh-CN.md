# 三连强幂数的 Pell 下降定理

[← 目录](../../README.zh-CN.md) · [English](README.md) · 简体中文

**若存在最小的三连强幂中心，它的 Pell 指数必定无平方因子。** 证明的关键是有两个下降位置可选。若 $p^2$ 整除指数，将指数除以 $p$ 或 $p^2$，至少有一种选择能保留三连强幂性。

本文记录候选原创成果及其 [Lean 证明](PellDescent.lean)。原创优先权尚未核实。这些结论给出了 [Erdős 第 364 题](https://www.erdosproblems.com/364) 反例的必要条件，三连强幂数是否存在仍未解决。

## 局部判据

若一个正整数的每个素因子都至少出现两次，就称它为强幂数。若 $x>1$ 且 $x-1,x,x+1$ 都是强幂数，称 $x$ 为**中心**。考察偶数项模 4 的余数可知 $4\mid x$（`middle`）。记 $F(z)=(z-1)z(z+1)$。

取整数 $D>1$ 及方程 $z^2-Dv^2=1$ 的整数解 $z>1,v>0$。设整数 $m>1$，且

$$
X+Y\sqrt D=(z+v\sqrt D)^m.
$$

若 $X$ 是中心，则 $z<X$，且 `conicDescent` 给出

$$
z\text{ 是中心}\quad\Longleftrightarrow\quad
\text{对每个素数 }p\mid\gcd(m,F(z)),\quad p^2\mid F(z).
$$

为什么只需检查 $m$ 的素因子？递推式保证 $m$ 为奇数且 $4\mid z$，所以 $F(z)$ 的三个因子两两互素。若素数 $p$ 在 $z$ 中恰好出现一次，为使 $p^2\mid X$，必须有 $p\mid m$（`middleIndex`）。再看两端，写成 $Y=vt$，则 $X^2-1=(z^2-1)t^2$。对每个素数 $p\mid z^2-1$，都有 $p\mid t$ 当且仅当 $p\mid m$（`endpointFactor`）。这就覆盖了所有可能只出现一次的素因子。

## 双步下降与最小中心

令 $x_i+y_i\sqrt D=(A+B\sqrt D)^i$，其中 $A>1$、$B>0$ 且 $A^2-DB^2=1$。若 $x_k$ 是中心且素数 $p$ 满足 $p^2\mid k$，取 $z=x_{k/p^2}$ 和 $w=x_{k/p}$，则 $1<z<w<x_k$。

* 若 $p\nmid F(z)$，对 $p^2$ 次幂应用局部判据，得到 $z$ 是中心。
* 若 $p\mid F(z)$，中间的 $p$ 次幂保证 $p^2\mid F(w)$（`repair`）。再对 $p$ 次幂应用局部判据，得到 $w$ 是中心。

因此 `doubleDescent` 推出 `minimalIndex`。对最小中心，每个素数 $p\mid k$ 还必须在 $F(x_{k/p})$ 中**恰好出现一次**（`minimalObstruction`）。

## 改变 Pell 方程的系数

写成 $D=ds^2$，其中 $d$ 无平方因子。映射 $(X,Y)\mapsto(X,sY)$ 保持中心不变，换曲线后可以寻找第二坐标不被 $s$ 整除的根。若 $(A,sB)$ 相对于新曲线基本解 $(a,b)$ 的指数为 $r$，则新指数为 $m=rk$。

当 $D\equiv7\pmod8$ 时，`normalizeAxis` 证明最小中心对应的 $m$ 为无平方因子的奇数，$\gcd(m,b)=1$，并且 $d$ 的每个素因子都整除 $m,b$ 中恰好一个。这些条件仍允许 $m=1$。

## 定理三：跨双曲线基本解下降定理

取 $4\mid z$、$z>1$、$d=z^2-1$（此处不要求 $d$ 无平方因子），并取 $4z^2-1$ 的因子 $s>1$。令

$$
X=4z^3-3z,\qquad Y=(4z^2-1)/s.
$$

点 $(X,Y)$ 是系数 $D=ds^2$ 对应的基本解。换到系数为 $d$ 的曲线后，$(X,sY)$ 是 $(z,1)$ 的三次幂。前三个正整数次幂的第二坐标依次为 $1,2z,4z^2-1$，只有第三个能被 $s$ 整除。

**若 $X$ 是中心**，则对更小的整数 $z<X$，[`crossCube`](PellDescent.lean#L540-L571) 给出以下充要条件。

$$
z\text{ 是中心}\quad\Longleftrightarrow\quad 9\mid z(z^2-1).
$$

取 $z=900t+288$、整数 $t\ge0$、$s=5$，则**只要** $X$ 是中心，就能下降（[`crossFamily`](PellDescent.lean#L572-L595)）。这一族参数没有保证实际存在三连强幂数，也没有保证构造的 $D$ 等于从两端素因子根基数得到的系数。

## 背景与验证

[第 001 项](../pell-index-divisibility/README.zh-CN.md) 介绍了 Walker 的性质 Q 及 Sanna 关于 Lucas 数列的结果。本文沿用其中的递推式和 `forcedPell`，重点研究三项同时满足强幂性的判据和双步下降。

安装 elan 后，从仓库根目录运行以下命令。项目使用 Lean 4.36.0 和[固定版本的 Mathlib](lakefile.toml)。

```sh
cd erdos-364/lean/pell-descent
lake update
lake exe cache get
lake env lean PellDescent.lean
```

公理检查均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。同一文件也验证了[第 004 项的局部障碍与有界高度桥梁定理](../../notes/004.zh-CN.md)。
