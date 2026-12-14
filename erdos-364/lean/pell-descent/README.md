# Pell descent for three consecutive powerful numbers

[← Index](../../README.md) · English · [简体中文](README.zh-CN.md)

**If a least triple exists, its Pell index is squarefree.** The key is a choice of two smaller points. If $p^2$ divides the index, at least one of the points obtained by dividing the index by $p$ or by $p^2$ is the center of a smaller powerful triple.

This research note records candidate original results and their [Lean proofs](PellDescent.lean). Priority remains unverified. The results give necessary conditions for a counterexample to [Erdős problem 364](https://www.erdosproblems.com/364). They leave the existence question open.

## The local test

Call $x>1$ a **center** when each of $x-1,x,x+1$ is powerful, meaning that each prime divisor occurs at least twice. Necessarily $4\mid x$ by considering the even terms modulo 4 (`middle`). Write $F(z)=(z-1)z(z+1)$.

Let $z>1$ and $v>0$ solve $z^2-Dv^2=1$ in integers with $D>1$. Suppose $m>1$ and

$$
X+Y\sqrt D=(z+v\sqrt D)^m.
$$

If $X$ is a center, then $z<X$, and `conicDescent` gives

$$
z\text{ is a center}\quad\Longleftrightarrow\quad
p^2\mid F(z)\text{ for every prime }p\mid\gcd(m,F(z)).
$$

Why do only primes of $m$ matter? The recurrence forces $m$ odd and $4\mid z$, so the three factors of $F(z)$ are pairwise coprime. A prime occurring once in $z$ must divide $m$ for its square to divide $X$ (`middleIndex`). For the endpoints, write $Y=vt$. Then $X^2-1=(z^2-1)t^2$. For each prime $p\mid z^2-1$, we have $p\mid t$ exactly when $p\mid m$ (`endpointFactor`). This accounts for every possible missing square.

## Two steps and the least center

Write $x_i+y_i\sqrt D=(A+B\sqrt D)^i$ with $A>1$, $B>0$ and $A^2-DB^2=1$. Suppose $x_k$ is a center and $p^2\mid k$ for a prime $p$. Put $z=x_{k/p^2}$ and $w=x_{k/p}$. Then $1<z<w<x_k$.

* If $p\nmid F(z)$, the test at degree $p^2$ gives a center at $z$.
* If $p\mid F(z)$, the intermediate $p$-th power gives $p^2\mid F(w)$ (`repair`). The test at degree $p$ gives a center at $w$.

Thus `doubleDescent` implies `minimalIndex`. For the least center, every prime $p\mid k$ must also occur **exactly once** in $F(x_{k/p})$ (`minimalObstruction`).

## Changing the Pell coefficient

Write $D=ds^2$ with $d$ squarefree. The map $(X,Y)\mapsto(X,sY)$ keeps the center fixed and allows roots whose second coordinate need not be divisible by $s$. If $(A,sB)$ has index $r$ relative to the fundamental solution $(a,b)$ for $d$, the new index is $m=rk$.

For a least center with $D\equiv7\pmod8$, `normalizeAxis` proves that $m$ is odd and squarefree, $\gcd(m,b)=1$, and each prime dividing $d$ divides exactly one of $m,b$. The case $m=1$ remains possible under these tests.

## Theorem 3. Descent of a fundamental solution across Pell curves

Let $4\mid z$, $z>1$, $d=z^2-1$ (here $d$ need not be squarefree), and $s>1$ divide $4z^2-1$. Set

$$
X=4z^3-3z,\qquad Y=(4z^2-1)/s.
$$

The point $(X,Y)$ is fundamental for $D=ds^2$. On the curve for $d$, the point $(X,sY)$ is the cube of $(z,1)$. Indeed, the first three second coordinates are $1,2z,4z^2-1$, and only the third is divisible by $s$.

**If $X$ is a center**, the smaller integer $z<X$ satisfies the following criterion by [`crossCube`](PellDescent.lean#L540-L571).

$$
z\text{ is a center}\quad\Longleftrightarrow\quad 9\mid z(z^2-1).
$$

For $z=900t+288$, $t\ge0$, and $s=5$, this descent always applies **if** $X$ is a center ([`crossFamily`](PellDescent.lean#L572-L595)). This family supplies parameters, without asserting that any triple exists or that this $D$ equals the coefficient obtained from the radicals of the endpoints.

## Background and verification

[Entry 001](../pell-index-divisibility/README.md#prior-work) discusses Walker's property Q and Sanna's Lucas sequence results. The recurrence and `forcedPell` are reused here. The focus of this note is the simultaneous test for all three terms and the two-step descent.

From the repository root, with elan installed, use Lean 4.36.0 and the [pinned Mathlib revision](lakefile.toml).

```sh
cd erdos-364/lean/pell-descent
lake update
lake exe cache get
lake env lean PellDescent.lean
```

The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The same file also verifies [entry 004 on local obstructions and bounded-height lifting](../../notes/004.md).
