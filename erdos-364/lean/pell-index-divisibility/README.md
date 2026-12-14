# Index divisibility in Pell recurrences

[← Index](../../README.md) · English · [简体中文](README.zh-CN.md)

Which steps of a Pell recurrence can produce a solution whose second coordinate is divisible by every prime dividing $D$? This repository gives a Lean 4 proof of an index constraint and applies it to pairs of powerful numbers.

## Theorem and proof

Let $D > 1$ be an integer, and let $(A,B)$ be the positive integer solution of $A^2-DB^2=1$ with the smallest $B$. For every nonnegative integer solution of $x^2-Dy^2=1$, there is an integer $k \ge 0$ such that

$$
x+y\sqrt D=(A+B\sqrt D)^k,\qquad \gcd(D,y)\mid kB.
$$

The index $k$ counts steps from $(1,0)$. The [Lean proof](PellIndex.lean) uses descent to show that every solution occurs in the recurrence.

For $k=0$, the divisibility claim is immediate. For $k\ge 1$, expand the power. Every contribution to the coefficient of $\sqrt D$ except the linear term contains a factor of $D$, so

$$
y \equiv kB A^{k-1} \pmod D.
$$

Since $A^2\equiv 1\pmod D$, the factor $A^{k-1}$ is invertible modulo $D$. This gives the stronger equality $\gcd(D,y)=\gcd(D,kB)$. The Lean theorem `forcedPell` proves the stated divisibility by tracking the congruence $Ay\equiv kBx\pmod D$ through the recurrence.

## Application to powerful numbers

Write $\operatorname{rad}(r)$ for the product of the distinct prime divisors of $r$. A positive integer is powerful if the square of every prime dividing it also divides it. For two such integers $m,n$, write

$$
m=\operatorname{rad}(m)^2 a,\qquad n=\operatorname{rad}(n)^2 b.
$$

Take $D=ab>1$ and a fundamental solution as above. If nonnegative integers $X,t$ satisfy $X^2=mnt^2+1$, then $x=X$ and $y=\operatorname{rad}(m)\operatorname{rad}(n)t$ give a Pell solution.

Every prime $p$ dividing $ab$ divides $m$ or $n$, hence also $y$. The theorem gives $p\mid kB$. Thus `pairIndex` shows that **every prime dividing $ab$ but not $B$ must divide the index $k$**.

## Prior work

David T. Walker studied this constraint in 1976 in [*Consecutive Integer Pairs of Powerful Numbers and Related Diophantine Equations*, pp. 112–113](https://fq.math.ca/Scanned/14-2/walker.pdf#page=2). He called a solution one with *property Q* if every prime dividing $D$ divides its second coordinate. The construction above ensures property Q.

Walker assumes squarefree $D$ in Section 2. His equation (3) gives the binomial expansion used above. For the positive Pell equation, Theorems 2.2 and 2.5 together show that the positive solutions with property Q occur precisely at positive multiples of

$$
\prod_{\substack{p\text{ prime} \\ p\mid D,\ p\nmid B}}p.
$$

Walker lists only odd primes. When $D$ is even and squarefree, reducing the Pell equation modulo 4 forces $B$ to be even.

The theorem `pairIndex` allows square factors in $D=ab$ and any $t$ satisfying the equation. Walker's expansion still applies. For example, take $D=8$ with fundamental solution $(3,1)$. The second coordinate is odd at step 1, and step 2 gives $(17,6)$. Here the product must include 2. This example comes from $m=32$, $n=1$, $t=3$, and $X=17$.

The prime criterion also follows from Lucas sequence theory. Set $U_0=0$, $U_1=1$, and $U_{k+2}=2A U_{k+1}-U_k$. Then $y=BU_k$ and the discriminant is $4DB^2$. For a prime $p\mid D$, the first positive index at which $p\mid U_k$ is $p$, and $p\mid U_k$ exactly when $p\mid k$. See Carlo Sanna (2016), [*The p-adic valuation of Lucas sequences*, Lemma 2.1 (iv)–(v)](https://www.fq.math.ca/Papers1/54-2/Sanna02242016.pdf#page=3).

This repository documents the application and its Lean formalization without claiming priority.

## Verify the proof

The project pins Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With elan installed, run these commands from the repository root.

```sh
cd erdos-364/lean/pell-index-divisibility
lake update
lake exe cache get
lake env lean PellIndex.lean
```

The final lines of [PellIndex.lean](PellIndex.lean) print the axioms used by both theorems. The [original Gist](https://gist.github.com/GhostXia/97277d5d288f91a55d5d0c810c161462) preserves the earlier version written before we located Walker's paper.
