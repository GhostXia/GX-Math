# Divisibility dynamics and simultaneous fixed divisors

[中文完整推导](README.zh-CN.md) · [Dynamics](DivisorDynamics.lean) · [Simultaneous tests](FixedDivisor.lean) · [Example checks](check.py)

This is an independent research note. The [literature comparison](LITERATURE.md) identifies the prescribed-base criterion and threshold as candidates. Priority remains open.

## Which starting values reach a given endpoint?

Let $D$ map positive integers to positive integers and put $G(n)=\operatorname{lcm}(n,D(n))$. Suppose every prime power $p^e\mid D(m)$, $e\ge1$, has a witness $r\mid m$ with $2r\le p^e$ such that $p^e\mid D(x)$ for all multiples $x$ of $r$.

For any fixed point $M$, the orbit of $n$ reaches $M$ exactly when
$$
\operatorname{lcm}(n,D(M))=M.
$$
Indeed, if $M$ divides this lcm, all divisors of $M$ strictly below $2^{t+1}$ divide $G^t(n)$ by induction on $t$. Conversely, every input on a path to $M$ divides $M$, and the witness condition implies monotonicity for divisibility. When $D$ is squarefree-valued, each strict step from time $t$ introduces a prime at least $2^{t+1}$. Consequently $k$ strict steps give $G^k(n)\ge n2^{k(k+1)/2}$.

Allowing arbitrary multiplicities, let $W(m)=\prod_{p\mid m}p^{v_p(m)(v_p(m)+1)}$, the square of the product of all positive prime powers dividing $m$. Each strict step introduces at least one prime power at least $2^{t+1}$. Consequently
$$
W(G^k(n))\ge W(n)2^{k(k+1)}.
$$
If each prime exponent in $x=G^k(n)$ is at most $r$, then $x^{r+1}\ge W(x)$. The choice $D(m)=2^{v_2(m)+1}$ with seed 1 attains the weighted bound for every $k$, while $G^k(1)=2^k$. These results apply to $k$ consecutive strict updates and do not imply that an orbit must keep growing.

## Scaling, branching and exponent caps

Replace 2 in the trigger inequality by $C>1$. If at least $B$ different primes gain exponent each round and the final exponents are at most $R$, then $x_k^{R+1}\ge W(n)C^{Bk(k+1)}$. For three rounds from 1 with $R=2$, [ThreeRounds.lean](ThreeRounds.lean) proves $x_3\ge C^{\lceil9B/2\rceil}$ and the exact minimum 36 for $C=2,B=1$. The [classification note](Growth.zh-CN.md) proves on paper that the exponent is sharp as $C\to\infty$ and gives a finite linear programming characterization for fixed horizons. Lean covers integer scales, the lower bounds, finite restriction and extension, and the exact example.

For fixed $C>1$ and seed 1, let $M_k$ be the minimum after $k$ rounds. When $B\ge\lfloor(R+1)/2\rfloor$, [Section 6](Asymptotic.zh-CN.md) proves
$$
\log_C M_k=\frac{BR}{2\lfloor(R+1)^2/4\rfloor}k^2+O_{C,R,B}(k).
$$
For smaller $B$, all fixed ratios still have the same set of subsequential limits. General convergence there remains open. [JointTime.lean](JointTime.lean) verifies the joint arrival estimate and both finite and asymptotic lower bounds for arbitrary finite multiplicities and real trigger ratios. [Asymptotic.lean](Asymptotic.lean) verifies the diagonal timing recurrence. The matching upper bound and the limit equality are still paper proofs.

## Intersecting rapidly growing rules

For a nonempty set of bases $A\subseteq\{2,3,\ldots\}$, let $D_A(n)$ be the product of odd primes dividing $F_n(a)=a^{2n+1}-a$ for every $a\in A$. The witness for a prime $p$ is the lcm of the orders of $a^2\bmod p$ for $a\in A$ coprime to $p$, with empty lcm 1. It divides $(p-1)/2$.

For each even base alone, [Zsigmondy's theorem](https://mathworld.wolfram.com/ZsigmondyTheorem.html) applied to $a^2$ provides distinct primes of order $d$ for all $d\mid n$, using any prime of $a^2-1$ for $d=1$. Thus the next distinct-prime count is at least $\tau(n)\ge 2^{\omega(n)}$. Yet $A=\{2,22\}$ gives $1\to3\to21\to903\to903$.

With all bases, the rule is the odd part of the denominator of $B_{2n}$ by [von Staudt–Clausen](https://encyclopediaofmath.org/wiki/Von_Staudt-Clausen_theorem). For a given seed this orbit stops iff some pair $\{2,b\}$ with even $b$ stops. One direction follows from divisibility. If the all-base endpoint is $M$, choose $b$ even and primitive modulo every odd prime dividing $F_M(2)$ by CRT. This pair reproduces the all-base rule on every divisor of $M$.

## Exact denominators and a two-input obstruction

Write $U_n=\operatorname{den}(B_{2n})$. The gcd of all $F_n(a)$ is $U_n$: the common primes satisfy $p-1\mid2n$, and $F_n(p)$ has valuation one. For any finite set of indices two bases suffice simultaneously. Take the first to be the product of all primes up to twice the largest index plus one. Choose the second primitive modulo all primes dividing any first value. This retains all required primes exactly once.

With the first base $a$ prescribed, a second base exists iff **no** odd prime $p$ and indices $i,j$ in the set satisfy
$$
p\mid F_i(a),\quad p\nmid U_i,\qquad p(p-1)\mid 2j,\quad p^2\mid F_j(a).
$$
An extra prime at $i$ forces the second base to be a unit modulo $p$, so Euler's theorem forces a repeated prime at $j$. Conversely, at primes with no extra occurrences choose the second base congruent to $p\bmod p^2$. At other primes choose a primitive root modulo $p^2$ and combine by CRT. The displayed condition is precisely the obstruction to keeping the required multiplicity one.

For $a=2$ the first collision occurs at $p=17$, $i=4$, $j=136$. Smaller odd primes have $\operatorname{ord}_p(4)=(p-1)/2$. Hence the minimum total number of inputs including 2 on $1\le n\le N$ is 1 through 2, 2 from 3 through 135, and 3 thereafter.

No fixed finite set works globally. Pick a prime $p\equiv1\bmod 8\prod_{a\in A}a$, for example by Zsigmondy's theorem. Quadratic reciprocity makes every base a square modulo $p$. At every odd multiple of $(p-1)/4$, the gcd contains $p$ and $U_n$ does not.

## Verification scope

[DivisorDynamics](DivisorDynamics.lean) proves the propagation, basin, interval, counting, growth and comparison results. [FixedDivisor](FixedDivisor.lean) proves the Bernoulli denominator identity, the simultaneous criterion, both prefix thresholds, the three-input upper bound and global failure. [Primitive](Primitive.lean) proves the even-base case of the classical primitive divisor theorem. [Intersection](Intersection.lean) proves the trigger property, singleton growth, finite simulation and the stopping equivalence. The explicit 903 orbit and decimal examples are checked in Python.

From this directory, in a Lean 4.36.0 environment with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run the following in PowerShell.

```powershell
$build = New-Item -ItemType Directory -Path (Join-Path $env:TEMP ([guid]::NewGuid()))
$env:LEAN_PATH = "$build;$env:LEAN_PATH"
foreach ($name in 'DivisorDynamics','FixedDivisor','Primitive') {
    lean -o "$build/$name.olean" "$name.lean"
    if ($LASTEXITCODE) { throw "$name failed" }
}
lean -o "$build/Asymptotic.olean" Asymptotic.lean
if ($LASTEXITCODE) { throw "Asymptotic failed" }
lean JointTime.lean
if ($LASTEXITCODE) { throw "JointTime failed" }
lean ThreeRounds.lean
if ($LASTEXITCODE) { throw "ThreeRounds failed" }
lean Intersection.lean
if ($LASTEXITCODE) { throw "Intersection failed" }
python -B check.py
```
