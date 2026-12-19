# 第 080 项补记 · 最小指标的对数界与停滞条件

沿用[有限筛延拓定理](080-extension.zh-CN.md)。记 $a=1+\sqrt2$，$a^n=Q_n+R_n\sqrt2$。对整数 $B\ge2$，$h(B)$ 是使 $Q_j,Q_{j+2}$ 均无 $p\le B$ 的一次素因子的最小奇数 $j>1$。延拓定理保证它存在。本篇只研究[第 080 项](080.zh-CN.md)的轨道，未核查首发性。

## 证明与复核

* [PellEscape.lean](../lean/pell-descent/PellEscape.lean) 定义有限筛和最小指标。它用阶整除 $q-1$ 直接构造 $4B!-1$ 作为候选，独立于延拓补记。主要定理有 `unboundedIff`、`dichotomy`、`logBound`、`primeRank`、`escapeOfUnique` 和 `doubleLift`。最后一个定理把环同余写成两个整数系数的同余。
* [FourthDifference.lean](../lean/pell-descent/FourthDifference.lean) 通过无限下降证明互素情形的四次方差障碍，供 `nonsquare` 使用。
* [RankCover.lean](../lean/pell-descent/RankCover.lean) 的 `reciprocalDivergence` 证明无界性蕴含倒数和发散。证明把阶分成 $d\le T$ 和 $d>T$ 两组，分别用两个有限尾和控制。下文的正下密度加强仍为纸笔推论。
* 第 4 节为独立 Python 数值证书。Lean 证明不使用该表，未证明无界性或素指标唯一性。

在 `lean/pell-descent` 内使用锁定的 Lean 4.36.0 和 Mathlib，依次运行以下命令。

```sh
mkdir -p .lake/build/lib/lean
lake env lean -o .lake/build/lib/lean/PellDescent.olean PellDescent.lean
lake env lean -o .lake/build/lib/lean/FourthDifference.olean FourthDifference.lean
lake env lean -o .lake/build/lib/lean/PellEscape.olean PellEscape.lean
lake env lean RankCover.lean
```

公理检查只用到 `propext`、`Classical.choice`、`Quot.sound`。

## 1. 对数下界和永久停滞之间没有第三种渐近行为

记 $J$ 为首个两项均强幂的奇指标 $j>1$，没有则记为 $+\infty$。令
$$
 t(B)=\log_a(B+\sqrt{B^2+1})-2.
$$
对每个 $B$ 都有
$$
 h(B)=J\quad\text{或}\quad h(B)>t(B).
$$

证明。$h(B)\le J$。若严格小于，至少有一个素数 $q>B$ 在两项之一上恰出现一次。因此
$$
 B<q\le Q_{h(B)+2}=\tfrac12(a^{h(B)+2}-a^{-h(B)-2}).
$$
解出指标即得。特别地，只要 $h(B)\le t(B)$，就有 $h(B')=h(B)=J$ 对所有 $B'\ge B$ 成立。

所以哪怕只证明 $h$ 无界，就自动得到对所有 $B$ 的上述严格对数下界。若有真实解，则 $B\ge Q_{J+2}$ 时必定停在 $J$。此二分本身没有排除后一种情形。

## 2. 用有向图和费马定理限制停滞

对每个奇素数 $p$，把 $Q_p$ 的每个一次素因子 $q$ 画作边 $p\to q$。这些边都严格递增。事实上，模 $q$ 有 $2R_p^2=1$，故 $2$ 是平方，$q\equiv\pm1\pmod8$。由延拓定理中阶的计算，$a^2$ 的阶整除 $p$ 且不等于 1，于是阶为 $p$，且 $2p\mid q-1$。

若 $Q_n$ 强幂且 $p\mid n$，则每条这样的边都有 $q\mid n$。这是因为对奇数 $u=n/p$ 有 $Q_{pu}\equiv uQ_p\pmod{Q_p^2}$。因此 $n$ 的最大素因子 $P$ 没有出边，即 $Q_P$ 自身强幂。有限层中同样的论证只对 $q\le B$ 生效。

**平方障碍。** 任意奇数 $m>1$ 的 $Q_m$ 都不是平方。若 $Q_m=x^2$，令 $y=R_m$，则 $x^4+1=2y^2$，从而
$$
 y^4-x^4=((x^4-1)/2)^2=z^2>0.
$$
两直角边取 $2x^2y^2$ 和 $y^4-x^4$，斜边为 $y^4+x^4$，面积为 $(xyz)^2$，违反[费马直角三角形定理](https://en.wikipedia.org/wiki/Fermat%27s_right_triangle_theorem)。

**双重必要条件。** 若 $J$ 有限，取 $P_1,P_2$ 分别为 $J,J+2$ 的最大素因子。它们互异，且每个 $Q_{P_i}$ 都强幂而非平方。因此各存在一个奇数重数至少为 3 的素因子 $q_i$，满足
$$
 q_i^3\mid Q_{P_i},\qquad
 \operatorname{ord}_{q_i}(a^2)=P_i,\qquad
 a^{q_i-1}\equiv1\pmod{q_i^3}
 \quad\text{在 }\mathbb Z[\sqrt2]\text{ 中}.
$$
最后一式由 $a^{2P_i}-1=2a^{P_i}Q_{P_i}$ 和 $2P_i\mid q_i-1$ 得出。两阶不同，故 $q_1\ne q_2$。当 $B\ge Q_{J+2}$ 时还有 $q_i\le B^{1/3}$。所以若在 $B^{1/3}$ 内找不到两个具有不同奇素数阶的这类三次提升素数，必有 $h(B)>t(B)$。这里的“找不到”要求严格排除，抽样不够。

这把无限指标问题的一个充分条件缩小为：至多存在一个奇素数 $P$ 使 $Q_P$ 强幂。尚未证明该条件。两个这样的 $P$ 也不足以反推存在相邻解。

## 3. 从筛法反向检验逃逸所需的覆盖量

设 $D$ 为所有奇数阶 $r_q=\operatorname{ord}_q(a^2)>1$ 中满足 $q\parallel Q_{r_q}$ 的阶的集合，同阶只计一次。若 $h$ 无界，则
$$
 \sum_{d\in D}1/d=\infty.
$$

反证。若收敛，取 $Y$ 使 $\sum_{d>Y,d\in D}1/d<1/2$。令 $M$ 为不超过 $Y$ 的全部素数之积，取 $j=Mt-1$，$1\le t\le T$。两侧都避开 $M$ 的所有素因子。每个仍可能命中的 $d$ 与 $M$ 互素且大于 $Y$，至多排除 $2T/d+2$ 个 $t$。只需考虑 $d\le MT+1$。收敛推出 $\#(D\cap[1,X])=o(X)$，因为固定截点后的计数除以 $X$ 至多为相应倒数尾和。故排除总数严格小于 $(1-\delta)T$ 对某个 $\delta>0$ 及充分大的 $T$ 成立。余下的指标两侧都不触发任何一次素因子，给出正下密度的真实解，矛盾。

这是必要条件。单有发散不能证明每个整数都被覆盖，例如全部为 3 的奇倍数的抽象阶集合就会漏掉 $j\equiv-1\pmod6$。

## 4. 可复核的无条件有限下界

运行 [python -B tools/third_escape.py](../tools/third_escape.py)。脚本只用标准库，直接用 $Q_{n+2}=2Q_{n+1}+Q_n$，以一次素因子作排除证书。

| 整数 $B$ 范围 | $h(B)$ |
|---|---:|
| 2 到 6 | 3 |
| 7 到 40 | 5 |
| 41 到 102 | 17 |
| 103 到 238 | 19 |
| 239 到 424576 | 29 |
| 424577 到 $10^9$ | 281 |
| $10^9<B<54428513228236769441$ | 至少 281 |
| $B\ge54428513228236769441$ | 至少 1277 |

对 281、283 两个素数指标，用第 2 节的两条同余枚举至 $10^9$，确认没有任何素因子。对 $3\le j<1277$ 的全部奇指标，除五个以外均有不超过 424577 的一次素因子。五个额外见证逐个验算，最大者 $54428513228236769441$ 是 $Q_{281}$ 的一次素因子。脚本完整分解该见证减一，验证 3 的乘法阶等于该见证减一，因而证明其素性。上表最后两行仅为下界。

## 5. 后续研究 · 只跟踪模 4 余 3 的素数

[Lean 证明](../lean/pell-descent/PellEscape.lean)中的 `adjacentRestrictedLift` 给出另一个必要条件。设奇数 $j$ 对应真实解，则存在素数 $p,q$ 同时满足
$$
 p\equiv q\equiv3\pmod4,\qquad q^3\mid Q_p,\qquad
 p\mid q-1,\qquad (1+\sqrt2)^{q-1}\equiv1\pmod{q^3}.
$$

**证明。** 在 $j,j+2$ 中取模 4 余 3 的一侧 $n$。取 $n$ 的模 4 余 3 的最大素因子 $p$。对于任意 $q\equiv3\pmod4$ 的素因子 $q\mid Q_p$，若只出现一次，则 $q\mid n$ 且 $q>p$，与选择矛盾。因此这些 $q$ 至少出现两次。

奇数指标满足 $Q_i\equiv i\pmod4$，由 $Q_{i+2}=3Q_i+4R_i$ 从 $i=1$ 归纳可得。于是 $Q_p\equiv3\pmod4$，必有一个模 4 余 3 的素因子的重数为奇数，因此至少为 3。其余同余由第 2 节得到。

这里的 $p$ 只在指定同余类中最大，可能不同于第 2 节的最大素因子。不能推出 $Q_p$ 的所有素因子都重复，也不能把这个 $q$ 计作第三个互异的提升素数。

**新的充分条件。** `escapeOfClassWitness` 证明，只要对每个素数 $p\equiv3\pmod4$ 找到一个素数 $q\equiv3\pmod4$ 使 $q\parallel Q_p$，便有 $h(B)>t(B)$。例子包括 $3\to7\to239\to479$。这个条件允许同一项中有其他素数出现三次以上，不要求排除全部三次提升。尚未证明所有这类 $p$ 都有见证。

## 6. 模 4 覆盖的进展与限制

### 6.1 素数幂层的计数

取素数 $p\equiv3\pmod4$，$m=p^k$，$k\ge0$。由奇数倍指标展开，
$$
 W=Q_{mp}/Q_m\in\mathbb N,\qquad W\equiv p\pmod{Q_m}.
$$
又 $Q_i\equiv i\pmod4$ 对奇数 $i$ 成立，故 $W\equiv3\pmod4$。若素数 $q$ 同时整除 $W,Q_m$，则 $q=p$。但此时首次出现阶同时整除 $p^k$ 和 $p-1$，与阶大于 1 矛盾。因此 $W$ 的每个素因子都首次出现在 $p^{k+1}$，也在 $Q_{mp}$ 中保持原重数。

**逐层结论。** $W$ 至少有一个模 4 余 3 的素因子重数为奇数。故对每个 $d=p^{k+1}$，存在模 4 余 3 的素数 $q$，首次出现阶恰为 $d$，且
$$
 q\parallel Q_d\quad\text{或}\quad
 \big(q^3\mid Q_d\ \land\ (1+\sqrt2)^{q-1}\equiv1\pmod{q^3}\big).
$$
不同见证可以分属两个分支。第一层 $k=0$ 仍须排除所有合适见证都落入重复分支的情形。

**计数结论。** 假设 $n$ 为奇数且 $Q_n$ 强幂。取任意下限 $L$ 和有限集合 $S$，其中每个 $d$ 都是整除 $n$ 且不小于 $L$ 的上述素数幂。记
$$
 T_L=\{q:q\text{ 为素数},\ q\mid n,\ q\equiv3\pmod4,\ q>L\}.
$$
从 $S$ 逐层选择见证。由于首次出现阶唯一，这给出单射。一次因子由 `halfForce` 必须整除 $n$，又 $q>d$。因此至少有 $|S|-|T_L|$ 个互异的三次提升素数不整除 $n$，且首次出现阶属于 $S$。

例如取 $P$ 为 $n$ 的模 4 余 3 的最大素因子，$P^e\parallel n$。取 $L=P$ 和 $S=\{P,P^2,\ldots,P^e\}$，此时 $T_L$ 为空，必须有 **$e$ 个互异的三次提升素数**。若取 $S$ 为全部这类素数幂，$L$ 为这类最小素因子，则得到 $1+\sum_{p\mid n,\ p\equiv3\ (4)}(v_p(n)-1)$ 的下界，前提是至少有一个这类素因子。

[Lean](../lean/pell-descent/PellEscape.lean) 中对应 `layerAlternative`、`layerInjection`、`layerCount`。计数只给出必要条件，没有给出三次提升总数的上界。

### 6.2 长素数间隙和小见证搜索的上限

**结论。** 对任意常数 $C>0$，存在无穷多个模 4 余 3 的素数 $p$，使 $Q_p$ 的每个素因子 $q$ 都满足 $q>Cp\log p$。

**有限转移。** 令 $M=\prod_{r\le Y,\ r\text{ 素}}r$。若 $a+1,\ldots,a+G$ 各与 $M$ 有大于 1 的公因子，而 $pa\equiv1\pmod M$，则 $p>Y$。对 $q\mid Q_p$ 的素数写 $q=kp+1$。若 $1\le k\le G$，则存在素数 $r\le Y$ 整除 $a+k$，从而 $q\equiv p(k+a)\equiv0\pmod r$。这与 $r<p<q$ 矛盾。故 $q>(G+1)p$。此步已由 Lean 的 `coveredGap` 证明。

**无穷族（纸笔推论）。** 由 [Ford、Green、Konyagin、Maynard、Tao 的覆盖界，定义 1 和式 (1.2)](https://arxiv.org/pdf/1412.5029#page=3)，可以取长度
$$
 G\gg Y\log Y\,\frac{\log_3 Y}{\log_2 Y}
$$
的上述区间，$\log_j$ 表示迭代 $j$ 次自然对数。对覆盖的每个剩余类取相反数并用中国剩余定理合并，得到区间起点之前的整数 $a$。选择最长覆盖区间，则 $\gcd(a,M)=1$，否则区间还可向左延长。

对 $Y\ge2$，将 $p\equiv a^{-1}\pmod M$ 和 $p\equiv3\pmod4$ 合并。两条件模 2 相容，因为 $a$ 为奇数，所得剩余类与模数 $2M$ 互素。由 [Linnik 最小素数定理](https://personal.math.ubc.ca/~gerg/teaching/613-Winter2011/LinnikTheorem.pdf)，可取素数 $p\ll(2M)^A$，其中 $A$ 为绝对常数。由 $M\le4^Y$（Mathlib 的 `primorial_le_four_pow`），得 $\log p=O(Y)$。因 $G/Y\to\infty$，有限转移给出 $q/(p\log p)$ 趋向无穷的统一下界。又 $p>Y$，故得到无穷多个不同指标。

这个结论排除了给一次因子统一施加 $Cp\log p$ 搜索上限的方案。它没有排除更大的素数见证，也没有否定覆盖条件。外部覆盖界和 Linnik 定理未在本项目中形式化。

### 6.3 有限证书和一条失败的捷径

[标准库脚本](../tools/third_escape.py) 对 $p<227$ 的全部 26 个模 4 余 3 的素数逐个验证一次因子。较大素数用递归 Lucas 素性证书核验。结合第 5 节，若有真实解，则在模 4 余 3 的那一侧，模 4 余 3 的最大素因子至少为 227。脚本也验证了 $Y=13,M=30030,a=9439,G=21,p=859$ 的有限转移例子。

已知的 [Pell–Wieferich 素数 1546463](https://oeis.org/A238736) 提供了一个检验。令 $p=773231$，$q=2p+1=1546463$，二者都是模 4 余 3 的素数。直接在二次环中取模得到
$$
 Q_p\bmod q^3=2609128438608561251,\qquad q^2\parallel Q_p.
$$
因此即使最小候选 $2p+1$ 是素数，也不能直接把它用作一次因子。除去 $q^2$ 后，商仍为模 4 余 3，必有其他该类素因子，重数是否为 1 尚未确定。
