# 整除动力系统与伯努利数分母

[English](README.md) · [一般定理](DivisorDynamics.lean) · [同时检验](FixedDivisor.lean) · [实例复核](check.py)

**研究问题。** 单个算术规则可以让不同素因子的数量逐轮呈指数增长。两个这样的规则只保留共同要求时，轨道能否停住？答案是肯定的。更一般地，对任意一个给定的起点，所有底数共同作用下的轨道能停住，当且仅当某两个底数已经足够让它停住。可是没有任何固定的有限底数集能对所有输入都给出正确规则。

本专题不以任何特定猜想为前提。[查重记录](LITERATURE.md)逐项对照已有文献。指定底数的冲突判据和精确分界为候选贡献，尚不能断言首创。

## 一、从终点读出所有起点

取正整数值函数 $D$。记 $x_0=n$，$x_{t+1}=\operatorname{lcm}(x_t,D(x_t))$。假设对每个素数幂 $p^e\mid D(m)$（$e\ge1$），存在 $r\mid m$，满足
$$
2r\le p^e,\qquad r\mid x\ \Longrightarrow\ p^e\mid D(x).
$$
这允许同一素数幂在不同输入处有不同的充分条件。直接推得 $a\mid b\Rightarrow D(a)\mid D(b)$。

**终点判据。** 若 $D(M)\mid M$，则
$$
\exists t,\ x_t=M\quad\Longleftrightarrow\quad \operatorname{lcm}(n,D(M))=M.
$$
因此只须把 $M$ 中满足 $v_p(D(M))<v_p(M)$ 的那些完整素数幂相乘得到 $c$。全部起点恰好是 $c\mid n\mid M$，总数为 $\tau(M/c)$。这里 $\tau$ 计正约数。

**证明。** 若 $M\mid\operatorname{lcm}(n,D(M))$，则每个 $d\mid M$ 且 $d<2^{t+1}$ 都整除 $x_t$。对 $t$ 归纳。第零轮只有 1。对第 $t+1$ 轮，逐个考虑 $p^e\mid d$。不在起点中的素数幂必整除 $D(M)$，其充分条件 $r\mid M$ 满足 $r<2^{t+1}$，故在上一轮已经满足。若最小公倍数等于 $M$ 且 $M$ 固定，单调性还保证 $x_t\mid M$。取 $2^t\ge M$ 即得相等。反向利用沿途 $x_i\mid M$ 和 $D(x_i)\mid D(M)$ 即可。

**增长下界。** 将传播结论用于 $M=x_{t+1}$，此时 $M\mid\operatorname{lcm}(n,D(M))$。若 $x_{t+1}\ne x_t$，则有一个整除 $D(x_t)$ 而不整除 $x_t$ 的素数幂 $p^e$，且必有 $p^e\ge2^{t+1}$。若 $D$ 的输出均无平方因子，则可取 $e=1$，每轮至少乘上一个新素数。连续增长 $k$ 轮得到
$$
x_k\ge n\,2^{k(k+1)/2}.
$$

**允许重数的精确界。** 定义 $W(m)$ 为所有整除 $m$ 的正指数素数幂之积的平方。若 $p^a\parallel m$，则 $p,p^2,\ldots,p^a$ 都计入，故
$$
W(m)=\prod_{p\mid m}p^{v_p(m)(v_p(m)+1)}.
$$
每次严格更新时，已有的素数幂全部保留，新加入的 $p^e$ 贡献至少 $2^{2(t+1)}$。于是连续增长 $k$ 轮就有
$$
W(x_k)\ge W(n)\,2^{k(k+1)}.
$$
若仅知终值每个素因子的重数至多为 $r$，则 $x_k^{r+1}\ge W(x_k)$。这把重数限制转成了轨道大小的下界。取 $D(m)=2^{v_2(m)+1}$，从 1 出发得到 $x_k=2^k$，每一轮都在加权不等式中取等号。故一般情形无法把无平方因子的二次指数界直接搬到 $x_k$ 上。

这不保证轨道永不停住。大小条件不能无条件去掉。例如 $D(m)=\gcd(m,3)$，从 1 永远到不了固定点 3，但终点等式成立。

### 不同触发比例和分支数

[增长分类与最优界](Growth.zh-CN.md) 将上面的 2 换成比例 $C>1$。若每轮至少有 $B$ 个不同素数增加指数，终值重数至多为 $R$，就有 $x_k^{R+1}\ge W(n)C^{Bk(k+1)}$。从 1 出发、只看三轮、$R=2$ 时，[更强的下界](ThreeRounds.lean) 为 $C^{\lceil9B/2\rceil}$。取 $C=2,B=1$，精确最小值是 36。一般最优指数与渐近构造的证明范围见该文末节。

**固定比例，增加轮数。** 从 1 出发，每轮至少有 $B$ 个不同素数增加指数，终值重数至多为 $R$。当 $B\ge\lfloor(R+1)/2\rfloor$ 时，[第 6 节](Asymptotic.zh-CN.md)证明第 $k$ 轮的最小终值满足
$$
\log_C M_k=\frac{BR}{2\lfloor(R+1)^2/4\rfloor}k^2+O_{C,R,B}(k).
$$
更少分支下的一般收敛问题仍开放。[JointTime.lean](JointTime.lean) 已核验任意有限重数下的联合计价、有限轮下界和渐近下界。[Asymptotic.lean](Asymptotic.lean) 核验了上界构造中的错层时间递推。完整上界与极限等式仍为纸笔证明。

## 二、两条分别增长的规则，取交后可以停住

令 $F_n(a)=a^{2n+1}-a$，底数为整数 $a\ge2$。对非空底数集 $A$ 定义
$$
D_A(n)=\prod_{\substack{p\text{ 为奇素数}\\p\mid F_n(a)\ \forall a\in A}}p .
$$
记 $D_*$ 为取全部底数的情形。对每个奇素数 $p$，忽略 $p\mid a$ 的底数，取其余 $\operatorname{ord}_p(a^2)$ 的最小公倍数 $r$（空集取 1）。这些阶均整除 $(p-1)/2$，故即使 $A$ 无限也有 $r\le(p-1)/2$。且 $p\mid D_A(n)$ 等价于 $r\mid n$。因而第一节适用。

**单个偶底数的增长。** 固定偶数 $a\ge2$，每个正整数 $d$ 都有一个素数 $q_d$ 使 $\operatorname{ord}_{q_d}(a^2)=d$。当 $d=1$ 时取 $a^2-1$ 的素因子。当 $d>1$ 时应用 [Zsigmondy 定理](https://mathworld.wolfram.com/ZsigmondyTheorem.html) 于 $(a^2,1,d)$。$a^2\ne2$，且 $a^2+1$ 是大于 1 的奇数，所以两个例外均不出现。不同的 $d\mid n$ 给出不同的奇素因子。因此以 $\omega$ 表示不同素因子数，
$$
\omega(x_{t+1})\ge\tau(x_t)\ge 2^{\omega(x_t)} .
$$
从 1 开始，下界依次为 $0,1,2,4,16,65536,\ldots$。这是理论下界，不需要生成这些巨数。

**共同要求的终止。** 模 $p$ 的非零剩余类构成循环群，由 [von Staudt–Clausen 定理](https://encyclopediaofmath.org/wiki/Von_Staudt-Clausen_theorem)，
$$
D_*(n)=\prod_{\substack{p>2\text{ 素}\\ p-1\mid2n}}p
=\operatorname{den}(B_{2n})/2 .
$$
$D_*$ 与 $D_{\{2,22\}}$ 从 1 都得到 $1\to3\to21\to903\to903$。两者的 903 都是从全部八个正约数、且只从这些约数可达的固定点。它们在输入 7 的输出分别为 3 与 129，因此相同终点并不意味着沿途完全一致。数值 1806 已出现在 [Kellner 的分母等式研究](https://www.bernoulli.org/~bk/denombneqn.pdf) 中，本例不把该数值视为新发现。

## 三、固定除数的同时检验

目标 $U_n=\operatorname{den}(B_{2n})$ 是 $F_n$ 在所有整数取值的正最大公因数。素数 $p$ 整除所有值当且仅当 $p-1\mid 2n$，且 $F_n(p)$ 恰被 $p$ 整除一次。对有限非空指标集 $I$，要求同一组底数在每个 $n\in I$ 上分别恢复 $U_n$。本节保留 2 和全部重数，区别于上一节的奇素因子集合。

### 三个精确结论

1. **自由选择底数。** 任意有限 $I$ 只需两个底数。取 $a$ 为所有不超过 $2\max I+1$ 的素数之积。所有应出现的素数在 $F_n(a)$ 中恰好出现一次。对所有整除 $\prod_{n\in I}F_n(a)$ 的素数 $p$，同时令 $b$ 模 $p$ 为原根，用中国剩余定理解出 $b\ge2$。于是 $\gcd(F_n(a),F_n(b))=U_n$。对于前缀 $1\le n\le N$，当 $N\ge3$ 时一个底数不够，因为 $F_1(a)=6$ 强制 $a=2$，而 $F_3(2)=126\ne42$。
2. **预先指定一个底数 $a$。** 再加一个 $b$ 可行，当且仅当不存在同一奇素数 $p$ 和 $i,j\in I$ 使
   $$
   p\mid F_i(a),\quad p\nmid U_i,\qquad p(p-1)\mid2j,\quad p^2\mid F_j(a).
   $$
   若存在这样的冲突，则恰需三个底数（包括 $a$）。把第 1 条的两个底数加入即可。
3. **不限制指标。** 任何固定有限底数集都会在无穷多个指标处多给出一个素因子，即使只比较奇素因子集合也无法避免。

**第 2 条的证明。** 冲突的前两个条件迫使 $p\nmid b$。欧拉定理使 $p^2\mid F_j(b)$，与目标无平方因子矛盾。反过来，仅需对整除 $\prod_{n\in I}F_n(a)$ 的素数选取 $b$ 的局部值。若 $p$ 从没有错误出现，即每次命中都整除目标，取 $b\equiv p\pmod{p^2}$，就能把重数精确降至 1。这也处理 $p=2$。否则取 $b$ 为[模 $p^2$ 的原根](https://courses.mai.liu.se/GU/TATA54/Lectures/lecture5.pdf#page=13)。它模 $p$ 的阶为 $p-1$，模 $p^2$ 的阶为 $p(p-1)$。前者剔除所有多余素因子，后者与无冲突条件一起排除重复素因子。用中国剩余定理合并。

**精确分界。** 指定 $a=2$，$I=[1,N]$。对 $p=3,5,7,11,13$，4 的模 $p$ 阶依次为 $1,2,3,5,6$，均等于 $(p-1)/2$，故没有错误出现。对 $p\ge17$，冲突要求 $j\ge p(p-1)/2\ge136$。在 $p=17$ 时，$i=4$ 给出 $F_4(2)=510$，$U_4=30$，而 $j=136$ 给出 $U_{136}=69870$，$17^2\mid F_{136}(2)$。故最少底数总数为
$$
1\ (N=1,2),\qquad 2\ (3\le N\le135),\qquad 3\ (N\ge136).
$$
这是一条存在性结论。中国剩余定理构造的底数可能很大。

**第 3 条的证明。** 设 $L=8\prod_{a\in A}a$。可取素数 $p\equiv1\pmod L$，例如用 Zsigmondy 定理取 $2^L-1$ 的原始素因子。由二次互反律和 2 的补充律，每个 $a$ 都是模 $p$ 的非零平方。对 $n=(2t+1)(p-1)/4$，所有 $F_n(a)$ 都被 $p$ 整除，但 $p-1\nmid2n$。

## 四、两条主线如何相接

**给定起点的终止判据。** $D_*$ 的轨道终止，当且仅当存在一个偶数 $b\ge2$，使 $D_{\{2,b\}}$ 的轨道终止。且若前者停于 $M$，可令两条规则在 $M$ 的全部约数上完全相同。

证明：$D_*(x)\mid D_{\{2,b\}}(x)$，所以后者停住时前者始终整除它的终点。反向只需让 $b$ 在 $F_M(2)$ 的每个奇素因子模下都是原根，再附加 $b\equiv0\pmod2$。对 $m\mid M$ 有 $F_m(2)\mid F_M(2)$，所以同一个 $b$ 对所有这些输入都准确判定奇素因子。这里无需控制重数，因而与三点下界相容。

**开放方向。** 能否刻画 $D_*$ 的全部终止起点？能否给出同时检验所需底数的有效小上界？这两个问题都可以脱离最初的强幂数背景研究。

## 复核和边界

* [DivisorDynamics.lean](DivisorDynamics.lean) 证明传播、终点判据、起点区间与计数、增长和比较。最小起点用整组互素素数幂的最小公倍数表示。
* [FixedDivisor.lean](FixedDivisor.lean) 证明固定除数与伯努利分母相等、自由二点、指定底数充要条件、初始区间上单点与指定 2 的二点分界、三点上界及全局失败。形式化允许重复取值点，因此所求的是至多给定点数的可行性。结合下界即得最小点数。
* [Primitive.lean](Primitive.lean) 证明这里所需的经典原始素因子定理特例。若 $\Phi_d(a^2)$ 的素因子全都整除 $d$，则由等比和的整除性，每个素因子只出现一次，且均为奇数。于是 $|\Phi_d(a^2)|\le\varphi(d)^2\le3^{\varphi(d)}$，与分圆多项式的下界矛盾。
* [Intersection.lean](Intersection.lean) 证明任意底数集合（另有一个指定底数）的触发条件、单偶底数增长、全底数的素因子判据、有限模拟与终止等价。形式化用 $\gcd(n,(p-1)/2)$ 作充分条件。全体自然数中额外的 0 与 1 对固定除数没有影响。
* 903 的具体轨道、136 处的十进制分母等数例由 [check.py](check.py) 复核。一般分界的 Lean 证明只对 $p<17$ 的剩余类做有限检验。未扩大任何轨道搜索范围。

使用 Lean 4.36.0，Mathlib 固定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已配置该版本的环境中从本目录执行以下 PowerShell 命令。中间文件写入临时目录。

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
