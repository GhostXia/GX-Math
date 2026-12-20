# Literature comparison / 学术查重记录

2026-12-19 · Public web, arXiv, journal full text and OEIS. This is a scoped prior-art review, not a certificate of priority.

对象为本目录中两组命题。先按对象与结论检索，再按证明机制与等价表述检索，最后回查原文的量词、例外和数值。代表性检索式如下，空格表示关键词组合。

| 方向 | 可复查检索词 |
| --- | --- |
| 有限闭包 | acyclic implicational bases, convex geometry, uniquely generated closure, extreme points |
| 增长 | Novák numbers, Zsigmondy, distinct prime factors, divisor function, lower bound |
| 分母与轨道 | Bernoulli denominators, iteration, 1806, 903, gcd, primitive roots, 伯努利数 分母 固定除数 |
| 同时检验 | fixed divisor, two values, simultaneous, finite family, P-ordering, coprime values, x^n-x |
| 障碍与无穷情形 | 69870 510 136 Bernoulli 17, simultaneous quadratic residues finite set primes |

## 按最相近结果对照

1. **终点与区间。** [Jamison 与 Pfaltz 的唯一生成闭包论文](https://www.cs.virginia.edu/~jlp/05.uniquely.generated.pdf)及[无环蕴含基研究](https://doi.org/10.4230/LIPIcs.ISAAC.2025.24)提供了抽象背景。对固定终点的有限约数格，把素数幂当作属性，按数值升序添加规则。输入约数已经包含向下的幂链，输出要求也可同时加入全部低幂。充分条件中的各素数幂严格较小，因而可按升序确定缺失项。不能把唯一生成性本身列为创新。时间界 $2^t$ 和连续增长下界是利用数值尺度的具体推论，未据此主张首创。
2. **素因子数量。** [Kalmynin, On Novák numbers](https://arxiv.org/abs/1611.00417) 已用不同约数对应不同原始素因子，得到奇数指标上 $\omega(2^N+1)\ge\tau(N)-1$。这里换成 $a^{2N}-1$ 且 $a$ 偶，可消除例外。计数思路已有先例。
3. **分母。** [Kellner](https://www.bernoulli.org/~bk/denombneqn.pdf) 已证明 $\operatorname{den}(B_n)=n$ 的唯一解为 1806。[A106741](https://oeis.org/A106741) 收录 $n\mid\operatorname{den}(B_{2n})$，与本项目固定点所需的反向整除有别。903、分母乘积公式和单个数例均不主张优先权。
4. **同时检验。** [Prasad、Rajkumar、Reddy，定理 5.4 及推论 5.5](https://arxiv.org/pdf/1803.05780#page=12) 是最接近的先例。定理 5.4 对一个多项式和给定的非零取值允许补一个点。推论 5.5 涉及两多项式及其乘积共享一列点，点数没有固定为二。[固定除数综述](https://numdam.org/item/10.5802/cml.54.pdf) §3 的 FD 序列按次数控制整类多项式。这里是有限指标集上先选同一个 $b$，再对所有 $n$ 要求等式。逐个选 $b_n$ 不能推出这一点，$4,136$ 即反例。自由二点构造是经典 CRT 方法的应用。**指定底数的冲突充要条件及底数 2 的精确分界**是本轮最值得进一步查新的候选，暂未定位到等价陈述。
5. **全局失败与有限模拟。** 有限集的同时二次剩余可由互反律直接推出，参见[同时剩余模式的研究](https://www.sciencedirect.com/science/article/pii/S0022314X06001338)。本例只需所有符号均为正。无穷多个错误指标及有限约数集上的原根模拟均按经典工具的推论处理。

## 后续增长界的补检

追加检索词为 “product of prime power divisors”, “triangular exponents”, “iteration lcm growth prime powers” 与 “divisibility monotone closure”。区分了统计量本身与轨道不等式。例如 [A347284](https://oeis.org/A347284) 按递减约束为不同素数各取一个幂，本处对同一素数的每层幂都计入。在本轮公开检索中没有定位到同样的触发条件、加权增长界和逐时取等构造。该不等式可由传播引理和乘法计数推出，其首创性仍待核对。

限制：未穷尽付费全文、非英文文献、未索引稿件及不同符号下的等价命题。没有检索命中不能证明首次发现。Lean 核验的是命题与证明，不判定署名或优先权。

## 分支与重数的增长分类

以 “divisibility dynamics lcm iteration prime powers”, “divisor lattice linear programming prime powers”, “monotone closure branching growth” 和 “scheduling batch costs” 检索。比较对象为每轮不同素数的指数增量、重数上限与按比例缩小的触发约数。批调度中的任务可共享一次处理，在这里同一素数还要满足各低层的触发规则，单凭计数无法判定可实现性。线性规划的顶点原理及[素数定理](https://dlmf.nist.gov/27.12)是已有工具。暂未定位到[本节](Growth.zh-CN.md)三轮公式或整套有限表约化与最优指数构造的同述结果。该轮为公开检索，尚未确认优先权。

## 固定触发比例下的渐近常数

检索词包括 “divisibility dynamics lcm iteration prime powers”, “cube-free multiplicity optimal growth”, “harmonic scheduling” 与 “fractional matching”。单独限制各层到达时刻的调度模型没有表达触发约数之间的嵌套要求。公开检索尚未发现相同的配对引理或增长常数结论，首发性未确认。[新笔记](Asymptotic.zh-CN.md)中固定比例的素数还原用到相对长度趋零的区间，依据为 [DLMF 27.12.6](https://dlmf.nist.gov/27.12.E6)。仅使用固定相对长度区间的渐近式不能直接保证这一步。

## 多层联合计价与错层传播

对[第 6 节](Asymptotic.zh-CN.md)补检 “divisor lattice monotone growth lcm iteration”, “prime powers branching”, “batch scheduling cumulative capacities”, “max-plus timed event graphs” 及 “Motzkin Straus simplex edge products”。逐项对照如下。

* [并行批调度的下界](https://link.springer.com/article/10.1007/s10951-026-00887-y)也会放松批次分配。这里组价只在首次出现时扣除，预算由嵌套素数幂触发约数给出。
* [离散事件系统的 max-plus 方法](https://link.springer.com/article/10.1007/s10626-019-00294-w)提供了用递推描述到达时刻的背景。第 6.3 节的时间平移本身很初等，额外要求是同一坐标各层共享一个价格，而且高层规则在任意输入上都要兼容全部低层。
* [Motzkin–Straus 型二次极值](https://www2.math.upenn.edu/~wilf/website/SpectralBoundsForTheCliqueAndIndependence.pdf#page=2)已有经典理论。两整数和固定时乘积的最大值不主张原创。候选贡献是把嵌套触发归入前缀预算、消去同长递推的累计损失，并在足够多分支下给出匹配的素数构造。

本轮公开检索未定位到同一组假设下的增长常数公式，不能据此确认原创性。
