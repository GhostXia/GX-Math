# Erdős 第 364 题 — 三连强幂数研究

[English](README.md) · 简体中文 · [体系架构总览](ARCHITECTURE.zh-CN.md) · [返回仓库总目录](../README.zh-CN.md)

## 目标

本目录是对 [Erdős 第 364 题](https://www.erdosproblems.com/364) 的一项持续的、机器可核验的研究：**是否存在三个连续的强幂数？**（强幂数指每个素因子都至少以二次幂整除它的正整数。）Erdős 以及独立地 Mollin 与 Walsh 猜想不存在这样的三元组；该猜想至今未解决，而 $abc$ 猜想可推出这样的三元组至多有限多个。

下表每一条都是 Lean 4 定理，零 `sorry`，公理足迹仅包含标准公理（`propext`、`Classical.choice`、`Quot.sound`）：
- **001–015 项** 位于固定版本 Mathlib 的 Lake 工程中：[`lean/pell-index-divisibility/`](lean/pell-index-divisibility/README.zh-CN.md) 与 [`lean/pell-descent/`](lean/pell-descent/README.zh-CN.md)。
- **016–072 项** 位于 [`lean/pure/`](lean/pure/)，为零依赖纯 Lean 4.36.0 模块，无需 Mathlib，可直接运行 `lean <file>.lean` 完成内核验证。

这些条目是朝向猜想的部分结果——归约、正规形、障碍与认证界——而不是对猜想本身的证明。每篇笔记记录候选原创成果，学术优先权尚未核实。

## 主题总览（条目 001–072）

条目按主要角色归组；不少条目跨越两个主题。

| 主题 | 条目 | 主要产出 |
|---|---|---|
| 正规形与下降底座 | 001–015, 019–023, 025–028, 037, 047–051, 053–055, 058 | 端点正规形（[013](notes/013.zh-CN.md)）、Pell/二次/三次下降、有限搜索接口与可复用的三次 Thue 引擎。 |
| 筛法 | 029, 030, 041 | Euler–Legendre 属障碍、93 对可计算属筛与 338 对局部障碍筛。 |
| 端点闭合 | 040, 043, 059, 060, 062, 063, 065, 067, 069 | 所列小端点分支的无条件闭合、统一的 $1\le b,s\le30$ 分类、062/063 对 $(37,1)$ 与 $(61,1)$ 的独立互证、首个类数 4 的 $(337,1)$ 闭合，以及 $(b,3)$ 端点 $(29,3)$ 与 $(101,3)$ 的闭合。 |
| Chebyshev 屏障 | 016–018, 024, 031–036, 038, 039, 042, 044–046, 052, 056, 057, 061, 064, 066, 068 | 素数/合数指标的平方与立方屏障、强幂累积、Entry 066 的统一平方/塔耦合，以及 Entry 068 的模 $p^2$ Chebyshev–Frobenius 刚性。 |
| 理想格与奇偶判据 | 070–072 | 纯 `Int` 二次环 $\mathbb{Z}[\sqrt{-db}]$、约化参数界 $3a^2\le4B$、完整理想互反 $J\bar J=a\mathcal O$、**无条件 Lemma 16.2（`two_lattice_factorization`）**与 **Lemma 16.3（$d=2$ 奇偶判据）**（070），立方正规形（$b\mid h$）、**Proposition 16.1 有限搜索完备性**、小范围内核认证（$n\le2047$）、端点立方缩放（071），以及**端到端双理想格总定理**（072）。 |
| 条件接口 | [`if/`](if/README.zh-CN.md)（12 个模块） | MIT 轨道 1、未审 `openai/math` 轨道 2（含 Family 385 EMW 方向 L）、独立显式 `abc` 校准与 `SieveCoverage6` 闭环模板；与无条件条目严格隔离。 |

Entry 062 与 Entry 063 独立闭合 $(37,1)$ 与 $(61,1)$；Entry 065 使用 Entry 062 的 $(17,1)$ 闭合结果，并把八条闭合分支打包进单一分类。Entry 066 打包 Chebyshev 屏障，但不闭合新端点。Entry 067 把下降从类数 2 推进到 $D=674$ 的 4 阶循环类群，无条件闭合 $(337,1)$；其基例表与范数排除阈值都只针对该环。Entry 068 是自包含的模 $p^2$ Chebyshev–Frobenius 与非 Wieferich Pell 轨道刚性模块，不闭合端点。Entry 069 将 $(b,1)$ 无穷族方法推广到 $(b,3)$ 端点，认证 48/216 个模 9 剩余类，并无条件闭合 $(29,3)$ 与 $(101,3)$。Entry 070 完整实现了与类数无关的无条件双理想格下降引擎（3,879 行）：形式化环 $\mathcal{O}=\mathbb{Z}[\sqrt{-db}]$、完整理想互反 $J\bar J=a\mathcal O$、最短向量归约链、$D\beta\in L^3$、**Lemma 16.2（`two_lattice_factorization`，$d\in\{1,2\}$）**与 **Lemma 16.3（`step2_I_Jbar2_iff_even_norm`，$d=2$）**；本条目不证明高度界，也不闭合任何端点。

## 目录结构

- `ARCHITECTURE.md` / `ARCHITECTURE.zh-CN.md` — 三大支柱体系架构总览与精确最小开放缺口
- `notes/` — 双语研究笔记（`004`–`072`）
- `lean/pell-index-divisibility/` — 第 `001` 项的 Lake/Mathlib 工程
- `lean/pell-descent/` — 第 `002`–`015` 项的 Lake/Mathlib 工程
- `lean/pure/` — 第 `016`–`072` 项的零依赖纯 Lean 4.36.0 模块
- `if/` — 条件证明接口目录（12 个模块：MIT 复核 Alpöge–Claude 轨道 1、未审 `openai/math` 轨道 2 含 Family 385 EMW 方向 L 与独立显式 `abc` 校准；见 [`if/README.zh-CN.md`](if/README.zh-CN.md)，与无条件的 `001`–`072` 项严格隔离）
- `tools/` — 本地 Python 探测与交叉验证脚本

### 相关工作

[arXiv:2609.25011](https://arxiv.org/abs/2609.25011) 给出了把该猜想验证到 $10^{14}$ 以下的内核可核验工作：Lean 4 定理，零 `sorry`、不依赖可信的外部计算，做法是枚举奇强幂数，并用显式的非强幂见证排除幸存的相距 2 对。两种路径在 [012 项](notes/012.zh-CN.md) 汇合，该项把两个方向的接口都形式化：中心就是「中间项也强幂」的相距 2 强幂数对；一个恰好一次整除中间项的素数即可排除它；而 [009 项](notes/009.zh-CN.md) 的正规形用中心本身控制其判别式。[013 项](notes/013.zh-CN.md) 再进一步，把整个问题打包成单个方程 $b^3t^2=a^3s^2+2$（$a,b$ 互素无平方因子、落在两个剩余类中），并写明深层定理需要提供的确切前提：这类解的中间项都不是强幂数。

另一条公开线索是 ProofMesh 任务 [`L-erdos-p364`](https://proofmesh.goldbach.tech/workbench/L-erdos-p364)，它对同一问题做了分解，其中一条分支研究负 Pell 方程。[015 项](notes/015.zh-CN.md) 带出处记录该线索，把它归约为关于基本解的一条互素性陈述并形式化，报告一次独立复算，同时说明该陈述为何无法搬到本文使用的正 Pell 分支。

第三条线索（仅记录，未独立核验）：仓库 [`xingmengqaq/erdos-powerful-numbers`](https://github.com/xingmengqaq/erdos-powerful-numbers) 声称在 Lean 4 中证明了 Erdős 1976 年的间距猜想（Formal Conjectures 中的 `erdos_364.variants.strong`）：存在绝对常数 $c > 0$，使任意三个正强幂数 $x < y < z$ 满足 $z - x > x^c$。取 $z - x = 2$ 得 $x^c < 2$，因此若该证明成立，三连强幂数无条件地只有有限多组（无需假设 $abc$）。该证明依赖 `openai/math` 中的联合根基界与有效 $abc$ 型界（约 750 个模块），我们未构建也未审计；它给不出可用的 $c$ 值，故既不判定三连是否存在，也不替代下表的结构性归约。

### 否定性结果与范围边界

- **奇数 $W_n$ 的一致单平移 Runge：NO-GO（2026-12-15）。** 精确整数探测（[`chebyshev_odd_runge_uniform_probe.py`](tools/chebyshev_odd_runge_uniform_probe.py)，未在 Lean 中形式化）对所有测试到的奇数 $n\le101$ 验证了闭式：最小缩放为 $m_n=2^{K(n)}$，其中 $K(n)=\max(0,4\lfloor k/2\rfloor-s_2(\lfloor k/2\rfloor)-k)\approx(n-1)/2$（$n=2k+1$）；无穷远处强制的平移为 $c_n=0$（$n\equiv1,7\pmod8$）与 $c_n=-1$（$n\equiv3,5\pmod8$）；正性阈值 $y_0(n)$ 关于 $n$ 指数增长（例如 $y_0(47)=43171$、$y_0(49)=118$、$y_0(99)\approx4\times10^{12}$）。在 $y=2$ 处所需平移 $\delta_2(n)$ 仅在 $n=3,5,7,9,11,13,17,21$ 时等于 $c_n$；50 个测试到的奇数 $n\le101$ 中有 42 个失败，且 $\lvert\delta_2(n)\rvert$ 指数增长。因此不存在对全部 $\lvert y\rvert\ge2$ 一致有效的单平移纯整数多项式夹逼，小 $y$ 例外集是指数级的。这只是对该方法的 NO-GO：有限范围结果 [046](notes/046.zh-CN.md)、[052](notes/052.zh-CN.md)、[057](notes/057.zh-CN.md)（$n\le33$）仍然有效，也不为非证明新增编号条目。详见 [057](notes/057.zh-CN.md)。
- **ProofMesh 节点 `micro_e2a7a43c6d5f46f1957ffcb470daf200_1` 是分支引理，而非一致非平方定理。** 在 p364 结构假设下、对素数指标 $p=2n+1\mid x$，它排除 $v_p(W_p)=1$ 且余因子 $W_p/p$ 为平方的情形（等价于 $W_p=p\,m$，$m$ 为平方且 $p\nmid m$）。它对 $W_p$ 为平方、$p\nmid x$ 分支、合数奇指标或任意 $\lvert y\rvert\ge2$ 均无结论；其兄弟节点 `_2` 仍开放。因此它不能挽救一致 Runge 路线。
- **通用素数 Chebyshev 律（Entry 061）不是平方/立方分类。** 对每个奇素数 $p$，[`chebW_prime_factor_mod4p`](lean/pure/ChebyshevWpPrimeLaw.lean#L1512) 迫使每个整除 $W_p(y)$ 的素数 $q\ne p$ 满足 $q\equiv\pm1\pmod{4p}$；当 $p\mid y$ 时该商非平方、非立方、非强幂；当 $p\nmid y$ 时，文件约束素因子，并在 $W_p(y)=u^2v^3$、$v>0$ 下约束立方核（$p\equiv1,7\pmod8$ 时 $v\equiv1\pmod{8p}$ 且 $v=1$ 或 $v\ge8p+1$；$p\equiv3,5\pmod8$ 且 $y$ 为偶时 $v\equiv5\pmod8$ 且 $v\ge4p-1$）。它不判定 $p\nmid y$ 分支中 $W_p(y)$ 的平方或立方值，不覆盖合数指标，也不能挽救一致 Runge 路线。在 $p=7$ 处，它回收 Entry 044 的 $28/56$ 同余，但不包含其更强的 $v\ge113$ 界；见 [061](notes/061.zh-CN.md)。
- **统一 $(b, 1)$ 无穷族判据（Entry 062）无条件闭合 `(17, 1)`、`(37, 1)`、`(61, 1)`、`(5, 1)`，其余素数仍保持参数化。** [`b17_s1_no_solution`](lean/pure/B1InfiniteFamily.lean#L1693) 闭合了 `PAIRS29` 中的 `(17, 1)`（剩余开放分支从 22 减至 21）；将 [`b1_infinite_family_no_solution`](lean/pure/B1InfiniteFamily.lean#L787) 实例化到更多素数仍需提供对应二次环的 Minkowski 与单位下降证书，且其余 $b = 17$（$s > 1$）分支仍开放；见 [062](notes/062.zh-CN.md)。
- **类数 2 下降闭合（Entry 063）为 $(37,1)$ 与 $(61,1)$ 提供独立第二证明，并新无条件闭合 $(157,1)$。** 共享的 $\mathbb{Z}[\sqrt{D}]$ 引擎（$D=74,122,314$）将 $b^3t^2=a^3+2$ 归约到 $4(X+\sqrt{D})=K\gamma^3$，并对模 $9$ 排除全部单位陪集；不宣称 $b=29$、$3\mid s$ 整族。见 [063](notes/063.zh-CN.md)。
- **奇数合数指标 Chebyshev 律（Entry 064）把 Entry 061 从素数指标推广到奇数合数外层指标。** 合成律 $W_{pm}(y)=W_p(T_m(y))W_m(y)$ 将素因子律、精确赋值、偶 $y$ 模 $8$ 锁与立方核下界转移到外层因子；当 $T_p(y)$ 为强幂且 $p\nmid y$ 时，$W_p(y)$ 为强幂并满足 Entry 061 的立方核锁；当 $p\mid y$ 时 $v_p(T_p(y))=v_p(y)+1$。它仍不分类平方或立方值，不覆盖偶外层指标，也不闭合端点。见 [064](notes/064.zh-CN.md)。
- **小端点统一分类（Entry 065）：`1 ≤ b,s ≤ 30` 恰剩 21 个未闭合核对，八条闭合分支全部无条件证明。** [`legal_small_endpoint_mem_openKernelsLe30`](lean/pure/SmallEndpointsLe30Complete.lean#L9238) 把 Entry 013 的强制剩余类、Entry 041 的 338 对局部筛，以及 Entry 040、043、059、060、062 的闭合结果合成单一定理：每个 $b,s\le30$ 的合法端点都有 $(b,s)$ 属于 `openKernelsLe30` 且不属于 `closedKernelsLe30`。`if/` 桥接模块现已提供含 Entry 062 分支的 `SieveCoverage5`；全局 OAI 界与覆盖假设仍开放。见 [065](notes/065.zh-CN.md)。
- **统一 Chebyshev 屏障与素数幂塔耦合（Entry 066）：合数指标平方屏障与统一的强幂二分法（以强幂性为条件）。** [`chebW_square_barrier_infinite`](lean/pure/ChebyshevBarrierUnified.lean#L13317) 对奇数 $3\le b\le33$、偶 $|y|\ge2$ 以及素因子全为 $3\pmod4$ 的 $q$，无条件证明无穷族 $W_{qb}(y)\ne v^2$。[`chebT_powerful_composite_barrier`](lean/pure/ChebyshevBarrierUnified.lean#L13431) 在显式假设 $T_{pb}(y)$ 为强幂之下，把 $T_{pb}(y)$ 的两分支强幂屏障打包；[`chebT_prime_power_tower_strong_barrier`](lean/pure/ChebyshevBarrierUnified.lean#L13696) 将它在素数幂塔的每一层级上耦合起来。合数指标平方下降对 $p\equiv3\pmod8$ 无条件成立，对 $p\equiv7\pmod8$ 在内层商非平方时成立，但不覆盖 $p\equiv5\pmod8$；在合数可整除分支，假设是 $p\mid T_b(y)$，而不仅是 $p\mid y$。本条目不证明任何具体中项为强幂，也不解决 Erdős 364。见 [066](notes/066.zh-CN.md)。
- **类数 4 三分支下降（Entry 067）无条件闭合 $(337, 1)$。** 对 $b=337$，$D=674$，$\mathrm{Cl}(\mathbb{Z}[\sqrt{674}])\cong C_4$，分支为 $L\in\{1,5,7\}$，Minkowski 界 $A_0=26$。[`b337_s1_no_solution`](lean/pure/B337ClassNumber4Unconditional.lean#L3064) 证明对一切整数 $a,t$ 有 $337^3t^2\ne a^3+2$。主属 2 阶类由单位乘法范数下降 [`d674_norm_ne_pm_343`](lean/pure/B337ClassNumber4Unconditional.lean#L2182)（阈值 $B_0=14$）排除，而不是由局部同余排除；通用三分支引擎为 [`inIdeal_gen_3`](lean/pure/B337ClassNumber4Unconditional.lean#L2328)。$137,257,313,353$ 等其余 $h=4$ 素数需要各自的基例表与阈值；Erdős 364 整体仍开放。见 [067](notes/067.zh-CN.md)。
- **模 $p^2$ Chebyshev–Frobenius 刚性（Entry 068）是局部同余与 Pell 轨道定理，不是端点闭合。** [`chebT_shift_mod_sq`](lean/pure/ChebyshevFrobeniusNonWieferich.lean#L2469) 证明 $T_p(x+pk)\equiv T_p(x)\pmod{p^2}$，[`chebT_mod_prime`](lean/pure/ChebyshevFrobeniusNonWieferich.lean#L2487) 给出 Chebyshev–Fermat 律，[`pell_non_wieferich_of_chebT_mod_sq`](lean/pure/ChebyshevFrobeniusNonWieferich.lean#L2684) 在 $p^2\nmid(T_p(x)-x)$ 假设下推出沿 $n=p\pm1$ 的非 Wieferich 刚性。[`p364_split_lift_classes_unified`](lean/pure/ChebyshevFrobeniusNonWieferich.lean#L3857) 打包了 $4q\mid(p-1)$、$q\ge2$ 时的分裂提升类下界 $\lvert B(p)\rvert\ge p-1$。它不证明任何具体 Pell 轨道的非 Wieferich 性，不覆盖 $q=1$ 或非分裂类，也不解决 Erdős 364。见 [068](notes/068.zh-CN.md)。
- **端点 $(b,3)$ 无穷族判据（Entry 069）只闭合 $(29,3)$ 与 $(101,3)$。** [`b3_mod9_killed_48_of_216`](lean/pure/B3InfiniteFamily.lean#L2429) 内核认证 216 个合法模 9 剩余类中有 48 个杀死全部六个单位陪集，[`b3_infinite_family_no_solution`](lean/pure/B3InfiniteFamily.lean#L2256) 给出参数化判据。具体无条件闭合是 [`b29_s3_no_solution`](lean/pure/B3InfiniteFamily.lean#L2286) 与 [`b101_s3_no_solution`](lean/pure/B3InfiniteFamily.lean#L2333)；其余 $(b,3)$、未命中类与其他 $s$ 均仍开放。$b=101$ 的单位 $3141+221\sqrt{202}$ 是唯一实例化的新大单位情形，文件不宣称对任意 $D$ 的一般类群证明。见 [069](notes/069.zh-CN.md)。
- **双理想格下降（Entry 070，3,879 行）：Lemma 16.2（`two_lattice_factorization`）与 Lemma 16.3（`step2_I_Jbar2_iff_even_norm`）均已无条件证明。** [`two_lattice_factorization`](lean/pure/TwoLatticeIdealDescent.lean#L3594) 对 $d\in\{1,2\}$、$b>0$、$n=bh^2$ 与 $n+d=D^2E^3$ 无条件构造约化 $(a,x,c)$、$\sigma\in\{\pm1\}$、$t\in J^3$ 与 $s\in I\bar J^2$，满足 $t^2s^3=d\,a^6(d+\sigma h\omega)$、$N(t)=a^3D$ 与 $N(s)=da^2E$（利用 [`D_beta_mem_L3_d1`](lean/pure/TwoLatticeIdealDescent.lean#L3086)/[`D_beta_mem_L3_d2`](lean/pure/TwoLatticeIdealDescent.lean#L3217)，并在 $d=2$ 时通过 [`step2_I_Jbar2_iff_even_norm`](lean/pure/TwoLatticeIdealDescent.lean#L1426) 将 $s\in\bar J^2$ 直接升级为 $s\in I\bar J^2$）。初等立方正规形推论（$n=bh^2$ 强幂且 $b$ 无平方因子 $\Rightarrow b\mid h$）未单独形式化；本条目不证明任何高度界，也不闭合任何端点。见 [070](notes/070.zh-CN.md)。
- **`if/` 中 MIT/Formal Conjectures 桥接范围与算力限制。** 41 条 MIT 陈述中只有 `AbcInequalityRationals.Statement`（#2）与 `ExtendedRiemannHypothesis.Statement`（#20）有 MIT Formal Conjectures 桥接（`ABCBridge.lean`、`ERHBridge.lean`）；`if/` 使用的另外五条 MIT 目标——`AbcInequalityFields`、`MordellPlaneCurves`、`EffectiveMordellSharp`（`AllDegrees.Siegel` 与 `CurveHeights.Superelliptic`）、`SzpiroConjectureSharp`、`UniformMordellCountSharp`——**没有** FC 桥接。未解的 $(b,s)=(1,17)$ 与 $(1,23)$ 端点/Thue 曲线（亏格 1）虽不在 `MordellPlaneCurves`（$2\le g$）范围内，但方向 J 第 11 节现已将其接入条件接口 `EffectiveMordellSharp.AllDegrees.Siegel`（`2 < 2*g + n`，[`endpoint17_siegel_integral_height_bound`](if/P364FromAlpogeMordellAndFields.lean#L1806)、[`endpoint23_siegel_integral_height_bound`](if/P364FromAlpogeMordellAndFields.lean#L1826)），并同步接入 $W_n(y)=u^2/v^3$ 的 `Superelliptic` 接口；**但受限于有限算力，所得高度界（`siegelHeightBound 3 529 < tower 3 422` 与 `superellipticHeightBound < tower 3 126`）仍远超物理枚举能力，暂时无法借此证明这些分支无解**——此处仅作为接入思路的形式化留存。详见 [`if/README.zh-CN.md`](if/README.zh-CN.md)。

- **方向 H。** `SieveCoverage6 C` 等价于排除 $(ab)^2<C$ 内同时满足 `CubePairData` 与 `PowerfulMiddle` 的对象。八个排除引理已证，范围内的覆盖仍须独立证明。 [`sieveCoverage6_iff_bounded_exclusion`](if/P364SieveClosureBridge.lean#L11847)
- **方向 K。** 全局 `ExplicitAbcAt 1 q K` 在 $q=3,4,5$ 时分别对 $K\le131,1134,4129$ 为假。所列小常数蕴含均为空真。 [`not_explicitAbcAt_one_third`](if/P364ExplicitABCNonexistence.lean#L2778) 有限搜索 $X\le10^{14}$ 在本仓库中未被证明（只有 Entry 022 的 $b=1$、$X\le10^{13}$ 界）。Entry 030/041/040/043/059 本身——即使加上桥接中 `SieveCoverage5` 的 Entry 060 与 Entry 062——也**不能**给出 $(ab)^2\le900$ 甚至 $(ab)^2<225$ 的端点级覆盖：`(7,1,617,11427)`（$X=130{,}576{,}328$，见证 29）与 `(3,5,715893,332717)`（$X=13{,}837{,}575{,}261{,}124$，见证 19）都是真实 `CubePairData` 且中项非强幂；排除析取在 $C\le49$ 时空洞、对每个 $C>49$ 都失效，Entry 040 只排除 $(b,s)=(1,1)$。$(ab)^2<225$ 的关闭假设三个显式前提——`ExplicitAbcAt 1 3 6`、`ExplicitAbcAt 1 4 42` 与 Entry 022——而不是单独的 Entry 040。详见 [`if/README.zh-CN.md`](if/README.zh-CN.md)。
- **OpenAI Family 385 EMW 预印本未经同行评审且上游未形式化（方向 L）。** `if/P364FromOpenAIEMW.lean` 通过纯 `Nat` Lucas–Pratt 素性证书（最高 23 位素数）在内核中无条件证伪了 `pairs.tsv` 的全部 46 对步长 1 强幂数（[`openAI_EMW_46_pairs_no_triple`](if/P364FromOpenAIEMW.lean#L2137)），并在 15 个显式列出的步长 2 中心上无条件证伪了 `step2/pairs.json` 的全部 15 对步长 2 强幂数（[`openAI_EMW_step2_15_pairs_no_triple`](if/P364FromOpenAIEMW.lean#L2935)；先用 `step2_triple_odd` 证明 $n$ 为奇数）；但 OpenAI Family 385 的 Lean 形式化仅覆盖 Beal/FLT 而非 EMW，因此解析高度界 Theorem 15.4（步长 1/2）与 C++ 理想格穷举完备性 Proposition 16.1（步长 1/2）仍作为显式条件假设保留。详见 [`if/README.zh-CN.md`](if/README.zh-CN.md)。

## 目录

| 编号 | 定理 | 主题 | 证明 |
|---|---|---|---|
| 001 | [Pell 递推步数整除定理](lean/pell-index-divisibility/README.zh-CN.md) | 数论 · 强幂数 | [Lean 4](lean/pell-index-divisibility/PellIndex.lean) |
| 002 | [三连强幂数的 Pell 下降定理](lean/pell-descent/README.zh-CN.md) | 数论 · 强幂数 | [Lean 4](lean/pell-descent/PellDescent.lean) |
| 003 | [跨双曲线基本解下降定理](lean/pell-descent/README.zh-CN.md#定理三跨双曲线基本解下降定理) | 数论 · 强幂数 | [Lean 4 · crossCube](lean/pell-descent/PellDescent.lean#L540-L571) |
| 004 | [三连强幂下降中的局部障碍与有界高度桥梁定理](notes/004.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · heightBridge](lean/pell-descent/PellDescent.lean#L891-L911) |
| 005 | [三连强幂数的有界格点投影](notes/005.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · tiltedRoot](lean/pell-descent/PellDescent.lean#L1235-L1290) |
| 006 | [四球接触与三连强幂数的能量下降](notes/006.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · binaryDeltaTwo](lean/pell-descent/PellDescent.lean#L1757-L1764) |
| 007 | [判别式整除 Pell 第二坐标](notes/007.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · squarefreeDiscDividesY](lean/pell-descent/PellDescent.lean#L1997-L2061) |
| 008 | [能量泛函的极值集](notes/008.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · energyTwo](lean/pell-descent/PellDescent.lean#L2244-L2255) |
| 009 | [无需最小性的接触正规形](notes/009.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · contactNormalForm](lean/pell-descent/PellDescent.lean#L2359-L2370) |
| 010 | [接触三元组位于 Pell 轨道上](notes/010.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · contactOrbit](lean/pell-descent/PellDescent.lean#L2423-L2466) |
| 011 | [能量泛函的谱](notes/011.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · energySpectrum](lean/pell-descent/PellDescent.lean#L2540-L2565) |
| 012 | [与可核验有限搜索的接口](notes/012.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · contactSearchSpace](lean/pell-descent/PellDescent.lean#L2683-L2693) |
| 013 | [归约到端点方程](notes/013.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · triple_iff_cubePairMiddle](lean/pell-descent/PellDescent.lean#L2738-L2775) |
| 014 | [缺陷算子：正定性就是猜想本身](notes/014.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · defectOperator_pos_iff](lean/pell-descent/PellDescent.lean#L2834-L2888) |
| 015 | [负 Pell 下降叶归结为一条互素性陈述](notes/015.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · negPellDescent_iff_fundamental_coprime](lean/pell-descent/PellDescent.lean#L3001-L3004) |
| 016 | [奇次 Chebyshev-Pell 端点平方分解、中项同余与属论障碍](notes/016.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · pell_odd_endpoint_squares](lean/pure/ChebyshevGenus.lean) |
| 017 | [中项通用模 8 非平方律与端点辅助因子同余定理](notes/017.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW_mod_eight_not_square](lean/pure/ChebyshevTier1.lean) |
| 018 | [中项精确素数赋值传递与模 3 属论整族排除](notes/018.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW_exact_div](lean/pure/ChebyshevValuation.lean) |
| 019 | [属论免疫分支 $b = 1$ 的二次高度下降与 $\mathbb{Z}[\sqrt{2}]$ 奇偶锁定](notes/019.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · squareUpper_middle_dichotomy](lean/pure/SquareUpperSplit.lean) |
| 020 | [$\mathbb{Z}[\sqrt{2}]$ 与 $t \pm 1$ 耦合、偶虚部模 8 锁定及 $b = 1$ 验证至 $4\times 10^{20}$](notes/020.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · zsqrt2_t_mod8_of_even_im](lean/pure/ZSqrt2Coupling.lean) |
| 021 | [$t + \sqrt{2} = \alpha^3 \beta^2$ 的完整统一模 8 二分律](notes/021.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · zsqrt2_unified_dichotomy](lean/pure/ZSqrt2UnifiedMod8.lean) |
| 022 | [$b = 1$ 分支至 $X \le 10^{13}$ 的纯 Lean 4 内核认证定理](notes/022.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · no_b1_triple_up_to_1e13](lean/pure/CertifiedB1.lean) |
| 023 | [从 `CubePairSolution` 到属论障碍与 $b = 1$ 至 $10^{13}$ 内核认证的端到端桥接](notes/023.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · cubePair_b1_no_middle_up_to_1e13](lean/pure/CertifiedB1.lean#L1063-L1088) |
| 024 | [二次互反律第二补充、偶 $a_0$ 下 $W_3(a_0) = 4a_0^2 - 3$ 的立方排除与 Chebyshev 复合律](notes/024.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · four_sq_ne_cube_add_three](lean/pure/ChebyshevCubicExclusion.lean) |
| 025 | [$\mathbb{Z}[\sqrt{2}]$ 单位群约化与 Norm-2 Pell 轨道不变量](notes/025.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · zsqrt2_unit_reduce](lean/pure/ZSqrt2UnitReduction.lean) |
| 026 | [$\mathbb{Z}[\sqrt{2}]$ 欧几里得整环与 $b = 1$ 分支的无条件分解定理](notes/026.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · zsqrt2_b1_unconditional_factorization](lean/pure/ZSqrt2UFD.lean) |
| 027 | [Pell-Chebyshev 轨道的一般奇指标素数传播律与精确 2-进刚性](notes/027.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebT_powerful_prime_propagation](lean/pure/ChebyshevPrimePropagation.lean) |
| 028 | [Norm-2 Pell 轨道到 Chebyshev 的精确桥接与 $a = 7, 23, 47$ 无上界指标强制整除](notes/028.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · a7_b1_forced_index_divisibility](lean/pure/Norm2ChebyshevBridge.lean) |
| 029 | [端点方程 $b^3 t^2 = a^3 s^2 + 2$ 的完整 Euler-Legendre 属论障碍与合数 $d = pq$ 整族排除](notes/029.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · cubePair_pq_composite_elim](lean/pure/CompositeLegendreObstruction.lean) |
| 030 | [统一可计算属论筛与 $d = ab \le 1000$ 全部 93 组判别式的无上界内核认证排除](notes/030.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · certified_93_genus_eliminations](lean/pure/UnifiedGenusSieve.lean) |
| 031 | [$\mathbb{Z}[\sqrt{3}]$ 欧几里得整环与完整立方排除 $4x^2 \neq 3y^3 + 3$](notes/031.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · four_sq_ne_three_cube_add_three](lean/pure/ChebyshevCubicComplete.lean) |
| 032 | [强幂 $W_3(y) = 4y^2 - 3$ 的结构分类、紧致立方核下界（$v \ge 13, 23$）与无穷族方法障碍](notes/032.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · W3_even_powerful_infinitely_many](lean/pure/ChebyshevW3PowerfulStructure.lean) |
| 033 | [五次 Chebyshev 商 $W_5(y)$ 结构分解、$5$ 的二次互反律与立方核下界 $v \ge 29$](notes/033.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · W5_even_cube_kernel_ge_29](lean/pure/ChebyshevW5Structure.lean) |
| 034 | [任意奇素数 Chebyshev 强幂互素拆分与合数指标递归下降定理](notes/034.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · powerful_chebT_composite_step_down](lean/pure/ChebyshevOddPrimeSplitting.lean) |
| 035 | [黄金比例环 $\mathbb{Z}[\phi]$ 欧几里得整环与 $W_5(y) = v^3$ 的精确三次 Thue 归约](notes/035.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · W5_cube_implies_thue](lean/pure/ZPhiW5CubicReduction.lean) |
| 036 | [强幂 Chebyshev 中项的整除格投影与素数幂塔全层下降定理](notes/036.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · powerful_chebT_prime_power_tower](lean/pure/ChebyshevPrimeTreeDescent.lean) |
| 037 | [端点与中项联立的 Chebyshev 三连强幂整除格定理](notes/037.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · powerful_triple_divisor_projection](lean/pure/ChebyshevCoupledLattice.lean) |
| 038 | [基于纯整数 $\mathbb{Z}[\theta]$ 单位群下降与 Skolem $3$-进法的 $W_5$ 三次 Thue 方程完整求解](notes/038.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · thue_W5_all_solutions](lean/pure/W5CubicThueComplete.lean) |
| 039 | [基于 $\mathbb{Z}[\phi]$ 唯一分解与 $\mathbb{Z}[\theta]$ 上 Skolem $3$-进法的 $5 \mid y$ 分支 $Q_5(z) = 2000 z^4 - 100 z^2 + 1 = v^3$ 完整求解](notes/039.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · Q5_cube_no_nonzero_z](lean/pure/Q5CubicThueComplete.lean) |
| 040 | [基于 $\mathbb{Z}[\sqrt{2}]$ 唯一分解与纯整数 $\mathbb{Z}[\alpha]$ 单位群下降的 Mordell 方程 $t^2 - 2 = a^3$（$b = 1, s = 1$ 分支）完整求解](notes/040.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · mordell_t2_sub_2_eq_a3_iff](lean/pure/MordellB1S1Complete.lean) |
| 041 | [端点方程平方自由核的局部障碍筛：338 组认证排除与 $(b,s)=(1,3),(3,1),(1,5)$ 分支的空洞性](notes/041.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · small_kernel_batch_338](lean/pure/SmallKernelLocalSieve.lean#L609) |
| 042 | [七次 Chebyshev 商 $W_7(y)$ 的结构：判别式 $7$ 恒等式、精确 $7$-进赋值、立方核锁定与二次剩余前驱](notes/042.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · W7_discriminant_identity](lean/pure/ChebyshevW7Structure.lean#L101) |
| 043 | [基于 $\mathbb{Z}[\sqrt{2}]$ 唯一分解与六个三次 Thue 方程局部障碍的 $(b, s) = (1, 7)$ 端点分支 $t^2 - 2 = 49 a^3$ 完整求解](notes/043.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b1_s7_no_solution](lean/pure/B1S7Complete.lean#L1501) |
| 044 | [七次 Chebyshev 商 $W_7(y)$ 的素因子律 $p \equiv \pm 1 \pmod{28}$、Runge 平方夹逼与 $\lvert y \rvert \ge 2$ 时的立方核界 $v \ge 113$](notes/044.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · W7_prime_factor_mod28](lean/pure/ChebyshevW7PrimeLaw.lean#L1070) |
| 045 | [五次 Chebyshev 立方分支的单文件端到端汇总：$T_5(y)$ 的 5-分支余因子永不为立方数](notes/045.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · T5_cofactor_no_cube](lean/pure/W5EndToEnd.lean#L4166) |
| 046 | [奇次 Chebyshev 商的 Runge 连续平方夹逼：$\lvert y \rvert \ge 2$ 时 $W_3, W_5, W_7, W_9, W_{11}, W_{13}$ 永不为完全平方](notes/046.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW13_not_square](lean/pure/ChebyshevOddSquareRunge.lean#L524) |
| 047 | [端点分支 $(b, s) = (1, 17)$ 与 $(1, 23)$ 的 $\mathbb{Z}[\sqrt{2}]$ 下降：完整归约到每支两个未解三次 Thue 方程](notes/047.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b1_s17_iff_openThue](lean/pure/B1S17S23Complete.lean#L1883) |
| 048 | [$(b, s) = (3, 5)$ 与 $(3, 23)$ 核分支：强制剩余类障碍、一个显式解，以及 $\mathbb{Z}[\sqrt{6}]$ 下降到剩余三次 Thue 方程的条件归约](notes/048.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · no_forcedResidue_of_b_eq_three](lean/pure/B3Sqrt6Descent.lean#L283) |
| 049 | [基于 $\mathbb{Z}[\sqrt{14}]$ 的 $(b, s) = (7, 11)$ 与 $(7, 25)$ 分支部分下降：固定素数分解、八个三次 Thue 局部障碍与四个剩余方程](notes/049.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b7_reduction_to_four_thue](lean/pure/B7Sqrt14Descent.lean#L1106) |
| 050 | [一般分裂素数下降模板，以及为何整个 `b = 1, 7 ∣ s` 族不可能为空](notes/050.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · seven_family_counterexample](lean/pure/B1SevenDividedFamily.lean#L1298) |
| 051 | [纯整数三次 Thue 引擎的可复用三次整环、范数与 Cholesky 证书模板（探索性）](notes/051.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · WeightedSos3.nonneg](lean/pure/CubicThueEngine.lean#L266) |
| 052 | [更高次奇 Chebyshev 商的 Runge 型平方夹逼：$W_{15}, W_{17}, W_{19}, W_{21}$ 在 $\lvert y \rvert \ge 2$ 时永不为平方数](notes/052.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW21_not_square](lean/pure/ChebyshevOddSquareGeneral.lean#L438) |
| 053 | [端点分支 $(b, s) = (1, 17)$ 的部分结构归约：自包含下降、三次环范数恒等式与两个剩余 Thue 方程](notes/053.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b1_s17_no_solution_iff_openS17](lean/pure/B1S17Complete.lean#L2021) |
| 054 | [端点分支 $(b, s) = (1, 23)$ 方程 $t^2 - 2 = 529 a^3$ 的自包含下降、三次域范数重述与剩余 Thue 缺口](notes/054.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b1_s23_no_solution_iff_openNorm23](lean/pure/B1S23Complete.lean#L2087) |
| 055 | [端点分支 $(b, s) = (5, 1)$ 的 $125 t^2 = a^3 + 2$：Mordell 变换、同余、显式 $\mathbb{Z}[\sqrt[3]{2}]$ 下降与平方提取缺口](notes/055.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b5_s1_no_solution_of_squareExtraction](lean/pure/B5S1Complete.lean#L495) |
| 056 | [奇次 Chebyshev 商平方值的合数指标降维：分解、gcd 控制与模 8/16 下降](notes/056.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW_composite_square_structure](lean/pure/ChebyshevCompositeSquareReduction.lean#L513) |
| 057 | [奇次 Chebyshev 商的 Runge 型平方夹逼：$W_{23}, W_{25}, W_{27}, W_{29}, W_{31}, W_{33}$ 在 $\lvert y \rvert \ge 2$ 时永不为平方数](notes/057.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW33_not_square](lean/pure/ChebyshevOddSquareGeneral2.lean#L1401) |
| 058 | [备用条件路线：$125 t^2 = a^3 + 2$ 的 $\mathbb{Z}[\sqrt{10}]$ 下降与无条件模 9 障碍](notes/058.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b5_s1_no_solution_of_cubeDescent](lean/pure/B5S1Alternate.lean#L406) |
| 059 | [基于纯整数 $\mathbb{Z}[\sqrt{10}]$ 类数 2 下降的 $(b, s) = (5, 1)$ 端点分支（$125 t^2 \neq a^3 + 2$）无条件完整求解](notes/059.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b5_s1_no_solution](lean/pure/B5S1Unconditional.lean#L1179) |
| 060 | [广义类数 2 二次下降引擎与四条 $b = 29$ 端点分支 $(29,3),(29,9),(29,19),(29,21)$ 的无条件清空](notes/060.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b29_small_branches_no_solution](lean/pure/B29DescentBranches.lean#L1823) |
| 061 | [素数下标 Chebyshev 商 $W_p(y)$ 的统一素因子律与立方核锁](notes/061.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW_prime_factor_mod4p](lean/pure/ChebyshevWpPrimeLaw.lean#L1512) |
| 062 | [端点 $(b, 1)$ 的统一无穷素数族闭合判据与 $(17, 1)$、$(37, 1)$、$(61, 1)$ 无条件闭合](notes/062.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b17_s1_no_solution](lean/pure/B1InfiniteFamily.lean#L1693) |
| 063 | [类数 2 下降无条件闭合 $(37,1)$、$(61,1)$、$(157,1)$ 端点分支](notes/063.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b37_s1_no_solution](lean/pure/B37B61B157Unconditional.lean#L1998) |
| 064 | [合数指标 Chebyshev 商律与强幂中项耦合](notes/064.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW_composite_outer_prime_factor_mod4p](lean/pure/ChebyshevCompositeWpTheory.lean#L2418) |
| 065 | [小端点核的统一分类（$b,s \le 30$）：21 个未闭合核对与 8 个无条件闭合分支](notes/065.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · legal_small_endpoint_mem_openKernelsLe30](lean/pure/SmallEndpointsLe30Complete.lean#L9238) |
| 066 | [统一 Chebyshev 屏障与素数幂塔耦合](notes/066.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebT_prime_power_tower_strong_barrier](lean/pure/ChebyshevBarrierUnified.lean#L13696) |
| 067 | [类数 4 三分支下降与 $(337,1)$ 的无条件闭合](notes/067.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · b337_s1_no_solution](lean/pure/B337ClassNumber4Unconditional.lean#L3064) |
| 068 | [模 $p^2$ Chebyshev–Frobenius 刚性与非 Wieferich Pell 轨道](notes/068.zh-CN.md) | 数论 · Pell–Chebyshev 刚性 | [Lean 4 · p364_split_lift_classes_unified](lean/pure/ChebyshevFrobeniusNonWieferich.lean#L3857) |
| 069 | [端点 $(b,3)$ 的模 9 无穷族与 $(29,3)$、$(101,3)$ 的无条件闭合](notes/069.zh-CN.md) | 数论 · 端点闭合 | [Lean 4 · b101_s3_no_solution](lean/pure/B3InfiniteFamily.lean#L2333) |
| 070 | [无条件双理想格主理想化（Lemma 16.2）与 $d=2$ 奇偶判据（Lemma 16.3）](notes/070.zh-CN.md) | 数论 · 理想格 | [Lean 4 · two_lattice_factorization](lean/pure/TwoLatticeIdealDescent.lean#L3594) |
| 071 | [立方正规形、Proposition 16.1 有限搜索完备性、小范围内核认证（$n \le 2047$）与端点立方缩放](notes/071.zh-CN.md) | 数论 · 理想格 | [Lean 4 · prop16_1_finite_search_completeness](lean/pure/TwoLatticeProp16Bridge.lean#L480) |
| 072 | [步长 1/2 强幂三元组双理想格与 Proposition 16.1 端到端无条件总定理](notes/072.zh-CN.md) | 数论 · 理想格 | [Lean 4 · powerful_triple_two_lattice_finite_search_master](lean/pure/TwoLatticeMasterTheorem.lean#L4825) |
