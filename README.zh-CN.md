# GX 的数学仓库

[English](README.md) · 简体中文

## 概述

这是一个持续推进的 Lean 4 机器可核验数学研究大仓库。每个顶层目录对应一个独立的数学问题或研究专题，包含各自的总目录、双语研究笔记、Lean 4 形式化证明以及本地可复现计算脚本。

所有已发布的定理均在 Lean 4 下通过类型检查、零 `sorry`，公理足迹仅包含标准公理（`propext`、`Classical.choice`、`Quot.sound`）。

## 专题目录

| 目录 | 问题 | 条目 | 形式化证明 | 状态 |
|---|---|---|---|---|
| [`erdos-364/`](erdos-364/README.zh-CN.md) | [Erdős 第 364 题](https://www.erdosproblems.com/364) — 是否存在三个连续的强幂数（[体系架构总览](erdos-364/ARCHITECTURE.zh-CN.md)） | 001–072（+ 12 项 `if/`） | 无条件：Mathlib（`001`–`015`）+ 纯 Lean 4.36.0（`016`–`072`）；条件接口：[`if/`](erdos-364/if/README.zh-CN.md)（轨道 1 MIT：方向 I–J；轨道 2 `openai/math`：Core + A–H `SieveCoverage6`、L；外加独立的方向 K 校准） | 进行中 |
| [整除动力系统](divisor-dynamics/README.zh-CN.md) | 终点判据、轨道增长与固定除数的同时检验 | 独立专题 | Lean 证明及学术查重记录 | 进行中 |
| [`parity-tools/`](parity-tools/README.zh-CN.md) | 奇偶性障碍、双线性色散与算术可观测性—高阶矩降核理论（对齐 `GX-Genesis` 与 `ProofMesh-Bench-725`） | 25 个纯 Lean 模块 + 9 个 Python 引擎 | 100% 零依赖纯 Lean 4.36.0（25/25 通过 725 `check_lean_kit.py` + 内核审计；含 3 套零公理自动编译证书与诚实条件哥德巴赫闭环桥） | 进行中 |
| [`unified/`](unified/README.zh-CN.md) | **跨专题大融合 V2**（`erdos-364` × `divisor-dynamics` × `parity-tools` × ProofMesh 三轮压测）— 赋值动力、双误差稳健、Ramanujan 树—CRT 能量与卷积对偶 | 七卡大融合主定理套件 V2（9 个纯 Lean 模块） | 零依赖纯 Lean 4.36.0（`GrandUnificationMaster.lean` V2 + 卡 1–7 + 二进归约） | 进行中 |

## 阶段性核心成果

| 日期 | 条目 / 轨道 | 阶段性成果 | 核心证明 |
|---|---|---|---|
| 2026-12-24 | `unified/` | **`GX-Math` 七卡大融合主定理套件 V2（三轮 ProofMesh 跨领域压测反哺锻造）**：9 个零依赖纯 Lean 4.36.0 模块全通——**卡 1**（`UnifiedObservabilityDynamics.lean`）：$m$-无幂动力别名与 $\tau(x_0)+k \le \tau(x_k) \le m^{\omega(x_k)}$；**卡 2+3**（`RobustObservability.lean`）：双误差 $Y=Z+G+L$ 分离、短箱子对消与 $2k$-阶矩不变性；**卡 4**（`RamanujanAdditiveEnergy.lean`）：精确整数 Ramanujan 能量与素数模方差非负性；**卡 5A+5B**（`RamanujanTreeCRT.lean`、`RamanujanTensorFactorization.lean`）：素数幂 $p^k$ 树纤维方差、模 $d$ 碰撞强制、超度量 $m$-强幂障碍与 CRT 张量分解 $E_{q_1 q_2}(w_1 \otimes w_2)=E_{q_1}(w_1)E_{q_2}(w_2)$；**卡 6**（`ConvolutionAutocorrelation.lean`）：纯整数卷积—自相关对偶、等差 Fejér 配对与 CRT 重叠乘性；**卡 7**（`DualValuationDynamics.lean`）：顶层 $v_p$ 纤维坍缩与下降移位因子指数收缩；汇总于 **V2 总入口**（`GrandUnificationMaster.lean`）+ `DyadicOrderReduction.lean` | [`unified/`](unified/README.zh-CN.md) · [总入口 V2](unified/GrandUnificationMaster.lean) · [卡 5A](unified/RamanujanTreeCRT.lean) · [卡 5B](unified/RamanujanTensorFactorization.lean) · [卡 6](unified/ConvolutionAutocorrelation.lean) · [卡 7](unified/DualValuationDynamics.lean) |
| 2026-12-24 | `parity-tools/` | **《算术可观测性与高阶矩降核理论》与 `GX-Genesis` 四大闭环（25/25 全通）**：形式化任意（线性或非线性）解码器的信息论不可恢复主定理（`ObservabilityKernel.lean`）、根式商 $\mathbb{N}_{>0}/\mathrm{rad}$ 与素幂盲区定理（`RadicalObservability.lean`）、$m$-无幂无限严格递降别名核阶梯 $\ker\mathcal{O}_{2\text{-free}} \supsetneq \ker\mathcal{O}_{3\text{-free}} \supsetneq \cdots$（`PrimePowerHierarchy.lean`）以及**双线性跳跃主定理**（证明单一固定双线性卷积 $\tau = \zeta * \zeta$ 一步跨越整条无限 $m$-无幂阶梯，`BilinearJumpTheorem.lean`）；配套零公理自动编译证书覆盖闭环 A+C 双台账（$N=56$ 晚发 $p^2$ 盲区墓碑 + $N=60$ CEGIS 精确恢复）与闭环 B 五维 Maynard–Tao 变分瑞利商突破（$M_5 > 2002/1000 > 2$） | [ObservabilityKernel](parity-tools/ObservabilityKernel.lean) · [PrimePowerHierarchy](parity-tools/PrimePowerHierarchy.lean) · [BilinearJump](parity-tools/BilinearJumpTheorem.lean) · [CegisObsChainCerts](parity-tools/CegisObsChainCerts.lean) · [MaynardRayleighCert](parity-tools/MaynardRayleighCert.lean) |
| 2026-12-23 | `parity-tools/` | **零依赖纯 Lean 4.36.0 奇偶障碍、筛法、色散工具箱与 `ProofMesh-Bench-725` 战线 II 全引擎（3/3）内核桥接**：构建独立零依赖解析数论与筛法底座——具体 Dirichlet 卷积环、内核可计算 $\mu$ 与零前提 $k$-重 Heath-Brown 恒等式（`MobiusInversion.lean`）、Type-II 双线性色散、Schur–Gram 大筛法与加权 Montgomery–Vaughan（`LargeSieveOrthogonality.lean`、`SelbergSieve.lean`）、精确 Buchstab 恒等式与 Brun 纯筛（`CombinatorialSieve.lean`）、无条件陈氏 $1+2$ 见证提取（`ChenOnePlusTwo.lean`）、实 Dirichlet 特征正交与精确整数 Ramanujan 和/哥德巴赫局部因子（`QuadraticCharOrthogonality.lean`、`RamanujanSums.lean`）、诚实条件哥德巴赫闭环桥（`ConditionalGoldbachClosure.lean`）以及 725 战线 II 全部 3 个引擎的自动内核验算桥接 | [`parity-tools/`](parity-tools/README.zh-CN.md) · [MobiusInversion](parity-tools/MobiusInversion.lean) · [ChenOnePlusTwo](parity-tools/ChenOnePlusTwo.lean) · [RamanujanSums](parity-tools/RamanujanSums.lean) · [ConditionalGoldbach](parity-tools/ConditionalGoldbachClosure.lean) |
| 2026-12-15 | `072` + `if/` H | **端到端无条件双理想格总定理（`070`+`071`）与 `SieveCoverage6` + 体系架构总览**：将 Entry 070（Lemma 16.2/16.3）与 Entry 071（立方正规形 + Prop 16.1 完备性）在单一文件内零断层合并为无条件主定理 [`powerful_triple_two_lattice_finite_search_master`](erdos-364/lean/pure/TwoLatticeMasterTheorem.lean#L4825)；将 `P364SieveClosureBridge.lean` 升级为八析取 **`SieveCoverage6`**（纳入 `Entry071CubeScaleKills`，覆盖 `(5,27)`、`(17,27)` 与全部 `(b, s_0 k^3)` 无穷族）；发布三大支柱架构总览 [ARCHITECTURE.zh-CN.md](erdos-364/ARCHITECTURE.zh-CN.md) | [072](erdos-364/notes/072.zh-CN.md) · [总定理](erdos-364/lean/pure/TwoLatticeMasterTheorem.lean#L4825) · [覆盖六](erdos-364/if/P364SieveClosureBridge.lean#L11827) · [体系架构](erdos-364/ARCHITECTURE.zh-CN.md) |
| 2026-12-15 | `071` | **立方正规形、Proposition 16.1 有限搜索完备性、小范围内核认证（$n \le 2047$）与端点立方缩放**：补齐 Entry 070 的 $b \mid h$ 缺口（`powerful_cube_normal_form`），将步长 1/2 三元组归约至 Entry 070，证明 `allReducedQuadParams` 与 `shortQElems` 的完备性（`prop16_1_finite_search_completeness`），在纯内核中无条件认证 $n \le 2047$ 无步长 1/2 强幂三元组，并证明 `endpoint_cube_scaling`（经 Entry 059/062 闭合 $(5,27)$ 与 $(17,27)$，将 $1\le b,s\le30$ 开放对从 21 压至 **19**） | [071](erdos-364/notes/071.zh-CN.md) · [TwoLatticeProp16Bridge.lean](erdos-364/lean/pure/TwoLatticeProp16Bridge.lean#L480) |
| 2026-12-15 | `070` | **无条件双理想格主理想化（Lemma 16.2）与 $d=2$ 奇偶判据（Lemma 16.3）**：纯 `Int` 环 $\mathcal{O}=\mathbb{Z}[\sqrt{-db}]$、约化参数界 $3a^2\le 4B$、完整理想互反 $J\bar J=a\mathcal{O}$、最短向量归约链、$D\beta\in L^3$、$d\in\{1,2\}$ 的 **Lemma 16.2（`two_lattice_factorization`）**（构造约化 $(a,x,c)$、$\sigma\in\{\pm1\}$、$t\in J^3$ 与 $s\in I\bar J^2$ 使 $t^2s^3=d\,a^6(d+\sigma h\omega)$、$N(t)=a^3D$、$N(s)=da^2E$）与 $d=2$ 的 **Lemma 16.3（`step2_I_Jbar2_iff_even_norm`）**；不证明高度界且不闭合端点 | [070](erdos-364/notes/070.zh-CN.md) · [Lemma 16.2](erdos-364/lean/pure/TwoLatticeIdealDescent.lean#L3594) · [Lemma 16.3](erdos-364/lean/pure/TwoLatticeIdealDescent.lean#L1426) |
| 2026-12-15 | `if/` 方向 L | **OpenAI Family 385 EMW 接口（`Theorem 15.4` + `Proposition 16.1`）与 61 对强幂数内核全清**：纯 `Nat` Lucas–Pratt 素性引擎（DAG 全部 106 个素数、最高 23 位）在内核中无条件证伪 `pairs.tsv` 全部 46 对步长 1 强幂数（`openAI_EMW_46_pairs_no_triple`）与 `step2/pairs.json` 全部 15 对步长 2 强幂数（`openAI_EMW_step2_15_pairs_no_triple`），步长 1 闭合 `OAI_EMW_Theorem15_4_Exact + OAI_EMW_Prop16_1_Completeness → ∀ x, ¬ IsPowerfulTriple x`，步长 2 闭合 `OAI_EMW_Theorem15_4_Step2 + OAI_EMW_Prop16_1_Step2_Completeness → ¬ IsStep2PowerfulTriple n`；上游 EMW 预印本未经同行评审且上游无 EMW 的 Lean 形式化 | [P364FromOpenAIEMW.lean](erdos-364/if/P364FromOpenAIEMW.lean#L2137) · [步长 2](erdos-364/if/P364FromOpenAIEMW.lean#L2935) · [闭环](erdos-364/if/P364FromOpenAIEMW.lean#L2226) · [合并](erdos-364/if/P364FromOpenAIEMW.lean#L3012) |
| 2026-12-15 | `069` | **端点 $(b,3)$ 的模 9 无穷族与 $(29,3)$、$(101,3)$ 无条件闭合**：内核认证 48/216 个剩余类覆盖全部六个单位陪集，通用纯 `Int` 的 $L=2$、$s=3$ 下降引擎，具体闭合 $29^3t^2\ne 9a^3+2$ 与 $101^3t^2\ne 9a^3+2$（$b=101$ 的大单位 $3141+221\sqrt{202}$） | [069](erdos-364/notes/069.zh-CN.md) · [B3InfiniteFamily.lean](erdos-364/lean/pure/B3InfiniteFamily.lean#L2429) |
| 2026-12-15 | `068` | **模 $p^2$ Chebyshev–Frobenius 刚性与非 Wieferich Pell 轨道**：证明 $T_p(x+pk)\equiv T_p(x)\pmod{p^2}$ 与 Chebyshev–Fermat 律，推出 Pell 单位沿 $n=p\pm1$ 的非 Wieferich 刚性，并对 $4q\mid p-1$、$q\ge2$ 给出纯整数提升类下界 $\lvert B(p)\rvert\ge p-1$ | [068](erdos-364/notes/068.zh-CN.md) · [ChebyshevFrobeniusNonWieferich.lean](erdos-364/lean/pure/ChebyshevFrobeniusNonWieferich.lean#L2469) |
| 2026-12-15 | `067` | **类数 4 三分支下降与 $(337,1)$ 无条件闭合**：在 $\mathbb{Z}[\sqrt{674}]$（$\mathrm{Cl}\cong C_4$，分支 $L\in\{1,5,7\}$）中把理想约化推广到三分支，以范数 $+1$ 单位乘法下降排除主属 2 阶类（阈值 $14$），并证明 $337^3t^2\ne a^3+2$；其余 $h=4$ 素数仍需各自证书 | [067](erdos-364/notes/067.zh-CN.md) · [B337ClassNumber4Unconditional.lean](erdos-364/lean/pure/B337ClassNumber4Unconditional.lean#L3064) |
| 2026-12-15 | `066` | **统一 Chebyshev 屏障与素数幂塔耦合**：单一零依赖综合模块，整合 Entry 024/031/034/036/045/046/052/056/057/064，证明复合指标无限平方屏障（`chebW_square_barrier_infinite`）、两分支强幂二分（`StrongPowerCompositeBarrier`）、素数幂塔逐步屏障（`chebT_prime_power_tower_strong_barrier`）及小指标 $W_3/W_5$ 排除 | [066](erdos-364/notes/066.zh-CN.md) · [ChebyshevBarrierUnified.lean](erdos-364/lean/pure/ChebyshevBarrierUnified.lean#L13618) |
| 2026-12-15 | `065` + `if/` H | **小端点核全量分类（$1 \le b, s \le 30$）与 `SieveCoverage5`**：合并 Entry 041（338 组局部障碍）、Entry 048（$b \equiv 1, 5 \pmod 8$）与全部 8 条闭合分支 `(1,1)`、`(1,7)`、`(5,1)`、`(17,1)`、`(29,3/9/19/21)` 为单一无条件总定理，将 $1 \le b, s \le 30$ 精确压至 **21 个开放对**；同步将 Entry 062 `(17,1)` 接入 `P364SieveClosureBridge.lean` 升级为七析取 `SieveCoverage5` | [065](erdos-364/notes/065.zh-CN.md) · [SmallEndpointsLe30Complete.lean](erdos-364/lean/pure/SmallEndpointsLe30Complete.lean#L9238) · [覆盖五](erdos-364/if/P364SieveClosureBridge.lean#L11691) |
| 2026-12-15 | `064` | **合数指标 Chebyshev 商律与强幂中项耦合**：将 Entry 061 的统一 $W_p$ 规律推广到奇数合数外层指标 $W_{pm}(y)=W_p(T_m(y))W_m(y)$；证明外层素因子律 $q\equiv\pm1\pmod{4p}$、精确 $p$-进赋值 $1$、偶 $y$ 模 $8$ 锁与立方核界 $v\equiv5\pmod8$、$v\ge4p-1$；当 $T_p(y)$ 为强幂且 $p\nmid y$ 时，$W_p(y)$ 为强幂并满足立方核锁 $v\equiv1\pmod{8p}$、$v=1\lor v\ge8p+1$（$p\equiv1,7\pmod8$）以及 $v\equiv5\pmod8$、$v\ge4p-1$（$p\equiv3,5\pmod8$、偶 $y$）；当 $p\mid y$ 时 $v_p(T_p(y))=v_p(y)+1$；不关闭端点分支 | [064](erdos-364/notes/064.zh-CN.md) · [ChebyshevCompositeWpTheory.lean](erdos-364/lean/pure/ChebyshevCompositeWpTheory.lean#L2418) |
| 2026-12-15 | `063` | **类数 2 二次下降无条件闭合 $(37,1)$、$(61,1)$、$(157,1)$ 端点分支**：给出 $37^3t^2\ne a^3+2$（$D=74$，$\varepsilon=43+5\sqrt{74}$）与 $61^3t^2\ne a^3+2$（$D=122$，$\varepsilon=11+\sqrt{122}$）的独立第二证明，以及 $157^3t^2\ne a^3+2$（$D=314$，$\varepsilon=443+25\sqrt{314}$）的新闭合；共用 $\mathbb{Z}[\sqrt{D}]$ 引擎，将端点方程归约到 $4(X+\sqrt{D})=K\gamma^3$，全部单位陪集模 $9$ 排除；不宣称 $b=29$、$3\mid s$ 整族 | [063](erdos-364/notes/063.zh-CN.md) · [B37B61B157Unconditional.lean](erdos-364/lean/pure/B37B61B157Unconditional.lean#L1998) |
| 2026-12-15 | `062` | **端点 $(b, 1)$ 的统一无穷素数族闭合判据与 $(17, 1)$、$(37, 1)$、$(61, 1)$ 无条件闭合**：推广纯 `Int` 类数 2 理想约化（`inIdeal_gen_L`，同时支持 $L = 2$ 与 $L = 3$）、通用 $j = 0$ 正性排除（对一切 $b \ge 1$ 均有 $3m^2 n + 2bn^3 \ne b$）与覆盖 $48/108$ 剩余类的符号模 $9$ 判据（$N(\varepsilon) = \pm 1$）；实现**首个 $b \equiv 1 \pmod 8$（$b > 1$）无条件端点闭合** `(17, 1)`（此前在 `PAIRS29` 中被局部筛判为阻塞），并无条件闭合 `(37, 1)`、`(61, 1)` 且回收 `(5, 1)` | [062](erdos-364/notes/062.zh-CN.md) · [B1InfiniteFamily.lean](erdos-364/lean/pure/B1InfiniteFamily.lean#L1693) |
| 2026-12-15 | `061` | **素数下标 Chebyshev 商 $W_p(y)$ 的统一素因子律与立方核锁**：对每个奇素数 $p$，任意素数 $q \ne p$ 若整除 $W_p(y)$ 则 $q \equiv \pm 1 \pmod{4p}$；$p \mid y$ 时精确 $p$-进赋值为 $1$（非平方、非立方、非强幂），并给出模 $8$ 二分律与 $p \equiv 3,5 \pmod 8$、偶 $y$ 的非平方推论；条件立方核素因子律、$p\equiv1,7\pmod8$ 时 $v \equiv 1 \pmod{8p}$ 且 $v=1 \lor v\ge8p+1$、$p\equiv3,5\pmod8$ 且偶 $y$ 时 $v\equiv5\pmod8$ 与 $v\ge4p-1$；在 $p=7$ 处回收 Entry 044 的 $28/56$ 同余（不重新证明其更强界 $v\ge113$）；不关闭端点分支 | [061](erdos-364/notes/061.zh-CN.md) · [ChebyshevWpPrimeLaw.lean](erdos-364/lean/pure/ChebyshevWpPrimeLaw.lean#L1512) |
| 2026-12-15 | `060` | **无条件清空四条 $b = 29$ 端点分支 $(29,3),(29,9),(29,19),(29,21)$**：推广的纯整数 $\mathbb{Z}[\sqrt{58}]$ 类数 2 下降（通用引擎 + 自包含分支模块）；下降形式模 9 全部被排除；其余 $b = 29$ 分支与 $b = 5, 13, 17$ 仍阻塞；$b = 17$ 没有 $D = 34$ 引擎 | [060](erdos-364/notes/060.zh-CN.md) · [B29DescentBranches.lean](erdos-364/lean/pure/B29DescentBranches.lean#L1823) |
| 2026-12-15 | `if/` 方向 I + H | **Entry 013 前向归约进入 `if/`，覆盖三/四闭环**：纯整数归约 `IsPowerfulTriple → CubePairSolution`（附 $(ab)^2 < (\mathrm{alpogeK}\,2)^3$）；桥接文件嵌入 Entry 059 与 Entry 060，并在不需要 `h013`/`Entry040NoMordell` 假设的情况下证明 `no_powerful_triple_of_coverage3`/`no_powerful_triple_of_coverage4` | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L1186) · [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean#L7666) · [覆盖四](erdos-364/if/P364SieveClosureBridge.lean#L11610) |
| 2026-12-15 | `if/` 方向 J | **MIT Fields-`abc`、平面曲线 Mordell 与 `EffectiveMordellSharp`（`Siegel` + `Superelliptic`）桥接（均无 FC 桥接）**：次数 2 的 `AbcInequalityFields` 推出 `y^(6k-16) ≤ C^2 * 16^8`；`MordellPlaneCurves` 与 `EffectiveMordellSharp.Superelliptic` 覆盖 $W_n(y)=u^2$（奇 $n\ge7$）与 $W_n(y)=v^3$（奇 $n\ge5$）；第 11 节将亏格 1 的 $(1,17)/(1,23)$ 端点与三次 Thue 曲线接入 `EffectiveMordellSharp.AllDegrees.Siegel`（`2 < 2*g + n`）。**算力限制说明：** 受限于有限算力，`siegelHeightBound 3 529 < tower 3 422` 与 `superellipticHeightBound < tower 3 126` 仍远超物理枚举能力，**暂时无法借此证明**这些分支无解，仅将接入思路形式化留存 | [P364FromAlpogeMordellAndFields.lean](erdos-364/if/P364FromAlpogeMordellAndFields.lean#L885) · [Siegel](erdos-364/if/P364FromAlpogeMordellAndFields.lean#L1765) · [Superelliptic](erdos-364/if/P364FromAlpogeMordellAndFields.lean#L1888) |
| 2026-12-15 | `if/` 方向 K | **独立的小常数显式 `abc` 校准（非 MIT、非 OAI）**：`K ≤ 56`（$\varepsilon=1/4$）⇒ $x+1<10^{14}$，`K ≤ 42` ⇒ $x+1<10^{13}$；$\varepsilon=1/5$ 时 `K ≤ 630`/`398`；$\varepsilon=1/3$ 时 `K ≤ 9` ⇒ $(ab)^2<729$；单独 `ExplicitAbcAt 1 4 8` 或 `1 5 7` ⇒ 无三连强幂数；有限搜索与 `DiscSieveCoverage` 模板均保留显式假设，并诚实注明 030/041/040/043 并**不**覆盖 $(ab)^2\le900$（存在真实且有非强幂中项的解 `(7,1,617,11427)` 与 `(3,5,715893,332717)`） | [P364ExplicitABCNonexistence.lean](erdos-364/if/P364ExplicitABCNonexistence.lean#L1346) |
| 2026-12-15 | `057` 附记 / 探测 | **奇数 $W_n$ 的一致单平移 Runge 为 NO-GO（边界结果）**：闭式 $K(n)\approx(n-1)/2$ 与强制平移 $c_n$、指数级 $y_0(n)$、$y=2$ 平移在 50 个测试到的奇数 $n\le101$ 中 42 个失效；不新增编号条目 | [057](erdos-364/notes/057.zh-CN.md) · [探测脚本](erdos-364/tools/chebyshev_odd_runge_uniform_probe.py) |
| 2026-12-15 | `if/` 方向 I | **对接 MIT 独立核验的 Alpöge–Anonymous–Claude `abc`**：直接对齐 `AbcInequalityRationals.Statement`（`tower 3 (12*n+90)`，[MIT 复核页](https://math.mit.edu/~drew/alpoge-anon-claude/index.html)与 `ABCBridge.lean`），导出 `x + 1 < (tower 3 126)^8`、有限性、形式可判定性与 `(ab)^2 < (tower 3 114)^3` | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L800) |
| 2026-12-15 | `059` | **首个无条件 $b = 5$ 端点分支清空（$(5, 1)$）**：用零理想乘法的纯整数 $\mathbb{Z}[\sqrt{10}]$ 类数 2 下降，无条件证得对任意整数 $a, t$ 均有 $125 t^2 \neq a^3 + 2$（等价于 $X^2 - 10 \neq 5 a^3$） | [059](erdos-364/notes/059.zh-CN.md) · [B5S1Unconditional.lean](erdos-364/lean/pure/B5S1Unconditional.lean#L1179) |
| 2026-12-14 | `044`、`046`、`052`、`056`–`057` | **奇次 Chebyshev 平方与立方核屏障**：证得全部奇数 $3 \le n \le 33$ 在 $\lvert y \rvert \ge 2$ 时 $W_n(y)$ 永不为平方数、合数奇指标平方降维，以及 $W_7$ 素因子律 $p \equiv \pm 1 \pmod{28}$ 与立方核下界 $v \ge 113$ | [044](erdos-364/notes/044.zh-CN.md) · [056](erdos-364/notes/056.zh-CN.md) · [057](erdos-364/notes/057.zh-CN.md) |
| 2026-12-14 | `040`、`043` | **无条件清空两条 $b = 1$ 端点分支（$(1, 1)$ 与 $(1, 7)$）**：用纯整数 $\mathbb{Z}[\alpha]$ 单位群下降完整求解 Mordell 方程 $t^2 - 2 = a^3$（$\iff a = -1, t = \pm 1$），并证得对全体整数 $t^2 - 2 \neq 49 a^3$ | [040](erdos-364/notes/040.zh-CN.md) · [043](erdos-364/notes/043.zh-CN.md) |
| 2026-12-14 | `024`、`031`、`038`–`039`、`045` | **三次与五次 Chebyshev 立方分支全解**：用纯整数 $\mathbb{Z}[\theta]$ Cholesky 单位下降与 Skolem $3$-进法，无条件证得 $W_3(y)$ 与 $T_5(y)$ 的 5-分支余因子（含 $5 \nmid y$ 与 $5 \mid y$）永不为立方数 | [038](erdos-364/notes/038.zh-CN.md) · [039](erdos-364/notes/039.zh-CN.md) · [045](erdos-364/notes/045.zh-CN.md) |
| 2026-12-14 | `030`、`041`、`048` | **无高度上界的内核认证筛法**：无条件排除 **93** 组属障碍对（$d = ab \le 1000$）与 **338** 组局部障碍核对（$1 \le b, s \le 30$）；强制剩余类锁定 $b \equiv 1, 5 \pmod 8$ 将 $\le 30$ 剩余候选压至 29 组 | [030](erdos-364/notes/030.zh-CN.md) · [041](erdos-364/notes/041.zh-CN.md) · [048](erdos-364/notes/048.zh-CN.md) |
| 2026-12-14 | `if/`（Core + A–H） | **条件证明接口套件（8 个模块）**：与无条件主线严格隔离，将 `openai/math` 假设桥接至 P364 显式门槛、可判定性、$k \ge 3$ 一致 Chebyshev 界、奇素数 $F_p$ 高度界、$(ab)^2 < C$ 临界节省、Erdős 1976 强间距与筛法闭环模板 | [`erdos-364/if/`](erdos-364/if/README.zh-CN.md) |
| 2026-12-14 | `012`–`013`、`022`–`023` | **单一方程归约与 $10^{13}$ 内核认证**：将 Erdős 第 364 题打包为单一端点方程 $b^3 t^2 = a^3 s^2 + 2$（`CubePairSolution`），并在纯 Lean 4 内核中认证 $b = 1$ 分支在 $X \le 10^{13}$ 下无解 | [013](erdos-364/notes/013.zh-CN.md) · [022](erdos-364/notes/022.zh-CN.md) · [023](erdos-364/notes/023.zh-CN.md) |
| 2026-12-13 | `001`–`007` | **Pell 下降与正规形底座**：在 Lean 4 + Mathlib 中形式化 Pell 步数整除、两步与跨曲线 Pell 下降、有界高度提升与判别式整除定理 | [001](erdos-364/lean/pell-index-divisibility/README.zh-CN.md) · [002–003](erdos-364/lean/pell-descent/README.zh-CN.md) · [004](erdos-364/notes/004.zh-CN.md) |

## Erdős #364 完整验证流程展示（潜在验证方向之一）

> [!NOTE]
> 以下流程基于本仓库当前已通过 Lean 4 内核验证的模块整理，展示 **Erdős 第 364 题的潜在验证方向之一**。图中严格区分了 **100% 无条件定理**（`erdos-364/lean/`）、**外部条件门槛接口**（`erdos-364/if/`）以及**尚未闭合的剩余缺口**。

```mermaid
flowchart TD
    A["Erdős #364：是否存在三个连续强幂数 (x, x+1, x+2)？"]
    B["阶段 1 · 无条件正规形归约 (lean/ 001–013, 048)\nCubePairSolution: b^3 t^2 = a^3 s^2 + 2，且 b ≡ 1, 5 (mod 8)\n中项落于 Pell-Chebyshev 轨道 X = T_n(y)"]
    C1["阶段 2A · MIT 独立复核陈述（if/ 轨道 1：方向 I & J）\n有理 abc 与 Entry 013 归约 · Fields abc 的 Chebyshev-Pell 界\nMordell 高度/有限性（亏格 >= 2；仅 #2/#20 有 FC 桥接）"]
    C2["阶段 2B · openai/math 接口群 (if/ Core + A–H, L)\n显式门槛、k >= 3 Chebyshev、F_p Vojta、强间距、Family 385 EMW（61 对内核全清：46 步长 1 + 15 步长 2）"]
    C3["阶段 2C · 独立显式 abc 校准（if/ 方向 K；非 MIT/OAI）\neps=1/4 时 K <= 8 或 eps=1/5 时 K <= 7 => 无三连（小 K abc 未证）\neps=1/4 时 K <= 56 => X <= 1e14 · 有限搜索 / 覆盖假设均显式保留"]
    D["阶段 3 · 无条件筛法、分支清空与屏障 (lean/ 016–072)\n93 属障碍 + 338 局部障碍 · (1,1), (1,7), (5,1), (17,1), (37,1), (61,1), (157,1), (29,3/9/19/21), (337,1), (29,3), (101,3), (5,27), (17,27) 已清空\nW_3/W_5 立方排除 · 奇 W_n 非平方 (n <= 33) · b=1 认证至 10^13 · W_p 律 · 模 p^2 刚性 · 双理想格端到端总定理 (070–072)"]
    E["阶段 4 · 闭环验证桥 (if/ 方向 H & I)\nEntry 013 前向归约 + SieveCoverage6 (030/041/040/043/059/060/062/071立方缩放) => 全局不存在"]
    F["当前剩余缺口\n将指数塔常数压低至可枚举范围，或建立覆盖幸存分支的统一结构下降"]

    A --> B
    B --> C1
    B --> C2
    B --> C3
    C1 --> E
    C2 --> E
    C3 --> E
    D --> E
    E -.-> F
```

| 阶段 | 验证状态 | 仓库对应产物 |
|---|---|---|
| **1. 正规形归约** | 100% 无条件（`001`–`013`、`048`） | [013](erdos-364/notes/013.zh-CN.md) · [048](erdos-364/notes/048.zh-CN.md) |
| **2A. MIT 独立复核陈述（`if/` 轨道 1）** | 条件于 MIT 复核陈述（仅 #2/#20 有 FC 桥接） | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L800) · [P364FromAlpogeMordellAndFields.lean](erdos-364/if/P364FromAlpogeMordellAndFields.lean#L885) |
| **2B. 解析上界（`openai/math`）** | 条件于未审 `openai/math` | [`erdos-364/if/`](erdos-364/if/README.zh-CN.md)（Core + A–H, L） |
| **2C. 显式 `abc` 校准（方向 K）** | 条件于小 $K$ 的 `abc`（非 MIT 复核、非 `openai/math`；有限搜索未证） | [P364ExplicitABCNonexistence.lean](erdos-364/if/P364ExplicitABCNonexistence.lean) |
| **3. 筛法、分支清空与屏障** | 100% 无条件（`022`、`030`、`038`–`046`、`052`、`056`–`072`） | [030](erdos-364/notes/030.zh-CN.md) · [040](erdos-364/notes/040.zh-CN.md) · [043](erdos-364/notes/043.zh-CN.md) · [045](erdos-364/notes/045.zh-CN.md) · [057](erdos-364/notes/057.zh-CN.md) · [059](erdos-364/notes/059.zh-CN.md) · [060](erdos-364/notes/060.zh-CN.md) · [061](erdos-364/notes/061.zh-CN.md) · [062](erdos-364/notes/062.zh-CN.md) · [063](erdos-364/notes/063.zh-CN.md) · [064](erdos-364/notes/064.zh-CN.md) · [065](erdos-364/notes/065.zh-CN.md) · [066](erdos-364/notes/066.zh-CN.md) · [067](erdos-364/notes/067.zh-CN.md) · [068](erdos-364/notes/068.zh-CN.md) · [069](erdos-364/notes/069.zh-CN.md) · [070](erdos-364/notes/070.zh-CN.md) · [071](erdos-364/notes/071.zh-CN.md) · [072](erdos-364/notes/072.zh-CN.md) |
| **4. 闭环验证桥** | 模板已证（覆盖三至六）；指数塔缺口仍开放 | [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean#L11827) · [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean#L1186) |

## 最新进展时间线（近 10 条）

| 日期 | 专题 | 编号 | 进展 | 证明 |
|---|---|---|---|---|
| 2026-12-15 | `erdos-364` | 072 | [步长 1/2 强幂三元组双理想格与 Proposition 16.1 端到端无条件总定理](erdos-364/notes/072.zh-CN.md) | [TwoLatticeMasterTheorem.lean](erdos-364/lean/pure/TwoLatticeMasterTheorem.lean#L4825) |
| 2026-12-15 | `erdos-364` | 071 | [立方正规形、Proposition 16.1 有限搜索完备性、小范围内核认证（$n \le 2047$）与端点立方缩放](erdos-364/notes/071.zh-CN.md) | [TwoLatticeProp16Bridge.lean](erdos-364/lean/pure/TwoLatticeProp16Bridge.lean#L480) |
| 2026-12-15 | `erdos-364` | 070 | [无条件双理想格主理想化（Lemma 16.2）与 $d=2$ 奇偶判据（Lemma 16.3）](erdos-364/notes/070.zh-CN.md) | [TwoLatticeIdealDescent.lean](erdos-364/lean/pure/TwoLatticeIdealDescent.lean#L3594) |
| 2026-12-15 | `erdos-364` | 069 | [端点 $(b,3)$ 的模 9 无穷族与 $(29,3)$、$(101,3)$ 的无条件闭合](erdos-364/notes/069.zh-CN.md) | [B3InfiniteFamily.lean](erdos-364/lean/pure/B3InfiniteFamily.lean#L2429) |
| 2026-12-15 | `erdos-364` | 068 | [模 $p^2$ Chebyshev–Frobenius 刚性与非 Wieferich Pell 轨道](erdos-364/notes/068.zh-CN.md) | [ChebyshevFrobeniusNonWieferich.lean](erdos-364/lean/pure/ChebyshevFrobeniusNonWieferich.lean#L2469) |
| 2026-12-15 | `erdos-364` | 067 | [类数 4 三分支下降与 $(337,1)$ 的无条件闭合](erdos-364/notes/067.zh-CN.md) | [B337ClassNumber4Unconditional.lean](erdos-364/lean/pure/B337ClassNumber4Unconditional.lean#L3064) |
| 2026-12-15 | `erdos-364` | 066 | [统一 Chebyshev 屏障与素数幂塔耦合](erdos-364/notes/066.zh-CN.md) | [ChebyshevBarrierUnified.lean](erdos-364/lean/pure/ChebyshevBarrierUnified.lean) |
| 2026-12-15 | `erdos-364` | 065 | [小端点核的统一分类（$b,s \le 30$）：21 个未闭合核对与 8 个无条件闭合分支](erdos-364/notes/065.zh-CN.md) | [SmallEndpointsLe30Complete.lean](erdos-364/lean/pure/SmallEndpointsLe30Complete.lean) |
| 2026-12-15 | `erdos-364` | 064 | [合数指标 Chebyshev 商律与强幂中项耦合](erdos-364/notes/064.zh-CN.md) | [ChebyshevCompositeWpTheory.lean](erdos-364/lean/pure/ChebyshevCompositeWpTheory.lean) |
| 2026-12-15 | `erdos-364` | 063 | [类数 2 二次下降无条件闭合 $(37,1)$、$(61,1)$、$(157,1)$ 端点分支](erdos-364/notes/063.zh-CN.md) | [B37B61B157Unconditional.lean](erdos-364/lean/pure/B37B61B157Unconditional.lean) |

## 条件证明接口进展（`erdos-364/if/`）

与 100% 无条件的 `001`–`072` 项严格隔离，[`erdos-364/if/`](erdos-364/if/README.zh-CN.md) 现已包含 **12 个零依赖纯 Lean 4.36.0 模块**：两条外部桥接轨道——MIT 独立复核的 **Alpöge–Anonymous–Claude** 已发布陈述（方向 I–J；仅 `AbcInequalityRationals` 与 `ExtendedRiemannHypothesis` 有 FC 桥接）与未经同行评审的 `openai/math` 假设（Core + 方向 A–H、L）——外加独立的显式小常数 `abc` 校准接口（方向 K；既非 MIT 复核也非 `openai/math`）：

| 方向 | 涵盖内容 | 状态 | 模块 |
|---|---|---|---|
| Core | 显式门槛 `(x+1)^2 < N`、有限性、有限搜索闭环桥与互素三项等差强幂数上界 | 已验证 | [ConditionalP364FromEffectiveABC.lean](erdos-364/if/ConditionalP364FromEffectiveABC.lean) |
| **方向 A** | P364 可判定性、完整解集列表 `allTriplesBelow N` 与 `CubePairSolution` 判别式/坐标双有界（对齐 `oaiThreshold 1 3`） | 已验证 | [P364DecidabilityFromOAI.lean](erdos-364/if/P364DecidabilityFromOAI.lean) |
| **方向 B** | 基于 `sharp_higher_abc` 的 $k \ge 3$ 强幂 Chebyshev-Pell 中项统一上界（`y^(6k-16) ≤ C^2 * 16^8`） | 已验证 | [P364ChebyshevIndexBoundFromOAI.lean](erdos-364/if/P364ChebyshevIndexBoundFromOAI.lean) |
| **方向 C + F** | 联立 $F_3 / F_5$ 与任意奇素数 $F_p$ 的对数一般型 Vojta/Bombieri–Lang 高度界及无穷参数族排除 | 已验证 | [P364BombieriLangCoupledSurface.lean](erdos-364/if/P364BombieriLangCoupledSurface.lean) |
| **方向 D** | `CubePairSolution` 额外 $1/(ab)$ 判别式节省（临界 $\delta = 1/3$ 得 `(ab)^2 < C`，$\delta = 1/5$ 得 `(ab)^3 X < C`） | 已验证 | [P364EndpointCubePairFromOAI.lean](erdos-364/if/P364EndpointCubePairFromOAI.lean) |
| **方向 E** | Erdős 1976 强三点幂间距猜想（`x < (z - x)^(2e)`）与任意固定间距 $g \ge 2$ 有限性 | 已验证 | [P364StrongPowerGapFromOAI.lean](erdos-364/if/P364StrongPowerGapFromOAI.lean) |
| **方向 G** | `openai/math` 的四项和例外轨与 Effective Zilber–Pink 陈述接口（`OAI_MinimalFourTermException`、`OAI_EffectiveZilberPink`）及纯 Lean 的 P364 桥接模板 | 接口已验证 | [P364OAIZilberPinkInterface.lean](erdos-364/if/P364OAIZilberPinkInterface.lean) |
| **方向 H** | OAI 临界界 `(ab)^2 < C` + 无条件 Entry 030/040/041/043/059/060 筛法闭环模板；Entry 040、043、059 与 060 的证明已并入文件，`SieveCoverage2 C` 去掉原先的 `Entry040NoMordell` 假设，`SieveCoverage3 C`（加入 Entry 059）证明 `no_powerful_triple_of_coverage3`，`SieveCoverage4 C`（加入 Entry 060）证明 `no_powerful_triple_of_coverage4`；两个三连闭环均使用文件内 Entry 013 归约，不再需要 `h013` 或 `Entry040NoMordell` 假设 | 已验证 | [P364SieveClosureBridge.lean](erdos-364/if/P364SieveClosureBridge.lean) |
| **方向 I** | 直接对接 Alpöge–Anonymous–Claude 显式有理数 `abc`（`tower 3 (12*n + 90)`，[MIT 独立核验](https://math.mit.edu/~drew/alpoge-anon-claude/index.html)并通过 `ABCBridge.lean` 桥接至 Formal Conjectures）：`x + 1 < (tower 3 126)^8`、有限性、形式可判定性与 `(ab)^2 < (tower 3 114)^3`，以及 `if/` 内的纯 `Int` Entry 013 前向归约（`IsPowerfulTriple → CubePairSolution`、`(ab)^2 < (alpogeK 2)^3`） | 已验证 | [P364FromAlpogeClaudeABC.lean](erdos-364/if/P364FromAlpogeClaudeABC.lean) |
| **方向 J** | MIT 复核的 `AbcInequalityFields.Statement` 与 `MordellPlaneCurves.Statement`（均**无** FC 桥接）：次数 2 的 Fields `abc` → 方向 B 型 Chebyshev-Pell 界（`y^(6k-16) ≤ C^2 * 16^8`）；`K = ℚ` Mordell 高度 → $W_n(y)=u^2$（奇 $n\ge7$）与 $W_n(y)=v^3$（奇 $n\ge5$）的显式高度界与有限列表有限性，**条件于显式的 `MITMordellRationalHeight` 与 `HasMordellPlaneData` 接口假设（非独立定理）**；亏格 1 的 $(1,17)/(1,23)$ 曲线明确在 Mordell 范围之外 | 已验证 | [P364FromAlpogeMordellAndFields.lean](erdos-364/if/P364FromAlpogeMordellAndFields.lean) |
| **方向 K** | 独立的小常数显式 `abc` 校准（非 MIT 复核、非 `openai/math`）：`ExplicitAbcAt p q K` 在 $\varepsilon=1/4$ 时给出 `K ≤ 56`/`42` ⇒ $x+1<10^{14}$/$10^{13}$，在 $\varepsilon=1/5$ 时给出 `K ≤ 630`/`398`，在 $\varepsilon=1/3$ 时 `K ≤ 9` ⇒ $(ab)^2<729$；单独 `ExplicitAbcAt 1 4 8` 或 `1 5 7` ⇒ 无三连强幂数；有限搜索与 `DiscSieveCoverage` 模板均保留显式假设；覆盖警告：030/041/040/043 并**不**覆盖 $(ab)^2\le900$（存在真实且有非强幂中项的解 `(7,1,617,11427)` 与 `(3,5,715893,332717)`） | 有条件（小 $K$ `abc` 未证） | [P364ExplicitABCNonexistence.lean](erdos-364/if/P364ExplicitABCNonexistence.lean) |
| **方向 L** | OpenAI Family 385 EMW 预印本接口（步长 1：`Theorem 15.4` $ns^3 < 2^{112.15} \le 2^{114}$ + `Proposition 16.1` 46 对完备性；步长 2：$ns^3 \le 3\cdot 2^{126}$ + 15 对完备性；未经同行评审，上游无 EMW 的 Lean 代码），配合纯 `Nat` Lucas–Pratt 素性引擎在内核中 100% 无条件证伪 `pairs.tsv` 全部 46 对步长 1 强幂数（`openAI_EMW_46_pairs_no_triple`）与 `step2/pairs.json` 全部 15 对步长 2 强幂数（`openAI_EMW_step2_15_pairs_no_triple`；DAG 106 个素数最高 23 位） | 已验证（61 对无条件；界与完备性有条件） | [P364FromOpenAIEMW.lean](erdos-364/if/P364FromOpenAIEMW.lean) |

## 仓库结构约定

每个专题目录统一采用以下分层结构：

- `README.md` / `README.zh-CN.md` — 问题描述、相关工作与完整条目索引
- `notes/` — 双语研究笔记（`NNN.md` 与 `NNN.zh-CN.md`）
- `lean/` — 无条件 Lean 4 形式化代码，区分 Lake/Mathlib 工程与零依赖独立 `pure/` 模块
- `if/` — 条件证明接口目录（轨道 1 MIT 复核 Alpöge–Claude 陈述、轨道 2 未审 `openai/math` 假设与独立显式 `abc` 校准；与 `lean/` 严格隔离）
- `tools/` — 本地计算探测与验证脚本（不被 Lean 内核信任，仅用于探索与交叉核验）
