# 统一定理尚缺的中间项目

[主定理说明](Unified.zh-CN.md) · [全库架构](ARCHITECTURE.zh-CN.md)

**最先做 A 和 B。** 在同一个偶数上，先证明一个可构造的小窗口必落在每个包含允许起点的封闭集合内，再用因子图或缺陷上界证明窗口中有命中。这样可以直接调用 `Encloses.pay`。若这个条件过强，则允许根据封闭集合改变窗口，并明确构造要读哪些信息。

记 $P$ 为容纳全部起点且对每条素因子边封闭的奇素数集合，$M_N(P)=\sum_{p\in P}(3\Psi_N(p)-N)_+$。下面每项都列出需要新增的数学结果和可判定的验收条件。项目编号表示内容分组。

## A　保留可达性的窗口

- **缺口**　已有不对称窗口、短乘积和分带判据在给定候选集上成立。全体素数上的收获可能全部落在起点到不了的地方。
- **中间定理**　从实际符号路径的因子和少量已知边构造 $W$，证明对当前 $P$ 有 $W\subseteq P$。将每种缺陷上界变成 `Window` 的去重缺陷余量，或直接给出 $\exists p\in W,\ \operatorname{Prime}(N-p)$。若计数只给总体下界，还需扣除 $P$ 外的最大贡献。
- **验收**　原版 $6142$ 不能用外部的 11 通过。修复版须给出 11 属于窗口的证明。再在每行平方自由、避开 2 和 3、$H^2<N$ 的路径上做独立实例，不能沿用 $6142$ 的宽松参数。

## B　把因子图限制在同一个封闭集合

- **缺口**　七项总纲已有相应的局部判据。其他文件独立定义了顶点、邻接、重数、分量和删点操作。全图的下界或最小度在限制到子图后可能失效。
- **中间定理**　将 $p\in W$ 的补数编码为因子与余因子组成的边，证明编码的去重条件、余因子覆盖和删点后仍保留的边数。将估计送入 `SharedTargetContext` 的第 6 或 7 项。谱隙和手性判据须核对方向及所有出边。
- **验收**　给出一个不预设命中点的实例，直接从子图数据构造 `Seven`。用 $94$ 检验默认周期漏边，用 $128$ 检验全分支封闭的负例。将未知可达性作为输入不算完成。

## C　原值恢复与起点区分

- **缺口**　模压缩丢失的信息可以恢复到什么程度，取决于原值的允许范围。$6142$ 的两种起点只需要两层。任意多条重构路径可能共享同一余数与部分原值。
- **中间定理**　在给定读数预算下，从候选起点的支持集证明每个失败实例与参考读数至少相差 $t+1$ 个位置。或构造一个成功实例与一个失败实例，它们在全部允许读数下相同。还需说明取得原值质量的成本。
- **验收**　先复现 `CyclicFactorTest.blind` 和 `Example6142.sharp`。再在一个余数有至少三个可能原值的场景中给出有证明的必要补测数。不得把补数是否为素数当作原始读数。

## D　从能量上界提取带方向的余量

- **缺口**　差分能量非负、反射能量绝对值受控以及卷积恒等式都允许方向不利或恰好为零。它们单独不能给出 `Margin` 要求的严格分离。
- **中间定理**　对同一域、同一权重和同一反射中心证明核分量正交，再由素幂、CRT 或自相关估计推出 $\|y\|^2 E<(\langle y,Y\rangle-m)^2$ 且 $\langle y,Y\rangle>m$。最后给出与主定理分数相连的账本不等式。
- **验收**　正例中核误差和受控误差都非零，误差界由模块定理推出。另用等能量异起点的例子验证去掉方向条件不能得到保证。

## E　解析输出归属到固定目标

- **缺口**　正的三线性和、某个细胞成功或重分带账本有余量，均未指定命中的那一对来自当前 $N,P$。`Four` 中的比较条件仍需外部证明。
- **中间定理**　先从一条通道开始。对给定数据证明其输出不超过 $sM_N(P)$，其中 $s$ 在检查是否命中前即可确定。若使用四通道总纲，必须覆盖其所有可能输出。跨目标平均还需排除例外集合包含指定目标的情形。
- **验收**　提供从输入系数到比较界的完整推导，并在 $M_N(P)=0$ 的封闭集合上验证每个受控输出都不为正。不能用读出 $M_N(P)$ 后再选择的放大倍数声称算法提速。

## F　从赋值动力传递到反射轨道

- **缺口**　整除上升、移位下降与 $p\mapsto q\mid N-p$ 有不同的转移关系。十卡总汇中并列成立的命题没有自动产生这个映射。
- **中间定理**　指定由当前顶点或其补数算出的赋值统计量。证明沿默认段不增，并能从指定落点找到严格下降的一条边或直接命中。允许将等高的默认周期压缩为一个状态，再接 `ranked_switching`。
- **验收**　对 $94$ 证明两次切换足够，且在 $6142$ 原封闭集合上明确指出严格下降假设在哪里失效。全局严格下降与已有反例冲突。

## G　跨领域模型的适用条件

- **缺口**　函数域判别式、微分次数、Pell 轨道、埃及分数、量子干涉和 Beatty 密铺的对象不同。仅凭相似的恒等式无法传回整数素性。
- **中间项目**　分三条独立路线验收。函数域和 Pell 路线要建立保留非零性及整除关系的专门化。埃及分数和 Beatty 路线要证明覆盖的是当前允许起点，并界定遗漏量。量子干涉路线要把有符号观测写成同一有限指标集上的整数加权和，给出误差预算。
- **验收**　每条路线至少证明一个可代入 A、C 或 D 的具体不等式，或给出保持原观测却改变目标的反例。做不到时保留为独立专题。

## 逐文件核对

本次联编共 66 个 Lean 文件。`check_unified.py` 从声明的类型和证明体递归追踪本地常量。主定理引用 14 个模块，含自身。实例再引用 3 个，共 17 个。余下 49 个按首要缺口分组。表中每个文件出现一次。若总纲在本文件内重证了其他卡的思想，独立卡文件仍列在待连接组。

| 归属 | 作用与文件数 | 文件 |
|---|---|---|
| 主定理 | 声明与证明传递引用（14） | [CycleReflection](fusion/CycleReflection.lean)、[FiniteSwitching](fusion/FiniteSwitching.lean)、[NonErgodicParityDynamics](NonErgodicParityDynamics.lean)、[ReflectionDescentDynamics](ReflectionDescentDynamics.lean)、[MultiOrbitSiphonDynamics](MultiOrbitSiphonDynamics.lean)、[IrreversibleCollapseCore](IrreversibleCollapseCore.lean)、[TinyBandLinearFluxDetector](TinyBandLinearFluxDetector.lean)、[GlobalValuationTowerObstruction](GlobalValuationTowerObstruction.lean)、[ArithmeticFiberEnergyTheorem](ArithmeticFiberEnergyTheorem.lean)、[RobustObservability](RobustObservability.lean)、[NonErgodicCoveringGrandMaster](NonErgodicCoveringGrandMaster.lean)、[HorizonAndPrecipitationGrandMaster](HorizonAndPrecipitationGrandMaster.lean)、[UnifiedObservabilityDynamics](UnifiedObservabilityDynamics.lean)、[Unified](fusion/Unified.lean) |
| 实例新增 | 实际路径和重构证明（3） | [ParityCycles](ParityCycles.lean)、[Reseeding](fusion/Reseeding.lean)、[ParityHorizonObstructionMaster](ParityHorizonObstructionMaster.lean) |
| A | 保留可达性的窗口（7） | [AsymmetricNonErgodicWindow](AsymmetricNonErgodicWindow.lean)、[BandPolynomialAndParityBarrier](BandPolynomialAndParityBarrier.lean)、[ChebyshevLogMassAndSmoothLeakage](ChebyshevLogMassAndSmoothLeakage.lean)、[RoughBandSeparation](RoughBandSeparation.lean)、[ShortProductTruncatedWindow](ShortProductTruncatedWindow.lean)、[PureSemiprimeUniverseObstruction](PureSemiprimeUniverseObstruction.lean)、[SubBandParityTaxLedger](SubBandParityTaxLedger.lean) |
| B | 闭集合内的因子图（13） | [BipartiteIncidenceAndModDParity](BipartiteIncidenceAndModDParity.lean)、[ChiralPolarizationC4Amplification](ChiralPolarizationC4Amplification.lean)、[ChiralSiphonProjection](ChiralSiphonProjection.lean)、[CoprimeSiphonDiophantineRigidity](CoprimeSiphonDiophantineRigidity.lean)、[CoreColliderRigidity](CoreColliderRigidity.lean)、[EulerBettiCavityAndMooreLattice](EulerBettiCavityAndMooreLattice.lean)、[LargePrimeFluxConservation](LargePrimeFluxConservation.lean)、[LegendreIsotopeTomography](LegendreIsotopeTomography.lean)、[MultiRegimeCoveringMaster](MultiRegimeCoveringMaster.lean)、[MultiplicativeEnergyC4Obstruction](MultiplicativeEnergyC4Obstruction.lean)、[PercolationTwoCoreAndMolloyReed](PercolationTwoCoreAndMolloyReed.lean)、[SiphonConfinementAndFreeQuarks](SiphonConfinementAndFreeQuarks.lean)、[SpectralGapAndKnockoutCollapse](SpectralGapAndKnockoutCollapse.lean) |
| C | 原值恢复和观测分离（6） | [CyclicFactorTest](CyclicFactorTest.lean)、[DelsarteBinaryCollapseEscape](DelsarteBinaryCollapseEscape.lean)、[NonErgodicMasterClosure](NonErgodicMasterClosure.lean)、[ParityBarrierSpiral](ParityBarrierSpiral.lean)、[RamanujanLorentzEscape](RamanujanLorentzEscape.lean)、[QuantumCSSSyndromeHyperplane](QuantumCSSSyndromeHyperplane.lean) |
| D | 能量到带符号误差界（7） | [ConvolutionAutocorrelation](ConvolutionAutocorrelation.lean)、[RamanujanAdditiveEnergy](RamanujanAdditiveEnergy.lean)、[RamanujanTensorFactorization](RamanujanTensorFactorization.lean)、[RamanujanTreeCRT](RamanujanTreeCRT.lean)、[ReflectedEnergyDecomposition](ReflectedEnergyDecomposition.lean)、[ReflectedRamanujanEnergy](ReflectedRamanujanEnergy.lean)、[SidonAntipodalEnergyObstruction](SidonAntipodalEnergyObstruction.lean) |
| E | 解析量到同一目标的质量（7） | [VaughanBilinearDecomposition](VaughanBilinearDecomposition.lean)、[CharacterSumDispersionAndSqrtCancellation](CharacterSumDispersionAndSqrtCancellation.lean)、[BurgessL4AmplificationAndWeylDiff](BurgessL4AmplificationAndWeylDiff.lean)、[TrilinearL3CircleMinorArcs](TrilinearL3CircleMinorArcs.lean)、[RouteBTrilinearBilinearMaster](RouteBTrilinearBilinearMaster.lean)、[ParallelCellOsmosisExceptionalSet](ParallelCellOsmosisExceptionalSet.lean)、[QuantumChaosRepulsionBathCompression](QuantumChaosRepulsionBathCompression.lean) |
| F | 赋值与轨道的兼容性（3） | [DualValuationDynamics](DualValuationDynamics.lean)、[DyadicOrderReduction](DyadicOrderReduction.lean)、[GrandUnificationMaster](GrandUnificationMaster.lean) |
| G | 跨领域模型的适用条件（6） | [DifferentialRamificationABC](DifferentialRamificationABC.lean)、[EgyptianFractionCoveringObstruction](EgyptianFractionCoveringObstruction.lean)、[FunctionFieldStickelbergerParity](FunctionFieldStickelbergerParity.lean)、[PellChebyshevPowerfulABC](PellChebyshevPowerfulABC.lean)、[QuantumInterferenceTraceAndBell](QuantumInterferenceTraceAndBell.lean)、[QuasicrystalSturmianAndBeattyTiling](QuasicrystalSturmianAndBeattyTiling.lean) |
