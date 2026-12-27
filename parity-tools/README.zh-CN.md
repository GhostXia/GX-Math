# `parity-tools/` · 奇偶性障碍与双线性色散形式化工具箱

[双线性色散与 Farkas 核验器](BilinearDispersion.lean) · [算术可观测性与高阶矩降核理论](ObservabilityKernel.lean) · [根式等价、素幂盲区与双线性降核](RadicalObservability.lean) · [m-无幂可观测性无限阶梯定理](PrimePowerHierarchy.lean) · [双线性跳跃定理（相邻素幂差值）](BilinearJumpTheorem.lean) · [自动发现的 N=60 可观测性零公理证书](ObservabilityCerts.lean) · [CEGIS 双台账链证书 N=56/60](CegisObsChainCerts.lean) · [Vaughan 与任意阶 Heath-Brown 恒等式](VaughanHeathBrown.lean) · [具体 Dirichlet 卷积环与支集截断](DirichletConvRing.lean) · [具体 Möbius 反演与无条件 Heath-Brown](MobiusInversion.lean) · [具体 Type-II 双线性色散闭环](TypeIIDispersion.lean) · [大筛法 Gram 对偶与模正交方差](LargeSieveOrthogonality.lean) · [实 Dirichlet 特征正交与不完全特征和](QuadraticCharOrthogonality.lean) · [Ramanujan 和与哥德巴赫奇异级数局部因子](RamanujanSums.lean) · [Selberg Λ²-筛与加权 Schur 大筛法](SelbergSieve.lean) · [组合筛、Buchstab 恒等式与 Brun 纯筛](CombinatorialSieve.lean) · [三维锥面 Hecke 相位恒等式](ConePhaseIdentity.lean) · [Harman–Buchstab 证书核验器](HarmanCert.lean) · [12 分支 Harman 自动生成证书](HarmanMultiBranchCert.lean) · [Maynard–Tao 矩阵商证书](MaynardRayleighCert.lean) · [725 CEGIS 障碍内核证书](Bench725CegisCerts.lean) · [725 双重表示与 Lichtman 缺口证书](Bench725DualRepCerts.lean) · [725 张量刚性阴性墓碑证书](Bench725TensorCerts.lean) · [条件哥德巴赫奇偶闭环主定理](ConditionalGoldbachClosure.lean) · [陈氏 1+2 条件见证定理](ChenOnePlusTwo.lean) · [Farkas 障碍脚本](tools/farkas_cert.py) · [Harman 证书生成脚本](tools/harman_lp_cert.py) · [725 CEGIS→Lean 桥接脚本](tools/cegis_to_lean.py) · [725 DualRep→Lean 桥接脚本](tools/dual_rep_to_lean.py) · [725 Tensor→Lean 桥接脚本](tools/tensor_to_lean.py)

本专题承接 `Parity-Lab 1218` 的非遍历研究思路，专注于**零依赖纯 Lean 4.36.0 形式化工具**：
1. **通用双线性色散骨架与 Farkas 核验器**（`BilinearDispersion.lean`）：精确整数 Cauchy–Schwarz、双线性平方的对角/非对角精确拆分、精确整数 Farkas 对偶障碍证书核验器以及奇偶闭环归约接口；
2. **通用 Vaughan 与任意阶 $k$-重 Heath-Brown 恒等式**（`VaughanHeathBrown.lean`）：在抽象交换环上证明 4 项 Vaughan 恒等式（无公理依赖），另用标准公理对全体 $k \in \mathbb{N}$ 统一证明 $k$-重 Heath-Brown 恒等式（含 $k=2,3$ 显式展开）及反证法最小共谋删点下界；
3. **三维锥面 Hecke 相位恒等式与门 3 反例**（`ConePhaseIdentity.lean`）：无条件形式化 $P_{\text{cone}}(p) \equiv 0$（奇素数逐点零化）、Brahmagupta–Fibonacci 半素数精确展开与 $101 \cdot 197$ 符号不定反例；
4. **任意维 Harman–Buchstab 筛法证书核验器**（`HarmanCert.lean`）：清分母精确整数上下界核验器，支持外部 LP 求解器生成的任意维 Buchstab 分支证书一键内核验证；
5. **具体 Dirichlet 卷积交换环与精确支集截断**（`DirichletConvRing.lean`）：在具体算术函数 `ArithFn` 上构造零依赖 Dirichlet 卷积环（证明结合律、交换律、单位元与分配律），并将抽象 Heath-Brown 恒等式落地为逐点精确截断定理 `pow_vanishes_below` 与 `heath_brown_exact_below_pow`（当 $n < (U+1)^k$ 时余项 $R^k(n) \equiv 0$）；
6. **Möbius 反演、整除观测与 Heath-Brown 恒等式**（`MobiusInversion.lean`）。`mu_mul_zeta`、`mobius_inversion` 与 `mu_unique` 给出卷积逆元、精确反演及唯一性。`truncMu_remainder_vanishes` 用于证明 `unconditional_heath_brown`。`divisibility_recovery_iff` 证明在 $1,\ldots,B$ 的任意非负整数权重上，整除观测决定整数值目标 $t$ 当且仅当保留所有 $(t*\mu)(d)\ne0$ 的模数 $1\le d\le B$。限制到补数子集时，充分性保留，必要性要重新检验。
7. **具体 Type-II 卷积双线性色散与奇偶闭环**（`TypeIIDispersion.lean`）：将具体卷积 `dConv α β` 精确改写为截断双线性核 `cutoffKernel` 和式（`typeII_conv_as_bilinear`），直接导出具体对角/非对角色散上界（`typeII_dispersion_bound`）与端到端奇偶闭环归约（`typeII_parity_closure`）；
8. **离散大筛法、Schur–Gram 对偶与模剩余类方差**（`LargeSieveOrthogonality.lean`）：纯整数证明 Gram 矩阵行和界直接导出大筛法对偶界 `large_sieve_gram_bound`、双线性大筛法 `typeII_bilinear_large_sieve`（$\le \Delta \|\alpha\|_2^2 \|\beta\|_2^2$）、正交系 Bessel 不等式 `bessel_orthogonal_bound` 与模 $q$ 剩余类方差精确恒等式 `ap_variance_identity`；
9. **Selberg $\Lambda^2$-筛与加权 Schur / Montgomery–Vaughan 大筛法**（`SelbergSieve.lean`）：无条件清分母 Selberg 上界筛定理 `selberg_lambda_sq_upper_bound`、主项/余项精确拆分 `selberg_main_rem_split`、非均匀权重的加权 Schur 大筛法 `weighted_schur_large_sieve` 以及 $\{1..30\}$ 筛去 $\{2,3,5\}$ 的内核验证示例 `selberg_sifted_demo_30`；
10. **组合筛、精确 Buchstab 恒等式与 Brun 纯筛**（`CombinatorialSieve.lean`）：通用 Rosser–Iwaniec 线性组合筛上下界 `comb_sieve_upper_bound` / `comb_sieve_lower_bound`、对任意权重与素数列表成立的精确 Buchstab 递推恒等式 `buchstab_exact_identity` 与迭代下界 `buchstab_iterated_lower_bound`，以及基于 Pascal 望远镜恒等式的 Brun 纯筛（1919）偶截断上界/奇截断下界 `brun_pure_even_upper` / `brun_pure_odd_lower`；
11. **多分支 Harman–Buchstab 离线证书生成器与 12 分支内核证书**（`tools/harman_lp_cert.py` + `HarmanMultiBranchCert.lean`）：纯 Python 标准库计算 $D = 10^6$ 清分母 Buchstab 区间包络，自动导出并内核核验 12 分支正下界证书（`472749 < evalSieve`，即 $c > 0.472749$）；
12. **ProofMesh-Bench-725 CEGIS 对偶障碍 $\to$ Lean 4 内核验算桥接**（`tools/cegis_to_lean.py` + `Bench725CegisCerts.lean`）：直接调用 725 仓库的 `research/front2/cegis_barrier.py`（`farkas_cone` 与 `selberg_9cell`），自动清分母并导出 Lean 4.36.0 内核验证的 Farkas 锥障碍与超平面零化子定理（锁定 `config_sha256` / `result_sha256`）；
13. **ProofMesh-Bench-725 双重表示指数损耗 $\to$ Lean 4 内核证书桥接**（`tools/dual_rep_to_lean.py` + `Bench725DualRepCerts.lean`）：直接调用 725 仓库的 `research/front2/dual_rep_tracker.py`（冻结基准 Lichtman 2612.01398v1），无条件证明域阻断防伪定理与互补回落保护，并以**零公理**内核核验函数域 `3/5` 回归与整数域 `poincare_sheaf_trace` 阻断回落 `9/10`（精确缺口 `3/10`）；
14. **ProofMesh-Bench-725 张量刚性沙盒 $\to$ Lean 4 墓碑证书桥接**（`tools/tensor_to_lean.py` + `Bench725TensorCerts.lean`）：收口 725 战线 II 最后一个引擎 `tensor_sandbox.py`（模块 E），证明秩-1 Frobenius 分解恒等式与多尺度阈值门阴性可靠性，并以**零公理**内核核验 `tensor-sandbox-lite` 的诚实阴性墓碑证书；
15. **二元哥德巴赫条件见证**（`ConditionalGoldbachClosure.lean`）。`GoldbachAnalyticInput` 除计数和解析界外，还要求 `hPair_sound` 把真标志推出为两项的素性。`goldbach_witness_of_analytic_input` 给出 `∃ p < N, IsPrime p ∧ IsPrime (N - p)`。文件用 $4=2+2$ 验证正例，并排除把 $p=0$ 标为真的情形。
16. **陈氏 $1+2$ 条件见证**（`ChenOnePlusTwo.lean`）。`chen_count_witness` 保留布尔计数结论。`chen_one_plus_two_witness` 固定移位 $N-p$，在筛表覆盖、计数界、严格余量和 `hSound` 下给出 `∃ p ∈ dom, IsPrime p ∧ IsP2 (N - p)`。$P_2$ 表示素数或两个素数的乘积，允许重复因子。$6=2+2^2$ 是一个实例。数值余量 `2100 + 1132 < 6931` 本身不提供筛法估计。
17. **实 Dirichlet 特征正交性、不完全特征和界与 Gram 精确对角化**（`QuadraticCharOrthogonality.lean`）：通过模 $q$ 有限双射不变性 `sumL_range_bijection` 无条件证明任意非平凡实特征完整和为零（`char_complete_sum_zero`）、任意截断不完全和界 $|\sum_{n<N}\chi(n)| \le N \bmod q < q$（`char_incomplete_sum_bound`）、两两正交性 `real_char_orthogonality` 与整周期 Gram 矩阵精确对角化 `real_char_gram_offdiag_zero`（附 $\chi_3, \chi_4, \chi_5, \chi_8$ 零公理核验）；
18. **精确整数 Ramanujan 和 $c_q(n)$、Gauss 欧拉函数定理与哥德巴赫局部因子**（`RamanujanSums.lean`）：以 Kluyver–Möbius 卷积 $c_q(n) = (g_n * \mu)(q)$ 构造精确整数 Ramanujan 和，无条件证明除数正交恒等式 $\sum_{d \mid q} c_d(n) = q \cdot \mathbf{1}_{q \mid n}$、Gauss 定理 $\sum_{d \mid q} \varphi(d) = q$、周期性、互素取值 $c_q(n)=\mu(q)$、素数精确公式 $c_p(n) = (p-1)\mathbf{1}_{p \mid n} - \mathbf{1}_{p \nmid n}$，以及哥德巴赫奇异级数局部因子精确展开与奇素数严格正性 `goldbach_odd_prime_factor_pos`；
19. **算术可观测性与非线性高阶矩降核理论**（`ObservabilityKernel.lean` + `RadicalObservability.lean` + `ObservabilityCerts.lean` + `tools/obs_ablation_finder.py`）：全新信息论公理化框架——证明别名核等价、任意解码器不可恢复主定理、消融必要性、筛权 $2k$-阶矩与分段例外集界；进一步在 `RadicalObservability.lean` 无条件证明**根式等价定理**（无平方因子整除观测系的精确别名商即根式商 $\mathbb{N}_{>0}/\mathrm{rad}$）、**素幂盲区定理**（$\forall d$ 无平方因子，$d \mid p^e \iff d \mid p$）、观测核反单调/严格降核以及**对称双线性缺口精确充要条件** $Q_M(f) \ne Q_M(g) \iff \langle f-g,\, M(f+g)\rangle \ne 0$；配套精确有理数 RREF 自动发现器在 $N=60$ 导出零公理内核证书；
20. **CEGIS 观测证书**（`tools/cegis_obs_loop.py` 与 `CegisObsChainCerts.lean`）。对 $X_N=\{N-p:p<N,\ p\text{ 为素数}\}$ 上的非负权重，目标为素数坐标的权重和。基准包括所有无平方因子模和素数平方。$N=56$ 时 $27,45$ 都能区分第一对反例，只有 $45$ 能单独恢复目标。`exact_repairs_N56` 还验证前两阶约数矩合用可恢复。`three_moment_alias_N110` 给出前三阶矩都相同、目标分别为 $1,0$ 的两组输入。数值恢复本身不保证正下界。
21. **Maynard–Tao 矩阵商证书**（`tools/maynard_rayleigh_cert.py` 与 `MaynardRayleighCert.lean`）。Python 用有理数计算 $k=5$ 的单纯形积分。四个试函数 $1,s_1,s_1^2,s_1^3$ 的浮点迭代值 $1.965288$ 不构成全空间上界。Lean 对七个基函数对应的给定整数矩阵和向量验证分母为正、商 $270602810/135106464>2002/1000>2$。按 [Maynard 命题 4.2–4.3](https://arxiv.org/pdf/1311.4600#page=5)，无条件下可用 $M_k>4$ 保证两个素数，本例未达到该门槛。
22. **$m$-无幂模与素幂**（`PrimePowerHierarchy.lean`）。在正整数域上，所有 $m$-无幂模均无法区分 $p^{m-1}$ 和 $p^m$，而下一层允许 $p^m$，由此得到严格递降的核链。$m=3$ 允许全部无立方因子模，严格包含无平方因子模和素数平方的并集，例如 $45=3^2\cdot5$。
23. **从相邻素幂到二元权重**（`BilinearJumpTheorem.lean`）。相邻素幂满足 $\tau(p^m)-\tau(p^{m-1})=1$。混合输入可以抵消。`divCount_prime_pow_mul` 证明 $p\nmid b$ 时 $\tau(p^e b)=(e+1)\tau(b)$。按二进制数位和的奇偶给两列 $p^e,bp^e$ 配相反符号，得到对所有无平方因子模、所有纯素幂模及前 $K$ 阶约数矩都不可见的差，其素数目标为 1。`paired_alias_survives` 证明给定 $r$ 个两两互素、均与 $p$ 互素且大于一的因子时，少于 $r$ 个额外整除行无法消掉所有这些差。素数补数窗口的存在性使用 [Lê–Wolf 定理 4](https://arxiv.org/pdf/1210.4659#page=2)，密度和自适应查询的推论见 GX-Genesis §6.1。这些外部步骤未计入 Lean 核验范围。

## 目录结构

| 文件 | 内容 | 验证状态 |
| :--- | :--- | :--- |
| [BilinearDispersion.lean](BilinearDispersion.lean) | 精确整数 Cauchy–Schwarz、双线性色散对角/非对角拆分、Farkas 障碍核验器与奇偶闭环归约接口 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [ObservabilityKernel.lean](ObservabilityKernel.lean) | 算术可观测性别名核、任意解码器不可恢复主定理、消融必要性、筛权 $2k$-阶矩/分段例外集界与矩降核演示 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [RadicalObservability.lean](RadicalObservability.lean) | 根式等价定理（$\mathbb{N}_{>0}/\mathrm{rad}$）、素幂盲区定理、严格降核与对称双线性破别名充要恒等式 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [PrimePowerHierarchy.lean](PrimePowerHierarchy.lean) | 通用 $m$-无幂素幂盲区定理、严格无限降核阶梯 $\ker \mathcal{O}_{m\text{-free}} \supsetneq \ker \mathcal{O}_{(m+1)\text{-free}}$ 与 $m$-截断赋值商定理 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [BilinearJumpTheorem.lean](BilinearJumpTheorem.lean) | 约数个数公式、二次矩增量、二元权重的有限差分构造与额外整除行的数量下界 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [ObservabilityCerts.lean](ObservabilityCerts.lean) | 由 `obs_ablation_finder.py` 在 $N=60$ 自动发现并导出的零公理不可恢复 + 二次矩降核证书 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [CegisObsChainCerts.lean](CegisObsChainCerts.lean) | $N=56,110$ 混合输入反例与 $N=56,60$ 恢复等式，七项核验均不依赖公理 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [VaughanHeathBrown.lean](VaughanHeathBrown.lean) | 抽象交换环 4 项 Vaughan 恒等式（零公理）、任意阶 $k$-重 Heath-Brown 恒等式与反证法共谋删点下界 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [DirichletConvRing.lean](DirichletConvRing.lean) | 具体算术函数 Dirichlet 卷积交换环、支集截断引理 `pow_vanishes_below` 与逐点精确 Heath-Brown 展开 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [MobiusInversion.lean](MobiusInversion.lean) | 精确 Möbius 反演、完整区间的整除观测充要判据与 $k$ 重 Heath-Brown 恒等式 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [TypeIIDispersion.lean](TypeIIDispersion.lean) | 具体 Dirichlet 卷积到双线性核的精确改写、Type-II 对角/非对角色散上界与端到端奇偶闭环归约 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [LargeSieveOrthogonality.lean](LargeSieveOrthogonality.lean) | 精确整数大筛法 Schur–Gram 对偶、双线性大筛法、正交系 Bessel 不等式与模 $q$ 剩余类方差恒等式 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [QuadraticCharOrthogonality.lean](QuadraticCharOrthogonality.lean) | 实 Dirichlet 特征完整和零化、不完全和界、两两正交与整周期 Gram 精确对角化（含 $\chi_3,\chi_4,\chi_5,\chi_8$） | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [RamanujanSums.lean](RamanujanSums.lean) | 精确整数 Ramanujan 和 $c_q(n)$、除数正交恒等式、Gauss $\sum_{d\mid q}\varphi(d)=q$ 与哥德巴赫局部因子正性 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [SelbergSieve.lean](SelbergSieve.lean) | 精确整数 Selberg $\Lambda^2$-筛上界、主项/余项拆分、加权 Schur / Montgomery–Vaughan 大筛法与具体内核示例 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [CombinatorialSieve.lean](CombinatorialSieve.lean) | 通用组合筛上下界、精确 Buchstab 恒等式、迭代下界与 Brun 纯筛（1919）偶/奇截断定理 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [ConePhaseIdentity.lean](ConePhaseIdentity.lean) | 三维锥面 $x^2+y^2=n$ 的 CM 模形式 $C_4/C_8$ 恒等式、素数零化、半素数精确展开与门 3 负值反例 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [HarmanCert.lean](HarmanCert.lean) | 任意维清分母 Harman–Buchstab 上下界证书核验器与陈氏三分支演示证书 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [HarmanMultiBranchCert.lean](HarmanMultiBranchCert.lean) | 由 `harman_lp_cert.py` 自动导出的 12 分支 Harman–Buchstab 清分母整数内核证书 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [MaynardRayleighCert.lean](MaynardRayleighCert.lean) | 给定矩阵和向量的精确商大于 $2002/1000$，无公理依赖 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [Bench725CegisCerts.lean](Bench725CegisCerts.lean) | 由 `cegis_to_lean.py` 从 725 `cegis_barrier.py` 自动导出的 3 条 Farkas 锥/超平面零化子内核证书 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [Bench725DualRepCerts.lean](Bench725DualRepCerts.lean) | 由 `dual_rep_to_lean.py` 从 725 `dual_rep_tracker.py` 自动导出的 Lichtman 函数域/整数域缺口零公理证书 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [Bench725TensorCerts.lean](Bench725TensorCerts.lean) | 由 `tensor_to_lean.py` 从 725 `tensor_sandbox.py` 自动导出的多尺度张量刚性阴性墓碑零公理证书 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [ConditionalGoldbachClosure.lean](ConditionalGoldbachClosure.lean) | 显式隔离解析输入的诚实条件二元哥德巴赫奇偶闭环与素数对见证提取主定理（零全局公理） | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [ChenOnePlusTwo.lean](ChenOnePlusTwo.lean) | 陈氏 $1+2$ 筛法（Buchstab 恒等式 + $P_2$/三素因子划分）条件见证提取 | 纯 Lean 4.36.0（零外部依赖、零 `sorry`） |
| [tools/farkas_cert.py](tools/farkas_cert.py) | 基于门 1 对抗族与精确整数/有理数对偶的最小障碍证书生成脚本 | 本地可复现 Python |
| [tools/harman_lp_cert.py](tools/harman_lp_cert.py) | 纯标准库 Buchstab–Harman 区间包络计算与多分支 Lean 4 证书自动生成器 | 本地可复现 Python |
| [tools/cegis_to_lean.py](tools/cegis_to_lean.py) | 打通 725 `research/front2/cegis_barrier.py` 与 Lean 4.36.0 内核的一键清分母验算桥接脚本 | 本地可复现 Python |
| [tools/dual_rep_to_lean.py](tools/dual_rep_to_lean.py) | 打通 725 `research/front2/dual_rep_tracker.py`（Lichtman 基准）与 Lean 4.36.0 内核的验算桥接脚本 | 本地可复现 Python |
| [tools/tensor_to_lean.py](tools/tensor_to_lean.py) | 打通 725 `research/front2/tensor_sandbox.py`（张量刚性沙盒）与 Lean 4.36.0 内核的墓碑证书脚本 | 本地可复现 Python |
| [tools/audit_725_compliance.py](tools/audit_725_compliance.py) | 调用 725 官方 `check_lean_kit.py` + `lean.exe` 对全套模块执行公理与合规联合审计。每个文件须有全限定名的 `#print axioms`，报告缺失或不匹配即失败 | 本地可复现 Python |
| [tools/obs_ablation_finder.py](tools/obs_ablation_finder.py) | 精确有理数 RREF 别名核自动发现、最小破别名除数消融与零公理 Lean 4 证书编译器 | 本地可复现 Python |
| [tools/cegis_obs_loop.py](tools/cegis_obs_loop.py) | 优先检验单行恢复，生成 Lean 证书。`--scan-moments` 统计 $10\le N\le1000$ 的 496 个偶数窗口，并核验 $N=55\,340$ 和 $6\,561\,100$ 的二元输入、$N=8\,156\,260$ 的七阶矩反例，不写入文件 | 本地可复现 Python |
| [tools/maynard_rayleigh_cert.py](tools/maynard_rayleigh_cert.py) | GX-Genesis 闭环 B 精确单纯形积分 Maynard–Tao 广义特征值优化与零公理 Lean 4 编译器 | 本地可复现 Python |
| [tools/parity_four_control_probe.py](tools/parity_four_control_probe.py) | 四组对照的数值实验 | 探索脚本 |
| [tools/parity_round2_probe.py](tools/parity_round2_probe.py) | 第二轮奇偶性数值实验 | 探索脚本 |

**核验范围。** `#print axioms` 仅报告指定声明的依赖。`ramanujan_table_demo` 使用 `propext` 和 `Quot.sound`。缺报与无公理依赖须分开判断。可在仓库根目录用下例复测缺报，需已有 725 仓库和可执行的 Lean。

```python
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

with TemporaryDirectory() as tmp:
    Path(tmp, "Unprinted.lean").write_text(
        "theorem test (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\n", encoding="utf-8")
    audit = run([executable, "parity-tools/tools/audit_725_compliance.py", "--tools-root", tmp],
                capture_output=True, text=True)
    assert audit.returncode == 1 and "missing or mismatched #print axioms" in audit.stdout
```

## 快速复核

在仓库根目录执行（需将 Lean 4.36.0 的 `lean` 加入 `PATH`，或通过 `--lean-bin` / `LEAN_BIN` 指定）：

```bash
lean parity-tools/BilinearDispersion.lean
lean parity-tools/ObservabilityKernel.lean
lean parity-tools/RadicalObservability.lean
lean parity-tools/PrimePowerHierarchy.lean
lean parity-tools/BilinearJumpTheorem.lean
lean parity-tools/VaughanHeathBrown.lean
lean parity-tools/DirichletConvRing.lean
lean parity-tools/MobiusInversion.lean
lean parity-tools/TypeIIDispersion.lean
lean parity-tools/LargeSieveOrthogonality.lean
lean parity-tools/QuadraticCharOrthogonality.lean
lean parity-tools/RamanujanSums.lean
lean parity-tools/SelbergSieve.lean
lean parity-tools/CombinatorialSieve.lean
lean parity-tools/ConePhaseIdentity.lean
lean parity-tools/HarmanCert.lean
lean parity-tools/ChenOnePlusTwo.lean
lean parity-tools/ConditionalGoldbachClosure.lean
python parity-tools/tools/harman_lp_cert.py --emit-lean parity-tools/HarmanMultiBranchCert.lean
lean parity-tools/HarmanMultiBranchCert.lean
python parity-tools/tools/cegis_to_lean.py --verify-lean
python parity-tools/tools/dual_rep_to_lean.py --verify-lean
python parity-tools/tools/tensor_to_lean.py --verify-lean
python parity-tools/tools/obs_ablation_finder.py --n 60 --verify-lean
python parity-tools/tools/cegis_obs_loop.py --verify-lean
python parity-tools/tools/cegis_obs_loop.py --scan-moments
python parity-tools/tools/maynard_rayleigh_cert.py --k 5 --verify-lean
python parity-tools/tools/audit_725_compliance.py
python parity-tools/tools/farkas_cert.py
```
