# `unified/` 体系架构总览 · 卡 1–55 与符号蕴含环研究

[English](ARCHITECTURE.md) · 简体中文 · [返回 `unified/` 首页](README.zh-CN.md) · [真·大定理（形态一+二）](ArithmeticFiberEnergyTheorem.lean) · [视界与析出总纲（第 60 模块）](HorizonAndPrecipitationGrandMaster.lean) · [十卡套件总汇 V4](GrandUnificationMaster.lean)

---

## 一、定位与设计原则

`GX-Math/unified/` 含 62 个独立模块和十三个跨模块文件（联编共 75 个模块，全部七项 A–G 已收官：含 `fusion/Choice*.lean`、`fusion/Reachability*.lean`、`fusion/SignedEnergy*.lean` 与 `fusion/Transfer*.lean`），使用 Lean 4.36.0，无 Mathlib 依赖。逐条查看 `#print axioms` 可区分空依赖与仅使用标准公理的声明。

全套体系通过 **`GX-Genesis`** 双飞轮演进锻造而成：
1. **横向融合**（`erdos-364` × `divisor-dynamics` × `parity-tools`）：提炼素幂赋值截断与双线性观测量 $\tau = \zeta * \zeta$；
2. **发散飞轮（§6.4 跨题压力测试）**：将大定理投向 5 个 ProofMesh 跨领域前沿题（`p1095`、`p1103`、`p1108/p365`、`p291`、`p1055`），从“为什么解不出来”反向逼出 **卡 5A/5B、卡 6、卡 7**；
3. **收敛螺旋（§6.5 Mode E1 锚定主目标）**：锚定**奇偶性障碍（Parity Barrier）**，吸收 `parity-lab-1218` 四重对照组协议与 `Type-II (3,3)` 单侧下界思想，经四轮正面碰撞—析出缺口—补齐重撞，锻造出 **卡 8、卡 9、卡 10A/10B**；
4. **真·大定理提纯（§6.6 命名诚实律与双向升维）**：严格区分「并行合取套件总汇（[GrandUnificationMaster.lean](GrandUnificationMaster.lean) V4）」与真正的统一大定理，锻造出 **[ArithmeticFiberEnergyTheorem.lean](ArithmeticFiberEnergyTheorem.lean)**——同时满足 **形态一（单一算术纤维母定理 `fiber_involution_dual_error_master` $\to$ 卡 4/5A/10A/10B 四条直接推论）** 与 **形态二（端到端单链贯通 `end_to_end_dual_error_reflected_witness` 与 `end_to_end_dual_error_goldbach_pair`，将卡 2+3 $\to$ 卡 8 $\to$ 卡 9 首尾接力证出抗双误差的哥德巴赫素数对存在定理）**。

---

## 二、十卡架构全景依赖图

```mermaid
flowchart TD
    C1["卡 1 · 零噪声赋值动力\nUnifiedObservabilityDynamics.lean\nSameMTruncVal m / lcmOrbit / τ(x₀)+k ≤ m^ω(x_k)"]
    C23["卡 2+3 · 双误差稳健观测\nRobustObservability.lean\nY = Z + G + L / 短箱子对消 / 2k阶矩例外集"]
    C4["卡 4 · 纯整数 Ramanujan 能量\nRamanujanAdditiveEnergy.lean\nE_q = ∑ d μ(q/d) ∑ W(d,r)² / E_p ≥ 0"]
    C5A["卡 5A · 素幂树方差与超度量障碍\nRamanujanTreeCRT.lean\nE_{p^k} ≥ 0 / 模d碰撞强制 / 超度量m强幂障碍"]
    C5B["卡 5B · CRT 乘性张量分解\nRamanujanTensorFactorization.lean\nE_{q₁q₂} = E_{q₁}E_{q₂} / |R_{q₁q₂}| ≤ E_{q₁q₂}"]
    C6["卡 6 · 卷积—自相关对偶\nConvolutionAutocorrelation.lean\n∑(u*v)² = ∑ auto(u)auto(v) / Fejér配对"]
    C7["卡 7 · 对偶赋值动力\nDualValuationDynamics.lean\n顶层 v_p 纤维坍缩 / 下降移位指数收缩"]
    C8["卡 8 · 奇偶螺旋第1轮\nParityBarrierSpiral.lean\n乘性秩-1 PSD / 单侧存活 / Δ₁翻负墓碑"]
    C9["卡 9 · 粗糙偶Ω带状分离\nRoughBandSeparation.lean\n击穿 rough.25 对照 / 哥德巴赫容斥存在判据"]
    C10A["卡 10A · 反射 Ramanujan 能量\nReflectedRamanujanEnergy.lean\n|R_p(w,N)| ≤ E_p(w) / +1 vs -1/(p-1) 比值律"]
    C10B["卡 10B · 交叉项分解与素幂反射控制\nReflectedEnergyDecomposition.lean\n2pD·u_⊥(N%p) 精确交叉项 / |R_{p^k}| ≤ E_{p^k}"]
    M4["总合成入口 V4\nGrandUnificationMaster.lean\ngx_grand_unification_master_v1..v4"]

    C1 --> M4
    C23 --> M4
    C4 --> C5A & C5B & C10A & M4
    C5A --> C5B & C10B & M4
    C5B --> C10B
    C6 --> C10A
    C7 --> M4
    C8 --> C9 & C10A & M4
    C9 --> M4
    C10A --> C10B & M4
    C10B --> M4
```

---

## 三、核心对偶矩阵（Symmetry & Duality Table）

| 维度 | 正向支柱 | 精确对偶支柱 | 统一桥梁 |
|---|---|---|---|
| **赋值截断方向** | 卡 1：自上截断（`SameMTruncVal m` 消去 $v_p \ge m$） | 卡 7A：顶层投影（`top_vp_stratum_mod_p` 消去 $v_p < v_p(L)$） | $p$-进赋值塔双端截断 |
| **算术轨道方向** | 卡 1：上升整除轨道 $x_t \mid x_{t+1}$（$\tau(x_0)+k \le m^{\omega(x_k)}$） | 卡 7B：下降移位收缩 $2 x_{t+1} \le x_t + 1$（$2^{r+s}(x_r-1)+1 \le x_0$） | 乘性单调 vs. 移位收缩 |
| **误差模型** | 卡 2+3：$L^2$ 能量误差 $L$（Cauchy–Schwarz 控制） | 卡 2+3 / 卡 4：任意大盲区核误差 $G \in \ker\mathcal{O}$（正交精确零化） | 双误差稳健 $Y = Z + G + L$ |
| **加性核符号** | 卡 4：差集能量 $E_q(w) = \sum w_x w_y c_q(x-y) \ge 0$ | 卡 10A/10B：反射能量 $R_q(w,N) = \sum w_x w_y c_q(x+y-N)$（可负） | $\lvert R_{p^k}\rvert  \le E_{p^k}$ 与 CRT $\lvert R_{q_1 q_2}\rvert  \le E_{q_1 q_2}$ |
| **域与空间** | 卡 6：物理空间加法卷积 $\sum (u *_Q v)^2$ | 卡 6：位移自相关内积 $\sum \mathrm{auto}(u,h)\mathrm{auto}(v,h)$ | 纯整数 Plancherel 对偶 |

---

## 四、奇偶性障碍研究记录

| 轮次 | 研究问题 | 数值实验与反例 | 对应的 Lean 结果 |
|---|---|---|---|
| **第 1 轮** | 乘性 Liouville 秩-1 PSD 撞哥德巴赫加性限制 | 无限制 $Q_{\mathbf{1}}(\lambda) \ge 0$；加性限制下 $M=7,N=50$ 翻负为 `-1`（缺口 $\Delta_1$）；$M=40$ 无权盲区可被 $\chi_4$ 破盲至 `16` | **卡 8** [ParityBarrierSpiral.lean](ParityBarrierSpiral.lean) |
| **第 2 轮** | 四重对照组（含 `rough.25` 粗糙偶 $\Omega$）筛选真奇偶信号 | 反射 Liouville 与短区间 Fano 方差均败给 `rough.25`；带状除数 `bdc(N^0.25, N^0.5)` 以 `0.000` vs `+1.051` 彻底击穿 `rough.25` | **卡 9** [RoughBandSeparation.lean](RoughBandSeparation.lean) |
| **第 3 轮** | 解剖前沿 `Type-II (3,3)` 四元卷积 1,400× 对消 | 实测 $R_p(\tau_\mu, N)/E_p(\tau_\mu)$ 精确呈现 `+1`（$p\mid N$）与 `-1/(p-1)`（$p\nmid N$）奇异级数比值律 | **卡 10A** [ReflectedRamanujanEnergy.lean](ReflectedRamanujanEnergy.lean) |
| **第 4 轮** | 实测碰撞正交分解猜想与合数模控制 | $p=3 \nmid N$ 处捕获 `4,876×` 峰值，精准证伪朴素界并挖出精确交叉项 $2 p D u_\perp(N\bmod p)$；合数模控制 100% 成立 | **卡 10B** [ReflectedEnergyDecomposition.lean](ReflectedEnergyDecomposition.lean) + **卡 5B** CRT 反射控制 + **V4 总汇** |
| **第 5 轮** | 新真·大定理 + 去重分摊 + Delsarte 多模锥正面再撞奇偶性障碍 | 发现 `bdc ≤ 3` 精确三次坍缩 $6\,\mathrm{ind}=11b-6b^2+b^3$ 与纯二次包络 $4b-b^2$（缺口 $\Delta_2$）；同时捕获反射对称集上偶 $\Omega$ 对手在 $B_{\text{cone}}$ 达 `0.7997` 的盲区（缺口 $\Delta_3$） | **卡 11** [BandPolynomialAndParityBarrier.lean](BandPolynomialAndParityBarrier.lean) + [ArithmeticFiberEnergyTheorem.lean](ArithmeticFiberEnergyTheorem.lean)（Delsarte 锥 + 去重单链） |
| **第 6 轮** | 深度解剖武器 A（纯二次交叉回扣）与武器 B（`bandMult × (1 - λ)`） | 武器 A 跨尺度稳定 `< 0.968`，但暴露除数乘积门槛 $\theta^* \approx 0.90$（缺口 $\Delta_4$）；武器 B 剥离出 $S_{\text{rw}} = T_{\text{sieve}} - T_{\text{parity}}$（$T_{\text{sieve}} = +1.36\lvert P\rvert$，实测 $T_{\text{parity}}/T_{\text{sieve}} = -0.480$），证明升级陈氏 $1+2 \to$ 哥猜 $1+1$ 仅需单侧非平凡节省 $T_{\text{parity}} < T_{\text{sieve}}$（缺口 $\Delta_5$） | **卡 11 升级** [BandPolynomialAndParityBarrier.lean](BandPolynomialAndParityBarrier.lean)（`goldbach_of_any_nontrivial_parity_saving` & `dual_error_goldbach_of_parity_gap`） |
| **第 7 轮** | 测试 `d_lo = 1..17` 零粗糙极限，定位 `T_sieve` 崩盘死因 | 捕获 `bandMult` 误计合数除数导致 `d_lo = 1` 砸至 `-7,446`（缺口 $\Delta_6$）；升级为纯素数 `primeBandMult` 后 `d_lo = 1` 翻正至 `+2,224`（飙升 `+9,670`），渐近粗糙度门槛从 $\alpha = 0.25$ 骤降至 $\alpha > \frac{1}{2e^2} \approx 0.0677$ | **卡 11 零粗糙升级** [BandPolynomialAndParityBarrier.lean](BandPolynomialAndParityBarrier.lean)（`primeBandMult`、`zero_roughness_prime_detector`、`dual_error_zero_roughness_goldbach_of_parity_gap`） |
| **第 8 轮** | 从「非遍历（Non-Ergodic）」视角重撞奇偶墙（倍增耦合对 $E_q(N)$ + 纤维洛伦兹锥逃逸 + 短区间/二进切分） | 发现全局遍历失败（$S \ge 0$）仍可借非遍历纤维能量冲出洛伦兹锥 $S^2 < \sum v_F^2$（及抗双误差版）提取哥猜素数对；同时捕获两块非遍历墓碑：倍增权重下移抵消 $\lambda(qm)=-\lambda(m)$（缺口 $\Delta_7$）与 $N\equiv 1, q\equiv 2\pmod 3$ 强制 $3\mid(N-p)$（缺口 $\Delta_8$） | **卡 12** [NonErgodicParityDynamics.lean](NonErgodicParityDynamics.lean)（洛伦兹锥双误差逃逸 + 倍增上循环精确消去 + $\Delta_7/\Delta_8$ 墓碑） |
| **第 9 轮** | 将非遍历洛伦兹锥对接卡 4/10B 素数模 Ramanujan 差集能量 $E_q$ 与反射能量 $R_q$ | 发现 $N=10^5, q=3$ 上即使污染 `bandMult` 致全局 $S=+7322>0$ 失败，真实素数仍以 $E_3 = +4.035\times 10^8 > 1.072\times 10^8 = 2S^2$（**3.76×**）击穿；提炼双线性正核母定理与双谱锥（$E_q > (q-1)S^2$ 与 $R_q < -S^2$）并捕获反射对称下 $R_q=E_q\ge 0$ 盲区墓碑（缺口 $\Delta_9$） | **卡 13** [RamanujanLorentzEscape.lean](RamanujanLorentzEscape.lean)（双线性正核母定理 + 双误差 $E_q$ 逃逸 + $R_q < -S^2$ + $\Delta_9$ 墓碑） |
| **第 10 轮** | 把全模纤维分成整除与非整除两组 | 二元判据不含 $(q-1)^2$。放大引理另需 $A>0$，$N=12$ 给出 $A=0$ 的反例 | [卡 14](DelsarteBinaryCollapseEscape.lean) 与 [条件接口](NonErgodicMasterClosure.lean) 在 $N=48$ 验证完整输入。一般情形仍需误差分解与严格余量 |
| **第 11 轮** | 放弃遍历全区间，以近 $N$ 非对称窗口 $S_H = S \cap (N - (d_{\text{lo}}+1)^3, N)$ 同时正面冲击 $\Delta_4$ 与 $\Delta_{11}$ | 全局对称单变量失败在 `1.003–1.022 > 1.0`；局部化至 $H \approx N^{0.75}$ 后，$N-x$ 精确二次坍缩 $2\,\mathrm{ind}=3b-b^2$，**零 $\lambda$、零交叉项**单变量泛函跨 $N=10^4..3\cdot 10^5$ 稳定压穿 **`0.806–0.894 < 1.0`**（加交叉回扣压至 **`0.763–0.787`**），彻底免疫纯偶 $\Omega$ 半素数对手（$M_{\text{asym}}=12 \ge 6$）；新解析前沿收敛至短窗 $b_1(x)^2$ 评估（缺口 $\Delta_{12}$） | **卡 15** [AsymmetricNonErgodicWindow.lean](AsymmetricNonErgodicWindow.lean)（立方二次坍缩 + 零 $\lambda$ 零交叉项单变量双误差哥猜定理 + 非对称交叉回扣） |
| **第 12 轮** | 对 $b_1(x)^2, b_2(N-x)^2$ 实施非对角短乘积截断 $d_1 d_2 \le D \le H$，正面击穿缺口 $\Delta_{12}$ | 证明 $b^2 \ge b + \mathrm{offDiagShort}(D)$ 令任意截断均为严格上界，且一切三素数自动满足 $d_1 d_2 < H$（零损失）；实测在 $D = H$ 达 **`0.759–0.847`**（渐近极限 $\approx 0.919 < 1.0$），带幂节省的 $D = H^{0.85} \approx N^{0.6375}$ 仍达 **`0.824–0.931`**，甚至 $D = H^{0.75} \approx N^{0.5625}$ 仍全尺度 `< 1.0` | **卡 16** [ShortProductTruncatedWindow.lean](ShortProductTruncatedWindow.lean)（短乘积截断双误差哥猜定理 + 三素数自动短乘积包含定理） |
| **第 13 轮（方向 C）** | 彻底告别筛法，构造奇素数集上的确定性反射下降自映射 $\Psi_N(p) = \mathrm{gpf}(N - p)$ | 实测 $N \le 30000$ 零陷阱圈（`GB_basin = 100%`），从 $p_0 = 3$ 仅 6–14 步即命中哥猜对；但在 $N = 10^5$ 捕获 2 个真实非哥猜陷阱圈（`L = 5, 7`），锁定真·非遍历动力障碍（缺口 $\Delta_{14}$：排除长陷阱圈） | **卡 17** [ReflectionDescentDynamics.lean](ReflectionDescentDynamics.lean)（零遍历抽屉轨道二分 + $N=2^m$ 无不动点 + $\Delta_{14}$ 5-周期陷阱圈墓碑） |
| **第 14 轮** | 二次多项式的判别式和根 | 对每个整数 $a$，有奇素数 $p$ 使 $x^2\equiv a\bmod p$ 有解。$a\ne0$ 时还可取 $p\nmid a$ | [卡 18](FunctionFieldStickelbergerParity.lean) 的计算演示使用标准公理 |
| **第 15 轮（方向 B）** | 构造全局反射结式 $\mathrm{Res}(F_N, \widetilde{F}_N)$ 与 Erdős $\binom{2n}{n}$ 式 $p$-进赋值塔 $\mathcal{G}_N = \prod (N-p)$ | 实测精确吻合 $(\frac{1}{2}-\alpha)/\alpha < 1 \iff \alpha > 1/4$（$\alpha=0.25$ 达 `0.9279 < 1.0`），但 $\alpha=0$ 时光滑合数把 `V_ratio` 推至 `4.1807`（缺口 $\Delta_{16}$：无粗糙预筛时光滑污染淹没 $3^{\lvert P\rvert}$） | **卡 19** [GlobalValuationTowerObstruction.lean](GlobalValuationTowerObstruction.lean)（全局反射结式等价 + $p$-进赋值塔哥猜判据 + $\Delta_{16}$ 光滑污染墓碑） |
| **第 16 轮（多轨 CRN）** | 引入物理/化学/生物三合一多轨模型：图灵长短程双通道（`gpf × spf`）+ 全素因子化学反应网 $\mathcal{R}_N$ | $N=10^5$ 单轨被困素数从 **`869` 瞬间清零至 `0`**，全部 9,591 个奇素数至多 7 步（全 CRN 至多 5 步）达哥猜吸收态，彻底粉碎 $\Delta_{14}$；同时锁死全局障碍 $\Delta_{17}$（无哥猜对 $\implies$ 全集 $P_N$ 自身为巨型封闭虹吸管） | **卡 20** [MultiOrbitSiphonDynamics.lean](MultiOrbitSiphonDynamics.lean)（图灵双通道分叉 + 封闭化学虹吸管二分 + $\Delta_{17}$ 全局虹吸管墓碑） |
| **第 17 轮（核剥离）** | 对 $\Delta_{17}$ 实施不可逆一步坍缩与生物负选择入度-0 剥离（`inDegPeel`） | 证明无哥猜对时上三分之二 $H_N = (N/3, N-3]$ 入度恒零（$M_N$ 右侧块恒零），$\Delta_{17}$ 压缩至下三分之一 $3p \le N$；17 轮负选择剥离在 $N=10^5$ 剪除 **`98.7%`** 节点（`9,591 → 121`），残核内封闭虹吸管为 `0` | **卡 21** [IrreversibleCollapseCore.lean](IrreversibleCollapseCore.lean)（高能禁区等价 + 一步坍缩 + 负选择剥离 `inDegPeel`） |
| **第 18 轮（通量守恒）** | 解剖 $1.3\%$ 残核（$\lvert C\rvert =121$）为何无封闭虹吸管，提炼纯双计数守恒律 | 发现残核合数泄漏为 `0.0%`、哥猜素数占 `18.2%`（22/121）直接穿出残核击碎虹吸管；双计数 $E(C, C_{\text{large}})$ 消去 $\lvert C_{\text{large}}\rvert$ 证出精确通量守恒 $\lvert C_{\text{zero}}\rvert  + \sum (\deg_{\text{in}}-1) \le \lvert C_{\text{small}}\rvert  \le \pi(\sqrt{N})$ | **卡 22** [LargePrimeFluxConservation.lean](LargePrimeFluxConservation.lean)（大素数唯一性 + 精确通量守恒律 + 下三分之一哥猜零发射） |
| **第 19 轮（粒子对撞）** | 借粒子加速器对撞探测 1.3% 残核内部：泡利排斥 + $N$ vs $N+2$ 双束对撞 + 夸克禁闭测试 | 实测删除 $C_{\text{small}}$ 后 $C_{\text{large}}$ 跨 $N=10^3..10^5$ **100% 蒸发至 `0`**（精确“夸克禁闭”：$C_{\text{large}}$ 是以 $C_{\text{small}}$ 为唯一源头的无环 DAG！）；证出泡利单射律与双束弹性选择定则（$\Delta=2$ 强制孪生素数） | **卡 23** [CoreColliderRigidity.lean](CoreColliderRigidity.lean)（全构造：泡利排斥 + 双束弹性选择定则 + 大对大动量转移界） |
| **第 20 轮** | 闭集与大素数圈 | $N=456$ 有大素数三圈。$N=2200$ 的闭集 $\{3,13,1471\}$ 包含大顶点 | [卡 24](SiphonConfinementAndFreeQuarks.lean) 保证闭集与小素数区相交 |
| **第 21 轮** | 模四投影与线性流 | $4\mid N$ 时从模四余一的候选点必有边指向模四余三的素数。$N=128$ 时 $3\leftrightarrow5$ 展示反向边也可存在 | [卡 25](ChiralSiphonProjection.lean) 的闭集限制与反射对消 |
| **第 22 轮（$S$-单位刚性）** | 扫描全部 4,996 个偶数 $N \in [10, 10000]$ 与 $10^9$ 内素数幂对，探查互素封闭虹吸管的真实存在性 | 证出互素虹吸管必 $\lvert S\rvert \ge 2$，且 2-元互素虹吸等价于 Pillai–Catalan 方程 $q^a-q=p^b-p$；同时捕获重磅 **Gap $\Delta_{20}$**：真实算术中存在 100% 互素非哥猜封闭虹吸（$N=2200, S=[3,13]$ 唯一 2-元解；$N=128$ 含 22/30 素数巨型互素虹吸），锁死局部 CRN 封闭的极限边界 | **卡 26** [CoprimeSiphonDiophantineRigidity.lean](CoprimeSiphonDiophantineRigidity.lean)（互素单点排除 + Pillai–Catalan 2-元对偶 + $\Delta_{20}$ 0 公理墓碑） |
| **第 23 轮** | 共享候选表上的两项充分条件 | $N=100$ 的通量为 $9<14$。模四违规恒空，自由参数的非零条件与失败置零合用会预设结论 | [卡 27](MultiRegimeCoveringMaster.lean) 保留通量与窗口评分判据及逆否命题 |
| **第 24 轮（极窄带线性）** | 专攻立方窗内的粗糙半素数缝隙，将带状因子基收缩至极窄带 $B_{\text{tiny}}=(d_{\text{lo}}, \lfloor\sqrt{H}\rfloor]\approx(N^{0.25}, N^{0.375}]$ | 彻底消去卡 15 的二次项 `3b-b^2` 与交叉项，升级为 100% 纯线性零 $\lambda$ 通量判据；跨 $N=10^3..3\cdot 10^5$ 合数遗漏 `0%`，比值稳定在 `0.294–0.381 < 1.0`（低于 $\ln(3/2)\approx 0.4055$，`2.62×–3.40×` 边际），支持 `1×` 线性抗双误差 | **卡 28** [TinyBandLinearFluxDetector.lean](TinyBandLinearFluxDetector.lean)（极窄带纯线性通量哥猜判据 + `1×` 抗双误差 + $N=1000$ 仅 3 素数 0 公理见证） |
| **第 27 轮（和积 $C_4$）** | 引入加性组合和积现象，在粗糙立方窗上对撞非对角乘性能量 $E_\times^{\text{off}}(A)$ 与和积比 $E_+/E_\times^{\text{off}}$ | 素数集 $E_\times^{\text{off}}\equiv 0$；对抗半素数因二分图 $C_4$ 爆发 `38×–300×`（和积比拉开 `127×–814×`）；$N=30{,}000$ 上 $\lvert A\rvert =182 > 131$ 直接触发粗糙合数溢出鸽巢 | **卡 29** [MultiplicativeEnergyC4Obstruction.lean](MultiplicativeEnergyC4Obstruction.lean)（全构造素数零碰撞 + `[propext]` 二分图 $C_4$ 碰撞 + 粗糙合数溢出） |
| **第 29 轮（谱间隙&敲除）** | 拆黑盒手段 1（敲钟测频：Perron–Frobenius 谱半径）与手段 4（基因敲除：最小反馈顶点集） | $N=128$ 封闭虹吸 $\rho(M)=1.0000$ 精确钉死，真实核心谱间隙 `0.046–0.500 > 0`；仅敲除 `8 / 9 / 26` 个枢纽素数（占 $P_N$ `0.27%`）即让 1.3% 残核 100% 蒸发归零；无实数纯 `Nat` 证出 Collatz–Wielandt 谱间隙判据与基因敲除统一禁闭律 | **卡 30** [SpectralGapAndKnockoutCollapse.lean](SpectralGapAndKnockoutCollapse.lean)（全构造谱钉死 + Collatz–Wielandt 谱间隙哥猜判据 + 基因敲除统一禁闭） |
| **第 30 轮（同位素&断层）** | 拆黑盒手段 2（断层扫描）、手段 3（侧信道四重对照）、手段 5（Legendre 同位素示踪） | 汉明重量/$v_2$/连分数 0 泄漏，Fermat 基-2 达 `100% vs 0.00%–0.57%`；Legendre 选择定则在 $C_{\text{small}}^2$ 禁绝 `49.8%–57.6%` 边（完全平方 $N=M^2$ 强制 100% 二次剩余）；多角同位素失配在 $N=1000$ 零除法直接认证 `[863, 947, 977]` 为哥猜素数 | **卡 31** [LegendreIsotopeTomography.lean](LegendreIsotopeTomography.lean)（全构造 Legendre 选择定则 + 完全平方 Paley 限制 + 零除法断层认证） |
| **非遍历综合（卡 32/34/35/37/39/40 真融合）** | 三母定理（虹吸降秩 + 二部图二阶矩 + $\mathbb{F}_2^r$ 校验子超平面）+ 七项充分条件（区域 7 融合卡 37/40 自动 2-Core 蒸发）+ 对径/模 $d$ 奇偶洛伦兹逃逸 | $N=14$ 同时实现七项；$N=140$ 证出区域 6 胜过区域 5；$N=110$ 仅凭零见证 `twoCoreIter 2 = []` 证出区域 7 严格胜过区域 5 与 6；母定理 C 同步推导出卡 25（$r=1$）与卡 38（$r=3$） | [NonErgodicCoveringGrandMaster.lean](NonErgodicCoveringGrandMaster.lean) 与 [NonErgodicMasterClosure.lean](NonErgodicMasterClosure.lean) 同步升级（仍未宣称全体偶数覆盖） |
| **第 33 轮（手征×$C_4$）** | 由大定理反推双向粗糙池 $C_{\text{bi-rough}}$，打通手征分裂（卡 25）与和积 $C_4$ 碰撞（卡 29） | 15/15 全尺度双向粗糙溢出（`1.64×–7.00×`）；$3 \nmid N$ 时 100% 樱桃同手征（`0/265` 异手征），配对槽砍半（`>2×` 压缩）令纯整数 $C_4$ 保证下界暴涨 **`3.78×–4.20×`** | **卡 32** [ChiralPolarizationC4Amplification.lean](ChiralPolarizationC4Amplification.lean)（全构造：同手征樱桃律 + 槽位 $>2\times$ 压缩 + 柯西–施瓦茨 $C_4$ 放大） |
| **跨题检验** | 抽象微分整环与分歧转移 | 积律要求 $A,B\ne0$，次数守恒另需次数等式 | [卡 33](DifferentialRamificationABC.lean) 证明 Wronskian 恒等式、转移积律与六个自然数上的次数推论。多项式到这些次数前提的桥接尚未给出 |
| **第 34–36 轮（反例与频域审计）** | 多素数极化 $\frac{s-2}{s-3}$、Mellin 频域 $F(t)=\sum(N-p)^{it}$ 与 $N\in[1000,30000]$ 全量 14,501 偶数扫描 | $\bmod 3$ 为唯一确定性排斥极点（$s\ge 5$ 增益仅 `+1.7%–6%`）；Mellin $L^4$ 对角项 $N^{1.5}$ 压过非对角 $N^{1.25}$，解析估计须先扣对角项；双向粗糙溢出（$\lvert C_{\text{bi}}\rvert<\lvert W\rvert$）在 14,501 个偶数中出现唯一例外 **$N=2228$**（`11=11`），同点极窄带线性通量为 `4<11`（`0.364`），二者联合失效为 `0/14,501` | 数值审计记录（$N=2228$ 仅说明单条充分条件在有限尺度存在例外，不构成对哥德巴赫猜想本身的反例） |
| **跨题检验（`p1085` × `p436`）** | 极值二部图 $K_{2,t+1}$-free Reiman 界与模 $d$ 完全加性奇偶重整化 | Fano 平面（$7\times 7, R=21$）精确取等 $21^2=441=7(21+42)$；$d=3$ 幂移位归零验证通过 | **卡 34** [BipartiteIncidenceAndModDParity.lean](BipartiteIncidenceAndModDParity.lean)（Reiman 界与卡 32 的 $C_4$ 下界对偶；模 $d$ 完全加性重整化推广 Liouville $d=2$） |
| **跨题检验（`p1103`）** | 对径和回避能量放大（破 $\Delta_{10}$ 稀释）× Sidon 差集唯一性单链消元 | `[1,2,6,13]` 在 $q=9$ 对径放大精确取等 `160=160`；`[1,5]` 在 $q=4$ 实现 4 倍压缩取等；`[1,2,5,11,19,24,26]` 由 $44<49$ 强制 $3^2\mid(x+y)$ | **卡 35** [SidonAntipodalEnergyObstruction.lean](SidonAntipodalEnergyObstruction.lean)（形态二单链：对径模能量下界 + Sidon 模能量上界 $\to$ 强制模 $q$/平方和碰撞判据） |
| **跨题检验（`p365` × `p931` × 卡 33）** | 无穷连续强幂 Pell 轨道 × `DiffDomain` Chebyshev 微分 Wronskian 坍缩与 ABC 极值 | $(D=8,x_0=3,y_0=1)$ 前 4 项精确生成 $(8,9),(288,289),(9800,9801),(332928,332929)$；Chebyshev 次数剖面 $(2k,0,2k,2k+1)$ 零松弛取等 | **卡 36** [PellChebyshevPowerfulABC.lean](PellChebyshevPowerfulABC.lean)（打通 `erdos-364` 与卡 33：`chebyshev_pell_identity` 0 公理、Wronskian 坍缩 `[propext]`） |
| **氢键晶格相变（冰晶→液态水）** | 拆解冰晶氢键定向排斥与高围长中空晶格，检验二部因子图在冻结态下的线性空腔界 | $N=100{,}004$ 上 $3\nmid N$ 手征极化令 $C_4$ 降 `21×`、$C_6$ 降 `148×`；$\alpha\in[0.55,0.72]$ 呈 100% 无环森林态，线性界 `50<78` 击败 Reiman；$\alpha=0.75$（$\beta_1=2$）欧拉–Betti `72<119` 仍成立 | **卡 37** [EulerBettiCavityAndMooreLattice.lean](EulerBettiCavityAndMooreLattice.lean)（Moore 体积膨胀 + 有根森林/欧拉–Betti 线性封顶 + 空腔哥猜判据；大尺度 $\beta_1$ 界仍开放） |
| **跨题检验（`L-erdos-p242`）** | 埃及分数 I/II 型与移位除数引擎、模 24 覆盖坍缩与 $(\mathbb{Z}/24\mathbb{Z})^\times$ 四子群禁闭 | 23/24 类无条件关闭；Mordell 模 840 幸存类精确为 6 平方 `{1,121,169,289,361,529}`；$p=73$ 见证 `(20,292,730)` | **卡 38** [EgyptianFractionCoveringObstruction.lean](EgyptianFractionCoveringObstruction.lean)（I 型/移位除数/模 24 坍缩均 `[propext, Quot.sound]`；导出 `p242_paired_sieve_core` 四子群二分） |
| **跨学科（量子 CSS 码）** | 将卡 38 四子群与卡 25/32 手征投影统一升维为 $\mathbb{F}_2^r$ 校验子分离超平面与 CSS 稳定子码 | $(\mathbb{Z}/24\mathbb{Z})^\times\simeq\mathbb{F}_2^3$ 64 对同构核验；Steane `[[7,1,3]]` 码（$H=[85,51,15]$）全 1/2 权重检错与逻辑算符 $L=127$ 核验通过 | **卡 39** [QuantumCSSSyndromeHyperplane.lean](QuantumCSSSyndromeHyperplane.lean)（形态一母定理 `f2_syndrome_avoidance_hyperplane_mother` 一行推论化卡 38） |
| **跨学科（统计物理渗流）** | 承接卡 37 冰晶→液态相变，建立二部 2-Core 剥离精确阈值与 Molloy–Reed 临界度序列泛函 | 路径 $Q_{\text{MR}}=-2$（冰晶蒸发）、$C_6+3$ 叶 $\to C_6$（$Q_{\text{MR}}=0$ 临界）、$\theta$-图 $Q_{\text{MR}}=+6$（超临界）核验通过 | **卡 40** [PercolationTwoCoreAndMolloyReed.lean](PercolationTwoCoreAndMolloyReed.lean)（卡 37 逆定理 + `twoCoreIter=[]` 自动无环证书 + 0 公理 $Q_{\text{MR}}=0$） |
| **跨学科（凝聚态准晶）** | 1D Penrose/Fibonacci 切割投影 Sturmian 1-平衡与有限 Rayleigh–Beatty 零重叠零空隙互补密铺 | $(F_6,F_7,F_8)=(8,13,21)$ 上 `{1..19}` 精确不交密铺、全窗 1-平衡及二间隙 `{2,3}`/`{1,2}` 0 公理核验通过 | **卡 41** [QuasicrystalSturmianAndBeattyTiling.lean](QuasicrystalSturmianAndBeattyTiling.lean)（Sturmian 1-偏差、Beatty 精确互补划分与 Fibonacci 准晶密铺） |
| **第 37 轮（卡 37–41 回撞奇偶墙）** | 用三母定理+七项充分条件（2-Core 渗流、CSS 校验子、准晶 Beatty 切片）回撞奇偶墙并扫测 $(\gamma,\alpha)$ 相图 | 24/24 点区域 7 全胜，但锁死 **缺口 $\Delta_{21}$**：$N=3\times 10^4\to 10^6$ 时 `2C/E` 从 `41.9%→86.4%`、$\beta_1/E$ 从 `12.9%→54.5%`；薄壳 $H\le 4 d_{\text{lo}}^2$ 保持冰晶态（`2C=0`）却使左侧 $|W_{\text{win}}|>0$ 撞上线性筛 $s\le 2$ 壁垒；有限模 CSS 校验子下奇偶差为逻辑算符 `∈ ker(H_Z)`；Beatty 切片呈无偏采样（`0.743` vs `0.756`） | 诚实边界审计记录（揭示「冻结—筛水平」守恒律：压低 $H/d_{\text{lo}}^2$ 冻结图但锁死线性筛，拉宽 $H$ 放开筛但触发渗流融化） |
| **第 38 轮（非筛法薄壳探索）** | 检验薄二次壳 $H = 4 d_{\text{lo}}^2$ 上零筛切比雪夫对数质量守恒与固定模预筛并集界 | $N\le 10^6$ 上粗糙对数占比稳定在 `60.1%–62.8%`（零筛法给出 $P^+(N-p)>d_{\text{lo}}$），混合数 `s·r` 泄漏占 `67.6%`；固定 $\bmod 30$ 预筛压低泄漏至 `33.5%` 且并集界 `0.582<1` | **卡 42** [ChebyshevLogMassAndSmoothLeakage.lean](ChebyshevLogMassAndSmoothLeakage.lean)（光滑–粗糙精确分解 + 零筛切比雪夫质量守恒 + 混合泄漏与薄壳哥猜判据） |
| **路线 B（非光学探测器）** | 跳出 1D 线性筛，建立纯 `Int` Dirichlet 卷积环、抽象 Vaughan 恒等式与 Type-II 双线性色散消元 | $1..30$ 上 Möbius 反演与 $(U=2,V=3)$ 逐点 Vaughan 恒等式、$1..6$ Type-II 归零、双线性柯西–施瓦茨与色散拆分全部核验通过 | **卡 43** [VaughanBilinearDecomposition.lean](VaughanBilinearDecomposition.lean)（Dirichlet 卷积结合/交换律 + Vaughan 精确分解 + Type-II 色散拆分） |
| **路线 B（特征和平方根对消）** | 对接卡 43 Type-II 色散，证出 $\mathbb{F}_p$ 二次特征完备和归零、Paley–Jacobsthal `-1` 对消与 Type-II 平方根节省 | $p=7,11,13$ 全移位 `-1` 对消、$p=11$ 方差 `30=5×6` 与 $B^2\le 11\|\alpha\|_2^2\|\beta\|_2^2$ 核验通过 | **卡 44** [CharacterSumDispersionAndSqrtCancellation.lean](CharacterSumDispersionAndSqrtCancellation.lean)（精确 `-1` 移位对消 + Paley 方差 + Type-II $\sqrt{p}$ 节省） |
| **路线 B（Burgess $L^4$ & 三线性 $L^3$）** | 并行补齐 Weyl 移位 / Burgess $L^4$ 四元组分解与三线性 $L^3$ 圆法劣弧压制（精确分离 $k=3$ 与 $k=2$ 视界） | $p=11$ 四阶矩核验通过；$S=10, M=3, E_2=25, R=20$ 上 $k=3$ 裕度 `+125 > 0` 而 $k=2$ 为 `-5 ≤ 0` | **卡 45** [BurgessL4AmplificationAndWeylDiff.lean](BurgessL4AmplificationAndWeylDiff.lean) + **卡 46** [TrilinearL3CircleMinorArcs.lean](TrilinearL3CircleMinorArcs.lean) |
| **路线 B（形态二端到端总定理）** | 将卡 43–46 焊接为不预设 `|F| ≤ M` 的端到端三线性圆法总定理（含双线性 $\sqrt{p}$ 与 Burgess $L^4$ 双链路） | 构造认证 `QuadCharMod 7` 实例并直接调用总定理在 $R_{\text{major}}=103 > 102$ 处证出 $0 < R_3$ | **卡 47** [RouteBTrilinearBilinearMaster.lean](RouteBTrilinearBilinearMaster.lean)（`routeB_end_to_end_trilinear_master` + `routeB_L4_burgess_trilinear_master`） |
| **路线 A（奇偶视界障碍总定理）** | 以 0 公理核不可分辨母原理统一有限模/CSS、Selberg 筛/$\Delta_{21}$ 薄壳与 $k=2$ Parseval 视界（与卡 47 精确对偶） | Steane `L=127` 致盲 `[85,51,15]`、`{5,7}` vs `{9,15}` 致盲模 4 双线性探测器、`k=2` 锁死 (`-1 ≤ 0`) vs `k=3` 逃逸 (`+118 > 0`) | **卡 48** [ParityHorizonObstructionMaster.lean](ParityHorizonObstructionMaster.lean)（0 公理母定理 + 三视界精确障碍定理） |
| **桥接（多细胞并联透析）** | 将细胞壁浓度差析出 / Montgomery–Vaughan 例外集均摊形式化为形态二端到端主链，桥接卡 47 与卡 48 | $R_{\min}=5\le 16=E_2$（单细胞 `-11 ≤ 0` 锁死）下，5 细胞并联（`64 < 3×25 = 75`）强制至多 2 例外、至少 3 细胞严格析出 | **卡 49** [ParallelCellOsmosisExceptionalSet.lean](ParallelCellOsmosisExceptionalSet.lean)（$L^4$ 浴池压制 + Chebyshev 例外集界 + 单细胞 vs 并联击穿） |
| **量子双线（酉干涉/迹公式 & GUE 谱排斥）** | 并行形式化带符号酉干涉/离散迹公式/Bell-CHSH 边界，并用 `[50000,51998]` 实测 GUE 负协方差（$H=32$ 压缩 `8.65×`）升级卡 49 | $2\times 2$ Hadamard 精确相消 `0`、Laplacian 迹 `4=1+3` / `10=1²+3²`；$B=[50000..50006]$ 卡 49 失效 (`100 ≤ 122`) 而卡 51 凭 `offDiagCov = -118` 强制析出 | **卡 50** [QuantumInterferenceTraceAndBell.lean](QuantumInterferenceTraceAndBell.lean) + **卡 51** [QuantumChaosRepulsionBathCompression.lean](QuantumChaosRepulsionBathCompression.lean) |
| **反转哥猜（纯半素数宇宙）** | 反向假设 $1+1$ 失败迫使薄立方窗为 100% 纯半素数，提炼最底层四次—三次守恒矛盾律与超 BV 走廊 | 构造性证出 $d_{\text{lo}}^4 < D^2 \le H \le d_{\text{lo}}^3$ 矛盾及 $d_{\text{lo}}=5$ 处超 BV 走廊 $(D=26,H=125)$ 与 $N=1000$ 通量赤字 `1<5` | **卡 52** [PureSemiprimeUniverseObstruction.lean](PureSemiprimeUniverseObstruction.lean)（全构造四次—三次不可兼得律 + 纯半素数溢出判据） |
| **黑盒分带消除（奇偶税账本）** | 按 $\alpha = \log q_1/\log N$ 对 $N=300{,}000$ 半素数做质谱分馏，形式化分带加权奇偶税账本与重硬核免疫定理 | 轻+中馏分占 `70.4%`、重硬核占 `29.6%`；重硬核维持 `2.00×` 不动、可控带压至 `1.50×` 即得 `1986350 < 1988400` 强制 $0<A$ | **卡 53** [SubBandParityTaxLedger.lean](SubBandParityTaxLedger.lean)（构造性分带账本 + 重硬核免疫定理 + 经典 `2×` 锁死） |
| **第 60 模块里程碑（双翼总纲）** | 熔合卡 46–53 为双母定理（正向析出 `[propext, Quot.sound]` + 反向视界 0 公理）与四通道破壁总定理 | 四重严格分离见证：单细胞 $k=2$ 锁死下通道 1/2/3/4 破壁，且通道 3 严格击败通道 2、通道 4 击穿 $N=300{,}000$ 经典 `2×` 筛 | **卡 54** [HorizonAndPrecipitationGrandMaster.lean](HorizonAndPrecipitationGrandMaster.lean)（双母定理 × 四通道破壁总纲） |
| **整数 ABC 桥接（Erdős #364）** | 将标准整数 ABC（$\varepsilon=1/6$ 去分母纯 `Nat` 接口）桥接到 `erdos-364/` 与卡 33、卡 36 | 构造性证出 $\mathrm{rad}(n)^2\mid n$ 及连续三强幂数必满足 $n+1<K^4$；认证 `rad 288=6`、`rad 289=17`、`rad(1·80·81)=30≤2·3·10` | **卡 55** [AbcToErdos364Bridge.lean](AbcToErdos364Bridge.lean)（`abc_implies_erdos364_triple_bound` + `abc_effective_closes_erdos364`） |

---

## 五、跨模块证明与核验清单

[Unified.lean](fusion/Unified.lean) 将有界切换可达性、容纳起点的全部封闭集合上的反射结式、超过 $N/3$ 的入边和观测误差界接入同一判据。见[定理说明](Unified.zh-CN.md)和[中间项目清单](Bridges.zh-CN.md)。[CyclicFactorTest.lean](CyclicFactorTest.lean) 独立测试了实例所用的双层纤维恒等式。

[CycleReflection.lean](fusion/CycleReflection.lean) 导入 `ParityCycles` 和卡 12、17、21、28、48。符号路径强制出的合数提供反射轨道的起点，通量充分条件与相邻两步充要条件作用于同一组轨道。

[FiniteSwitching.lean](fusion/FiniteSwitching.lean) 在该证明上接入卡 1 的素数整除引理与卡 20 的全部素因子边，证明可达时的切换次数上界，并核验任意分支均无法逃离的封闭集合。

[Reseeding.lean](fusion/Reseeding.lean) 给出负号粗糙合数的素因子上界，据此证明 $128$ 上所有重构起点均受阻，并复用外部素因子选择器核验 $6142$ 的局部替换。在仓库根目录运行 `python unified/check_unified.py` 即可联编全部模块并审查传递公理依赖。

下列 62 个独立模块也可逐个运行 `lean unified/<File>.lean` 核验。

1. **[HorizonAndPrecipitationGrandMaster.lean](HorizonAndPrecipitationGrandMaster.lean)（卡 54 · 第 60 模块里程碑：双母定理（正向析出 + 0 公理反向视界）与四通道破壁总纲，熔合卡 46–53）**
2. **[ArithmeticFiberEnergyTheorem.lean](ArithmeticFiberEnergyTheorem.lean)（真·大定理：单一纤维母定理 $\to$ 4 推论 + Delsarte 多模锥 + 抗双误差去重单链）**
3. **[BandPolynomialAndParityBarrier.lean](BandPolynomialAndParityBarrier.lean)（卡 11：粗糙四次区间 `bdc ≤ 3`、精确三次多项式坍缩、纯二次哥德巴赫判据与反射对称奇偶盲区墓碑）**
4. **[NonErgodicParityDynamics.lean](NonErgodicParityDynamics.lean)（卡 12：非遍历正象限洛伦兹锥双误差逃逸、乘性倍增上循环精确消去与 $\Delta_7/\Delta_8$ 墓碑）**
5. **[RamanujanLorentzEscape.lean](RamanujanLorentzEscape.lean)（卡 13：非遍历双线性正核母定理、Ramanujan 差集/反射双谱锥逃逸、抗双误差 $E_q$ 判据与 $\Delta_9$ 墓碑）**
6. **[DelsarteBinaryCollapseEscape.lean](DelsarteBinaryCollapseEscape.lean)（卡 14：多模 Delsarte 锥全谱逃逸、$k=2$ 二元坍缩模无关双误差逃逸与 $\Delta_{10}$ 稀释墓碑）**
7. **[NonErgodicMasterClosure.lean](NonErgodicMasterClosure.lean)（非遍历总收官：抽象双线性正核母定理 + 零全局公理 `Delta11Input` 诚实条件闭环 + $\Delta_{11}$ 边界紧性与 $4A$ 放大）**
8. **[AsymmetricNonErgodicWindow.lean](AsymmetricNonErgodicWindow.lean)（卡 15：非对称非遍历窗口 $H\approx N^{0.75}$ 立方二次坍缩、零 $\lambda$ 零交叉项单变量双误差哥猜逃逸）**
9. **[ShortProductTruncatedWindow.lean](ShortProductTruncatedWindow.lean)（卡 16：短乘积截断 $d_1 d_2 \le D \le H$ 双误差哥猜定理与三素数自动短乘积包含定理）**
10. **[ReflectionDescentDynamics.lean](ReflectionDescentDynamics.lean)（卡 17 · 方向 C：零筛法确定性反射下降动力 $\Psi_N(p) = \mathrm{gpf}(N-p)$ 轨道二分与 $\Delta_{14}$ 陷阱圈墓碑）**
11. **[FunctionFieldStickelbergerParity.lean](FunctionFieldStickelbergerParity.lean)（卡 18 · 方向 A：函数域 Stickelberger 代数破奇偶与 $\Delta_{15}$ 整数环无全局 Frobenius 墓碑）**
12. **[GlobalValuationTowerObstruction.lean](GlobalValuationTowerObstruction.lean)（卡 19 · 方向 B：全局反射结式、$p$-进赋值塔哥猜判据与 $\Delta_{16}$ 光滑污染墓碑）**
13. **[MultiOrbitSiphonDynamics.lean](MultiOrbitSiphonDynamics.lean)（卡 20 · 多轨 CRN/图灵双通道：分叉清零 $\Delta_{14}$、封闭虹吸管二分与 $\Delta_{17}$ 全局虹吸管墓碑）**
14. **[IrreversibleCollapseCore.lean](IrreversibleCollapseCore.lean)（卡 21 · 不可逆一步坍缩与生物负选择核剥离：$H_N$ 入度恒零、下三分之一压缩与 `inDegPeel`）**
15. **[LargePrimeFluxConservation.lean](LargePrimeFluxConservation.lean)（卡 22 · 负选择残核大素数通量守恒律：$|C_{\text{zero}}| + \sum (\deg_{\text{in}}-1) \le |C_{\text{small}}|$）**
16. **[CoreColliderRigidity.lean](CoreColliderRigidity.lean)（卡 23 · 粒子对撞残核刚性：全构造泡利排斥 + 双束弹性选择定则 + 大对大动量转移界）**
17. **[SiphonConfinementAndFreeQuarks.lean](SiphonConfinementAndFreeQuarks.lean)（卡 24 · 无条件虹吸管禁闭律与 $\Delta_{18}$ 自由夸克圈 0 公理墓碑）**
18. **[ChiralSiphonProjection.lean](ChiralSiphonProjection.lean)（卡 25 · 手征虹吸三重禁闭 + $\Delta_{19}$ 奇特征哥猜零化构造性墓碑 + §6.7 四边界 0 公理紧致见证）**
19. **[CoprimeSiphonDiophantineRigidity.lean](CoprimeSiphonDiophantineRigidity.lean)（卡 26 · 互素虹吸管 Pillai–Catalan 丢番图刚性与 $\Delta_{20}$ 真实互素虹吸 0 公理墓碑）**
20. **[MultiRegimeCoveringMaster.lean](MultiRegimeCoveringMaster.lean)（卡 27 · 多条件分域覆盖主定理、全局高能通量鸽巢律与 $N=100$ 0 公理通量赤字见证）**
21. **[TinyBandLinearFluxDetector.lean](TinyBandLinearFluxDetector.lean)（卡 28 · 区域 5 极窄带纯线性通量哥猜判据、`1×` 抗双误差与 $N=1000$ 0 公理见证）**
22. **[MultiplicativeEnergyC4Obstruction.lean](MultiplicativeEnergyC4Obstruction.lean)（卡 29 · 区域 6 全构造素数零乘性碰撞、二分图 $C_4$ 障碍与粗糙合数溢出）**
23. **[SpectralGapAndKnockoutCollapse.lean](SpectralGapAndKnockoutCollapse.lean)（卡 30 · 手段 1&4 敲钟谱间隙 Collatz–Wielandt 判据与基因敲除统一禁闭）**
24. **[LegendreIsotopeTomography.lean](LegendreIsotopeTomography.lean)（卡 31 · 手段 2&5 全构造 Legendre 同位素选择定则与零除法断层认证）**
25. **[ChiralPolarizationC4Amplification.lean](ChiralPolarizationC4Amplification.lean)（卡 32 · 全构造手征极化槽位 $>2\times$ 压缩与二分图 $C_4$ 下界 `3.78×–4.20×` 放大）**
26. **[DifferentialRamificationABC.lean](DifferentialRamificationABC.lean)（卡 33 · Wronskian、分歧转移与条件次数不等式）**
27. **[BipartiteIncidenceAndModDParity.lean](BipartiteIncidenceAndModDParity.lean)（卡 34 · 二部图 $K_{2,t+1}$-free Reiman 界与模 $d$ 完全加性奇偶重整化）**
28. **[SidonAntipodalEnergyObstruction.lean](SidonAntipodalEnergyObstruction.lean)（卡 35 · 对径和回避能量放大、Sidon 差集装填与强制模 $q$ 和障碍）**
29. **[PellChebyshevPowerfulABC.lean](PellChebyshevPowerfulABC.lean)（卡 36 · Pell–Chebyshev 连续强幂轨道、微分 Wronskian 坍缩与 ABC 零松弛紧致）**
30. **[EulerBettiCavityAndMooreLattice.lean](EulerBettiCavityAndMooreLattice.lean)（卡 37 · 氢键中空晶格、二部 Moore 体积膨胀与欧拉–Betti 线性空腔定理）**
31. **[EgyptianFractionCoveringObstruction.lean](EgyptianFractionCoveringObstruction.lean)（卡 38 · 埃及分数参数恒等式、模 24 覆盖坍缩与四子群障碍）**
32. **[QuantumCSSSyndromeHyperplane.lean](QuantumCSSSyndromeHyperplane.lean)（卡 39 · 量子 CSS 稳定子码与 $\mathbb{F}_2^r$ 校验子超平面母定理）**
33. **[PercolationTwoCoreAndMolloyReed.lean](PercolationTwoCoreAndMolloyReed.lean)（卡 40 · 统计物理渗流相变、二部 2-Core 剥离与 Molloy–Reed 临界判据）**
34. **[QuasicrystalSturmianAndBeattyTiling.lean](QuasicrystalSturmianAndBeattyTiling.lean)（卡 41 · 凝聚态准晶、Sturmian 切割投影 1-偏差平衡与 Beatty 互补密铺）**
35. **[ChebyshevLogMassAndSmoothLeakage.lean](ChebyshevLogMassAndSmoothLeakage.lean)（卡 42 · 零筛切比雪夫乘性质量守恒、光滑–粗糙分解与薄壳混合泄漏定理）**
36. **[VaughanBilinearDecomposition.lean](VaughanBilinearDecomposition.lean)（卡 43 · 路线 B：Dirichlet 卷积环、抽象 Vaughan 恒等式与 Type-II 双线性色散界）**
37. **[CharacterSumDispersionAndSqrtCancellation.lean](CharacterSumDispersionAndSqrtCancellation.lean)（卡 44 · 路线 B：二次特征和正交性、Paley–Jacobsthal `-1` 对消与 Type-II 平方根节省）**
38. **[BurgessL4AmplificationAndWeylDiff.lean](BurgessL4AmplificationAndWeylDiff.lean)（卡 45 · 路线 B：Weyl 移位差分、$L^4$ Hölder 放大与 Burgess 四元组分解）**
39. **[TrilinearL3CircleMinorArcs.lean](TrilinearL3CircleMinorArcs.lean)（卡 46 · 路线 B：三线性 $L^3$ 圆法劣弧压制与 $k=3$ vs $k=2$ 视界分离）**
40. **[RouteBTrilinearBilinearMaster.lean](RouteBTrilinearBilinearMaster.lean)（卡 47 · 路线 B 形态二端到端总定理：Vaughan × 特征和 $\sqrt{p}$ 节省 × Burgess $L^4$ × 三线性 $L^3$）**
41. **[ParityHorizonObstructionMaster.lean](ParityHorizonObstructionMaster.lean)（卡 48 · 路线 A 奇偶视界障碍总定理：0 公理核不可分辨母原理 × 有限模/CSS × Selberg 筛/$\Delta_{21}$ 薄壳 × $k=2$ vs $k=3$ 视界二分）**
42. **[ParallelCellOsmosisExceptionalSet.lean](ParallelCellOsmosisExceptionalSet.lean)（卡 49 · 多细胞并联透析：劣弧 $L^4$ 浴池压制 × Chebyshev 例外集界 × 单细胞视界击穿定理）**
43. **[QuantumInterferenceTraceAndBell.lean](QuantumInterferenceTraceAndBell.lean)（卡 50 · 量子酉干涉、离散谱迹公式与 Bell/CHSH 经典隐变量边界）**
44. **[QuantumChaosRepulsionBathCompression.lean](QuantumChaosRepulsionBathCompression.lean)（卡 51 · 量子混沌能级排斥、负协方差浴池压缩与卡 49 超越定理）**
45. **[PureSemiprimeUniverseObstruction.lean](PureSemiprimeUniverseObstruction.lean)（卡 52 · 反转哥猜：纯半素数宇宙通量守恒、四次—三次不可兼得律与超 BV 走廊）**
46. **[SubBandParityTaxLedger.lean](SubBandParityTaxLedger.lean)（卡 53 · 黑盒分带加权奇偶税账本、重硬核免疫定理与经典 `2×` 筛法锁死）**
47. [UnifiedObservabilityDynamics.lean](UnifiedObservabilityDynamics.lean)（卡 1）
48. [RobustObservability.lean](RobustObservability.lean)（卡 2+3）
49. [RamanujanAdditiveEnergy.lean](RamanujanAdditiveEnergy.lean)（卡 4）
50. [RamanujanTreeCRT.lean](RamanujanTreeCRT.lean)（卡 5A）
51. [RamanujanTensorFactorization.lean](RamanujanTensorFactorization.lean)（卡 5B：差集 + 反射 CRT 张量分解与控制）
52. [ConvolutionAutocorrelation.lean](ConvolutionAutocorrelation.lean)（卡 6）
53. [DualValuationDynamics.lean](DualValuationDynamics.lean)（卡 7）
54. [ParityBarrierSpiral.lean](ParityBarrierSpiral.lean)（卡 8）
55. [RoughBandSeparation.lean](RoughBandSeparation.lean)（卡 9）
56. [ReflectedRamanujanEnergy.lean](ReflectedRamanujanEnergy.lean)（卡 10A）
57. [ReflectedEnergyDecomposition.lean](ReflectedEnergyDecomposition.lean)（卡 10B）
58. [DyadicOrderReduction.lean](DyadicOrderReduction.lean)（二进与乘法阶初等归约工具）
59. [GrandUnificationMaster.lean](GrandUnificationMaster.lean)（V1–V4 十卡套件合取总汇）
60. **[NonErgodicCoveringGrandMaster.lean](NonErgodicCoveringGrandMaster.lean)（三母定理：虹吸降秩 3 推论 + 二部图二阶矩 $\to$ 卡 32/34 + $\mathbb{F}_2^r$ 校验子超平面 $\to$ 卡 25/38 + 七项充分条件含卡 37/40 零见证 2-Core 蒸发区域 7）**
61. [ParityCycles.lean](ParityCycles.lean)（符号蕴含路径、合数障碍与二次恒等式）
62. **[AbcToErdos364Bridge.lean](AbcToErdos364Bridge.lean)（卡 55 · 整数 ABC $\varepsilon=1/6$ 到 Erdős #364 连续三强幂数有限性 $n+1<K^4$ 纯整数桥接）**
