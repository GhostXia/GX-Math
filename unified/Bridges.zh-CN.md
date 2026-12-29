# GX-Math 普适研究交接书 · 七个中间项目

> **全部七个中间项目（A–G）四轮融合均已完成！**
> - **首轮 A → C**：观测纤维、极小冲突族判据与共同动作（[Choice.lean](fusion/Choice.lean)、[ChoiceExamples.lean](fusion/ChoiceExamples.lean)、[首轮记录](#首轮记录)）；
> - **次轮 B → F**：无预算/带预算可达性对偶与分离计费秩下降步数界（[Reachability.lean](fusion/Reachability.lean)、[ReachabilityExamples.lean](fusion/ReachabilityExamples.lean)、[次轮记录](#次轮记录b--f)）；
> - **第三轮 D → E**：带符号能量稳健分离、全局泄漏到局部见证与 `D → E → C` 单链（[SignedEnergy.lean](fusion/SignedEnergy.lean)、[SignedEnergyExamples.lean](fusion/SignedEnergyExamples.lean)、[第三轮记录](#第三轮记录d--e)）；
> - **第四轮 G**：跨系统结构迁移（多数核心定理 **0 公理**）、四类映射失效反例与算术回传前提（[Transfer.lean](fusion/Transfer.lean)、[TransferExamples.lean](fusion/TransferExamples.lean)、[第四轮记录](#第四轮记录g--跨系统结构迁移与七项收官)）。
>
> 全库联编 **75** 个纯 Lean 4.36.0 模块（62 独立 + 13 跨模块）、`7,712` 个常量、`6,090` 个定理条目（其中 `618` 个零公理），零警告、零 `sorry`。

[现有算术定理说明](Unified.zh-CN.md) · [符号路径与重构数据](ParityCycles.zh-CN.md) · [架构总览](ARCHITECTURE.zh-CN.md)

## 1　当前基线与研究纪律

本文件替代旧版七项计划。算术研究基线为 [GX-Math 06dedbb](https://github.com/GhostXia/GX-Math/tree/06dedbba6af7f0d03d26584d97a4fa17a0d6e6c0/unified)。`3e94feb` 只改交接书，`830d0f0` 未改 `unified/`。首轮证明与复核脚本见 [967e85d](https://github.com/GhostXia/GX-Math/commit/967e85d62aedc78c2fb48806aeafe714d1c6c7db)。继续工作前先看当前分支和差异，若已有后续提交，先更新基线，勿覆盖他人改动。

方法依据固定到 GX-Genesis 的已提交版本 `5a2cdb9`。参见[第五章阶段 6](https://github.com/GhostXia/GX-Genesis/blob/5a2cdb9aca9823d417730705a565934f73064c65/chapters/05-operational-playbook.zh-CN.md#L94)、[第六章 §6.4–6.5](https://github.com/GhostXia/GX-Genesis/blob/5a2cdb9aca9823d417730705a565934f73064c65/chapters/06-grand-unification-and-stress-testing.zh-CN.md#L179)和[§6.6–6.7](https://github.com/GhostXia/GX-Genesis/blob/5a2cdb9aca9823d417730705a565934f73064c65/chapters/06-grand-unification-and-stress-testing.zh-CN.md#L263)。下文的模型、项目编号和验收例是 GX-Math 对这些原则的具体落实。

| 状态 | 可以沿用的结论 | 边界 |
|---|---|---|
| Lean 已证 | `Unified.unified_master` 将容差内的逐实例成功，等价地写成每个封闭集合上的正余量条件 | `Problem` 固定为偶数和奇素数起点。`Wins` 允许起点随实例改变 |
| Lean 已证 | `closure_duality`、`Encloses.mass_iff` 联系有界切换、反射结式与高于 $N/3$ 的入边 | 允许检查全部封闭集合，尚无一般的低成本构造 |
| Lean 已证 | `Example6142.sharp` 给出预选 5 和 11 两个单起点实例的补测阈值 | 第 4 节比较的是两组多起点证书，量词和读数均已变化 |
| 条件与等价改写 | `Four` 需要将解析输出控制在同一封闭集合的质量内。`margin_iff` 允许把已知正余量直接作为读数。`Encloses.local_iff` 的逆向使用已知的素数补数 | 这些构造不能独立证明查询更少，也没有给出无条件的素数对存在证明 |

**普适性验收。** 允许保留算术特例。母定理的基本定义应能脱离素数、最大素因子、特定模数和 $N/3$。命名为统一大定理前，至少做到以下一项。

1. **一条母定理推出多个特例。** 说明母对象的参数、原定理如何实例化、哪些独立假设仍需证明。用不同问题的实例检查抽象有没有丢失内容。
2. **同一输入上的端到端推导。** 前一步结论实际供下一步使用，展示任何单张方法卡未给出的新结论。只将各卡并列或增大导入数，记作工具索引。

对等价前提、空前提和依赖答案的选择逐项反审。计算节省须分别报告预处理、查询次数、每次查询成本、切换次数、免费段长度和核验证书的成本。把全域枚举移到预处理阶段，仍按全域枚举记录。

## 2　共享模型与关键量词

第一轮取有限非空的实例集 $W$ 和有限非空的公共动作集 $A$。实例 $w$ 含隐藏状态、合法动作、转移规则、目标和非负成本。合法动作随实例变化，非法动作一律记为失败。给定行动预算 $B$，令

$$
S_B(w)=\{a\in A:\ a\text{ 在 }w\text{ 合法，且能以不超过 }B\text{ 的成本达到目标}\}.
$$

第一版只要求选定起点后存在路线。若后续步骤仍看不到状态，须另定义依赖观测历史的策略并证明其可执行性。若环境可以对抗性选边，须另写全称量词。

事先固定允许的读数 $O_i$、查询位置列表 $D$、参考向量 $y$ 及容差 $t$。按位置计差异数 $d_D$，定义

$$
F_t(y)=\{w\in W:d_D(O(w),y)\le t\}.
$$

| 任务 | 要证明的式子 | 选择时掌握的信息 |
|---|---|---|
| 逐实例存在 | $\forall w\in F_t(y),\ \exists a\in S_B(w)$ | 可依赖真实实例 |
| 固定读数下的统一选择 | $\exists a\in A,\ \forall w\in F_t(y),\ a\in S_B(w)$ | 只能依赖 $y$ 和公开参数 |
| 可执行选择规则 | 给出算法 $g$，对每个可实现的 $y$，有 $g(y)\in\bigcap_{w\in F_t(y)}S_B(w)$ | 还须满足查询和计算预算 |

分别记录空纤维、无合法动作和合法动作全部失败。应用时必须给出兼容实例，不能用空纤维宣布成功。固定参考值、任意位置读数出错以及自适应查询是三种不同设定。查询预算与行动预算分开记。

## 3　七个项目的交付要求

### A　观测纤维与可辨识性

- **Lean 已证，见 `refine_exact`、`refine_fiber`、`label_iff` 和 `Ports.hidden`。** 给出允许的观测族。证明增添准确读数如何细分纤维，以及固定容差下扩充同一参考向量如何缩小兼容集。刻画目标标签在每个非空纤维上恒定与标签可由读数决定的等价性。另给独立的分离条件或不可区分见证。
- **验收。** 复现 `CyclicFactorTest.blind` 与 `Example6142.sharp`。再做一个至少有三个可能原值的投影和一个非算术例。明确恢复整个状态、判定标签、选择共同动作各需哪些信息。不得把成功标签本身列入可查询坐标。
- **交给 C。** 提供兼容关系、可查询坐标及成本，保留至少一对同观测异结果的输入。

### B　封闭集合与可达性对偶

- **Lean 已证，见 `Unified.Reachability.reach_iff_closed`、`reach_iff_not_blocked`、`reach_from_iff_closed`、`breach_iff_aug_reach` 和 `breach_iff_bclosed`。** 对一般有向转移系统，证明从允许起点集能到达目标，当且仅当每个包含起点且对全部出边封闭的集合都与目标相交。带预算时在 `(状态, 剩余预算)` 上建图（`budgetStep`），只允许可支付边 `cost a b ≤ rem`，并在 `BClosed` 下给出双向对偶。
- **验收。** 用可达闭包（`reachableClosure_closed`）与全部失败点证明两向，已通过 `empty_init_unreached`、`zero_cost_cycle_not_forced`、`default_cycle_with_exit_escapes` 与 `closed_fail_blocks` 四个边界例（同时证出带预算可达性严格强于普通可达性）。已将 `FiniteSwitching.reachable_iff` 和 `Unified.closure_duality` 的图论部分作为推论导出（`finiteSwitching_reachable_iff_corollary`、`unified_closure_duality_graph_core`）。反射结式和三分之一阈值留在算术层。
- **交给 F。** 给出 `closed_refutes_descent`：任何对 `default` 与 `intervene` 均封闭且不含目标的集合都直接证伪所有 `(A, rank, L)` 秩下降规则；`budget_flips_common_choice` 演示预算 `B=0 → 1` 如何在观测不变时改变 `S_B` 与共同动作的存在性。计算完整闭包的代价另列于[次轮记录](#次轮记录b--f)。

### C　部分信息下的统一选择

- **Lean 已证，见 `failure_iff` 和 `query_bound`。** 令冲突族 $U\subseteq W$ 满足 $\bigcap_{w\in U}S_B(w)=\varnothing$。证明统一选择失败当且仅当当前纤维包含一个冲突族，并给出小见证和独立的查询下界。允许不同实例有多个成功动作。
- **Lean 已证，见 `small`、`tight`、`Ports.pairwise` 和 `Ports.triple`。** 若 $|A|=m$，统一选择失败时，对每个动作选一个使其失败的兼容实例，去重后至多留下 $m$ 个实例。取 $W=A$，令所有实例的读数相同、$S_B(i)=A\setminus\{i\}$，即可达到该上界。取 $m=3$ 时每两组都有公共动作，三组却没有，故只检查成对碰撞不够。
- **Lean 已证，见 `hitting_iff` 和 `anchored`。** 对无噪声、预先固定查询的有限模型，给每个按包含关系极小的冲突族 $U$ 定义 $E_U=\{i:O_i\text{ 在 }U\text{ 上不恒定}\}$。证明所有非空读数纤维均有共同动作，当且仅当所选坐标集合与每个 $E_U$ 相交。若有 $E_U=\varnothing$，即使读完也失败。再研究哪些结构能缩小见证或避免枚举全部冲突族。自适应情形需单独证明。
- **验收。** 完成第 4 节的失败与补测两向。再做三动作紧例，区分“共同动作存在”和“低成本地找出动作”。将成功集的判定交给 B、F，不能在测算查询成本时免费读出全部 $S_B(w)$。

这里有两种不同的量化任务。给定读数时只需找出一个兼容冲突族即可证伪。设计观测时要同时排除所有冲突族。先证明无噪声结论，再考虑固定查询下允许任意至多 $t$ 个位置失真的版本。后一版本要检查冲突族中所有读数的半径 $t$ 球是否有公共交点，不能只把无噪声判据中的“不同”改成“两两距离大”就宣称等价。

### D　带符号能量与稳健分离

- **Lean 已证，见 `Unified.SignedEnergy.signed_separation_from_robust`、`signed_margin_lower_bound`、`signed_upper_separation`、`signed_separation_tight_boundary`、`constant_kernel_annihilated` 和 `robust_separates_worlds`。** 在共同有限指标集上复用 `robust_dual_error_separation`，从 `Y = Z + G + L`、`⟨v, G⟩ = 0`、`‖L‖² ≤ E` 与严格单侧余量 `‖v‖² * E < (⟨v, Y⟩ - m)²` 推出 `m < ⟨v, Z⟩`；以公开零均值对比向量 `v = [1, 1, -1, -1]` 消除常数核漂移（非循环构造），并证出 Cauchy–Schwarz 等号边界 `L = -c * v` 的紧性。
- **验收。** `pos_dual_error_example` 同时含非零核误差 `G = 100` 与非零受控误差 `L`（`‖L‖² = 2`）；`neg_equal_energy_opposite_direction` 在等能量反方向（`‖v‖² * E = 16 = (⟨v, Y⟩ - m)²`）处精确取到 `⟨v, Z⟩ = m = 1`，证明严格 `<` 不可弱化为 `≤`；`dec_chain_eliminates_conflict` 将 D 的输出直接传入 E 与 C。

### E　全局统计到局部见证

- **Lean 已证，见 `Unified.SignedEnergy.local_pos_of_leakage_bound`、`scaled_local_pos_of_leakage_bound`、`exists_local_witness_of_sum_pos` 和端到端单链 `robust_signed_to_local_witness`。** 从 `T = T_P + T_out`、`L ≤ T`、`T_out ≤ U < L` 推出 `0 < L - U ≤ T_P` 并提取存在见证 `∃ x ∈ P, 0 < w x ∧ Witness x`（严格保留存在量词）。
- **验收。** `global_pos_local_zero_counterexample` 给出总体 `T = 10 > 0` 但子集 `P = [0, 1]` 贡献为零的反例；`short_box_periodic_leakage_channel` 从 `RobustObservability.box_periodic_cancellation_bound`（`q = 3, B = 1, S = 0, H = 7`）独立推出泄漏上界 `T_out ≤ 1`；`four_prechosen_scale_control` 在不知哪条通道触发前固定倍数 `scale = 1` 控制 `horizon_escape_four_pathway_master` 全部三类输出；`dec_chain_eliminates_conflict` 在同一输入上串通 `D → E → C`。

### F　非遍历动力与秩下降

- **Lean 已证，见 `Unified.Reachability.ranked_descent_bound`、`intervention_floor`、`dynRoute_to_breach` 和 `closed_refutes_descent`。** 对默认转移 `dflt`（0 干预费、1 步）和可控干预 `intervene`（1 干预费、1 步）分别计费。建立从 `A` 中状态出发、在至多 $L$ 步默认转移内命中或可用一次干预进入严格低秩状态的规则后，对初始秩 $h$ 证明至多干预 $h$ 次、总步数至多 $(h+1)L+h$（无 `Classical.choice` 依赖）。
- **验收。** 已将 `FiniteSwitching.cost_floor` 与带显式步数界的 `ranked_switching` 作为推论导出（`finiteSwitching_cost_floor_odd`、`finiteSwitching_ranked_switching_with_steps`）。在 $94$ 上恢复恰需两次切换与 3 步路线（`exact_two_at_94_via_reachability`），在 $6142$ 原封闭集合上形式化证伪一切秩下降规则（`descent_fails_on_6142`），并在 $128$ 上证明全部双负重构种子被阻塞（`all_rebuilds_blocked_at_128`）。新增灵感源于 ProofMesh `L-erdos-p583` 的非算术锁圈切换系统，达到精确紧界 $(2+1)\cdot 2+2=8$ 步。干预点搜索与局部规则核验开销已单独报告。

### G　跨系统结构迁移

- **Lean 已证，见 `Unified.Transfer`（[fusion/Transfer.lean](fusion/Transfer.lean)）。** 通过 `LiftMorphism`（`lift_breach`、`lift_reach`，**0 公理**）、`SimMorphism`（`sim_breach`、`pullback_closed`、`transfer_breach_impossibility` **0 公理**，`pullback_bclosed`）、`DynLiftMorphism`（`transfer_dynRoute` **0 公理**、`transfer_ranked_descent`）、`ChoiceMorphism`（`transfer_common_choice`、`transfer_executable_policy` **0 公理**、`transfer_choice_impossibility`）与 `transfer_signed_local_witness`，严格区分正向成功提升、逆向不可能性拉回、同一读数下的可执行策略提升与预算放大。
- **验收。** `prod_locked_descent_transfer`、`tagged_cycle_lift_reuse` 与 `tagged_port_policy_transfer` 完成跨系统正向复用；`arithmetic_6142_obstruction_via_sim` 将 `N=6142` 映射到二态陷阱并显式列出新增算术前提；四类失效反例 `failure_1_projection_merges_states`、`failure_2_abstract_path_not_liftable`、`failure_3_cost_inflation`、`failure_4_goal_distortion` 全部纯 Lean 证毕。另含 ProofMesh `L-erdos-p282` 与 `L-collatz-descent-open-v2` 的迁移/失效见证。

## 4　首轮回归例与复现方法

**Python 与 Lean 均已复核。** `Unified.Choice.Rows6142` 的 `realized`、`legal`、`wins`、`only23`、`coarse` 和 `sharp` 复用 `FiniteSwitching` 与 `Reseeding`。固定 $N=6142$、根 15、同一反向路径，隐藏具体的正向路径。只有下列两个实例，读数为双负行按证书左右顺序分别模 210，容差为零。合法动作是任选该行任一端的素因子作为起点，切换预算为 1。

| 实例 | 有序双负行 $(x,y)$ | 读数 | 合法起点 | 一条成功路线 |
|---|---|---|---|---|
| `alternate` | $(2737,3405)$ | $(7,45)$ | $3,5,7,17,23,227$ | $23\to29$，再由 $29+6113=6142$ 命中 |
| `repaired` | $(3157,2985)$ | $(7,45)$ | $3,5,7,11,41,199$ | $11+6131=6142$ 直接命中 |

公共合法起点只有 $3,5,7$。三者都在 $C=\{3,5,7,13,17,19,157,227,409,877\}$ 内。每个 $p\in C$ 的补数都是合数，且其全部素因子都在 $C$ 内，所以增加切换次数也没有共同成功起点。若允许补测 $x\bmod 8$，两行分别得到 1 和 5，可据此选 23 和 11。对这两个实例，原读数之外零次补测不够，一次足够。若事先知道路径编号或读出完整候选集，信息模型已经改变。

在 GX-Math 仓库根目录用 PowerShell 运行以下命令。使用正常的 Python 解释器，勿用 `-O` 关闭断言。该命令也会复算原有路径和闭集。

```powershell
python -c "
from runpy import run_path
d = run_path('unified/check_parity_cycles.py')
neg, factors = d['negatives'], d['factors']
(x,y), = neg(d['alternate'])
(u,v), = neg(d['repaired'])
assert (x,y,u,v) == (2737,3405,3157,2985)
assert (x%210,y%210) == (u%210,v%210) == (7,45)
a, b = set(factors(x*y)), set(factors(u*v))
assert a == {3,5,7,17,23,227} and b == {3,5,7,11,41,199}
assert a & b == {3,5,7}
d['check_closed'](6142, d['closed6142'], a & b)
assert 29 in factors(6142-23) and factors(6142-29) == [6113]
assert factors(6142-11) == [6131] and (x%8,u%8) == (1,5)
print('6142 common-choice obstruction and one extra reading verified')
"
```

## 5　新对话执行顺序

1. **核对事实。** 运行 `git status --short --branch`、`git log -3 --oneline` 和第 4 节命令。阅读 `Problem`、`Wins`、`unified_master`、`Example6142.sharp` 的真实声明。先找已有实现，避免重写。
2. **首轮 A → C 已完成。** 固定有限非空模型，先跑单实例、空成功集、三动作紧例和 $6142$。写出统一选择失败的小见证定理、无噪声固定查询的极小冲突族判据及两向证明。比较查询前后的最坏冲突规模或最少读数。尚未证明最优时分别报告上下界。
3. **次轮 B → F 已完成。** 将抽象成功关系实例化为有预算的路径与分离计费的 `DynRoute`。明确起点、路径和策略各自允许依赖哪些信息。回到 $94,128,6142$（$128$ 的普通 Liouville 反例含非平方自由辅助行，$6142$ 使用 $H^2>N$，两者均不否定平方自由且 $H^2<N$ 的加强版）。详情见[次轮记录](#次轮记录b--f)。
4. **第三轮 D → E 与第四轮 G 均已完成。** 七个中间项目（A–G）已全部形成纯 Lean 形式化、自动化 Python 复核脚本与 ProofMesh 跨题压力测试记录。详情见[第三轮记录](#第三轮记录d--e)和[第四轮记录](#第四轮记录g--跨系统结构迁移与七项收官)。
5. **回归。** 从仓库根目录运行 `python unified/check_parity_cycles.py`、`python unified/check_choice.py` 和 `python unified/check_unified.py`。最后一项使用 Lean 4.36.0，可用环境变量 `LEAN` 指定可执行文件。对新增定理检查 `#print axioms`、无 `sorry`、无新增全局公理，区分空依赖与允许的 `propext`、`Quot.sound`、`Classical.choice`。若新增入口，另查其实际依赖。脚本已纳入 A → C 和两个旧回归例的引用审计。

**跨题压力测试。** 依 GX-Genesis 选择 3–5 道结构迥异的陌生开放题，先核对原题、来源与当前状态。首轮三题见下方记录，下表保留后续选题方向。已有算术回归例和小型自造反例不计入陌生题数量。

| 候选方向 | 首先尝试迁移 | 重点检查 |
|---|---|---|
| 组合覆盖与共同见证 | A、C | 冲突规模能否由结构参数而非动作总数控制 |
| 部分观测控制 | B、C、F | 每例有路线能否提升为同一可执行策略 |
| 低阶矩逆问题 | A、D | 允许的观测是否保留所需的符号方向 |
| 图的局部探测 | B、E、F | 子图截断是否漏掉出口或目标外贡献 |
| 赋值或移位动力 | D、F、G | 原系统的下降量能否沿新转移保持 |

**每轮记录一行。** 原题与来源、原缺口、允许输入、拟复用的定理、断裂的具体推理、边界例、缺口类别、独立新引理、回到原题前后的数值或分支数、验证命令与提交。优先按“代数域过窄、缺少对偶配对、单向演化不对称”归类。遇到同一证明骨架要注明已有来源。

**推进与停止。** 原缺口解决或门槛、查询数、开放分支数等有可复核改善才记作进展。仍卡在同一零空间时，停止追加同类例子，转查对偶障碍。达到已知硬边界时，把未证输入写成显式条件，保留从条件到结论的证明。连续两轮陌生题未暴露新缺口或与独立证明同构时，按 §6.5 复盘并结束该轮扩展。

### 首轮记录

**定理和量词。** 以下名称位于 `Unified.Choice`。在第一轮取非空有限类型 $W$，用无重复的非空表 `acts` 列完 $m$ 个动作。$S(w,a)$ 同时要求合法和预算内成功。一般证明只枚举动作，因而也适用于无限 $W$。$R(y,w)$ 可以是任意兼容关系。

1. 固定 $y$，若无共同动作，每个动作都有一个兼容的失败实例。逐个加入并跳过重复项，得到至多 $m$ 个实例。若仍有真子集冲突，就限制到该子集，长度严格下降。反向把任一共同动作代入冲突定义便矛盾。`failure_iff` 因而给出按包含关系极小、无重复的见证。极小不保证基数最小。`tight` 在每个实例只禁用同名动作时证明任何冲突都必须含全体动作对应的实例。
2. **母定理 `all_iff`。** 所有读数下都有共同动作，当且仅当没有极小冲突族能共享一个兼容读数。无噪声时，若 $U$ 在所选坐标上处处恒定，取其中任一成员的读数便得到共同读数。反向，能共享读数的成员在每个已选坐标上一致。这给出 `hitting_iff`。非空动作表保证冲突族有成员。空纤维自动满足存在式，实际应用须另证可实现性。
3. `query_bound` 只需列出 $r$ 个冲突并给出坐标归属，使能区分第 $j$ 族的每个坐标都归属 $j$。于是查询列表映到归属列表后覆盖 $r$ 个不同编号，长度至少 $r$。这与仓库 [paired_alias_survives](../parity-tools/BilinearJumpTheorem.lean) 的一次排除至多一个候选同构。若某族全域恒定，`Conflict.hit` 直接排除任何固定设计。`anchored` 则从一个兼容实例和覆盖其全部成功动作的 $k$ 项子表得到 $k+1$ 的见证上界，须独立证明覆盖。
4. `refine_exact` 使用坐标包含，`refine_fiber` 在同一参考向量、同一容差下使用保留重数的子序列。`noisy_iff` 要求每个极小冲突族的半径 $t$ 球无公共交点。独立失真的重复测量须用不同位置编号，令每个位置读取相应物理坐标。同一编号重复会复用同一参考值。三位偶校验字 $000,011,101,110$ 的半径一球两两相交，四球交为空，可配合四动作同名禁用例核验。这里没有自适应决策树结论。

**返回原例。** `CyclicFactorTest.blind` 复核两种能量相同而第 9 次系数差为 2，`Unified.Example6142.sharp` 复核原单起点固定参考阈值 $t<n$。本轮多起点用 `Rows6142`。有序双负行的存在和唯一值分别由 `realized` 和 `identify` 给出。`legal` 检查三槽列表确实覆盖两端全部素因子，`menu` 检查它们都在公共表内。对任意预算，`only23` 用闭集排除第一行除 23 外的五个起点。第二行不允许 23。即使预算为零，每个单例也均成功，所以补测前恰有大小 2 的极小冲突，补测后没有冲突。允许的三个探针中，任意固定列表有效当且仅当包含左端模 8，甚至可以单独读取这一项。

**默认路线复查。** 第 4 节给出的一次切换是捷径。沿最大素因子走，$6142-23=29\cdot211$，$6142-211=3^2\cdot659$，$6142-659=5483$ 为素数。`first_free_hit` 排除了前两处的命中，证明默认路线在第二步首次命中。因此在给定两行和三种探针的模型下，`sharp` 对每个自然数切换预算都成立。原两项之外最少补测一次，最少切换零次。补测只用于选起点，没有把分解结果作为可查询标签。

| 问题与允许输入 | 断裂、类型与独立检查 | 返回后的数值与边界 |
|---|---|---|
| 第 4 节两条证书，只给有序余数 | 逐例选点无法交换量词，缺少共同动作的对偶条件。用闭集、两条实际路线和 `Conflict.hit` | 公共表 9 项，第一行可行项恰为 23。原两项读数加 0 次失败，加 1 次成功。无合法动作时和合法动作全败时都由 `dead` 排除，须另外检查合法表 |
| 非算术三端口，坏端口为 $0,1,2$，只读编号奇偶 | `Ports.pairwise` 每对可避开，`triple` 三者合并失败。仅成对检查丢失多元冲突 | 0 次失败，1 次足够。偶数选 1，奇数选 0。0 和 2 仍同读数，故既不能恢复状态，也不能判定“坏的是 2”。`label_iff` 给出一般判定标准 |

**成本。** 预处理按第 4 节重算两条正向路径和共用反向路径、分解四个端点、检查闭集的十个补数及其全部素因子，并核对两条命中证书。这里离线检查了两个实例，未把成功集当作观测。在线每个探针是一次指定余数读取，假设接口直接返回余数。若需构造路径或分解整数，成本另计。已给两项时补测一次，`pick` 只比较一次。从 23 出发可走两步默认边，核验两次最大素因子和终点。也可用一次切换直接走到 29，核验非默认边和终点。从 11 出发直接停止。切换数和实际步数分别计费。端口例用一次奇偶读取和一次分支，无路径成本。一般判据不提供低成本算法。直接制表要判定 $|W|m$ 个成功关系，枚举全部子集可达 $2^{|W|}$。核验给定冲突可为每个动作提供一条失败证书，另验成员兼容性，证书内部成本由应用承担。

**陌生题压力测试。** 三题均保留原问题的开放部分。下列为纸笔归约和有限复核，Lean 覆盖通用引理及上面的两个实例。测试没有改善三道开放题的已知全局界。

| 原题与状态来源 | 输入、迁移和断裂 | 小界与回查 |
|---|---|---|
| [Frankl 并闭集猜想](https://arxiv.org/abs/math/0702348)，[有限高度进展](https://arxiv.org/abs/2608.25147)。非空并集的有限并闭族是否总有元素出现于至少一半成员中 | 取 $X$ 为 $k$ 位字全体，$k\ge 2$。隐藏族为 $\{\varnothing,\{j\},X\}$。每次问某位为 1 的半区内是否包含一个非空成员。直接计数得 $j$ 频数 2，其余均为 1，故可用 `unique_iff`。一般族未必有唯一答案，更未证每族都有答案，缺少从并闭性到频数的桥梁 | 全零字与各单位字组成 $k$ 对冲突，每对只有对应位能区分。`query_bound` 给出至少 $k$ 次，读完恰好够。$k=2$ 时 4 个族需 2 次。回到 6142，只需第一行有唯一成功起点，未假定第二行唯一 |
| [孤独跑者猜想](https://arxiv.org/abs/2612.35780)，[一般下界](https://arxiv.org/abs/2610.23790)。$n$ 个不同正整数速度是否总能同时距整点至少 $1/(n+1)$ | 隐藏速度组，动作是共同时间。连续动作域超出有限表。固定有限批速度后，每个约束在一周期内是有限个闭区间，非空交的最左端必是某个左端点。汇总所有候选速度的左端点即可无损离散化。无界速度下表长无统一控制 | $\{1,2\}$ 只容许 $1/3,2/3$，两者对速度 3 都失败。$\{1,3\}$ 可取 $4/9$。同读首速时 0 次补测失败，补读第二速度奇偶 1 次足够。回查 6142 同样必须独立核验候选表完备性 |
| [Hadwiger–Nelson 平面色数](https://teorth.github.io/optimizationproblems/constants/27a.html)。按该页所列已重放的预印本下界，尚需区分 6 与 7 | 有限单位距离图上，实例为一条边，动作是全图着色，成功要求该边异色。零查询下的共同动作正是合法着色。读边后换着色会改变原量词。有限子图与整平面的联系已有 de Bruijn–Erdős 紧致性定理，仍缺六色构造或相反的有限障碍 | 单位正三角形的二色表由 8 项按换色对称缩到 4 项，固定一条边异色后剩 2 项。`anchored` 给 3 边上界，任两边可染，故紧。三色时冲突消失。回到 6142 同一界从 9 降至 $1+1=2$，实际只有两个世界 |

**复核与停止。** 在[证明提交](https://github.com/GhostXia/GX-Math/commit/967e85d62aedc78c2fb48806aeafe714d1c6c7db)上运行第 5 节三条命令。`check_choice.py` 枚举 $8^3\cdot 2^3=4096$ 个三实例、三动作、单二值坐标设计，并复算噪声和三题边界。Lean 4.36.0 联编 68 个模块，5776 个定理条目中 518 个无公理依赖。全库只见三项允许公理，`failure_iff`、`hitting_iff`、`noisy_iff` 和新 `sharp` 均使用三项。前三者各仅引用一个本地模块，新 `sharp` 引用 13 个。原两个入口因共享 `distance` 分别引用 15 和 18 个。下一缺口是由实际预算转移判定 $S_B$，留给 B → F。

### 次轮记录（B → F）

**定理与量词。** 以下核心定理位于 [fusion/Reachability.lean](fusion/Reachability.lean)（`Unified.Reachability` 命名空间，零本地依赖，不出现素数、`gpf`、模数或 $N/3$），每条均仅引用 1 个本地模块：

1. **无预算与带预算对偶（Part B）。** `reach_iff_closed`（`[propext, Classical.choice, Quot.sound]`）证明从 `init` 可达 `goal` 当且仅当每个包含 `init` 且对 `step` 封闭的集合都与 `goal` 相交；反向利用失败点集合 `fun a => ¬ ∃ n, Reach step goal a n` 构造障碍。`breach_iff_aug_reach`（无 `Classical.choice`）把带预算路径精确等价到增广状态空间 `(S × Nat, budgetStep)` 的无预算可达性，`breach_iff_bclosed` 由此导出带预算双向对偶。`breach_mono` 与 `breach_implies_reach` 给出单调性与单向蕴含。
2. **分离计费与秩下降母定理（Part F）。** `DynRoute dflt intervene goal a k steps` 将干预次数 `k`（仅 `intervene` 计 1）与总步数 `steps`（两类转移均计 1）分开记账。`ranked_descent_bound`（仅 `[propext, Quot.sound]`）证明若 `A` 中每个状态都能在至多 $L$ 步默认转移内命中或通过一次干预进入严格低秩的 `A` 状态，则从 $s_0\in A$ 存在 `k ≤ rank s₀` 且 `steps ≤ (rank s₀ + 1) * L + rank s₀` 的路线。`intervention_floor`（仅 `[propext, Quot.sound]`）给出一般高度下界。`closed_refutes_descent`（仅 `[propext, Quot.sound]`）证明任何对 `dflt` 与 `intervene` 均封闭且不含目标的集合都直接证伪所有 `(A, rank, L)` 下降规则。`dynRoute_to_breach` 将动态路线回嵌到 Part B 的带预算图（若某 `intervene` 边恰好与 `dflt` 重合，则预算图记 0 费，满足 `k' ≤ k`）。

**边界例与算术回归（[fusion/ReachabilityExamples.lean](fusion/ReachabilityExamples.lean)）。**

- **算术推论。** `finiteSwitching_reachable_iff_corollary`、`unified_closure_duality_graph_core` 分别从 `reach_from_iff_closed` 与 `reach_iff_closed` 导出旧定理的图论核心（结式与 $N/3$ 留在算术层）；`finiteSwitching_cost_floor_odd` 与 `finiteSwitching_ranked_switching_with_steps` 补出显式 `InOddPrimes` 前提并加强出 `(rank p + 1) * L + rank p` 总步数界。
- **四项 B 类边界。** `empty_init_unreached`（空起点）、`zero_cost_cycle_not_forced`（零成本环）、`default_cycle_with_exit_escapes`（默认环 `0↔1` 加 1 费出口 `1→2`：`B=0` 不可达且有 `BClosed` 证书，`B=1` 经 2 步可达，严格分离普通可达与预算可达）、`closed_fail_blocks`（真封闭失败集）。
- **算术回归与衔接首轮 `Choice`。** `exact_two_at_94_via_reachability` 在 $N=94,p=3$ 恢复恰需 `k=2` 次切换、3 步路线（$3\to 7\to 29\to 5$）；`descent_fails_on_6142` 证明 `closed6142` 上不存在任何可逃逸的 `(A, rank, L)` 规则；`all_rebuilds_blocked_at_128` 证明 $N=128$ 全部双负行种子落入封闭障碍（仍注：`128` 辅助行非平方自由、`6142` 含 $H^2>N$，均不否定平方自由且 $H^2<N$ 的加强版）；`budget_flips_common_choice` 演示观测完全相同时，把行动预算从 `B=0` 提高到 `B=1` 即可使 `S_B` 从无共同动作翻转为有共同动作。
- **非算术锁圈切换模型（灵感源于 ProofMesh `L-erdos-p583`）。** 10 状态 `LockedState` 中默认转移形成周期 $L=2$ 的锁圈，跨圈切换将残余秩从 `2 → 1 → 0`，末段再经 $L=2$ 步默认演化到达 `done`。`p583_ranked_bound`（`[propext, Quot.sound]`）给出 `k ≤ 2, steps ≤ 8`，`p583_bound_sharp`（仅 `[propext]`）精确达到 `k = 2, steps = (2+1)*2+2 = 8`，`p583_floor` 证明 `2 ≤ k`，`p583_budget_one_blocked` 用 `BClosed` 证明 `B=1` 阻塞而 `B=2` 可行，`p583_trapped_refutes_descent` 证明无出口锁圈 `trapped` 证伪一切下降规则。

**成本拆分（按 `GX-Genesis §6.6` 诚实记账）。** 一般 `reach_iff_closed` 与 `breach_iff_bclosed` 不提供低成本闭包构造算法；在有限状态数 $|S|$ 与预算 $B$ 上枚举完整 `BClosed` 闭包的最坏代价为 $O(|S|\cdot (B+1) + |E|\cdot(B+1))$。`ranked_descent_bound` 的 `(h+1)L+h` 只界定沿给定规则的**执行步数**，不计**预处理/寻找干预点**（如在 `L-erdos-p583` 中搜索跨圈切换或整数中分解 $N-p$）与**核验局部下降规则**（需检查全部 $a \in A$）的成本。

**ProofMesh 跨题压力测试（已诚实领题、探测并释放，当前无悬挂租约）。**

| 任务与节点 | 对应融合项目与核心发现 | 状态与记录 |
|---|---|---|
| `L-erdos-p583 :: pm583DeletedEdgeEscape`（Gallai 路径分解，跨锁圈切换逃逸） | 直接对应 B（锁圈封闭障碍）+ F（跨圈路径切换）。穷举检查 `C4, C6, C3·C4, K24, C3+ears, Tri+3ears, K222, two_cut_8` 全部存在逃逸分解（`K222` 经 `card==q_escape`，其余经 `card<=q-1`）；全部被测边均不满足 `Locked`（要求每个相交路径包含圈上 2 个不同顶点及其全部圈上邻点）。 | 研究开放；已按 Notice #13 诚实提交 `LOCAL_STUCK` 并释放（`failure_id: 8996`），未做退化拆分 |
| `L-erdos-p1055 :: p1055_orbit_product_cover`（减法 GCD 轨道 `f(x)=x-gcd(D,x)` 覆盖） | 对应 F（轨道下降终止 `f^[s] A = 0`）+ B（终端素数覆盖）。将结论否定式精确化归为：对全部 `s` 个非零轨道元素，`q_x = (Db - x)/gcd(D,x)` 必须同时为 `1` 或 `> M` 的素数（且 `b > M` 为素数、`2^s D < M`、`m ≤ 4Ks`）。与指南小例 `D=4,A=3,M=32,b=79 → 313,157,79` 完全吻合。 | 研究开放；已诚实提交 `LOCAL_STUCK` 并释放（`failure_id: 8997`），未做退化拆分 |

**复核结果。** `python unified/check_choice.py`、`python unified/check_parity_cycles.py`、`python unified/check_reachability.py`（穷举核验 `2187` 组 3 状态带预算对偶实例、`(h+1)L+h` 在 `{0..4}²` 紧性、`94/128/6142` 与锁圈模型）及 `check_unified.py`（Lean 4.36.0 联编 **71** 个模块、`7500` 个常量、`5978` 个定理条目、`584` 个零公理，全库公理仍严格限定 `[propext, Quot.sound, Classical.choice]`）全部通过，零警告零 `sorry`。下一轮接 D、E，随后用 G 检验跨系统迁移。

### 第三轮记录（D → E）

**定理与量词。** 核心定理位于 [fusion/SignedEnergy.lean](fusion/SignedEnergy.lean)（`Unified.SignedEnergy`，仅依赖 `RobustObservability`，无素数、模数或哥德巴赫专属前提；`local_pos_of_leakage_bound` 与 `scaled_local_pos_of_leakage_bound` 仅引用 1 个本地模块，其余引用 2 个）：

1. **Part D（带符号能量与稳健分离）。** `signed_separation_from_robust` 与 `signed_margin_lower_bound` 导出 `m < ⟨v, Z⟩` / `m + 1 ≤ ⟨v, Z⟩`；`signed_upper_separation` 给出对称上界；`signed_separation_tight_boundary` 证明 `L = -c * v` 精确取到 Cauchy–Schwarz 等号 `‖v‖² * ‖L‖² = ⟨v, L⟩²`；`constant_kernel_annihilated` 证明公开零均值向量 `v` 无需观测 `Z` 即可消去任意常数核漂移；`robust_separates_worlds` 将单侧稳健分离提升为两世界信号必有坐标差异。
2. **Part E（全局统计到局部见证）。** `local_pos_of_leakage_bound` 与 `scaled_local_pos_of_leakage_bound`（无 `Classical.choice`）从总量下界与独立泄漏上界推出局部正量；`exists_local_witness_of_sum_pos` 提取存在见证 `∃ x ∈ P, 0 < w x ∧ Witness x`；`robust_signed_to_local_witness` 将 D 与 E 串成端到端单链，严格保留存在量词。

**验收例与 `D → E → C` 单链（[fusion/SignedEnergyExamples.lean](fusion/SignedEnergyExamples.lean)）。**

- **D 类正负边界。** `pos_dual_error_example` 在 `dom4 = [0,1,2,3]`、公开零均值 `v = [1,1,-1,-1]`（`‖v‖²=4`）、非零核漂移 `G = 100` 与非零受控误差 `L = [1,0,0,-1]`（`‖L‖²=2`）下满足 `8 < (4-1)² = 9`，证出 `1 < ⟨v, Z⟩`；`neg_equal_energy_opposite_direction` 在等能量反方向（`‖v‖²*E = 16 = (5-1)²`）处给出 `⟨v, Z⟩ = 1`，证明严格 `<` 不可放宽为 `≤`。（注：若 `v` 或 `m` 由未知标签反推，则仅属等价改写，如 `Unified.margin_iff`。）
- **E 类反例与解析通道。** `global_pos_local_zero_counterexample` 给出 `T=10>0` 而 `P=[0,1]` 上贡献为零的反例；`short_box_periodic_leakage_channel` 直接调用 `RobustObservability.box_periodic_cancellation_bound`（`q=3, B=1, S=0, H=7`）独立推出泄漏上界 `T_out ≤ 1`，当 `T ≥ 3` 时强制提取 `P` 中见证；`four_prechosen_scale_control` 在不知哪条通道触发前固定倍数 `scale = 1` 统一控制 `horizon_escape_four_pathway_master` 全部三类输出。
- **同一输入 `D → E → C` 端到端。** `dec_blind_conflict` 证出盲观测下 `{false, true}` 构成冲突（无共同动作）；`dec_chain_eliminates_conflict` 在同一输入上依次通过 `robust_separates_worlds`（D）分离两世界、`robust_signed_to_local_witness`（E）提取 `P = [0, 2]` 内局部见证、再以认证比特 `1 < ⟨v, Z⟩` 消除冲突使每个纤维存在共同动作（C）。
- **非算术跨题小模型。** `p583_signed_pricing_violation`（灵感源于 `qdz583_priced_residual_cycles`）证明当总根需求严格超过非负路径邻点总价格 `∑ paid < ∑ demand` 时必存在未付清需求为正的根；`p375_local_prime_bucket_witness`（灵感源于 `p375_qdz_divisor_packing`）证明总计数 `≥ 4` 且溢出素数泄漏 `≤ 1` 时必存在非溢出局部素数见证。

**成本拆分（诚实记账）。** `signed_separation_from_robust` 的在线核验仅需 $O(|D|)$ 算术运算（计算 `⟨v, Y⟩` 与 `‖v‖²`），但独立取得 `E` 与泄漏上界 `U` 属于领域假设或预处理开销；`exists_local_witness_of_sum_pos` 在给定正和后至多线性扫描 $|P|$ 项寻找见证，不提供亚线性搜索算法。

**ProofMesh 跨题压力测试（已诚实领题、探测并释放，当前无悬挂租约）。**

| 任务与节点 | 对应融合项目与核心发现 | 状态与记录 |
|---|---|---|
| `L-erdos-p375 :: p375_qdz_divisor_packing`（阶乘截断与光滑除数装填） | 对应 E（全局总数与溢出素数泄漏）。设非溢出素数 `A = {p∣M : v_p(M) ≤ log_p(k-1)}`、溢出素数 `B = M.primeFactors \ A`；每个 `p ∈ B` 必在 `V \ R` 中存在见证，朴素界 `|R| ≤ |A| + |B|` 泄漏了 `B`。计算阶乘截断上界（`k=62, n=200001 ⇒ |R| ≤ 23.30`；`k=70 ⇒ 27.84`；`k=80 ⇒ 33.81`；`k=100 ⇒ 46.58`），并在 `k < 25, B = ∅` 范围未见 `|R| > |A|` 反例。 | 研究开放；已诚实提交 `LOCAL_STUCK` 并释放（`failure_id: 8999`） |
| `L-erdos-p583 :: qdz583_priced_residual_cycles`（带符号权定价剩余圈下降） | 对应 D（任意带符号整数权 `w : V → G.Subgraph → ℤ` 与非负价格 `b` 的线性对偶定价）。严格违背该定价不等式即可认证下降（其对偶形式已抽象为 `p583_signed_pricing_violation`），但排除通过全部带符号检验的极小分解仍开放。 | 研究开放；已诚实提交 `LOCAL_STUCK` 并释放（`failure_id: 9000`） |

**复核结果。** `python unified/check_signed_energy.py`（穷举 50,625 组双误差分离试验、5,236 组严格余量、等号边界、周期泄漏、`D → E → C` 及两类非算术模型）与 `check_unified.py`（Lean 4.36.0 联编 **73** 个模块、`7571` 个常量、`6030` 个定理条目、`588` 个零公理，全库公理严格限定 `[propext, Quot.sound, Classical.choice]`）全部通过，零警告零 `sorry`。下一轮接 **G（跨系统结构迁移）**。

### 第四轮记录（G · 跨系统结构迁移与七项收官）

**定理与量词。** 核心定理位于 [fusion/Transfer.lean](fusion/Transfer.lean)（`Unified.Transfer`），多项直接构造性迁移定理达到 **0 公理依赖**：

1. **带预算与无预算双向迁移。** `LiftMorphism`（状态映射 `φ`、成本倍数 `cScale`、目标反映与步提升）由 `lift_breach`（**0 公理**）将抽象预算 `B` 内路线提升为具体预算 `cScale * B`、同步数路线；`lift_reach`（**0 公理**）为无预算推论。反向 `SimMorphism` 由 `sim_breach`、`pullback_closed`、`transfer_breach_impossibility`（均 **0 公理**）及 `pullback_bclosed`（仅 `[propext]`）将抽象不可能性拉回具体系统。
2. **动力秩下降迁移（对接 F）。** `DynLiftMorphism` 由 `transfer_dynRoute`（**0 公理**）与 `transfer_ranked_descent`（`[propext, Quot.sound]`）保持干预次数 `k` 与 `(rank + 1) * L + rank` 总步数界。
3. **选择与可执行策略迁移（对接 A/C）。** `ChoiceMorphism` 由 `transfer_common_choice` 与 `transfer_executable_policy`（均 **0 公理**，后者仅引用 **1** 个本地模块）保证同一读数下提升出同一个可执行动作；`transfer_choice_impossibility` 沿逆向转移冲突与不可能性。
4. **能量到局部见证迁移（对接 D/E）。** `transfer_signed_local_witness` 沿单调能量不等式将抽象带符号下界送入具体目标子集 `PC` 的存在见证 `∃ x ∈ PC`。

**验收例与四类失效反例（[fusion/TransferExamples.lean](fusion/TransferExamples.lean)）。**

- **正向跨系统复用。** `prod_locked_descent_transfer` 将 `LockedState` 秩下降规则提升到带附加标志位的乘积系统 `LockedState × Bool`（仍 `k ≤ 2, steps ≤ 8`）；`tagged_cycle_lift_reuse`（仅 `[Quot.sound]`）以 `cScale = 2` 将 `cycleExit` 提升到 2 倍成本带标签系统；`tagged_port_policy_transfer` 将 3 端口奇偶策略直接提升到 6 态 `(port, tag)` 系统且不改变读数。
- **算术回传与显式新增前提。** `arithmetic_6142_obstruction_via_sim` 将 `N = 6142`（`crnEdge 6142`、`Reflects 6142`）通过前向模拟映射到二态陷阱并拉回 `Blocked`；显式列出两项新增算术前提：（1）`closed6142` 全部补数为合数；（2）全部补数整除 `closed6142.prod ^ 4`。
- **四类映射失效反例。**
  1. `failure_1_projection_merges_states`（投影合并状态）：两冲突世界被塌缩为单世界后抽象 `Choice.Common` 成立、具体失败；
  2. `failure_2_abstract_path_not_liftable`（抽象路径不可提升）：`φ(0)=φ(1)=0, φ(2)=1`，抽象边 `0→1` 可达而具体边仅 `1→2`，`0` 完全阻塞；
  3. `failure_3_cost_inflation`（代价增加）：同图同提升但 `costA = 1 < 2 = costC`，抽象 `B=1` 可行、具体 `B=1` 失败（`B=2` 可行）；
  4. `failure_4_goal_distortion`（目标失真，**0 公理**）：抽象 `goalA = True`、具体 `goalC = False`。
- **ProofMesh 跨题见证。** `p282_modular_lift_failure` 证明 `L-erdos-p282` 基三元组 `(y=7, d=2, c=1)` 在第 0 步即因 `mod 2` 同余冲突无法提升；`collatz_link_descent_transfer` 认证 `L-collatz-descent-open-v2` 中 `Link 3 1 0 5` 与 `Link 31 27 3 0` 两条精确轨道迁移。

**ProofMesh 跨题压力测试（已诚实领题、探测并释放，当前无悬挂租约）。**

| 任务与节点 | 对应融合项目与核心发现 | 状态与记录 |
|---|---|---|
| `L-erdos-p282 :: p282_small_residue_path_exclusion`（乘性模链同余提升终止） | 对应 G（模链路径提升与失效）。`E20` 检查点已将终止性归结为排除 `a_j` 的有界 `liminf` 与发散两类情形（含 `PM20.many` 互异素因子代表）；另验证 `(y=7, d=2, c=1)` 在 `N=1` 即因 `LHS=0 ≠ 1=RHS (mod 2)` 无法提升。 | 研究开放；已诚实提交 `LOCAL_STUCK` 并释放（`failure_id: 9002`） |
| `L-collatz-descent-open-v2 :: micro_0e36c0ad053e8bef_8`（Collatz `Link` 迁移与 `Rare`/`Cycle` 排除） | 对应 G（赋值/移位动力轨道迁移）。扫描 `x ∈ [3, 31], x ≡ 3,7 (mod 12)`：`3,7,15,19` 均 `Link` 至 `y=1`，`31` 经 `(27,3,0,31,0,2)` 迁移至 `27`，而 `27` 持续 `Good` 超过 30 步（无 `≤20` 步迁移）；对全体 `R` 的排除仍开放。 | 研究开放；已诚实提交 `LOCAL_STUCK` 并释放（`failure_id: 9003`） |

**全库七项收官复核。** `check_parity_cycles.py`、`check_choice.py`、`check_reachability.py`、`check_signed_energy.py`、`check_transfer.py` 五个 Python 复核脚本全部退出码 `0`；`check_unified.py`（Lean 4.36.0）联编 **75** 个模块、**7,712** 个常量、**6,090** 个定理条目（其中 **618** 个零公理），零警告、零 `sorry`，全库公理严格限定 `[propext, Quot.sound, Classical.choice]`。

### 边界诚实声明（收官）

全部七个中间项目（A–G）已形成域无关的纯 Lean 母定理框架、反例边界、可复核成本拆分与跨题压力测试记录；本框架**并未宣称**无条件证明哥德巴赫猜想、Erdős #583/#1055/#375/#282 或 Collatz 猜想。这些开放题的剩余硬缺口（如全局多圈切换、一致阶乘装填界、同时素性间隔覆盖、有界 `liminf`/发散与长 `Good` 轨道排除）均已作为显式前提或独立开放节点诚实保留。

## 6　旧项目和 66 个文件的去向

下表保留 `06dedbb` 的历史分类，**“旧 A–G”不再是执行顺序**。箭头表示建议由哪些新项目接手。原 A 的窗口归属转入 B、E，原 C 的恢复问题拆给 A、C。新 C 的共同选择命题需要另行证明。其余算术工作继续作为应用和反例来源。

基线联编共 66 个 Lean 文件。`check_unified.py` 从声明的类型和证明体递归追踪本地常量。主定理引用 14 个模块，含自身。实例再引用 3 个，共 17 个。余下 49 个按旧版首要缺口分组。每个文件在下表出现一次，文件引用数不衡量普适性。

| 归属 | 作用与文件数 | 文件 |
|---|---|---|
| 主定理 | 声明与证明传递引用（14） | [CycleReflection](fusion/CycleReflection.lean)、[FiniteSwitching](fusion/FiniteSwitching.lean)、[NonErgodicParityDynamics](NonErgodicParityDynamics.lean)、[ReflectionDescentDynamics](ReflectionDescentDynamics.lean)、[MultiOrbitSiphonDynamics](MultiOrbitSiphonDynamics.lean)、[IrreversibleCollapseCore](IrreversibleCollapseCore.lean)、[TinyBandLinearFluxDetector](TinyBandLinearFluxDetector.lean)、[GlobalValuationTowerObstruction](GlobalValuationTowerObstruction.lean)、[ArithmeticFiberEnergyTheorem](ArithmeticFiberEnergyTheorem.lean)、[RobustObservability](RobustObservability.lean)、[NonErgodicCoveringGrandMaster](NonErgodicCoveringGrandMaster.lean)、[HorizonAndPrecipitationGrandMaster](HorizonAndPrecipitationGrandMaster.lean)、[UnifiedObservabilityDynamics](UnifiedObservabilityDynamics.lean)、[Unified](fusion/Unified.lean) |
| 实例新增 | 实际路径和重构证明（3） | [ParityCycles](ParityCycles.lean)、[Reseeding](fusion/Reseeding.lean)、[ParityHorizonObstructionMaster](ParityHorizonObstructionMaster.lean) |
| 旧 A → B、E | 保留可达性的窗口（7） | [AsymmetricNonErgodicWindow](AsymmetricNonErgodicWindow.lean)、[BandPolynomialAndParityBarrier](BandPolynomialAndParityBarrier.lean)、[ChebyshevLogMassAndSmoothLeakage](ChebyshevLogMassAndSmoothLeakage.lean)、[RoughBandSeparation](RoughBandSeparation.lean)、[ShortProductTruncatedWindow](ShortProductTruncatedWindow.lean)、[PureSemiprimeUniverseObstruction](PureSemiprimeUniverseObstruction.lean)、[SubBandParityTaxLedger](SubBandParityTaxLedger.lean) |
| 旧 B → B、F | 闭集合内的因子图（13） | [BipartiteIncidenceAndModDParity](BipartiteIncidenceAndModDParity.lean)、[ChiralPolarizationC4Amplification](ChiralPolarizationC4Amplification.lean)、[ChiralSiphonProjection](ChiralSiphonProjection.lean)、[CoprimeSiphonDiophantineRigidity](CoprimeSiphonDiophantineRigidity.lean)、[CoreColliderRigidity](CoreColliderRigidity.lean)、[EulerBettiCavityAndMooreLattice](EulerBettiCavityAndMooreLattice.lean)、[LargePrimeFluxConservation](LargePrimeFluxConservation.lean)、[LegendreIsotopeTomography](LegendreIsotopeTomography.lean)、[MultiRegimeCoveringMaster](MultiRegimeCoveringMaster.lean)、[MultiplicativeEnergyC4Obstruction](MultiplicativeEnergyC4Obstruction.lean)、[PercolationTwoCoreAndMolloyReed](PercolationTwoCoreAndMolloyReed.lean)、[SiphonConfinementAndFreeQuarks](SiphonConfinementAndFreeQuarks.lean)、[SpectralGapAndKnockoutCollapse](SpectralGapAndKnockoutCollapse.lean) |
| 旧 C → A、C | 原值恢复和观测分离（6） | [CyclicFactorTest](CyclicFactorTest.lean)、[DelsarteBinaryCollapseEscape](DelsarteBinaryCollapseEscape.lean)、[NonErgodicMasterClosure](NonErgodicMasterClosure.lean)、[ParityBarrierSpiral](ParityBarrierSpiral.lean)、[RamanujanLorentzEscape](RamanujanLorentzEscape.lean)、[QuantumCSSSyndromeHyperplane](QuantumCSSSyndromeHyperplane.lean) |
| 旧 D → D | 能量到带符号误差界（7） | [ConvolutionAutocorrelation](ConvolutionAutocorrelation.lean)、[RamanujanAdditiveEnergy](RamanujanAdditiveEnergy.lean)、[RamanujanTensorFactorization](RamanujanTensorFactorization.lean)、[RamanujanTreeCRT](RamanujanTreeCRT.lean)、[ReflectedEnergyDecomposition](ReflectedEnergyDecomposition.lean)、[ReflectedRamanujanEnergy](ReflectedRamanujanEnergy.lean)、[SidonAntipodalEnergyObstruction](SidonAntipodalEnergyObstruction.lean) |
| 旧 E → D、E | 解析量到同一目标的质量（7） | [VaughanBilinearDecomposition](VaughanBilinearDecomposition.lean)、[CharacterSumDispersionAndSqrtCancellation](CharacterSumDispersionAndSqrtCancellation.lean)、[BurgessL4AmplificationAndWeylDiff](BurgessL4AmplificationAndWeylDiff.lean)、[TrilinearL3CircleMinorArcs](TrilinearL3CircleMinorArcs.lean)、[RouteBTrilinearBilinearMaster](RouteBTrilinearBilinearMaster.lean)、[ParallelCellOsmosisExceptionalSet](ParallelCellOsmosisExceptionalSet.lean)、[QuantumChaosRepulsionBathCompression](QuantumChaosRepulsionBathCompression.lean) |
| 旧 F → F、G | 赋值与轨道的兼容性（3） | [DualValuationDynamics](DualValuationDynamics.lean)、[DyadicOrderReduction](DyadicOrderReduction.lean)、[GrandUnificationMaster](GrandUnificationMaster.lean) |
| 旧 G → G | 跨领域模型的适用条件（6） | [DifferentialRamificationABC](DifferentialRamificationABC.lean)、[EgyptianFractionCoveringObstruction](EgyptianFractionCoveringObstruction.lean)、[FunctionFieldStickelbergerParity](FunctionFieldStickelbergerParity.lean)、[PellChebyshevPowerfulABC](PellChebyshevPowerfulABC.lean)、[QuantumInterferenceTraceAndBell](QuantumInterferenceTraceAndBell.lean)、[QuasicrystalSturmianAndBeattyTiling](QuasicrystalSturmianAndBeattyTiling.lean) |
