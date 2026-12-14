# GX 的数学仓库

[English](README.md) · 简体中文

## 目标

本仓库是对 [Erdős 第 364 题](https://www.erdosproblems.com/364) 的一项持续的、机器可核验的研究：**是否存在三个连续的强幂数？**（强幂数指每个素因子都至少以二次幂整除它的正整数。）Erdős 以及独立地 Mollin 与 Walsh 猜想不存在这样的三元组；该猜想至今未解决，而 $abc$ 猜想可推出这样的三元组至多有限多个。

下表每一条都是 Lean 4 定理，在固定版本的 Mathlib 下通过类型检查、零 `sorry`，已发布陈述的公理足迹为 `propext`、`Classical.choice`、`Quot.sound`。这些条目是朝向猜想的部分结果——归约、正规形、障碍与等价性——而不是对猜想本身的证明。仓库按条目持续推进；每篇笔记记录候选原创成果，学术优先权尚未核实。

### 相关工作

[arXiv:2609.25011](https://arxiv.org/abs/2609.25011) 给出了把该猜想验证到 $10^{14}$ 以下的内核可核验工作：Lean 4 定理，零 `sorry`、不依赖可信的外部计算，做法是枚举奇强幂数，并用显式的非强幂见证排除幸存的相距 2 对。两种路径在 [012 项](pell-descent/012.zh-CN.md) 汇合，该项把两个方向的接口都形式化：中心就是「中间项也强幂」的相距 2 强幂数对；一个恰好一次整除中间项的素数即可排除它；而 [009 项](pell-descent/009.zh-CN.md) 的正规形用中心本身控制其判别式。[013 项](pell-descent/013.zh-CN.md) 再进一步，把整个问题打包成单个方程 $b^3t^2=a^3s^2+2$（$a,b$ 互素无平方因子、落在两个剩余类中），并写明深层定理需要提供的确切前提：这类解的中间项都不是强幂数。

另一条公开线索是 ProofMesh 任务 [`L-erdos-p364`](https://proofmesh.goldbach.tech/workbench/L-erdos-p364)，它对同一问题做了分解，其中一条分支研究负 Pell 方程。[015 项](pell-descent/015.zh-CN.md) 带出处记录该线索，把它归约为关于基本解的一条互素性陈述并形式化，报告一次独立复算，同时说明该陈述为何无法搬到本文使用的正 Pell 分支。

## 目录

| 编号 | 定理 | 主题 | 证明 |
|---|---|---|---|
| 001 | [Pell 递推步数整除定理](pell-index-divisibility/README.zh-CN.md) | 数论 · 强幂数 | [Lean 4](pell-index-divisibility/PellIndex.lean) |
| 002 | [三连强幂数的 Pell 下降定理](pell-descent/README.zh-CN.md) | 数论 · 强幂数 | [Lean 4](pell-descent/PellDescent.lean) |
| 003 | [跨双曲线基本解下降定理](pell-descent/README.zh-CN.md#定理三跨双曲线基本解下降定理) | 数论 · 强幂数 | [Lean 4 · crossCube](pell-descent/PellDescent.lean#L540-L571) |
| 004 | [三连强幂下降中的局部障碍与有界高度桥梁定理](pell-descent/004.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · heightBridge](pell-descent/PellDescent.lean#L891-L911) |
| 005 | [三连强幂数的有界格点投影](pell-descent/005.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · tiltedRoot](pell-descent/PellDescent.lean#L1235-L1290) |
| 006 | [四球接触与三连强幂数的能量下降](pell-descent/006.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · binaryDeltaTwo](pell-descent/PellDescent.lean#L1757-L1764) |
| 007 | [判别式整除 Pell 第二坐标](pell-descent/007.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · squarefreeDiscDividesY](pell-descent/PellDescent.lean#L1997-L2061) |
| 008 | [能量泛函的极值集](pell-descent/008.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · energyTwo](pell-descent/PellDescent.lean#L2244-L2255) |
| 009 | [无需最小性的接触正规形](pell-descent/009.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · contactNormalForm](pell-descent/PellDescent.lean#L2359-L2370) |
| 010 | [接触三元组位于 Pell 轨道上](pell-descent/010.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · contactOrbit](pell-descent/PellDescent.lean#L2423-L2466) |
| 011 | [能量泛函的谱](pell-descent/011.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · energySpectrum](pell-descent/PellDescent.lean#L2540-L2565) |
| 012 | [与可核验有限搜索的接口](pell-descent/012.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · contactSearchSpace](pell-descent/PellDescent.lean#L2683-L2693) |
| 013 | [归约到端点方程](pell-descent/013.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · triple_iff_cubePairMiddle](pell-descent/PellDescent.lean#L2738-L2775) |
| 014 | [缺陷算子：正定性就是猜想本身](pell-descent/014.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · defectOperator_pos_iff](pell-descent/PellDescent.lean#L2834-L2888) |
| 015 | [负 Pell 下降叶归结为一条互素性陈述](pell-descent/015.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · negPellDescent_iff_fundamental_coprime](pell-descent/PellDescent.lean#L3001-L3004) |
| 016 | [奇次 Chebyshev-Pell 端点平方分解、中项同余与属论障碍](pell-descent/016.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · pell_odd_endpoint_squares](pell-descent/ChebyshevGenus.lean) |
| 017 | [中项通用模 8 非平方律与端点辅助因子同余定理](pell-descent/017.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW_mod_eight_not_square](pell-descent/ChebyshevTier1.lean) |
| 018 | [中项精确素数赋值传递与模 3 属论整族排除](pell-descent/018.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · chebW_exact_div](pell-descent/ChebyshevValuation.lean) |
| 019 | [属论免疫分支 $b = 1$ 的二次高度下降与 $\mathbb{Z}[\sqrt{2}]$ 奇偶锁定](pell-descent/019.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · squareUpper_middle_dichotomy](pell-descent/SquareUpperSplit.lean) |
| 020 | [$\mathbb{Z}[\sqrt{2}]$ 与 $t \pm 1$ 耦合、偶虚部模 8 锁定及 $b = 1$ 验证至 $4\times 10^{20}$](pell-descent/020.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · zsqrt2_t_mod8_of_even_im](pell-descent/ZSqrt2Coupling.lean) |
| 021 | [$t + \sqrt{2} = \alpha^3 \beta^2$ 的完整统一模 8 二分律](pell-descent/021.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · zsqrt2_unified_dichotomy](pell-descent/ZSqrt2UnifiedMod8.lean) |
| 022 | [$b = 1$ 分支至 $X \le 10^{13}$ 的纯 Lean 4 内核认证定理](pell-descent/022.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · no_b1_triple_up_to_1e13](pell-descent/CertifiedB1.lean) |
| 023 | [从 `CubePairSolution` 到属论障碍与 $b = 1$ 至 $10^{13}$ 内核认证的端到端桥接](pell-descent/023.zh-CN.md) | 数论 · 强幂数 | [Lean 4 · cubePair_b1_no_middle_up_to_1e13](pell-descent/CertifiedB1.lean#L1063-L1088) |
