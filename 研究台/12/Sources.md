# 同一条交换检验的原台出处

[总论](README.md) · [主证明](Transfer.md) · [统一判据](Compass.md) · [出处数据](evidence.json) · [原许可](../licenses/Apache-2.0.txt)

本页是引用与适用性记录，不是另外提出的研究方向。**先固定检验，再对照材料**：原对象能不能沿不同坐标重新拼接？若能，交替差受什么控制？若不能，哪项原假设会在重拼时丢失？

[平台公开研究台](https://www.goldbach.tech/problems/?lang=zh)与[公开总览接口](https://www.goldbach.tech/api/v1/desks?visibility=public)在北京时间 2026 年 12 月 31 日 22:08 核对，59 个公开台的标识集合和既存目录一致。数学材料使用[固定源版本 f6a71f16](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures)，不是站点的实时全部内容。哈希碰撞实验室只计入公开目录，不取其命题或方法；其余 58 个台各有本页一份可定位的原声明。这里不声称读完、验证或使用了每台的每一项成果。

预存的全站材料记录区分登记任务、入口文件、站方已证与本地内核回放。下列每条已核对任务标识、登记命题摘要、源文件 Git 字节和声明行。原文保留署名与许可，供查前提；不代表下载了全部依赖或重新编译了整站。中文只转述所用命题或特指分支。凡本文续推的结论，均与原命题分段呈现。

**供给**指原命题或其前提提供了可迁移的运算、恒等式或合法性判据；**代入**指拿固定对象套用本辑的差分规则；**边界**指出一项不能默认为真的前提。三类中只有被主文明确引用的才是该步证明的材料。所谓两轴能分别选取，不要求后续给它们的联合分布是乘积分布。

## Alspach 有限阿贝尔群凯莱图哈密顿分解猜想

**供给**　·　[AbelianCayleyHamilton.StongCartesianProduct](original/lean/Conjectures/AbelianCayleyHamilton/StongCartesianProduct.lean#L31)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/AbelianCayleyHamilton/StongCartesianProduct.lean#L31)

**原命题所用部分。** 取原定理的 $`3\le r\le s`$ 分支。两个有限简单图分别有 $`r,s`$ 条两两边不交并覆盖全部边的哈密顿圈，笛卡尔积图就有由 $`r+s`$ 条圈组成的同类分解。

**本文对照。** 两轴分别任选一张带分解的因子图，全体第一轴圈数至少为三且不超过任一第二轴圈数。原定理保证每个交叉积都可分解；读数取分解圈数，恰为行项加列项，四角差为零。并未保证各角分解之间能逐圈对齐。

任务：`L-abelian-cayley-hamilton-stong-cartesian-product`

## 人工智能基础理论

**供给**　·　[AiFoundations.FourierCoordinateEnergy](original/lean/Conjectures/AiFoundations/FourierCoordinateEnergy.lean#L10)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/AiFoundations/FourierCoordinateEnergy.lean#L10)

**原命题所用部分。** 对布尔 $`n`$ 立方体上任一取值为正负一的函数，采用均匀平均归一化的 Walsh 系数。所有含第 $`i`$ 位的系数的平方和恰为翻转该位使函数变值的均匀概率 $`I_i`$。

**本文对照。** 本文取 $`n\ge1`$，全盒交替差除以 $`2^n`$ 恰是全坐标 Walsh 系数。原式给出其平方不超过任一 $`I_i`$；再沿该位把顶点两两配对，不变的对全消，故绝对值本身也不超过 $`I_i`$。这里后一句是额外推导。

任务：`L-ai-foundations-fourier-coordinate-energy`

## Hartsfield-Ringel 反魔幻图猜想

**边界**　·　[AntimagicGraphs.MinDegreeSevenWeightedAntimagic](original/lean/Conjectures/AntimagicGraphs/MinDegreeSevenWeightedAntimagic.lean#L14)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/AntimagicGraphs/MinDegreeSevenWeightedAntimagic.lean#L14)

**原命题所用部分。** 有限简单图最小度至少七时，对每组实顶点权，都存在把边集双射到从一至边数的整数的标号，使各点的权加所接边标号之和两两不同。原命题还给出整数权和无权情形。

**本文对照。** 两轴是顶点权与边标号，读数取某点的加权和。若不验互异，四角差确为零。但取零权的合法标号，再只改一个点的权使它与另一点同分，旧标号便失效；新权虽另有合格标号，两个合法配对却不保证可交叉。

任务：`L-antimagic-graphs-min-degree-seven-weighted-antimagic`

## arXiv 论文开放猜想

**代入**　·　[ArxivProblems.PlanarRectangleUnionPiercing](original/lean/Conjectures/ArxivProblems/PlanarRectangleUnionPiercing.lean#L1771)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/ArxivProblems/PlanarRectangleUnionPiercing.lean#L1771)

**原命题所用部分。** 固定整数 $`q>2`$，$`k,p\ge q`$。有限指标族每项是至多 $`k`$ 个平面轴平行闭矩形的非空并，任意 $`p`$ 项中至少有 $`q`$ 项共点。原上界给出 $`m`$ 点刺穿集，$`m^{q-2}\le C_qk^qp^{q-1}`$。

**本文对照。** 本文固定一项，在点的横、纵坐标上读取是否落入该并集。单矩形的四角差绝对值至多一，但并集可达二：各项用同一对只覆盖相对两角的小矩形，族仍满足共点条件。刺穿点数量界并不保留单矩形的局部差界。

任务：`L-arxiv-problems-planar-rectangle-union-piercing`

## Ben Green 百大数学问题

**代入**　·　[BenGreen.RectangleWeakNet](original/lean/Conjectures/BenGreen/RectangleWeakNet.lean#L31)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/BenGreen/RectangleWeakNet.lean#L31)

**原命题所用部分。** 存在绝对常数 $`C`$，对每个正整数 $`k`$ 和有限平面点集 $`A`$，有至多 $`C\#A/k`$ 个点的集合 $`T`$，刺中每个包含 $`A`$ 中至少 $`k`$ 个点的轴平行闭矩形。$`T`$ 不必包含于 $`A`$。

**本文对照。** 固定一个矩形，用点的横、纵坐标作两轴，成员指示等于两个区间指示的乘积；于是四角差是两个一维差的乘积，绝对值至多一。本文的角换须在完整网格或原点集内四角齐全处做，弱网保证刺中而不保证补角。

任务：`L-ben-green-rectangle-weak-net`

## 数学专著开放问题

**代入**　·　[BookProblems.BookProblem425](original/lean/Conjectures/BookProblems/BookProblem425.lean#L2392)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/BookProblems/BookProblem425.lean#L2392)

**原命题所用部分。** 原命题给出一个紧 Hausdorff 空间，任意两点间有把前者送到后者的自同胚；其中存在一族两两不交的非空开集，且该族的基数严格大于连续统的基数。

**本文对照。** 把自同胚允许的起点和终点作为两轴，读数为两点是否同落在族中某一开集。取两个不同开集各一点，两轴都选这两点。齐性保证每对均有各自见证；不交性使对角读一、交叉读零。故两条对角线各自均分的表边际相同而读数均值相差一。

任务：`L-book-problems-book-problem-425`

## 平面布朗运动的埋藏点

**供给**　·　[BrownianBuriedPoints.Landing](original/lean/Conjectures/BrownianBuriedPoints/Landing.lean#L1225)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/BrownianBuriedPoints/Landing.lean#L1225)

**原命题所用部分。** 路径律为同一实布朗概率律的二重积；$`S`$ 紧连通且非单点，从 $`x\notin S`$ 出发，对几乎每条路径 $`f`$，令 $`p=Y_x(f,\inf\{t\ge0:Y_x(f,t)\in S\})`$，按原式取值。充分小的 $`s>0`$，$`s<R\le\mathrm{diam}(S)/4`$，$`\ell=\log(R/s)\ge10`$，$`d(c,p)\le s`$，$`d(y,c)\ge R/8`$ 时下述概率受统一上界控制。

**本文对照。** 读数为从 $`y`$ 抵达中心 $`c`$、半径 $`8s`$ 的闭球且抵达前避开 $`S`$ 的概率。取两轴满足 $`d(c,p)\le s`$、$`d(y,p)\ge R/8+s`$，则交叉皆合法。由原界与非负性，四角差绝对值至多 $`2C\exp(-\ell+C\sqrt{\ell\log(2+\log(1/s))})`$。

任务：`L-brownian-buried-points-landing`

## BSD 猜想：椭圆曲线的 L 函数与算术不变量

**供给**　·　[Bsd.ClosureLabelCovarianceApi](original/lean/Conjectures/Bsd/ClosureLabelCovarianceApi.lean#L1449)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Bsd/ClosureLabelCovarianceApi.lean#L1449)

**原命题所用部分。** 取原命题协方差展开一项：非平凡环 $`R`$ 带度量，$`L`$ 为可测空间上的原台 Label，按其归一化律积分。实函数 $`g,h`$ 及 $`gh,g^2`$ 可积时，协方差等于 $`E(gh)-E(g)E(h)`$。

**本文对照。** 本文在两轴各选一族有限值可测观测量。在同一底层律下任选 $`g,h`$，读数取协方差；四角差恰为两观测量之差的协方差。若改为比较 $`(g,h)`$ 两份同边际联合表，则均值乘积抵消，协方差差值只看乘积读数。

任务：`L-bsd-closure-label-covariance-api`

## Caccetta–Häggkvist 猜想

**代入**　·　[CaccettaHaggkvist.DhpPartitionCounting](original/lean/Conjectures/CaccettaHaggkvist/DhpPartitionCounting.lean#L328)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/CaccettaHaggkvist/DhpPartitionCounting.lean#L328)

**原命题所用部分。** 有限非空有向图无自环、无二圈及三圈，$`0\le\mu\le1`$ 为有理数。各点非邻数 $`c`$、非邻集内弧数 $`T`$、出邻与入邻间非邻对数 $`G`$ 满足 $`4\mu\sum G\le\sum(4c+c(c-1)+(1-\mu)T)`$ 时，存在点及下述划分满足原逆弧界。

**本文对照。** 固定点，将非邻点各自拨入入邻侧或出邻侧。读数 $`\tau`$ 数从出邻侧指到入邻侧的弧。拨动两点，四角差恰为两点间弧数的相反数，三阶差为零。原界仅说存在某点与某划分使 $`2(1+\mu)\tau`$ 不超过未同在任一侧的有序非邻对数。

任务：`L-caccetta-haggkvist-dhp-partition-counting`

## 中心组手稿形式化

**代入**　·　[CenterManuscripts.ComponentClassification](budgetlean/Conjectures/CenterManuscripts/ComponentClassification.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/CenterManuscripts/ComponentClassification.lean#L3)

**原命题所用部分。** 给定有限下标集上的有理数对集合，逐项有布尔标记：真时该项无限，假时该项等于指定有限名单。只要有真项，并集便无限；否则并集恰为这些有限名单的并。

**本文对照。** 本文取全部有限的分支，以各名单为独立轴，读并集大小。记 $`\delta_i(p)=\mathbf1_{p\in L_i^0}-\mathbf1_{p\in L_i^1}`$。在所有名单的并上求和，全零角取正，$`d\ge1`$ 时交替差为 $`(-1)^{d+1}\sum_p\prod_i\delta_i(p)`$，只有同时落在全部对称差中的点才有贡献。

任务：`L-center-manuscripts-component-classification`

## Stanley 树色对称函数同构猜想

**供给**　·　[ChromaticTrees.ProperRootedProductReduction](original/lean/Conjectures/ChromaticTrees/ProperRootedProductReduction.lean#L547)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/ChromaticTrees/ProperRootedProductReduction.lean#L547)

**原命题所用部分。** 两棵有限树、整数 k≥2 时，leafExtend 给每个原顶点接 k−1 个叶子，仍为树。取其直径条款：原树 T 有至少两点，扩展直径恰是 T 的直径加 2。

**本文对照。** 在至少两点的树与扩展倍率的全乘积上，读数取扩展后直径。换树的直径增量与 k 无关，故四角交替差为零；本文由此得保留树边际就保留期望，不能推广为所有图统计均不受扩展影响。

任务：`L-chromatic-trees-proper-rooted-product-reduction`

## 3n+1（考拉兹）猜想研究台

**供给**　·　[Collatz.BasinAffineStep](original/lean/Conjectures/Collatz/BasinAffineStep.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Collatz/BasinAffineStep.lean#L3)

**原命题所用部分。** 自然数 0<M≤X，实值序列 f 满足 f(0)=0。若从 0 到 2X 与某条仿射直线的逐点误差至多 εM，ε≥0，则从 X 到 X+M 的割线斜率距 f(2X)/(2X) 至多 3ε。

**本文对照。** 取若干起点 X 与步长 M，固定 f，要求每对都满足原前提且共用 ε。读割线斜率；基准只依赖起点，故四角差绝对值至多 12ε，两份同边际概率表的期望差至多 6ε。不能仅在对角组合上验前提。

任务：`L-collatz-basin-affine-step`

## EDGE -Public项目群

**边界**　·　[EdgePublic.TothClockVarianceShares](original/lean/Conjectures/EdgePublic/TothClockVarianceShares.lean#L445)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/EdgePublic/TothClockVarianceShares.lean#L445)

**原命题所用部分。** 取概率向量 a、r>0 及区间 [0,2] 上的概率密度 w。以趋于无穷的正数 D 归一化有限概率表上各自总数非零的计数向量（包括权为零的项）。若总数每阶降阶阶乘矩均为相应 D 幂的大 O，且非负参数的拉普拉斯变换收敛到 2rsa 的混合律（s 依 w），则各份额对 a 的绝对偏差均值趋零。

**本文对照。** 跨记录重拼坐标可能改变总数和份额分母；原表由整条计数向量的概率混合给出，没有保证换接仍是原支持中的向量，甚至可能拼出全零向量。这里的极限还要求联合拉普拉斯变换收敛，不能只由各自边际相同推得。

任务：`L-edge-public-toth-clock-variance-shares`

## Elliott–Halberstam 矩方法前沿

**代入**　·　[EhMomentFrontier.EhR4CenteredProductExpansion](original/lean/Conjectures/EhMomentFrontier/EhR4CenteredProductExpansion.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/EhMomentFrontier/EhR4CenteredProductExpansion.lean#L3)

**原命题所用部分。** 对任意三个实数 A、B、c，原式将两项中心化平方之差的平方，精确写为 A−B 与 A+B−2c 之积的平方。中心可任取，但原式本身只给平方，没有指定差值符号。

**本文对照。** 数值和中心是两个可独立选择的坐标，读数为平方偏差。本文直接保留符号展开：数值 A、B 与中心 c、d 构成的四角差恰为 2(A−B)(d−c)，故绝对值由两端跨度之积的两倍控制。

任务：`L-eh-moment-frontier-eh-r4-centered-product-expansion`

## Ember Edison的数论库

**供给**　·　[EmberEdisonNumberTheory.FrontierPanDivisorIdentity](original/lean/Conjectures/EmberEdisonNumberTheory/FrontierPanDivisorIdentity.lean#L10)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/EmberEdisonNumberTheory/FrontierPanDivisorIdentity.lean#L10)

**原命题所用部分。** 对任意自然数 K、N，Λ 的二项卷积（两正数和为 N）等于两段带负号的和：按 dk<N，把 μ(d)log(d)Λ(N−dk) 分成 k>K 和 1≤k≤K 两部分，前段先固定正 d，后段先固定 k。

**本文对照。** 对每一对截点 K 与总数 N，都能按原式拼接两段。以拼接总量为读数，改 K 的增量恰为零，故保 N 边际时均值不变。这里可交换的是截点与总数，不是让受 dk<N 约束的两个因子自由重拼。

任务：`L-ember-edison-number-theory-frontier-pan-divisor-identity`

## Erdős 问题集

**供给**　·　[Erdos.SmoothTriplesLayerProjectionIdentity](original/lean/Conjectures/Erdos/SmoothTriplesLayerProjectionIdentity.lean#L36)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Erdos/SmoothTriplesLayerProjectionIdentity.lean#L36)

**原命题所用部分。** 有限自然数对集、自然数标签、非负权 w 和实读数 c。各标签组总权 m、加权和 b。原式把加权平方和拆成组间的 b²/m 之和与组内按 b/m 中心化的加权平方残差，零权组按 Lean 除法取零。

**本文对照。** 在全矩形上取正乘积概率，依次用行、列作标签。本文由两次中心化得到残差 R=读数−行均值−列均值+总均值。独立各抽两行两列，四角差等于 R 的四角差，交叉项条件均值为零，故其均方为 4E(R²)。

任务：`L-erdos-smooth-triples-layer-projection-identity`

## Tutte 五流猜想

**边界**　·　[FiveFlow.CycleBoundaryPrefixCriterion](original/lean/Conjectures/FiveFlow/CycleBoundaryPrefixCriterion.lean#L5)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/FiveFlow/CycleBoundaryPrefixCriterion.lean#L5)

**原命题所用部分。** 在长度 k≥1 的环上给定模 5 的边界量 a，总和为零。按环顺序把每点之前的量相加，所得不同前缀值少于 5 个，当且仅当存在处处非零的环流 f 满足各点的当前流减前一流再加 a 为零。

**本文对照。** 若把每个点的边界量当独立坐标、以不同前缀值数为读数，固定其他点后最后一点已被总和确定。任何只换一个点的非平凡棱都会出界，故原判据不能直接提供全盒换法；此时删一点边际反而已确定整表。

任务：`L-five-flow-cycle-boundary-prefix-criterion`

## 高斯整数上的 Beal 方程与 Helenius 例子的唯一性

**代入**　·　[GaussianBeal.QuarticElevenNormBound](original/lean/Conjectures/GaussianBeal/QuarticElevenNormBound.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/GaussianBeal/QuarticElevenNormBound.lean#L3)

**原命题所用部分。** 自然数 T 满足 T 的十一次幂小于 2 的 194 次幂，则 T≤203739；对任意整数 u、v，只要 u²+v²≤T，两坐标的绝对值就都不超过 451。原命题给的是包围盒而非整个可行集。

**本文对照。** 在原整数圆盘上以实部 u、虚部 v 为坐标，平方范数为读数。虽然两点交叉重拼可能越出圆盘，但读数本身是两个单坐标函数之和，合法四角差为零；两边际相同就足以使期望相同，不需要把方盒当圆盘。

任务：`L-gaussian-beal-quartic-eleven-norm-bound`

## 广义拉马努金猜想

**供给**　·　[GeneralizedRamanujan.AverageCoinvariantKernel](original/lean/Conjectures/GeneralizedRamanujan/AverageCoinvariantKernel.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/GeneralizedRamanujan/AverageCoinvariantKernel.lean#L3)

**原命题所用部分。** 群 G 通过幺半群同态在线性复空间 V 上作用，K 是有限子群。对任意 v，所有 K 元作用后向量之和为零，当且仅当 v 属于所有 ρ(k)x−x 的复线性张成，k 属 K，x 遍历 V。

**本文对照。** 取非空有限全矩形的表空间，P、Q 分别平均行、列置换。零边际表差 D 满足 PD=QD=0，因而 D=(I−P)(I−Q)D。本文展开两次置换差作用在单格基上，正是四角正负交换；非全支撑未必容许这些置换。

任务：`L-generalized-ramanujan-average-coinvariant-kernel`

## 哥德巴赫猜想

**边界**　·　[Goldbach.CoprimeMassRectangle](original/lean/Conjectures/Goldbach/CoprimeMassRectangle.lean#L1719)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Goldbach/CoprimeMassRectangle.lean#L1719)

**原命题所用部分。** 两边分别有 m、n 个正整数权，等总量 P>0，权上界 p、r。若两边相等的子集和只可能同时空或同时全，则 mn≤P，且存在互素整数 n≤x≤p、m≤y≤r，使 xy≥P。这里只取原结论的非严格部分。

**本文对照。** 这不保证支撑含四角。本文取整数 t≥5，三行边际均为 t，列为 t−1,t−1,t+2，无相等非空真子和。三行取 (z,t−z,0)、(0,z−1,t+1−z)、(t−1−z,0,z+1)，整表除以 3t。1<z<t−1 时支撑同为无四角六环，首格均值却可变。

任务：`L-goldbach-coprime-mass-rectangle`

## 哥德巴赫的另一猜想

**供给**　·　[GoldbachOther.PairMoment](original/lean/Conjectures/GoldbachOther/PairMoment.lean#L92)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/GoldbachOther/PairMoment.lean#L92)

**原命题所用部分。** 令 $`R(n)`$ 计 $`1\le a\le n`$ 中使 $`n-2a^2`$ 为素数者。对自然数 $`H`$，至 $`2H^2`$ 的正奇数上 $`R(R-1)`$ 总和，等于两倍的 $`1\le a<b\le H`$ 配对和；各项数 $`3\le p\le2(H^2-b^2)`$ 中 $`p,p+2(b^2-a^2)`$ 同为素数者。

**本文对照。** 本文换元 $`n=p+2b^2`$，在同一奇数窗令 $`u_a(n)`$ 指示 $`n-2a^2`$ 为奇素数。每项正好是 $`\langle u_a,u_b\rangle`$，四角差即 $`\langle u_a-u_{a'},u_b-u_{b'}\rangle`$。只在两行标均小于两列标时四角全合法。

任务：`L-goldbach-other-pair-moment`

## 信息不等式与熵区域

**供给**　·　[InfoInequalities.Submodular](budgetlean/Conjectures/InfoInequalities/Submodular.lean#L123)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/InfoInequalities/Submodular.lean#L123)

**原命题所用部分。** 在 $`n`$ 个坐标、各有 $`k`$ 个字母的有限积上，固定非负且总和为一的质量表。$`H(S)`$ 为坐标集 $`S`$ 的边际熵，用自然对数。任意 $`S,T`$ 满足 $`H(S\cup T)+H(S\cap T)\le H(S)+H(T)`$。

**本文对照。** 本文固定左右两块不相交的坐标，各取一条子集包含链。读数为 $`H(A\cup B)`$。若 $`A\subseteq A',B\subseteq B'`$，对交叉两角应用原式，主对角之和减副对角之和非正。此处变的是观测集合，不把熵当成质量表的线性函数。

任务：`L-info-inequalities-submodular`

## Joshi abc 猜想

**供给**　·　[JoshiAbc.AdelicErrorSum](original/lean/Conjectures/JoshiAbc/AdelicErrorSum.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/JoshiAbc/AdelicErrorSum.lean#L3)

**原命题所用部分。** 对有限编号的实数组 $`w,q,r,h`$，只要逐项有 $`w_i\ge0`$ 且 $`-q_i-h_i\le r_i`$，便有 $`-\sum_i w_i q_i-\sum_i w_i h_i\le\sum_i w_i r_i`$；不需把权重归一化。

**本文对照。** 若两表之差已分解为合法盒交换，本文把系数符号吸收到盒的方向，绝对值作 $`w_i`$，有向读数差作 $`r_i`$。两类局部误差给出原式前提即可相加；要双侧界还须对 $`-r_i`$ 也有相同下界。原式本身不提供分解。

任务：`L-joshi-abc-adelic-error-sum`

## Kourovka 群论问题集

**供给**　·　[Kourovka.UniformLogClassBoundProductCard](original/lean/Conjectures/Kourovka/UniformLogClassBoundProductCard.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Kourovka/UniformLogClassBoundProductCard.lean#L3)

**原命题所用部分。** 对任意两个有限群 $`G,H`$，记 $`c`$ 为共轭类个数。原命题是 $`c(G\times H)=c(G)c(H)`$，无需两群同阶、交换或同构，也不涉及任意群扩张。

**本文对照。** 两个有限群族可自由取直积。本文得共轭类数的四角差为 $`(c(G)-c(G'))(c(H)-c(H'))`$。换读数为类数的对数则四角差恒零，因为每群至少有一个共轭类。故固定两侧边际时，对数均值不随配对改变。

任务：`L-kourovka-uniform-log-class-bound-product-card`

## 朗兰兹纲领

**供给**　·　[Langlands.TensorSpectrum](original/lean/Conjectures/Langlands/TensorSpectrum.lean#L6)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Langlands/TensorSpectrum.lean#L6)

**原命题所用部分。** 任意有限复数列 $`a,b`$ 及正整数 $`k`$，所有有序跨列配对的乘积的 $`k`$ 次幂总和，等于两列各自的 $`k`$ 次幂和之积。不要求无重根、非零或两列等长。

**本文对照。** 两侧各选一列谱，读数取乘积谱的 $`k`$ 次幂和。本文记单侧幂和为 $`s_k`$，四角差正是 $`(s_k(a)-s_k(a'))(s_k(b)-s_k(b'))`$。实读数可取其实部，绝对差由两侧幂和的直径之积控制。

任务：`L-langlands-tensor-spectrum`

## 刘济豪《函数域上的整体朗兰兹互反律与函子性》形式化

**代入**　·　[LanglandsBridges.BridgeAssembleComponentTrace](original/lean/Conjectures/LanglandsBridges/BridgeAssembleComponentTrace.lean#L5)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/LanglandsBridges/BridgeAssembleComponentTrace.lean#L5)

**原命题所用部分。** 代数闭特征零域上，闭指 Zariski 闭。$`H`$ 为一般线性群的闭子群，无非平凡的幺幂正规子群。取有限元组于 $`H`$。若其在某闭、正规、有限指数子群 $`K\le H`$ 下的同时共轭轨道闭，则该元组生成的含幺代数 $`R`$ 中，若所有 $`y\in R`$ 都使 $`\operatorname{tr}(xy)=0`$，则 $`x=0`$。

**本文对照。** 本文取复数域，读数为 $`\operatorname{Re}\operatorname{tr}(xy)`$，两侧可独立取 $`R`$ 中元素。若 $`x\ne x'`$，原结论保证某 $`y`$ 使差的迹非零，必要时以 $`iy`$ 替代。故用 $`x,x'`$ 与 $`y,0`$ 即能组成非零四角；有限候选库须含这些元素。

任务：`L-langlands-bridges-bridge-assemble-component-trace`

## 勒让德猜想

**边界**　·　[Legendre.SquareWindowMangoldtToPrimeCount](original/lean/Conjectures/Legendre/SquareWindowMangoldtToPrimeCount.lean#L4)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Legendre/SquareWindowMangoldtToPrimeCount.lean#L4)

**原命题所用部分。** 每个实数 $`c>0`$ 有门槛 $`n_0\ge3`$。对任何整数 $`n\ge n_0`$，若在 $`I_n=(n^2,n^2+2n]`$ 上的冯·曼戈尔特函数之和至少 $`c\log^2(n+1)`$，则其中的素数个数至少 $`(c/4)\log(n+1)`$。

**本文对照。** 若把窗号 $`n`$ 与窗内整数 $`m`$ 当两轴，原窗彼此不交，每个 $`m`$ 只属于一个窗。本文据此判定跨窗不能重拼成四角；不过 $`m`$ 边际已唯一确定整张联合表，任何读数的差都为零。这来自支撑结构，不是原下界无条件成立。

任务：`L-legendre-square-window-mangoldt-to-prime-count`

## 列表边染色猜想

**供给**　·　[ListEdgeColouring.SupportedRegionSwitch](original/lean/Conjectures/ListEdgeColouring/SupportedRegionSwitch.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/ListEdgeColouring/SupportedRegionSwitch.lean#L3)

**原命题所用部分。** 在有限边集 $`S`$ 中，不同边共端点即相邻。取列表含颜色 $`a`$ 或 $`b`$ 的边组成支撑。若 $`T`$ 是支撑内对相邻关系封闭的子集，逐边交换 $`T`$ 内列表的 $`a,b`$ 不改变是否有合法列表边染色。

**本文对照。** 取两个不交的闭区及一份合法染色。原证明在换列表时也交换区内实际颜色；支撑并集不变，故可独立切换两区得到四份合法配对。本文读出染为 $`a`$ 的边数，变化按区相加，四角差为零。只换染色而固定原列表未必合法。

任务：`L-list-edge-colouring-supported-region-switch`

## 刘济豪 liuxiv 论文形式化研究台

**供给**　·　[Liuxiv.AlternatingFourPfaffian](original/lean/Conjectures/Liuxiv/AlternatingFourPfaffian.lean#L52)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Liuxiv/AlternatingFourPfaffian.lean#L52)

**原命题所用部分。** 在交换环上，四阶矩阵 $`J`$ 满足对角为零且 $`J_{ij}=-J_{ji}`$，$`A`$ 为任意四阶矩阵。按三项带符号配对和定义 Pfaffian，则 $`\operatorname{pf}(A^\top JA)=\det(A)\operatorname{pf}(J)`$；不要求 $`A`$ 可逆。

**本文对照。** 取实数域，线性映射矩阵与交替型矩阵分别变化。本文读出拉回型的 Pfaffian，四角差等于行列式之差乘以原型 Pfaffian 之差。若所有 $`A`$ 行列式相同，则两份同边际配对表给出相同均值；否则可用两侧极差之积界住局部差。

任务：`L-liuxiv-alternating-four-pfaffian`

## 对数秩猜想

**代入**　·　[LogRank.SparseToRectangle](original/lean/Conjectures/LogRank/SparseToRectangle.lean#L82)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/LogRank/SparseToRectangle.lean#L82)

**原命题所用部分。** 布尔矩阵在行列集 $`R,C`$ 内有 $`B`$ 个假项。若 $`R`$ 非空，自然数 $`k,d`$ 满足 $`k`$ 不超过行数且 $`kB`$ 至多为 $`d`$ 倍行数，则可取 $`k`$ 行并删去至多 $`d`$ 列，使所得矩形全真。

**本文对照。** 本文取格值为零一读数。保留矩形 $`U\times V`$ 内所有四角差为零。在 $`R\times C`$ 上两份行、列边际同为 $`\alpha,\beta`$ 的表，其均值均落在 $`1-\alpha(R\setminus U)-\beta(C\setminus V)`$ 与 1 之间。须看被删边际质量，删列数少不等于质量小。

任务：`L-log-rank-sparse-to-rectangle`

## 孤独跑者猜想

**供给**　·　[LonelyRunner.ClosedBadArcPairOverlapFormula](original/lean/Conjectures/LonelyRunner/ClosedBadArcPairOverlapFormula.lean#L650)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/LonelyRunner/ClosedBadArcPairOverlapFormula.lean#L650)

**原命题所用部分。** 正整数 $`x<y`$，约成 $`a:b`$；记 $`r=s\bmod20,\ h(s)=r(20-r)`$。两速度在 $`(0,1)`$ 内同时距整数不超过 $`1/20`$ 的坏时长恰为 $`1/100+[h(a+b)-h(b-a)]/(400ab)`$。

**本文对照。** 取互不相交的两个正速度集作行列，每角先按速度从小到大排序，读重叠时长。由原式，四角差中常数消失；因 $`0\le h\le100`$，绝对值不超过四角各自 $`1/(4ab)`$ 之和。不同角须各自约分。

任务：`L-lonely-runner-closed-bad-arc-pair-overlap-formula`

## 数学百科未解猜想

**边界**　·　[MathEncyclopedia.BeckFialaSparseDiscrepancy](original/lean/Conjectures/MathEncyclopedia/BeckFialaSparseDiscrepancy.lean#L1234)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/MathEncyclopedia/BeckFialaSparseDiscrepancy.lean#L1234)

**原命题所用部分。** 原台列出的命题是存在绝对常数 $`C>0`$：有限点集上的有限指标集族，若每点最多出现在 $`t`$ 个集合中，则存在一个全局正负一着色，使每个集合的带符号总和绝对值均不超过 $`C\sqrt t`$。

**本文对照。** 本文取二值乘积盒，集合只取偶校验半边，读其指示。虽 $`t=1`$ 且可自由着色使集合和为零（$`d\ge2`$），盒差的符号却由各坐标强制交替，绝对值为 $`2^{d-1}`$。原命题的存在量词不控制这个指定着色。

任务：`L-math-encyclopedia-beck-fiala-sparse-discrepancy`

## MathOverflow 开放问题

**代入**　·　[Mathoverflow.HarmonicRectanglesPacking](original/lean/Conjectures/Mathoverflow/HarmonicRectanglesPacking.lean#L5)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Mathoverflow/HarmonicRectanglesPacking.lean#L5)

**原命题所用部分。** 对每个自然数 $`n`$，把单位正方形两轴分别按 $`1/(n+1),1/(n+2)`$ 缩放。原命题给出一组平移和旋转，使所得各矩形在闭单位正方形内，且两两内部不交。

**本文对照。** 固定该放置，旋钮为编号 $`n`$ 与缩放前的横、纵坐标 $`x,y`$，任取有限网格都可拼。读像点到固定点的距离平方。本文由旋转保持正交得每个 $`n`$ 下无 $`xy`$ 项，故三重交替差为零；相同删一边际必有相同期望。

任务：`L-mathoverflow-harmonic-rectangles-packing`

## 矩阵乘法的乘法次数

**供给**　·　[MatmulRank.DirectSumBilinearCertificate](original/lean/Conjectures/MatmulRank/DirectSumBilinearCertificate.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/MatmulRank/DirectSumBilinearCertificate.lean#L3)

**原命题所用部分。** 交换环上两组三指标乘法证书，三类输入指标均有可判等性，各有有限求和指标，系数和 $`\sum_q U_{qij}V_{qj'k}W_{qi'k'}`$ 等于三对指标全相等的指示。原台给出直和证书：全落同块时仍为该指示，跨块时为零。

**本文对照。** 取有限维实情形，独立变动左矩阵、右矩阵、输出测试矩阵。读直和乘积与测试矩阵的内积。本文按证书展开，八角差等于各项三个线性读数的增量之积再求和；三份增量若没有共同活跃的对角块，差恰为零。

任务：`L-matmul-rank-direct-sum-bilinear-certificate`

## 千禧年大奖难题及相关命题

**边界**　·　[Millennium.CubeCoordinateCancellation](original/lean/Conjectures/Millennium/CubeCoordinateCancellation.lean#L11)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Millennium/CubeCoordinateCancellation.lean#L11)

**原命题所用部分。** 三维实欧氏空间上处处连续可微、沿每个坐标单位平移不变的实函数，其任一坐标方向的偏导在单位立方体上的积分为零。周期性要求对每个点、每个坐标都成立。

**本文对照。** 不能把积分抵消当成角点抵消。本文取 $`g=\prod_{j=1}^3\sin(2\pi x_j)`$，读第一偏导。第一轴端值取 $`0,1/2`$，另两轴各取 $`1/4,3/4`$；盒差绝对值 $`16\pi`$，两半均匀表删一边际相同却有不同读数。

任务：`L-millennium-cube-coordinate-cancellation`

## 三个 10 阶正交拉丁方

**供给**　·　[MolsTen.ArbitraryPairMomentRectangleCertificate](original/lean/Conjectures/MolsTen/ArbitraryPairMomentRectangleCertificate.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/MolsTen/ArbitraryPairMomentRectangleCertificate.lean#L3)

**原命题所用部分。** 两个 $`n`$ 阶填表 $`A,B`$ 取 $`n`$ 种符号，只假设格子到符号对的映射单射。任意符号集 $`S,T`$ 的联合命中格数等于两集合大小之积，双补亦然；按 $`A`$ 值分组的 $`B\in T`$ 格数之任意自然数 $`e`$ 阶幂和为 $`n(\#T)^e`$，反向同理。

**本文对照。** 有限等势使每个符号对恰有一个原格，故两轴分别选两个符号即可合法换角。本文读 $`A\in S,B\in T`$ 联合指示，四角差为两个指示增量之积。允许对格重新赋权。若共同边际给两集的质量为 $`s,t`$，交概率的最大可变幅度为 $`\min(s,t,1-s,1-t)`$；两集非空且真时可选 $`s=t=1/2`$。

任务：`L-mols-ten-arbitrary-pair-moment-rectangle-certificate`

## 无三点共线

**供给**　·　[NoThreeInLine.MixedSecants](original/lean/Conjectures/NoThreeInLine/MixedSecants.lean#L12)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/NoThreeInLine/MixedSecants.lean#L12)

**原命题所用部分。** 有限整点集 $`A,U`$ 不相交、各自无三点共线时，并集无三点共线当且仅当双向混合检验都过关：从任一方取相异两点，另一方任一点均不在它们的割线上。

**本文对照。** 本文取 $`A_i=\{(0,i),(1,i)\},U_j=\{(2,j)\}`$，行列取 $`0,1,2`$。仅 $`i\ne j`$ 合法，没有完整四角。均匀循环配对 $`j=i\pm1\bmod3`$ 同行列边际，读第三点在割线上方的指示，两表期望却为 $`2/3,1/3`$。

任务：`L-no-three-in-line-mixed-secants`

## 奇完全数

**代入**　·　[OddPerfect.EulerComponentAbundancyBound](original/lean/Conjectures/OddPerfect/EulerComponentAbundancyBound.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/OddPerfect/EulerComponentAbundancyBound.lean#L3)

**原命题所用部分。** 对任意素数 $`p`$、自然数 $`a`$，只需二者都模四余一。原命题给出 $`p^a<\sum_{i=0}^a p^i\le5p^a/4`$，并不要求这些参数已经来自同一个奇完全数。

**本文对照。** 只在独立的底数、指数表上读归一几何和。本文取 $`p<p',a<a'`$，左上右下为正，四角差为 $`\sum_{i=a+1}^{a'}((p')^{-i}-p^{-i})`$，严格负且绝对值小于 $`1/20`$，因 $`p\ge5,a\ge1`$。

任务：`L-odd-perfect-euler-component-abundancy-bound`

## OEIS 开放猜想精选

**代入**　·　[Oeis.A000071](original/lean/Conjectures/Oeis/A000071.lean#L104)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Oeis/A000071.lean#L104)

**原命题所用部分。** 记 $`b(t)=F_t-1`$，$`F_t`$ 为 Fibonacci 数。任意奇自然数 $`k`$ 和正整数 $`n,m`$，原台给出 $`\gcd(b(k^n),b(k^m))=b(k^{\gcd(n,m)})`$。

**本文对照。** 固定奇数 $`k>1`$，两指数各自取自同一条有限整除链。读左侧公因数，则为 $`H(\min(n,m))`$，其中 $`H(u)=b(k^u)`$。本文取递增端点、主对角为正，四角差为 $`[H(\min(n_1,m_1))-H(\max(n_0,m_0))]_+`$；不同链上不能径取最小值。

任务：`L-oeis-a000071`

## 数学优化常数问题

**供给**　·　[OptimizationConstants.GaussianProjections](original/lean/Conjectures/OptimizationConstants/GaussianProjections.lean#L596)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/OptimizationConstants/GaussianProjections.lean#L596)

**原命题所用部分。** 实 $`n`$ 阶块组成 $`J=[[X,C],[C^T,Y]]>0`$，$`q=u^2-uv+v^2>0,p\ge7/2`$。$`L=\log\det,V=[uI,vI]J[uI,vI]^T,S=V(1,1)`$。$`L(V)\le b\cdot(L(X),L(Y),L(S))+n\log q-p[L(J)+n\log(4/3)]`$。

**本文对照。** 其中 $`b_i=2p/3+(u(u-v),v(v-u),uv)_i/q`$。取 $`n>0`$，固定正定的 $`J`$ 与 $`p`$，两投影系数独立取值且避开原点，读 $`L(V)`$。本文另由正定性得下界 $`n\log[\lambda_{\min}(J)(u^2+v^2)]`$。正角用原上界、负角减下界，反向再做一次，即夹住四角差。

任务：`L-optimization-constants-gaussian-projections`

## 经典论文开放问题

**供给**　·　[PaperProblems.HomometricFactorizationSpectrum](original/lean/Conjectures/PaperProblems/HomometricFactorizationSpectrum.lean#L1444)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/PaperProblems/HomometricFactorizationSpectrum.lean#L1444)

**原命题所用部分。** 设 M=2ⁿ。X,Y 为模 M 标准代表集的子集，同循环自相关及模 2ʳ 各类计数。若 d+e=n 且 X 含两个大小为 2ᵈ、2ᵉ 的子集 A,B，使每个余数唯一写成 a+b，而 Y 不能，则 n≥5、r+2≤n、d,e≥2；在这些 n,r 范围还存在半密度同统计例，X 适合所有上述 d,e，Y 不适合任何拆分。

**本文对照。** 用原题的唯一铺砌条件：在 A×B 上固定余数 t，读数为 a+b≡t 的指示。因仅一格命中，任一四角差只会是 0 或正负 1。同边际两表对该格的概率差至多 1/2；两行两列可选时用含它的对角与反对角各半即达。后两句为本文推演。

任务：`L-paper-problems-homometric-factorization-spectrum`

## K₆₄ 的完美 1-因子分解

**供给**　·　[PerfectFactorsSixtyFour.CommonShoreSwitchCount](original/lean/Conjectures/PerfectFactorsSixtyFour/CommonShoreSwitchCount.lean#L183)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/PerfectFactorsSixtyFour/CommonShoreSwitchCount.lean#L183)

**原命题所用部分。** 有限 X 至少两点，置换 p 定义跨岸配对 P，有限族 gⱼ 各为无不动点对合。若存在 j 使固定 P 和 gⱼ 的并图至少有三个连通分量，则任何同岸换边都失败；否则存在有效布尔标记。对任一有效标记，不同 x,y 的换边对全部 j 成功，当且仅当其左岸各位标记不同恰对应原并图不连通的 j。

**本文对照。** 把左岸换边的两个提名 x,y 当旋钮，读数为是否成功。非坏情形按原台把标记合成串 σ，分裂情形合成串 s，则成功须 x≠y 且 σ(x) 与 σ(y) 异或为 s。若四角都非对角，且两行标记串相同，两行的成功读数逐列相同，交替差为零。

任务：`L-perfect-factors-sixty-four-common-shore-switch-count`

## 平面雅可比猜想

**代入**　·　[PlanarJacobian.HankelGridNonvanishing](original/lean/Conjectures/PlanarJacobian/HankelGridNonvanishing.lean#L89)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/PlanarJacobian/HankelGridNonvanishing.lean#L89)

**原命题所用部分。** 特征零域上二元多项式 P 总次数 m≥3，D 为雅可比算子 J(P,·)。以第 i+j+1 次 D 作用于首坐标为项的 m+1 阶矩阵，其行列式 F 总次数≤B=m+1+(m+1)²(m−2)；若 F 非零，任意大小 s>B 的方格 S×S 至少有 s(s−B) 个非零点。

**本文对照。** 取实数域，把两个自变量作旋钮，读出 F。本文推得：若大小大于 B 的 S 上全部四角差为零，固定 a,b∈S 后，F(x,y)−F(x,b)−F(a,y)+F(a,b) 在 S×S 消失，逐变量插值即恒为零。故同边际有限概率表对 F 的期望相等；只用原台的次数界。

任务：`L-planar-jacobian-hankel-grid-nonvanishing`

## 通用素性证书算法优化

**边界**　·　[PrimeCertificates.Foursquareap111039581397396236726599704696](original/lean/Conjectures/PrimeCertificates/Foursquareap111039581397396236726599704696.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/PrimeCertificates/Foursquareap111039581397396236726599704696.lean#L3)

**原命题所用部分。** 已对齐的这条命题只断言：存在自然数首项 a 与公差 r，满足 r>10¹³，且 a、a+r、a+2r、a+3r 四项的平方和恰为 111039581397396236726599704696。

**本文对照。** 若只允许满足这个固定总和的 (a,r)，读数取末项 a+3r，则固定 r 后平方和随 a 严格增加，故合法 a 至多一个。仅 r 的边际已决定整张表；两份同边际表没有可调整空间。原命题给出存在性，没给出首项与公差自由重拼的权利。

任务：`L-prime-certificates-foursquareap-111039581397396236726599704696`

## 近平方素数

**供给**　·　[QuadraticPrimes.ShiftedResidueInvariance](original/lean/Conjectures/QuadraticPrimes/ShiftedResidueInvariance.lean#L5)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/QuadraticPrimes/ShiftedResidueInvariance.lean#L5)

**原命题所用部分。** 对任意自然数 m、a、b、c，若 a 与 b 除以 m 的余数相同，则 a²+1+c 和 b²+1+c 除以 m 的余数也相同。这里 c 没有依赖 a 或 b 的额外限制。

**本文对照。** 固定正模数 m，行选 a，列选偏移 c，读数为 a²+1+c 的模 m 余数。任意两行若同余，原式对每一列都成立，故该盒的四角差为零。将行限制在同一余数类时，期望只由列边际决定；不能据此把不同余数类的行也视为相同。

任务：`L-quadratic-primes-shifted-residue-invariance`

## 量子信息开放问题

**供给**　·　[QuantumProblems.SicAllDimensions](original/lean/Conjectures/QuantumProblems/SicAllDimensions.lean#L9)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/QuantumProblems/SicAllDimensions.lean#L9)

**原命题所用部分。** 原台声明：每个整数 d≥1，复 d 维欧氏空间中存在由 d² 个指标标记的单位向量族，任意两个不同指标对应向量的内积模方均为 1/(d+1)。这里只取该族的性质，不复核存在性证明。

**本文对照。** 两旋钮是两个可分别选取的指标，读数为内积模方。异指标格为 1/(d+1)，同指标格为 1。本文推得 d≥2 时，同取两指标作行列，四角差为 2d/(d+1)；对角与反对角各自均分质量，两表边际相同而期望相差 d/(d+1)，恰达读数全幅。

任务：`L-quantum-problems-sic-all-dimensions`

## 两隐藏层 ReLU 网络计算最大值所需的宽度

**代入**　·　[ReluMaxWidth.PairFaces](original/lean/Conjectures/ReluMaxWidth/PairFaces.lean#L1095)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/ReluMaxWidth/PairFaces.lean#L1095)

**原命题所用部分。** 设 n≥5，P(W,x) 为 Wᵢⱼ 加权的 max(xᵢ,xⱼ) 总和，D 为系数和。若 D(H)=1，且至多三值的 x 上，P(R,x) 加 q 个 vₖ 加权 ReLU(P(Uₖ,x)+wₖReLU(P(H,x))) 恒等于最大值，则 D(Uₖ)=0、D(Uₖ)+wₖ=0 各≥3 项；D(R)≠1 时 q≥5。

**本文对照。** 固定 x，把非负、总和为 1 的 W 当指标对 (i,j) 的概率表，读数为 max(xᵢ,xⱼ)。行列分别按两个值递增排序，本文算得四角差恰为两值区间交长的负值。因此可处理第一层加权项；不能把差额直接穿过外层 ReLU，或假定换表后网络仍精确。

任务：`L-relu-max-width-pair-faces`

## 线性有标签样本压缩猜想

**边界**　·　[SampleCompression.FixedDecodersToWeighted](original/lean/Conjectures/SampleCompression/FixedDecodersToWeighted.lean#L452)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/SampleCompression/FixedDecodersToWeighted.lean#L452)

**原命题所用部分。** 有限 X 上给定二元函数类 H。若每种样本大小都能各用同一解码器，从至多 k 个保留样本点输出与该大小的每个可实现样本的全部已知标签一致的函数，则任意有限可实现样本族及自然数权重下，存在解码器，按至多 2²⁰(k+1) 点的全部可用子样本累计成功权重，至少是样本总权重。

**本文对照。** 行是样本 S，列是保留消息 T，读数为解码输出是否符合 S 的全部已知标签。T 必须包含于 S 且大小合格，交叉重拼可能不合法；合法四角也须共用同一解码器。原台还允许同一行多次计功，其加权总量并非固定消息边际下的成功概率。

任务：`L-sample-compression-fixed-decoders-to-weighted`

## Sierksma Tverberg 分割计数猜想

**边界**　·　[SierksmaTverberg.FourDimElevenThreeParts](original/lean/Conjectures/SierksmaTverberg/FourDimElevenThreeParts.lean#L14)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/SierksmaTverberg/FourDimElevenThreeParts.lean#L14)

**原命题所用部分。** 任给 11 个带指标的四维实点，把指标分为三个非空、两两不交且覆盖全部指标的无序块，并要求三块对应点集的凸包有公共点。原台断言这类不同分割至少有 16 个，不要求点彼此不同。

**本文对照。** 按每块最小指标排序，取三块为坐标，读数可取最大块的大小。任意保留两块后，第三块只能是它们并集的补集；故任一删块边际都唯一决定分割的概率表。至少 16 个分割不意味着可独立更换其中一块，更不保证能拼成完整三维盒。

任务：`L-sierksma-tverberg-four-dim-eleven-three-parts`

## 斯坦纳5元系(4,5,21)存在吗？

**供给**　·　[SteinerFourFiveTwentyOne.ArbitraryUniverseDegreeMomentCertificate](original/lean/Conjectures/SteinerFourFiveTwentyOne/ArbitraryUniverseDegreeMomentCertificate.lean#L5)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/SteinerFourFiveTwentyOne/ArbitraryUniverseDegreeMomentCertificate.lean#L5)

**原命题所用部分。** 在 $`t`$ 点上的五元块族 $`P`$ 中，异块交至多三点。原定理的二阶矩项给出：各点出现次数平方之和等于全部有序块对（含同块）的交数之和，后者至多 $`5m+3m(m-1)`$，$`m`$ 为块数。

**本文对照。** 固定块族，分别取 $`B,C\in P`$，读交数。本文把它写为两个指示向量的内积，四角差就是两组向量差的内积。四角均为异块配对时绝对值至多 6；若允许同块则一般只能用 10，不能把异块界套到对角。

任务：`L-steiner-four-five-twenty-one-arbitrary-universe-degree-moment-certificate`

## 孙智伟二十四猜想（OEIS A281976）

**边界**　·　[SunTwentyFour.ManyShortHeadsWithPrescribedRoot](original/lean/Conjectures/SunTwentyFour/ManyShortHeadsWithPrescribedRoot.lean#L4)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/SunTwentyFour/ManyShortHeadsWithPrescribedRoot.lean#L4)

**原命题所用部分。** 若 $`n\equiv1\pmod4`$ 或 $`n\equiv8\pmod{16}`$ 则 $`a=2`$，否则为 1。对整数 $`A\ge1`$、充分大 $`D`$，除 $`O_{A,D}(X/\log^A X)`$ 个例外，$`3\le n\le X`$ 且 $`16\nmid n`$ 时至少有 $`(\log n)^{D-A-6}`$ 个短头。

**本文对照。** 短头 $`1\le t\le n`$ 满足 $`y=t(a+6t)\le(\log n)^{2D}`$，且存在自然数 $`z\le w`$ 使 $`a^4+y^2+z^2+w^2=n`$。固定 $`n`$ 后，因 $`y`$ 严增，每个可行的 $`(z,w)`$ 只配一个 $`t`$。把余项对视为一轴，其边际便决定整表，短头多不提供非退化换角。

任务：`L-sun-twenty-four-many-short-heads-with-prescribed-root`

## 自引力物质的最稳形状（Thomas–Fermi–Choquard）

**供给**　·　[Tfc.V2F3](original/lean/Conjectures/Tfc/V2F3.lean#L379)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Tfc/V2F3.lean#L379)

**原命题所用部分。** 原定理的弦长分项：令 $`v(x)=(1+\lVert x\rVert^2/100)^{-1}`$，$`S(x)=(v(x)x/5,2v(x)-1)`$。对任意三维实向量 $`x,y`$，球面弦长平方为 $`v(x)v(y)\lVert x-y\rVert^2/25`$；此项不依赖积分部分对函数的假设。

**本文对照。** 本文取有限点表、排除 $`x=y`$，读球面弦长平方与原距离平方之比的对数。它等于 $`\log v(x)+\log v(y)-\log25`$，四角差为零，且直接按边际求和便知两表同读数，即使删去对角使支撑不完整。

任务：`L-tfc-v2-f3`

## PCC/AH 猜想及单点零点分析问题

**代入**　·　[TriangleLogSaving.A01a](original/lean/Conjectures/TriangleLogSaving/A01a.lean#L4)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/TriangleLogSaving/A01a.lean#L4)

**原命题所用部分。** 任意实序列 $`z`$ 及自然数 $`n`$，在正整数三角形 $`a+b\le n`$ 上求和 $`z(a)z(b)`$，等于把 $`\sum_{a=1}^{k-1}z(a)z(k-a)`$ 从 $`k=1`$ 累加到 $`n`$。原式只重排求和，未假定坐标独立。

**本文对照。** 本文取 $`n\ge2`$。每个合法点与锚 $`(1,1)`$ 都补得出另外两角，故同边际概率表的乘积读数差精确等于各点表差加权的 $`(z(a)-z(1))(z(b)-z(1))`$ 之和。这里靠共同锚，不是把三角形当成全积。

任务：`L-triangle-log-saving-a01a`

## 三一致超图的图兰问题

**供给**　·　[TuranHypergraphs.BlowupDensityLifting](original/lean/Conjectures/TuranHypergraphs/BlowupDensityLifting.lean#L171)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/TuranHypergraphs/BlowupDensityLifting.lean#L171)

**原命题所用部分。** 原定理的首项：固定 $`r\ge4`$，$`N`$ 点上任一三一致超图 $`F`$ 若不含完整的 $`r`$ 点三图，则对每个正整数 $`t`$，存在 $`Nt`$ 点同样禁形的三图，边数为原边数的 $`t^3`$ 倍。

**本文对照。** 以原图 $`F`$ 与放大倍数 $`t`$ 为两个旋钮，读放大后的边数。每种交叉配对都有满足原式的见证，不要求见证唯一。本文四角差为原图边数差乘以两个倍数的立方差；限制倍数后即可由两项极差相乘给界。

任务：`L-turan-hypergraphs-blowup-density-lifting`

## 孪生素数猜想

**供给**　·　[TwinPrimes.BilinearRegroupingWithHalfIntegerProductCut](original/lean/Conjectures/TwinPrimes/BilinearRegroupingWithHalfIntegerProductCut.lean#L35)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/TwinPrimes/BilinearRegroupingWithHalfIntegerProductCut.lean#L35)

**原命题所用部分。** 原式取附加筛选恒真。两列有限自然数 $`u_i,v_j`$，$`b>0`$ 整除每个 $`u_i`$，阈值 $`Y\ge0`$。实权双和的项 $`a_ic_jg(u_i v_j)`$ 按 $`u,v`$ 值分别合并权重，切口 $`u_iv_j/b>Y`$ 可改为 $`u_iv_j>\lfloor bY\rfloor+1/2`$。

**本文对照。** 本文只用这个普通求和恒等式的切口，取 $`g=1`$，在完整指标对上读是否越界。按 $`u_i`$ 排序，命中列集逐行嵌套，故两行之差同号且仅取零或单位值，任意四角差绝对值至多 1。任意附加筛选可能破坏嵌套。

任务：`L-twin-primes-bilinear-regrouping-with-half-integer-product-cut`

## Vizing 图支配数猜想

**代入**　·　[Vizing.PackingColumnNeighborhoodCounts](original/lean/Conjectures/Vizing/PackingColumnNeighborhoodCounts.lean#L6)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Vizing/PackingColumnNeighborhoodCounts.lean#L6)

**原命题所用部分。** 对有限简单图 $`G,H`$，令 $`P`$ 是 $`G`$ 中闭邻域两两不交的点集，$`D`$ 支配笛卡尔积图，$`h`$ 为 $`H`$ 的最小支配数，另取 H 中闭邻域两两不交的点集的最大大小。原式第一界：$`D`$ 中首坐标落在 $`P`$ 或邻接 $`P`$ 的点数至少是 $`h`$ 乘 $`P`$ 的大小。

**本文对照。** 固定两图，$`P,D`$ 可独立替换；读上述点数。记两集合大小为 $`p,d`$，则读数夹在 $`hp`$ 和 $`d`$ 之间。本文对四角分正负各两项，得绝对差至多 $`d_0+d_1-h(p_0+p_1)`$；同边际两表的均值差也至多 $`\mathbb E d-h\mathbb E p`$。

任务：`L-vizing-packing-column-neighborhood-counts`

## Written on the Wall II 图论猜想

**代入**　·　[WrittenOnTheWall.EvenDistanceOscillation](original/lean/Conjectures/WrittenOnTheWall/EvenDistanceOscillation.lean#L4)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/WrittenOnTheWall/EvenDistanceOscillation.lean#L4)

**原命题所用部分。** 有限连通简单图至少有两个顶点，令 $`L`$ 为生成树叶数最大值，$`E(v)`$ 为到 $`v`$ 距离是偶数的顶点个数（含自身）。原定理给出任意有序顶点对都满足 $`1+E(v)\le L+E(w)`$。

**本文对照。** 本文用顶点对 $`(v,w)`$ 的偶距离计数差平方衡量配对离散程度。四角差是两方向计数增量之积的负二倍；交换顶点再用原界，每个增量绝对值至多 $`L-1`$，故四角差绝对值至多 $`2(L-1)^2`$。

任务：`L-written-on-the-wall-even-distance-oscillation`

## 零错误容量与覆盖码

**供给**　·　[ZeroErrorCodes.ProductConstruction](original/lean/Conjectures/ZeroErrorCodes/ProductConstruction.lean#L3)　·　[固定源文](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/ZeroErrorCodes/ProductConstruction.lean#L3)

**原命题所用部分。** 固定循环字母表大小 $`m`$、码长 $`a,b`$。每个码集内任意两个不同码字均有一位既不相等也不循环相邻。原定理说，任取这样的两码集 $`S,T`$，均存在长度 $`a+b`$、具同一性质的码集，码字数是两码字数之积。

**本文对照。** 把两个输入码集当可分别选取的坐标，读原定理所保的输出规模。任一交叉组合都合法，本文四角差正好等于两边码字数增量的乘积。若两输入都非空，改读规模的对数则四角差为零，同边际各表的平均对数规模相等。

任务：`L-zero-error-codes-product-construction`
