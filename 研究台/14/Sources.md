# 从原命题到这张表：哪些步骤已有，哪些条件变了？

[总论](README.md) · [核验范围](Checks.md) · [上辑出处](../13/Sources.md) · [原台任务与文件摘要](../12/evidence.json)

能把几份分表拼成一张表，不代表能拼成**同一张最优表**；能用实概率拼出它，也不代表有指定长度的等权样本能实现。下面按这些区别追溯所用工具。原台链接固定在 [f6a71f16](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures)，指向具体 Lean 声明。原命题、这里的代入和各篇另证的结果分开说；文献对照不构成优先权声明。

## 三盏灯的命中次数：原台有什么，另证了什么？

看见亮灯集合 $`S`$，答案 $`i`$ 在这一格有质量 $`x_{Si}`$，只准猜一次最多能拿到 $`\max_i x_{Si}`$。这里用的是样本内的计数定义，不是假设一个分类器能在新数据上保持这个成绩。对一组非负数按降序排成 $`q_1,\ldots,q_l`$，

```math
 \sum_i q_i-\max_i q_i=\sum_{i>1}q_i
 \ \le\ \sum_{i<h}\min(q_i,q_h)=\sum_{i>1}(i-1)q_i .
```

这是把多类损失转成成对重叠量的一步，通常不是等号。

[斯坦纳区组台的度矩证书](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/SteinerFourFiveTwentyOne/ArbitraryUniverseDegreeMomentCertificate.lean#L5)对每块五点、两不同块至多交三点的集合族，将 $`\sum_x\deg(x)^2`$ 改按**有序块对**计为 $`\sum_{B,D}|B\cap D|`$。这里借的是换计数顺序，不套它的区组界。在[总论式 (1)](README.md)中先固定一盏灯 $`h`$，在每个多亮格里单独处理标号 $`h`$ 的质量，再把同亮的一对 $`i,j\ne h`$ 改按**无序灯对**汇总。由分表定义，

```math
 \sum_{S\supseteq\{i,j\}}\min(x_{Si},x_{Sj})
 \le\min(b_{ij},b_{ji}).
```

再用每个答案下平均亮一盏的假设，把 $`h`$ 在多亮格上的那笔损失交给全灭格抵消，才有最大加权度这项修正。原计数恒等式并不要求、也不保证灯之间独立。

## 1. 先分清固定的是哪张表

给定答案 $`X`$ 与每份资料 $`C_j`$ 的联合律 $`B_j`$，答案边际同为 $`p`$。用 $`C`$ 表示全部资料，$`R`$ 表示一份兼容的拼法。固定分表时

```math
 M=\max_R H_R(X\mid C),\qquad
 H(p)-M=\min_R I_R(X;C).
```

右边在两份资料时就是 Bertschinger 等人[引理 4](https://www.mdpi.com/1099-4300/16/4/2161)中的优化。任意有限份时，Kolchinsky [式 (28)、(31) 及附录 G](https://www.mdpi.com/1099-4300/24/3/403)已证明它等于 Blackwell 并信息：在能分别模拟各份资料的共同实验中，使关于答案的互信息最低。这里最大化的是**条件熵**，不是联合熵；也不另加资料独立的要求。

可以从两个原台直接核对这条链上的一次比较。记 $`C_{-j}`$ 为其余资料，$`X`$ 暂取二值，$`T=\Pr_R(X=1\mid C)`$，$`T_j=\Pr_R(X=1\mid C_j)`$。

* [信息不等式台的次模性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/InfoInequalities/Submodular.lean#L123)对**同一**有限质量表的两组坐标成立。将不同大小的字母表补零，取 $`(X,C_j)`$ 与 $`(C_j,C_{-j})`$，四角余量就是 $`H(X\mid C_j)-H_R(X\mid C)=I_R(X;C_{-j}\mid C_j)`$。
* [Erdős 台的分层平方恒等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Erdos/SmoothTriplesLayerProjectionIdentity.lean#L36)要求非负权、实读数和分组标签。将正质量格编码成有限自然数对，以 $`R_C(c)`$ 加权，读 $`T`$，按 $`c_j`$ 分组。组均值是 $`T_j`$，故 $`\mathbb E(T-T_j)^2=\mathbb E T^2-\mathbb E T_j^2`$。

将条件互信息写成逐格相对熵，用自然对数下的 Pinsker 不等式，再用 $`x^2=2\int_0^1(x-s)_+\,ds`$（$`0\le x\le1`$），就得到一条便于复核的单轴界。令 $`S_j(s)=\mathbb E(T_j-s)_+`$，则

```math
 H(X\mid C_j)-M\ \ge\
 4\int_0^1\left(\max_\ell S_\ell(s)-S_j(s)\right)\,ds .
```

因为每个拼法都有 $`\mathbb E(T-s)_+\ge S_\ell(s)`$，最后才取最优拼法。这个推导只给下界，还没证明能在每个 $`s`$ 同时达到包络。做到这一点后，[二元篇 §2](Binary.md)的积分恒等式还能把右端的常数 $`4`$ 换成积分内的精确权 $`1/[s(1-s)]`$，两端取可积的极限。

## 2. 二元格是公知结果，不能直接推到多类

当**答案只有两类**时，后验是一条线上的概率变量。各后验律均值相同，凸序的最小共同上界对应 $`S_*(s)=\max_j S_j(s)`$。这条格公式与鞅耦合的依据可核对 Gerhold、Gülüm [定理 2.2、命题 2.3](https://arxiv.org/pdf/1512.06640#page=3)及[第 5 页的格公式](https://arxiv.org/pdf/1512.06640#page=5)。实验的表述见 Bertschinger、Rauh [命题 16](https://arxiv.org/pdf/1401.3146#page=8)。二元指状态数，不是字段数或字段的取值数。

**兼容拼法能实现这个上界**也有直接先例。de Oliveira、Ishii、Lin 的[引理 1–2、推论 1](https://academic.oup.com/restud/advance-article/doi/10.1093/restud/rdag117/8964908)及[附录 A.1](https://arxiv.org/pdf/2106.00088#page=35)说明：给定任何共同上界实验，拿到它的信号后，分别独立地用各自的转移规则生成各字段，就得到被该实验支配的兼容联合实验。若从最小共同上界出发，反向支配也成立。因此二元时同一拼法可对所有决策问题同时最坏。这里的独立性是**给定上界信号后**的，不是给定 $`X`$ 后的，也不是经验表各列独立。

[二元篇](Binary.md)进一步问哪些格能同时出现、整表是否唯一、指定表长能否取等。答案有三类以上时，Blackwell 序[一般不成格](https://arxiv.org/pdf/1401.3146#page=9)，不等于每组分表都没有最小共同上界。[通用拼法篇](Universal.md)的全正判据多问了一步：在 $`n\ge3`$ 且**每一张分表每项皆正**时，有通用表当且仅当某一份资料能单独模拟其余每一份。这不是要求联合表全正。[选择性擦除篇](Erasure.md)则允许部分读数直接确定答案；保留同一个最坏实验，比让剩余分表仍有自己的最坏实验更强。

两轴时最优表在共同正质量格上后验相同，见 Rauh、Schünemann、Jost [引理 3.4–3.5](https://www.kybernetika.cz/content/2021/3/383/paper.pdf#page=8)；其[注 3.2](https://www.kybernetika.cz/content/2021/3/383/paper.pdf#page=7)的秩一检验来自内部可以双向变化的四角，不能忽略支撑直接用于边界。

[四面体读数](Readout.md)从[量子信息台的等角条件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/QuantumProblems/SicAllDimensions.lean#L9)只取 $`d=2`$：四态两两重叠为 $`1/3`$。[第十二辑的显式投影](../12/Quantum.md)给出 $`\operatorname{tr}(\Pi(s)\Pi(t))=(1+s\cdot t)/2`$，在正四面体上直接核实；二维构造也见 Renes 等人的[原文第 5 页](https://arxiv.org/pdf/quant-ph/0310075#page=5)。本辑固定的是各测量结果与各字段的分表。要让同一拼法实现几个目标，整列测量概率须来自**同一份**四态混合；不是对同一个样品同时测量，也不需任意维存在性。

## 3. 从二选一到全序：多出来的是哪个读数？

记 $`m`$ 为逐对二选一的最少必错质量之和，$`m_p`$ 为仅凭先验比较的对应量。取 $`0<m<m_p`$。[上辑分工篇 §6](../13/PairOracle.md)固定逐对最优规则，按各标号败场数放入参考概率，余量给一个空标号。对**任意兼容拼法**都有

```math
 F_p(m)-H_R(X\mid C)=D(R\Vert R_C v).
```

左边不是 $`M-H_R(X\mid C)`$，除非这组分表容许 $`M=F_p(m)`$。[修复篇](Recovery.md)先分胜负类型，再拆回原字段。固定线性系统的距离由残差控制属于 [Hoffman 误差界](https://nvlpubs.nist.gov/nistpubs/jres/049/4/V49.N04.A05.pdf#page=1)；当轴数与读数个数可变，直接对原大表套这个定理并不能给出所需的一致常数。

看一个可手算的接口。[正交拉丁方台的矩形计数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/MolsTen/ArbitraryPairMomentRectangleCertificate.lean#L3)只需 $`n^2`$ 个格到两个 $`n`$ 值读数的映射单射，即得集合 $`S,T`$ 的联合命中数为 $`|S||T|`$。对均匀排列的两个不同标号 $`a,b`$，先在位置方格上取两个坐标作读数，**再扣去同位置的对角**。其余每对位置恰有 $`(n-2)!`$ 个排列原像，故

```math
 \Pr(k_a\in S,k_b\in T)=
 \frac{|S||T|-|S\cap T|}{n(n-1)} .
```

名次从零算，给定 $`a`$ 在 $`b`$ 前，$`a`$ 占第 $`k`$ 位的权重为 $`2(n-1-k)/[n(n-1)]`$。按名次律 $`w`$ 抽答案，若 $`\sum k w_k=m`$，双方的条件命中率正是 $`2(n-1-m)/[n(n-1)]`$ 与 $`2m/[n(n-1)]`$。每名旁观者的条件命中率仍为 $`1/n`$，因为交换 $`a,b`$ 不动它的位置。所以 $`m`$ 有理即可给出有理分表，**不用**假设 $`w`$ 有理。这是[上辑三类构造 §5](../13/Empirical.md)到[一般标号数](Precision.md)的连接。

普通胜率是线性排序多面体的坐标，见 Grötschel、Jünger、Reinelt [第 59 页](https://www.zib.de/userpage/groetschel/pubnew/paper/groetscheljuengerreinelt1985c.pdf#page=17)。只看若干标号的相对次序，已有 Sibony、Clémençon、Jakubowicz 的[子集边际分解，定理 2–3](https://proceedings.mlr.press/v37/sibony15.pdf#page=4)。设 $`n>t>2`$。若 $`n`$ 个标号的排列多重集还使每条由 $`t`$ 个不同标号组成的子序列都按指定顺序出现同样的 $`\lambda>1`$ 次，Gentle、Wanless [定理 2.2](https://arxiv.org/pdf/2202.01960#page=3)给出了低于 $`t`$ 阶的单符号位置矩限制。[次序篇](Orders.md)的分表却记录 $`\mathbb E[s_{ab}w_{k_i}]`$：一次胜负的符号乘上某个标号的**绝对名次权**。对 $`i`$ 求和才退回普通胜负。这里既不假定相对次序均匀，也不能从分表有理推出排列律有理；[比较分工篇](Matchings.md)中这两种有理性会给出不同限制。

### 分母必须来自同一张表

单轴、先验自选的截断几何熵界见 Béguinot、Rioul [定理 1](https://perso.telecom-paristech.fr/rioul/publis/202401beguinotrioul.pdf#page=2)。[表长上限篇](Precision.md)另须先证明：固定有理分表、$`0<m<m_p`$ 时，令 $`z`$ 为各段共用的几何公比，名次概率的有理张成空间恰为 $`\mathbb Q(z)`$。次数 $`d\ge2`$ 时，以 $`1`$ 和另 $`d-1`$ 个名次概率为基，共分母逼近用的是 [Perron 的经典结果](https://link.springer.com/article/10.1007/BF01464229)（数域基口径见 [Haynes、Roeder 第 6 页](https://arxiv.org/pdf/2006.06157#page=6)），本辑给出所需证明。

把逼近误差平方转成熵差，还要每个好格里有全部名次、所有分表保持精确且实拼法能取等。于是「至多 $`N`$ 条」时得到 $`N^{-2-2/(d-1)}`$。这并非指定分母的结论。[恰好 $`N`$ 条](Fibres.md)先要区分分表次数为整数，和取等支撑内存在有符号整数解；二者都不直接等于该支撑内有非负取等表。

[分表预算篇](Reports.md)则允许在给定 $`p,m`$ 下选择分表，只限制它们的共同分母，真实联合表可用实概率。它只需同时逼近分表强制的读数，未必是一整组数域基。当 $`1`$ 和这些读数张成的有理空间维数是 $`k+1`$、$`k\ge1`$ 时，一般依据 Schmidt 的[同时逼近定理](https://archive.ymsc.tsinghua.edu.cn/pacm_paperurl/20170108203220517747099)得到分表预算下的熵差 $`N^{-2-2/k+o(1)}`$；指数里的小量并非上下常数。[两长度反演](EqualBlocks.md)另证不同非平凡块长的两条名次均值能用有理运算读回公比，因而在无理公比下，每块都给出有理名次均值就会迫使非单点块等长。

还要防止从边际的算术性质误推可用的交换。[哥德巴赫台的整数质量矩形命题](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Goldbach/CoprimeMassRectangle.lean#L1719)要求两列正整数权等总量，且等和子集只能同时为空或同时为全体。它给出两列长度之积不超过总量，**不保证支撑里有四角**。[第十二辑的六环例](../12/Sources.md)取行和 $`t,t,t`$，列和 $`t-1,t-1,t+2`$，整数 $`t\ge5`$，符合此前提。删去每行每列各一个格，余下六环仍能交替加减，同边际不等于改动可以拆成支撑内的矩形交换。

## 4. 保住哪些边际，在哪些格里移动？

[广义拉马努金台的群平均核](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/GeneralizedRamanujan/AverageCoinvariantKernel.lean#L3)说，有限子群作用在复向量空间上，轨道和为零当且仅当向量由 $`\rho(g)v-v`$ 张成。对全积表逐槽平均，若每槽和均为零，逐槽施加「恒等减平均」不变；在单格基上展开就是各槽两个点之差的乘积。要求取值互不相同后，单槽换点却可能制造重复。[盒差篇](HarmonicArrays.md)要处理的正是这个限制。棋盘复形的顶维循环已有 Shareshian、Wachs [定理 6.3 与推论 6.5](https://www.math.miami.edu/~wachs/papers/torsion.pdf#page=37)的基与生成结论。

另一个对照是完整 Hamming 图。把 $`d`$ 槽谐阵在重复处补零，仍然每条线和为零，故各槽邻点和均为原值的负数，合起来是特征值 $`-d`$。对 $`N\ge4`$ 个标号，Valyuzhenich、Vorob’ev [定理 3](https://arxiv.org/pdf/1807.09139#page=13)取 $`i=j=d`$ 已给出总支撑至少 $`2^d`$。当 $`N\ge2d`$，各槽可各占两个专用符号，这个界可达；$`d<N<2d`$ 时，完整图的结论并不给出禁重复后的准确最小值。

[上辑支撑篇](../13/Faces.md)在正位置上用格质量作变量，既保每格总量，又保指定的单轴分组。把不同轴上的实数先放进有理张量积、最后才相乘，才看得见普通实数相乘会掩盖的相容性条件。乘法核 $`I`$ 的 $`I/I^2`$ 是标准的 [Kähler 微分模](https://stacks.math.columbia.edu/tag/00RW)，对应导子靠[泛性质](https://stacks.math.columbia.edu/tag/00RO)；交换两个因子只改变这里的微分符号约定。[同步提升](Lift.md)还要让多组投影来自同一个张量。

当每条粗轴都是常量，要求任意 $`k`$ 条轴合看时仍看不出答案，Kopp、Wiltshire-Gordon [定理 30](https://arxiv.org/pdf/1009.4188#page=16)已有有限源分类。写 $`r`$ 为总轴数，$`1\le k<r`$：$`r\le2k`$ 时能实现的恰是有理概率，$`r>2k`$ 时恰是代数概率。**半数这个分界本身已有先例。**

本辑要保住每个粗格的答案律，以及任意 $`k`$ 条细轴的后验等于相应粗后验。后者可以随读数改变。若每格各答案都为正，$`r>2k`$ 时[固定 $`k-1`$ 轴的一阶条件](Lift.md)就够；$`r=2k`$ 时还要核对[互补两半的张量](BoundaryLift.md)，[对半余式篇](Skyline.md)说明无需再加高阶条件。若有禁格，把常量结论逐格套用不能保证各组轴同时成立。此时保两轴的[三四轴条件](PairSmall.md)与[五轴起的条件](PairLift.md)分别处理；[代数轴](AlgebraicAxes.md)和[任意支撑上的有限阶判据](JetsOfTables.md)再分开利用字段概率的代数性质与允许位置。这里的有限阶指形式关系，不是用近似小数判定是否精确相等。

[辅助字段篇](Auxiliary.md)改变了一个量词：可以再添粗值恒定、细值也能被读者看见的独立字段，**合计仍只许读至多 $`k`$ 个字段**。设原有 $`n`$ 个字段，格权 $`A_c`$，格律 $`W_c`$ 可含零。对每个 $`|S|\le k-1`$ 的原字段组及每个粗值 $`b`$，要求 $`\sum_{c_S=b} A_c\,\partial W_c=0`$，其中 $`\partial`$ 遍历原始数据所生成实子域上、在 $`\mathbb Q`$ 上为零的实值导子，式中不对格权求导。若不满足，添多少都无用；满足时，准许细分原轴则添 $`m\ge k`$ 条且 $`n+m\ge2k+1`$ 就够，原轴一律不动则添 $`2k+1`$ 条就够。后者是统一最小保证，不等于每张具体表都需要这么多。

## 5. 一位不见就相同，全部看见却有差别

[人工智能基础台的坐标能量](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/AiFoundations/FourierCoordinateEnergy.lean#L10)对均匀布尔立方体上取值为 $`\pm1`$ 的函数，把翻转一位的影响写成含该位的 Walsh 系数平方和。[格频问题](../13/kappa/Guide.md)中，删任一位（包括二元答案位）并对该位求和后两表相同，故次数差沿每条棱反号。非零时除以共同绝对值，恰得这样的符号函数。每位影响都是一，而全部谱能量只有一，故只能剩含全部位的字符。这里均匀的是**用来展开的格点**，不是表里的样本频率。

再按输入奇偶性换列，[第三辑 §1](../03/compact/README.md)把第 $`j`$ 阶格频幂和之差写成 $`(u+1)^j-u^j`$ 的两列差，次数降一；[有限消元](../03/compact/Low.md)允许严格反例清分母回到整数表。允许输入位数与共同步长增长、不加同熵条件，才是[上辑精确取整线](../13/kappa/Gluing.md)与[首修正及连续阶梯差](../13/kappa/Sign.md)的口径。**只在整数半径读数**不等于把共同步长固定为一。

[整数半径篇](IntegerRadii.md)在 $`\kappa^{-2}`$ 无理时用到二次相位的 [Weyl 等分布](https://link.springer.com/article/10.1007/BF01475864)，并在正文证明对长段起点一致的版本；有理时须另算周期与端点。[首位移篇](Shift.md)直接约束原曲线的位移 $`-2A'(0)/\kappa`$，不以 $`\kappa^{-2}`$ 的算术性质为前提。

[整数分辨率](Resolution.md)固定无理频率，改变的是首位移。不能直接套用给定测度下**几乎处处频率**的逼近结论，参看 [Kristensen、Persson](https://arxiv.org/abs/2309.02893)。[有误差的观测窗](Windows.md)讨论的是解析函数类上的一致恢复，[逆谱篇](Inverse.md)的输入则是精确系数。泛型局部可识别，不是断言实际临界谱已经由有限次有误差的观测唯一恢复。

## 6. 哪些是本辑的 Lean 入口？

原台声明与本辑的形式化是两层证据。以下三处各有独立的前提和结论，不能由其中一处推称整辑都已形式化。

* [分表剥离](peellean/README.md)：核对上辑分工篇 §6–7 的两条下界、差量恒等式和下界取等条件，不以字段相互独立为前提。
* [三场胜负](orderlean/README.md)：三标号、有理分表、$`0<m<1`$、$`1+6m-3m^2`$ 不是有理平方，且真实条件熵碰到几何上界时，锁住的是三场胜负与答案的联合律，不是原字段的全部取值。
* [整数相位](radiuslean/README.md)：以逆跳点的展开为输入，处理显式相位与有理分支计数；不包括产生 $`\kappa`$ 的整条解析证明，也不包括无理相位的等分布。
