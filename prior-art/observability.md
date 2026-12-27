# 观测设计：能认出来、测得准、该测哪几条边？

[回到查新总表](README.md) · [相位扫描](../kempe/cognates/transfer.md) · [网络观测](../kempe/observability/README.md)

一张相位表可以扫很多次；一条先验是另给的精确线性信息，不计入测量预算。以下把**能否辨认、最坏响应有多大、哪种预算能取等**分开核对。总预算为 1，允许某项不测。响应指单位扰动产生的最小加权均方根读数，不是仪器的实测精度。

<a name="o01"></a>

## O01 · 两张相位表能读出任意多路的复相关吗？

**部分重合** · [单探测器模型与两表方案，§§1–3](../kempe/cognates/transfer.md)

[Hyland、Follin、Bunn，§2 式 (1)–(8)](https://arxiv.org/pdf/0808.2403#page=2)已有总功率和通道相位差读出。[Czerwiński，定理 4](https://arxiv.org/pdf/2001.08167#page=7)更接近：各对退相干率互异时，两个固定观测量各测 $`\binom n2+1`$ 个时刻，就能恢复所有非对角元。按扫描曲线分离各对、再解实虚部，这个思路已有。

后者用指数衰减与一般厄米观测量。仓库要求各路**功率**随同一旋钮线性变化，场幅开平方，每条边的相位都来自两个通道之差。对角功率已知、斜率互异时两表足够，仍需至少 $`n(n-1)`$ 个标量读数。四路例中两表共用六个对称位置会失败，只改一个位置就能满秩。

<a name="o02"></a>

## O02 · 几路共用同一斜率，最少要几张表？

**部分重合** · [斜率分组与同时可达性，§2](https://github.com/YueNing0327/math-archaeology/blob/ac02f7569b1d1a807c3309a9e322d4dfc8e819ef/kempe/cognates/transfer.md?plain=1#L35)

各斜率类有 $`n_g`$ 路，令 $`d_g=n_g(n_g-1)`$。连续相位下的最少表数是（空最大值取零）

```math
T_*=\max\left\{\max_{g<h}2n_gn_h,\ \max_g d_g,\ \frac12\sum_g d_g\right\}.
```

类间每对斜率只给一个标量位置。类内项只占常数和一次项两行：把第 $`g`$ 类写成 $`d_g`$ 份平行向量 $`(1,b_g)`$，[Edmonds，定理 1](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf#page=3)的独立集划分条件恰为单类不超过 $`T`$、合计不超过 $`2T`$。

但分得下，不代表能用同一组通道相位实现。仓库还要在相位比组成的行列式中找出不会抵消的单项式，保证各块同时满秩。未见上述划分定理直接给出这一步。

<a name="o03"></a>

## O03 · 中心取样的二次相位表

**直接对应** · [稳定测量的上界构造，§4](https://github.com/YueNing0327/math-archaeology/blob/ac02f7569b1d1a807c3309a9e322d4dfc8e819ef/kempe/cognates/transfer.md?plain=1#L134)

[Iosue 等，定理 2.7、式 (6)](https://arxiv.org/pdf/2311.13479#page=5)已经逐项写出 $`\phi_i=2\pi(ui+vi^2)/p`$ 的相位表，质数维另见[式 (29)](https://arxiv.org/pdf/2311.13479#page=14)。二阶设计使不同有向边的相位比正交，拆成实、虚列，均方各为 $`1/2`$。这不只是同用了傅里叶变换。

由该文[定理 4.4](https://arxiv.org/pdf/2311.13479#page=13)和[质数幂维的完全互无偏基](https://arxiv.org/pdf/quant-ph/0103162#page=16)，16 路还可用 256 张等权表达到相同响应 $`1/\sqrt2`$。仓库的 289 张是可行例，两者都不宣称最少。

<a name="o04"></a>

## O04 · 任意加测，能否把稳定所需的表数降到平方量级以下？

**可推得（固定门槛的量级）** · [公共近似与任意布点上界，§4](https://github.com/YueNing0327/math-archaeology/blob/ac02f7569b1d1a807c3309a9e322d4dfc8e819ef/kempe/cognates/transfer.md?plain=1#L105)

[Martinsson–Tropp，§20.1 式 (20.2)](https://arxiv.org/pdf/2002.01387#page=94)用分离近似压低矩阵秩。这里若所有通道对的根式都在同一 $`k`$ 维空间内逼近到误差 $`\epsilon`$，则 $`T`$ 张表的近似矩阵秩至多 $`kT`$。令 $`D=n(n-1)`$，按权重平方根缩放各行。每对正余弦的平方和为 1，故由[最优低秩逼近定理](https://math.ucla.edu/~njhu/notes/nla/eig/svd/)得

```math
(D-kT)\gamma^2\le\sum_{j>kT}\sigma_j^2\le D\epsilon^2/2 ,
```

其中奇异值降序排列，不足补零。即使端点熄灭，各对根式从 $`x`$ 到 $`y`$ 的改变量也不超过 $`2\sqrt{2|x-y|}`$。把旋钮区间等分为 $`k`$ 段，用中点常数逼近，误差至多 $`\sqrt{8/k}`$。给定响应下限 $`0<\gamma_0\le1/\sqrt2`$，取 $`k>8/\gamma_0^2`$，就必须有 $`T>D/(2k)`$。配合 O03 得到平方量级。

这是用旧工具作的推导。手稿进一步给出显式衰减界：16 路、斜率绝对值至多 $`1/2`$ 时，任意两张表的响应不超过 $`4\cdot2^{-60}`$。上面的分段常数估计给不出这个精度。

<a name="o05"></a>

## O05 · 共同证书里的谱函数

**直接对应（给定矩阵）** · [共同证书，§§3、6](../kempe/observability/certificate.md)

设信息矩阵 $`M`$ 有 $`n`$ 个升序特征值，可自选 $`r`$ 条先验，$`k=n-r`$。逐矩阵计算

```math
F_r(M)=\min_{r<j\le n}\frac{\lambda_1+\cdots+\lambda_j}{j-r}.
```

[Lo–Popescu，主定理 0 式 (7)](https://arxiv.org/pdf/quant-ph/9707038#page=5)取目标秩 $`k`$，将特征值除以正迹 $`S`$ 后倒排为 Schmidt 概率。原式令 $`j=r+h`$，成功概率正是 $`kF_r(M)/S`$。另见 [Nikolov，引理 14 式 (16)](https://arxiv.org/pdf/1412.0036#page=13)的同一截断值。

不同预算的迹可能不同。要得到共同证书的平方上界 $`B^2`$，须逐表还原 $`F_r`$ 再取最大，不能直接最大化上述概率。

<a name="o06"></a>

## O06 · 共同证书最多高估多少？

**未见同题（完整倍率）** · [上界、重新配重与逼近族](../kempe/observability/gap.md) · [复算](../kempe/observability/gap.py)

[Briët、Buhrman、Toner，引理 5 式 (9)](https://homepages.cwi.nl/~jop/groth-xor.pdf#page=5)已有同一球面投影因子；[Briët、de Oliveira Filho、Vallentin，§6](https://optimization-online.org/wp-content/uploads/2009/10/2443.pdf#page=10)也用有限随机向量逼近球面。两文比较向量嵌入或限秩目标，不是同一测量族上分别优化 $`F_r`$ 与第 $`r+1`$ 小特征值。

只准自选一条精确信息、每次读一个实数，真实最优响应 $`\Gamma>0`$ 时，跨有限模型的 $`B/\Gamma`$ 上确界为 $`\sqrt{1+8/\pi^2}`$，有限模型不取等。100 维逼近例夹在 1.34180 与 1.34553 之间。一次读两个数且共用权重时，同一先验条数下改为可达的 $`\sqrt2`$。不能把固定表的比值代入。

<a name="o07"></a>

## O07 · 哪种图保证只用刚够的读数？

**部分重合** · [Gram 森林分界](../kempe/observability/forest.md)

图的顶点是**候选读数**，非正交就连边。[Fiedler，推论 (2,5)](https://dml.cz/bitstream/handle/10338.dmlcz/101356/CzechMathJ_25-1975-4_11.pdf)已有树型矩阵无零坐标特征向量对应单根的结论。它不直接决定最优预算的支撑。

森林图样下，所有允许实现、所有可行的剩余维数 $`k`$，每个最优信息矩阵的秩都是 $`k`$，并且**存在**只用 $`k`$ 项的最优表。有环时，每种图样都能找到一种实现，迫使最优表用齐全部读数；不是每种实现都会失败。有限复核遍历了 3–5 个顶点的 760 张含环带标号图，不能代替一般证明。

<a name="o08"></a>

## O08 · 树上只设一个中心

**直接对应（单位树）** · [树上测量，§§1、6](../kempe/observability/tree.md) · [路径](../kempe/observability/chain.md)

这里的顶点改为**实际站点**。每条边测两端差除以边长。已知总和，不再给先验时，[Merris，定理 3.12 及前置定义](https://www.math.ucdavis.edu/~saito/data/graphlap/merris-graphlap-eigvals.pdf#page=17)转述了 Fiedler 的单位树公式。把边权和从 $`n-1`$ 改为 1，最优平方响应就是站点到一个连续中心的最小平方距离和的倒数。等质量路径任意边长的最优配重也见 [Sun 等，§5.2 Result 5](https://web.stanford.edu/~boyd/papers/pdf/fmmp.pdf#page=15)。

正质量、任意正边长的单中心式也可推得：[Göring、Helmberg、Wappler，式 (3)–(4)](https://optimization-online.org/wp-content/uploads/2008/10/2127.pdf#page=4)把问题对偶成嵌入方差最大化。沿边不增距给出树上平方距离和的上界。反向在重心处分支，按各枝质量乘距离的一阶矩配成闭合多边形，沿相应射线摆放各站，即得零均值且保留半径的嵌入。配平见 [Izeki–Nayatani，§5 例 3](https://arxiv.org/pdf/math/0410019#page=25)。

<a name="o09"></a>

## O09 · 多一条自由先验，恰好多一个中心？

**部分重合** · [多中心树定理](../kempe/observability/tree.md) · [七站反例复算](../kempe/observability/tree.py)

[Miclo，定理 25](https://perso.math.univ-toulouse.fr/miclo/files/2012/04/trees.pdf#page=29)在**固定**树生成元上给出多域谱等式。[Kwok、Lau、Tung，定义 1.9](https://arxiv.org/pdf/2203.06168#page=5)优化单个有序特征值，但可逆转移矩阵受逐点约束，不是一个总预算。

已知加权和，另自选 $`r`$ 条精确信息，令 $`b=r+1<n`$。站质量、边长任意为正。仓库把最优第 $`b+1`$ 小特征值（计入零根）写成 $`1/J_b`$，其中 $`J_b`$ 是各站到最近中心的加权平方距离和的最小值，中心可在边内。能构造只测 $`n-b`$ 条边的最优表，不保证每张表都如此：七站例中秩 5 和 6 同达 $`1/5`$。

<a name="o10"></a>

## O10 · 加上回路，指标最多移动几位？

**可推得（普通回路数上界）** · [一般图双界，§§1–2](../kempe/observability/cycles.md)

固定生成树，删除 $`g`$ 条非树边，按 [Fabila-Carrasco、Lledó、Post，定理 4.1(ii)](https://arxiv.org/pdf/2005.08080#page=13)每次交错一位，零权由极限处理。剩余预算不超过 1，树距离不小于原图距离，结合 O09 即得原图最优平方响应不超过 $`1/J_{b+g}`$。当 $`b+g\ge n`$ 时该界无信息。

这是**以多中心树公式为前提**的推论。指定切口或改用最少删几个顶点才能去掉所有环，需要另证；不能把删一条边的交错当作删一个点。

<a name="o11"></a>

## O11 · 单环上的偶数分界与等权比较

**部分重合** · [单环，§§3–5](../kempe/observability/cycles.md) · [等权清单复算](../kempe/observability/cycles.py)

[Fernandes、da Fonseca，命题 4.1](https://www.mat.uc.pt/preprints/ps/p0627.pdf#page=9)给出环型矩阵的交错。全正预算的质量归一化拉普拉斯矩阵取负后，环边非对角元为正；转回升序，重根只能从偶序号开始。也可从 Ge–Liu 的[定理 4.1](https://arxiv.org/pdf/2201.00198#page=15)和[引理 6.13](https://arxiv.org/pdf/2201.00198#page=27)核对无零坐标二重根的变号数。

还须证明全正最优时门槛必为重根，首序恰是 $`b+1`$；再用路径支撑结论，才得 $`b`$ 偶数时每个最优预算**恰断 $`b`$ 条边**。奇数不能照搬。十二站单位环、$`b=3`$ 时等权达到 $`1/12`$，严格胜过最佳断边的 $`1/15`$，只证明最优表必须全测，并未证明等权最优。

<a name="o12"></a>

## O12 · 固定各段和，能否越过断边基准？

**可推得** · [半圈判据，§§1–2](../kempe/observability/half-turn.md)

单位环均衡分成 $`b\ge3`$ 段，每段至少两站。现在**固定每段的和**。把边差投影到段内零和空间，应用 [Dette–Grigoriev，定理 2.1](https://arxiv.org/pdf/1403.3805#page=5)。断边基准最优，当且仅当其最小特征空间上存在迹一半正定证书，各边二次型不超过最小根，正权边取等。

各段单位斜坡的能量记作 $`C_i`$，总和为 $`C`$，端高为 $`A_i`$。用归一化斜坡作基，段内取等固定了证书对角元 $`C_i/C`$。把其对角线归一到 1 得 Gram 矩阵 $`X`$，跨段只须

```math
X_{i,i+1}\le\frac{1-A_i^2-A_{i+1}^2}{2A_iA_{i+1}}=-\cos\theta_i.
```

这正是 [Tanigawa，式 (2)、定理 3.2](https://arxiv.org/pdf/1603.08370#page=6)把全部环边标成负边的情形。偶环总可行；奇环须且只须角度和至少为 $`\pi`$。所以**严格改进**恰在奇数段、角度和不足半圈时存在。这是两项旧结果加上本题归约得到的结论，不能把固定段和换成任意可选先验。

<a name="o13"></a>

## O13 · 知道能改进，怎样挪预算？

**部分重合** · [改进配方、临界唯一性及排列，§§3–6](https://github.com/YueNing0327/math-archaeology/blob/ac02f7569b1d1a807c3309a9e322d4dfc8e819ef/kempe/observability/half-turn.md?plain=1#L53) · [有理数复算](../kempe/observability/half_turn.py)

[Izmestiev，定理 2](https://arxiv.org/pdf/1502.03186#page=2)中把角步长复制两遍、第二遍的函数值取相反数，就给出配方用到的反周期二次型非负性。[Tanigawa，引理 4.3](https://arxiv.org/pdf/1603.08370#page=9)的临界唯一性针对非退化紧奇环的 Gram 解，**不是预算唯一性**。跨段加多少、段内怎么扣、恰好半圈时能否把预算挪出段，仍需分别证明。

37 站分七段，只把一条累计和的截止站从 12 换到 11，段长仍是两个 6 和五个 5。角度和从约 183.56° 变为 176.19°，最优方案从七条段界全断变为每条边都要测。两种方案固定的是**不同先验**。后一种的有理数配方在 30 维段内零和空间严格超过 $`1/85`$，给的是可达下界，不是最优值。

<a name="o14"></a>

## O14 · 开链怎样弯，才最难拟合？

**部分重合** · [均匀链取等条件](../kempe/observability/geometry.md) · [五点精确解](../kempe/observability/small.md)

[Ding–He，定理 3.1、式 (19)–(20)](https://ranger.uta.edu/~chqding/papers/KmeansPCA1.pdf)给出固定点云上主成分残差与聚类代价的比较。分成 $`r+1`$ 段，各段重心都在某个 $`r`$ 维仿射平面上，所以最佳平面的残差不超过分段代价。各段拉直又只会增大或保持段内散布，见 O08。

仓库问**最坏折线能否达到这个上界**。单位质量、单位边长上限、允许任意环境维数时，取等当且仅当 $`r=0`$ 或 $`n\le2(r+1)`$。五点拟合直线时，最大残差平方和约 2.240039，小于分段代价 2.5。[Assumpção 等，§4 式 (6)](https://arxiv.org/pdf/2605.08508#page=7)已有谱和的投影表示；五点证明还要检查第三个非平凡根严格超过前两根之和，才能排除更高维构形。唯一的是极端折线的形状，不是拟合直线。

<a name="o15"></a>

## O15 · 环上测温：等距什么时候最好？

**部分重合** · [热环定理与短延迟反例](../kempe/observability/field.md) · [复算](../kempe/observability/field.py)

[Privat、Trélat、Zuazua，式 (4)–(5)](https://arxiv.org/pdf/1403.6445#page=5)优化固定测度的观测区域；[Faulhuber–Steinerberger，主定理](https://arxiv.org/pdf/2305.01532#page=2)优化周期高斯势的空间最小值。仓库在有限频带圆环上同时选精确先验、测温时刻、位置和权重，优化的是信息矩阵的单个有序特征值。

设 $`n`$ 个实系数中有 $`r`$ 条自选先验，$`2\le m=n-r<n`$，$`k=\lfloor m/2\rfloor`$。若最早时刻 $`\tau`$ 满足 $`e^{-2\tau(2k-1)}\le1/6`$，除旋转外，唯一最优测温分布是在该时刻等权测 $`m`$ 个等距点。这是充分条件，非临界值。九系数、三先验的强扩散例中，最优平方响应为 $`1/256`$，共同证书却给 $`129/32768`$。

[延迟很短时](https://github.com/YueNing0327/math-archaeology/blob/ac02f7569b1d1a807c3309a9e322d4dfc8e819ef/kempe/observability/field.md?plain=1#L224)，从正九边形任取六点能赢过正六边形。[Mohammadi–Marvasti，定理 3](https://arxiv.org/pdf/1405.3980#page=10)也从较密等距网选子集，优化的却是噪声下的平均失真及其方差。这里允许两种布点各选自己的先验，不宣称九取六全局最优。

### 复核范围

[相位表程序](../kempe/cognates/transfer.py)及[网络观测目录列出的八项复算](../kempe/observability/README.md)均按默认示例或检查模式运行通过。另以五组边长核对五点极值上下界，检查 486 组强扩散参数。整数与有理数检验、浮点对照、一般证明是三层证据，不能互代。

[返回总表](README.md)
