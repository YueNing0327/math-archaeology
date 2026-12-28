# 加托研究线：从导数抗抵消到区间实现

[后续查新：加托第 5–21 轮](a39f9dc/README.md)

[查新总表](README.md) · [加托研究入口](../gateaux/README.md)

按问题查找：[导数抗抵消](#ga01) · [伸缩和与校正](#ga03) · [区间门槛](#ga09) · [位置关联](#ga13)

先分清两个问题：已给定一组频率和振幅，对手可以任意调相位，能否保证在短窗里找到大导数？如果反过来让我们选函数，能否把窗口缩成相邻两阶，而且每一对都成功？后一个问题没有保留前一个问题的相位自由。

<a name="ga01"></a>

## GA01 · 固定频谱，任意相位能否同时压低一窗导数？

**部分重合** · [短窗证明](../gateaux/short-window.md)

[加托 1919 年刊本 §46](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=28) 给出阶乘加权的伸缩和。任意相位的双指标频谱是后来选取的检验模型，不是原文结论。

- [Bernal-González，2008，Lemma 2.1，p.1287](https://idus.us.es/server/api/core/bitstreams/0df6d996-ba47-41cc-a5f7-d79d3d9e0d11/content#page=4)：给定正阈值和无限阶数集，满足条件的函数在光滑函数空间中构成剩余集。对其中每个函数有无穷多对相邻阶，在每点至少有一阶越过指定阈值。这里没有预先固定全部频率和振幅。
- [fedja，MathOverflow，2011 年 11 月 21 日的回答](https://mathoverflow.net/questions/43462/existence-of-a-smooth-function-with-nowhere-converging-taylor-series-at-every-po)：以相邻两阶的较大者检测一项余弦，再让前后项相对较小。可以自行选择足够稀疏的单频序列。
- [Gautschi，1962，定理 1](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/016.pdf#page=3)与[1975，§§3–4](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/051.pdf#page=3)：以拉格朗日插值组合连续幂和，提取指定项并约束系数大小。对有限个不同节点，这是已有工具。

本仓库另需控制每个频块内未插值的无限尾项，并允许不同指标产生同一频率。对任意固定比隙 $`q\gt 1`$，每一充分大的指定块 $`K`$ 都要在宽 $`O(K/\log^2 K)`$ 的窗口内实现归一化最大值一致趋于 1。找到的大导数阶数可以随点、相位及频块改变。未查到上述文献给出这一整套保证；不据此认定首创或最优窗宽。

<a name="ga02"></a>

## GA02 · 不固定频谱，能否在每一点、每对相邻阶都超过指定阈值？

**部分重合：目标已明确提出，原配方与替代证明分开核对。** [原配方反例](../gateaux/adjacent-counterexample.md) · [替代构造](../gateaux/adjacent.md) · [复算](../gateaux/verify_adjacent.py)

[Bernal-González，Remarks 2.2(1)，p.1288](https://idus.us.es/server/api/core/bitstreams/0df6d996-ba47-41cc-a5f7-d79d3d9e0d11/content#page=5) 已明确提出逐点、全部正整数阶的实值目标，并列出一个正弦级数。本文只核对这一实值配方，不讨论同一备注中另一个复值配方。

1. 固定 $`c_n=3`$，原配方每一对相邻阶都能找到一个失手点，点可因阶而异。在反例页的频率增长条件下，仅改常相位也无效。不影响原文此前独立证明的 Lemma 2.1。
2. 替代构造在每一层约束折点的位置，再用半周期反号的积分算子使后续误差可求和。每次只用两阶，在局部直线段上还原大折点值。所得函数仍可写成实正弦级数，但不是原系数，也没有给 GA01 的任意相位保证。

本次未定位到专门修订该处的公开勘误。这里区分“原文提出目标”“列出的公式成立”“另有证明”三件事，研究笔记不作优先权认定。

## 从共同中心到整段校正

<a name="ga03"></a>

### GA03 · 正伸缩的共同中心半径

**可推得** · [伸缩矩与换中心](../gateaux/dilations.md)

对支于非负半轴的非零有限正测度，要求各阶矩有限，且原函数满足[命题 A](../gateaux/dilations.md)的光滑性和有界性。逐阶求导后，第 $`k`$ 个泰勒系数乘上 $`M_k=\int s^k\,d\nu`$。由 [Kinnunen，定理 1.49](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=27)，$`M_k^{1/k}`$ 趋于伸缩倍数的本质上确界 $`S`$。代入 [Cauchy–Hadamard 公式](https://www.math.toronto.edu/~ilia/Teaching/MAT354.2026/Power%20series.pdf#page=2)，原半径 $`0\lt R\lt\infty`$ 变为 $`R/S`$。原核在共同中心半径有限且非零时，无界伸缩给出零半径；这一点不决定其他位置。

<a name="ga04"></a>

### GA04 · 最少换中心次数

**可推得** · [伸缩矩与换中心](../gateaux/dilations.md)

在加托的具体例子中，[§28](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=17) 要求所有坐标共用同一个严格余量，[§§39–40](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=23) 有线段分步法，[§45](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=27) 限制复中心的半径。两实中心的坐标距离上确界为 $`S`$ 时，走 $`p`$ 步须有 $`S\lt p`$，反向等分即可。因此 $`0\lt S\lt\infty`$ 时最少走 $`\lfloor S\rfloor+1`$ 步；重合取零，无界则不可达。不是原文逐字给出的最短步数公式。

<a name="ga05"></a>

### GA05 · 免验矩的余弦探针

**直接对应** · [伸缩矩与换中心](../gateaux/dilations.md)

在 $`\pm j!d_n`$ 各放质量 $`e^{-j!}/(2n!)`$ 再除以总质量，特征函数恰为手稿 §4 的归一化探针。见 [Lukacs–Szász 1952，引理 1–2](https://msp.org/pjm/1952/2-4/pjm-v2-n4-p08-p.pdf#page=3)及[定理 2](https://msp.org/pjm/1952/2-4/pjm-v2-n4-p08-p.pdf#page=7)。存在正宽度的指数矩，等价于 $`d_n`$ 有界。无界时结论是不解析；若有矩发散，不能说所有阶导数都存在。

<a name="ga06"></a>

### GA06 · 连续混合的截断误差

**可推得** · [伸缩矩与换中心](../gateaux/dilations.md)

手稿 §5 在 $`x\gt0`$ 的积分就是 [DLMF 6.7.13](https://dlmf.nist.gov/6.7.E13) 的 $`f(1/x)/x`$。[6.12.5](https://dlmf.nist.gov/6.12.E5) 和 [6.12.7](https://dlmf.nist.gov/6.12.E7) 给出同一截断和有符号余项。将余项中的 $`s^{2m}e^{-s}`$ 归一化，对 $`y=s^2`$ 的凸函数 $`1/(1+x^2y)`$ 用 Jensen 即得另一侧。[矩与积分复算](../gateaux/verify_moments.py)。

<a name="ga07"></a>

### GA07 · 正区间校正与整段恒零

**未见同题** · [区间校正](../gateaux/interval.md)

[Bonet–Meise，定理 3.10](https://jbonet.webs.upv.es/wp-content/uploads/papers/bonet_meise----convolution.pdf#page=9)研究同一拟解析 Roumieu 空间内的卷积满射。这里改用对数坐标后，平移量 $`\log n`$ 无界；给的是局部 $`3/2`$ 阶 Gevrey 目标，要找半宽 2 的有界全纯校正核。把校正加到窄带核上，才得到[指定正紧区间内输出恒零](../gateaux/cancellation.md)、两侧自然边界仍在的例子。每段可另选核。[插值复算](../gateaux/verify_interval.py)的有限点误差不证明整段相等。

<a name="ga08"></a>

### GA08 · 周期核的局部导数下界

**部分重合** · [周期核](../gateaux/periodic.md)

[Berkes–Weber，On series of dilated functions](https://arxiv.org/pdf/1205.1326#page=1)研究给定周期函数的伸缩级数收敛性。这里要求半宽 1 的周期核至少有一个边界奇点，并允许每一对频率、倍数各自换相位。手稿 §§3–4 先在两个候选频率间切换，避开同频抵消，再将下界移到任意正长度区间。共同阶数子列只依赖原核，区间内取大值的点却可移动；这与 [GA01](#ga01) 的逐点短窗不同。

## 第三轮：算子和常数相同，定理也相同吗？

<a name="ga09"></a>

### GA09 · 阶乘伸缩和的 Mellin 符号

**直接对应** · [乘子与零点](../gateaux/zeros.md)

[加托 §46](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=28)已有伸缩和。记 $`P(z)=\sum_{n\ge1}n^z/n!`$，则在 Mellin 变换收敛且可交换求和时，符号为 $`P(-s)`$，参见 [Flajolet–Gourdon–Dumas，式 (6)](https://specfun.inria.fr/dumas/Publications/FlGoDu95.pdf#page=4)。[Abu-Ghuwaleh，预印本 v1，例 1](https://www.preprints.org/manuscript/202603.0779) 取 $`\beta=1`$，去掉 $`1/(2\pi)`$ 即为同式。其全轴反演会用到区间外的值；只给一段曲线时不能照搬。

<a name="ga10"></a>

### GA10 · 复乘子在移动圆盘中的零点计数

**可推得** · [乘子与零点](../gateaux/zeros.md)

[2022 年 MathOverflow 讨论](https://mathoverflow.net/questions/431777/has-anyone-characterized-the-zeroes-of-the-bell-numbers)已问复 Dobiński 延拓的零点，但不是任意虚部附近的局部密度。以下是归约，不是说原论文写过这个特例。

令 $`a\log a=\sigma`$，取中心 $`\sigma+iT`$、半径 $`\rho`$，其中 $`a=o(\rho)`$、$`\rho=o(\sigma)`$。对 $`b_n=n^\sigma/n!`$，从 $`n\ge2a`$ 起的比值界给 $`\sum n b_n^2=O(a\sum b_n^2)`$。用 [Montgomery–Vaughan 均值定理，见 Lubinsky 式 (1.4)](https://lubinsky.math.gatech.edu/Research%20papers/DirichletMeanValueJan2014Rohrs.pdf#page=2)，在任意高度附近长为充分大常数倍 $`a`$ 的竖段都能取到峰值，距手稿对数上界 $`A(\sigma)=\sigma\log a-\sigma+a`$ 仅差 $`O(\log\sigma)`$。

将这个估计用于圆周附近，取 [Sjöstrand，定理 1.1，式 (1.6)–(1.8)](https://arxiv.org/pdf/0910.0346#page=4) 的边界尺度为充分大常数倍 $`a`$。因 $`A''(\sigma)=1/(\sigma+a)`$，边界带和对数积分合计误差 $`O(\rho a/\sigma)`$，采样损失 $`O((\rho/a)\log\sigma)`$。二者均低于主阶，得零点数一致于 $`T`$ 地渐近于 $`\rho^2/(2\sigma)`$。[五个圆盘的复算](../gateaux/verify_zeros.py)只检查具体例子。

<a name="ga11"></a>

### GA11 · 门槛常数与 Specht 比

**直接对应** · [区间门槛](../gateaux/threshold.md)

[Fujii–Izumino–Seo 1998，页 307–308](https://www.jams.jp/scm/contents/Vol-1-3/1-3-8.pdf)给出算术平均与几何平均比较中的 Specht 比。令 $`R\gt1`$，$`\alpha=R\log R/(R-1)`$，直接化简得

```math
C(R)=\alpha e^{1-\alpha}
=\frac{e\log R}{(R-1)R^{1/(R-1)}}=\frac1{S(R)}.
```

相同的是最优常数，不是整套证明。以对数位置 $`d`$ 表示，均值比为 $`\alpha e^{-d}/(\alpha-d)`$，[倾斜校正](../gateaux/tilted.md)的目标是 $`4\alpha e^{-d}/(1+\alpha-d)^2`$。后者至多等于前者，故不能把前者的下界照抄过去。

<a name="ga12"></a>

### GA12 · 区间统一保证的锐界及等号

**未见同题** · [区间门槛](../gateaux/threshold.md)

取正紧区间 $`I=[l,r]`$ 严格在 $`J`$ 内部。导数增长率 $`D_J`$ 按 $`k!\sum_{n\ge1}n^k/n!`$ 归一化。手稿要求 $`D_J(h)\le C(r/l)`$ 时能在整个 $`I`$ 上用同一个核实现目标，包含[临界等号](../gateaux/endpoint.md)；增大上限则有[窗口输运反例](../gateaux/transport.md)，放宽自然边界也无解。[GA09](#ga09) 的符号公式和 [GA11](#ga11) 的常数均不能推出这两个方向。

这是所有目标的统一保证，不是单条曲线的充要条件。两段各自可做却不能合并，以及处处同导数型却一可一不可，是这组构造的应用。[门槛复算](../gateaux/verify_threshold.py)检查有限常数，不代替等号处的证明。

## 第四轮：怎样检验一整条曲线

<a name="ga13"></a>

### GA13 · 固定频谱权的有符号联合检验

**直接对应** · [关联矩阵](../gateaux/gram.md)

固定权重得到核 $`G`$，令 $`k(x,y)=h(x)h(y)`$。对每个有限点集 $`X`$ 检验 $`h_Xh_X^\mathsf{T}\preceq G[X]`$，即检验 $`k\preceq G`$。由 [Aronszajn 1950，§7](https://pages.stat.wisc.edu/~wahba/stat860public/pdf2/aronszajn.pdf#page=19) 的[包含定理](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/reproducing-kernel-approach-to-lebesgue-decomposition/D6C85487ABC9D29C3F79208BEED1F1B9)，这等价于 $`h`$ 在对应再生核 Hilbert 空间的单位球中。把不同位置带符号相加再取模平方，正是这个矩阵条件的二次型写法。

<a name="ga14"></a>

### GA14 · 换掉生成核，整段输出不变

**未见同题** · [关联矩阵](../gateaux/gram.md)

[Cordero–Nicola–Rodino，命题 6.3](https://arxiv.org/pdf/1310.5904#page=18)联系解析导数界与短时 Fourier 变换的指数衰减，不保证原核在整轴平方可积。[关联矩阵 §3](../gateaux/gram.md) 用移动高斯窗分出快慢两部分，把慢部分的伸缩输出交给[区间校正](../gateaux/construction.md)。要求相同的是指定区间上的输出，不是两条核相同。由此才可将 [GA13](#ga13) 用到原来的核类：允许按整条目标选一列权重，不可随网格重选。补自然边界可能改动预算。

<a name="ga15"></a>

### GA15 · 分层极限能否消出矛盾

**可推得** · [极限检验](../gateaux/limits.md)

取手稿 §1 各加权谱空间的交再乘实线，得到 Fréchet 空间。其连续对偶是各层对偶的并：范数递增，紧支谱又在每层稠密。允许有限合并和逐层取极限后，所有检验组成线性空间，每层截面范数闭，故在该 Hilbert 层弱闭。在该层有界球上，稠密性使层内弱拓扑与总空间的弱星拓扑一致。

每个零邻域的极集都落在某层有界球中，因此由 [Pták 1958，(4.1)](https://www.numdam.org/item/10.24033/bsmf.1498.pdf#page=15)和 [(6.4)](https://www.numdam.org/item/10.24033/bsmf.1498.pdf#page=33) 得检验空间弱星闭。若它不含 $`(0,1)`$，分离并归一化末坐标就得到一个公共解。这是在 [GA14](#ga14) 之后的抽象归约，不是有限步停机算法；手稿 §§4–6 预排跨层正交检验的细节不在原定理中。

<a name="ga16"></a>

### GA16 · 多带共用取值的联合插值

**部分重合** · [联合插值](../gateaux/pick.md)

用双曲正切将横带送到圆盘，单层矩阵就是 [Agler–McCarthy，定理 1.4](https://www.math.wustl.edu/~mccarthy/public_papers/KernelsandPick.pdf#page=2) 经对角合同与 Schur 补的形式。跨带费用是凸集交的支撑函数，见 [Legat–Jungers，命题 A.14](https://research.dial.uclouvain.be/server/api/core/bitstreams/13aa2b74-22b2-4530-b94e-aeed9fa4a53a/content#page=31)；此处各集合有公共内点。

手稿还要让不同倍数撞到同一点时共用变量，各带也共用同一张表，并让有限层最小残差递增到整段距离。§7 的两带反例是预设两档预算后分别可行、联合失败，不是说允许重选预算仍无解。

<a name="ga17"></a>

### GA17 · 逐带实现后拼出一个公共核

**未见同题** · [频带关联](../gateaux/bands.md)

手稿 §1 的 $`(\cos u-\cos 2u)/(\pi u^2)`$ 是实线 de la Vallée-Poussin 核，见 [Taupin 2001，式 (2.4)](https://projecteuclid.org/journals/annals-of-statistics/volume-29/issue-1/Semi-Parametric-Estimation-in-the-Nonlinear-Structural-Errors-in-Variables/10.1214/aos/996986502.pdf#page=5)。已有这个窗，不等于已有 §7 的拼合。各层在同一较大区间上各有解，未假定各解在窄带内有共同上界；手稿利用伸缩交换和[区间对偶估计](../gateaux/interval.md)，只在严格内区间构造单核。这里可以重选预算，与 [GA16](#ga16) 不矛盾。

<a name="ga18"></a>

### GA18 · 九点换位的能量增长阶

**可推得** · [九点换位](../gateaux/nine.md)

[Barthelmé–Usevich，§4.3 式 (31)–(32)](https://arxiv.org/pdf/1910.14067#page=19)给出光滑核的缩点展开。两轴分别取归一化前向差分，矩阵趋于各阶导数的 Gram 矩阵。手稿还要证极限正定且原数据斜率不为零。交换第 5、6 个值时，两数之差与步长 $`\delta`$ 同阶，八阶差分的系数之差绝对值为 $`126`$，再除以 $`\delta^8`$。最低能量是二次型，故主阶为 $`\delta^{-14}`$。这是用旧展开推得，并非原论文做过这次交换。

仅说任删一点能过、全体不能过也不必用特殊核：任取正定矩阵 $`G`$ 和每项非零的 $`c`$，令 $`y=Gc`$。分块消元给删掉第 $`i`$ 点的能量降幅 $`c_i^2/(G^{-1})_{ii}\gt0`$，预算取在两者之间即可。这个推论不能指定数据源和换位幅度。[九点实验](../gateaux/nine.html)从核矩阵首列出发，只换相邻两项；指定预算下，任删一点可精确拟合，九点即使逐点放宽到 0.001 仍不行。见[复算程序](../gateaux/verify_correlation.py)和[整数证据](../gateaux/verify_correlation.txt)。

## 核查边界

GA03–GA18 对照[研究稿 ac02f75](https://github.com/YueNing0327/math-archaeology/tree/ac02f7569b1d1a807c3309a9e322d4dfc8e819ef/gateaux)。这里分开标示原文已有、可从旧定理推得和仍需该算子专用证明的部分。未见同题不代表首创；[复算入口](../gateaux/README.md)中的有限计算也不代替一般证明。
