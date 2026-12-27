# 最优盒与投影：计算一个值，还是排除所有竞争者？

[回到查新总表](README.md) · [平面问题 T02](teichmuller.md#t02) · [三维研究稿](../teichmuller/norm-frontier/README.md) · [投影研究稿](../teichmuller/binary-transfer/README.md)

这里的费用按坐标投影与位置单价计算，不是通常的欧氏表面积。比较先例时，先固定谁能参加竞争：一个给定盒、所有盒，还是所有满足条件的形状。

<a name="g01"></a>

## G01 · 算出立方体的费用，和证明它最省

**部分重合** · [立方体定理](../teichmuller/research-next/cube-symmetric.md) · [数值计算](../teichmuller/research-next/cube-numerics.md) · [更完整的先例比较](../teichmuller/research-next/highdim-prior.md)

[Bailey–Borwein–Crandall，《Box integrals》式 (8)、(24)、(27)](https://www.reed.edu/physics/faculty/crandall/papers/boxintegrals-3.pdf#page=5)已有欧氏位置权的盒积分降维和级数。按最大坐标分区即可把盒积分换成面均值；三维约 3.842368 的数值不能单独当作新发现。

位置范数与法向成本互为对偶时，[Brasco–Franzina，定理 A.4](https://cvgmt.sns.it/media/doc/paper/1907/pstekl_final_rev.pdf#page=27)给出直接先例。若法向成本是各坐标绝对值之和，其对偶是最大坐标绝对值，并非欧氏长度。仍需比较的是：**不强制对偶**时，一般对称位置范数下能否对所有有限周长竞争者证明锐界，以及何时取等。

<a name="g02"></a>

## G02 · 线性定价，只在盒子里求最优尺寸

**直接对应（盒内优化）** · [线性定价](../teichmuller/research-next/matrix-balance.md)

[Altschuler–Parrilo，引理 2.4](https://arxiv.org/pdf/2004.02837#page=11)给出矩阵平衡的优化表述。去掉与尺寸无关的对角项，令半边长为 $`s_i`$、$`x_i=-\log s_i`$，目标即最小化 $`\sum_{i\ne j} A_{ij}e^{x_i-x_j}`$。取对数不改变最优解。

这一步可直接复用。要把**盒内最优**升为**所有形状中最优**，还要另证截线比较。

<a name="g03"></a>

## G03 · 三维全局最优，能否只查面上的矩形？

**部分重合** · [矩形判据](../teichmuller/norm-frontier/signed-bridge.md) · [指数分界](../teichmuller/norm-frontier/box-phase.md)

[Kleinberg–Tardos，引理 3.15 的证明](https://www.cs.cornell.edu/home/kleinber/focs95.pdf#page=16)已用外包矩形代替等容量网格上的连通割。[Nozawa，§4](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7180/ojm27_04_04.pdf#page=24)提供了连续流与割的对偶。

仓库需处理的是连续面上随位置变化的单向入口价，贴底与离底的代价不同。要证明三张面上**所有**矩形检验充要，还要从失败的矩形构造更便宜的薄台阶。再对全部正系数取统一保证，才得到约 32.03301528 的临界指数。旧网格结论不能直接读出该数；也不是说超过临界值后每张价格表都会失败。

<a name="g04"></a>

## G04 · 同样的投影，能否藏住不同位置的洞？

**可推得（配对构造）** · [同投影、同法向的球洞](../teichmuller/binary-transfer/invisible-holes.md)

Gardner–Gritzmann 的 [Uniqueness and Complexity in Discrete Tomography](https://mediatum.ub.tum.de/doc/1369311/1369311.pdf#page=4)（定理 4.3.1 及注 4.3.2）已有交替顶点与从共同背景取补的办法。Bianchi–Longinetti 的 [Reconstructing Plane Sets from Projections](https://doi.org/10.1007/BF02187787)（第 236 页，命题 4 后推论）已将点换成全等圆盘保持指定投影。

选三个活动坐标，每张二坐标投影至少丢掉其中一个。翻转那个坐标，正好给两边的孔心配对。平移相同的球不会改变对应表面点的法向，所以保留法向无需另一套配对。需要另外说明的是光滑连通域的实现，以及指定价格下各方向的费用差为何严格同号。不能把一般投影不唯一当成新发现。

<a name="g05"></a>

## G05 · 四维最坏误差，两组极值分布从哪里来？

**直接对应（离散分布）** · [四维最坏误差](../teichmuller/binary-transfer/minimax-four.md)

[Klein–Metsch，《On approximate inclusion-exclusion》式 (10)–(11)、定理 3.8](https://msp.org/iig/2008/6-1/iig-v6-n1-p16-p.pdf#page=13)取四个事件，补齐相同大小的总体，就得到下面的分布。表格是该层**每个角点**的份数，两边各有六份。

| 高位坐标个数 | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| 第一组 | 2 | 0 | 0 | 1 | 0 |
| 第二组 | 0 | 1 | 0 | 0 | 2 |

两组在任意一对坐标上的四格份数都是 2、1、1、2。这个离散例子已知。要走到仓库的结论，还要把角点比较推广到四个增量范围同宽的连续盒，给出最佳误差公式，并在指定几何模型里用光滑域逼近。没有把这些后续步骤归给原文。

<a name="g06"></a>

## G06 · 随机次序投影核：已知的概率公式够用吗？

**部分重合** · [随机次序与覆盖不等式](../teichmuller/binary-transfer/box-kernel.md) · [不能逐点硬拆的反例](../teichmuller/binary-transfer/edge-split.md)

| 组成步骤 | 对应的旧工具 |
|---|---|
| 随机排序后局部最优的概率乘积 | [Bertasius 等，定理 4.2、式 (7)](https://proceedings.mlr.press/v54/bertasius17a/bertasius17a.pdf#page=3)，对有限格使用逐坐标扰动 |
| 计入缺口的有效长度 | [Sugeno 积分，见 Anastassiou 定义 2.2](https://www.scielo.cl/pdf/cubo/v21n3/0719-0646-cubo-21-03-29.pdf#page=2)，把截线测度和阈值函数代入 |
| 参考点保值、保一阶导数 | [Erdoğan，式 (5.5)–(5.8)](https://web.eecs.umich.edu/~fessler/papers/files/diss/99%2Cerdogan.pdf#page=101)的可分离相切构造 |

要替代仓库工具，还需要带参考盒的覆盖不等式，进而对任意底集、不同高度和有缺口的截线给出下界。这里分开估计的是截线统计量，不是把多元幂根在每个原坐标点拆成二元幂根之和。

<a name="g07"></a>

## G07 · 为什么逐面检验就能排除所有更省的形状？

**部分重合** · [面片判据 §1](../teichmuller/high-limit/cut-prices.md) · [固定面合并 §2.2](../teichmuller/all-dimensions/local/README.md)

[Chambolle–Giacomini–Lussardi，《Continuous limits of discrete perimeters》式 (3.1)、(4.1)](https://www.numdam.org/article/M2AN_2010__44_2_207_0.pdf#page=11)已有按超水平集把集合费用延拓到函数的做法。例如，邻格从低值跳到高值，逐层数这道入口，积分后恰得正跳幅度。

手稿把给定权表的最佳盒归一化为单位盒，在正象限的每个 $`x_k=1`$ 面上检验**所有二进网格并**。沿每根切向截线，零端不收费，右端等于 1 仍收费；扣去段内导数积分后，内部每个进入点还要计两倍单价。由分层过渡到光滑函数，再按最大坐标分区，才能把面上的估计合回一般有限周长集。反过来，一张面上一次严格失败就能用薄台阶见证。

**复核要点。** 充分性要查所有面。固定法向后，所有切向都读同一块面片；每行只给出一次整体积分下界，再按边际分给各条出边。不能为不同出边各挑一次最有利的整行下界。也不能把 [G03](#g03) 的三维外包矩形法直接搬到高维。

<a name="g08"></a>

## G08 · 随机抽取各行后，怎样让同一个盒仍然最优？

**可推得（生成树配平）** · [指数单调性 §§2–5](../teichmuller/high-limit/threshold.md)

[Venttsel’–Freidlin，1970，引理 7.1、式 (7.2)](https://www.mathnet.ru/eng/rm5292)已用指向各根的生成树权重和表示平稳分布。[Pitman–Tang，定理 1.1 的证明](https://arxiv.org/pdf/1603.09017#page=11)列出同一个添边成环的配对。

对非对角边际 $`Q_{ij}`$ 同乘足够小的正常数，在对角补足行和到 1。每棵生成树都有 $`n-1`$ 条边，共同因子可消掉。于是以指向 $`i`$ 的树权和 $`\tau_i(Q)`$ 乘第 $`i`$ 行，所得边际流入流出相等。有零边时用多项式恒等式延拓，不要求退化链有唯一平稳分布。

**接回盒优化。** 设各行独立抽取，期望为原行单价，原表的非对角边际严格正且流量平衡。树根没有出边，树权和不依赖根的那一行。其他行各出一条边，故树权和的期望等于用平均边际算出的树权和，各根相等。配平后各行的期望便是原价乘同一个正常数。每次抽样都先让单位盒在盒中最优，才可比较期望；没有交换期望和下确界。把低指数行表示成高指数行的混合，另需手稿 §4。

<a name="g09"></a>

## G09 · 一份截线熵，能否同时控制两种误差？

**部分重合** · [好坏行联合引理](../teichmuller/all-dimensions/local/joint.md) · [任意坏行比例的分配，§1](../teichmuller/all-dimensions/local/eight.md)

[Shannon，1948，§6 性质 5–6](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf#page=12)给出条件熵的分组公式。手稿把从零起的单段称为好行，其他非空行称为坏行。按列只取占据概率的**一项** $`H(x)=-x\log x`$，不是完整的二元熵。若坏行比例为 $`b`$，坏行中占据某列的比例为 $`u`$，而好行在该列全空，则 $`H(bu)=uH(b)+bH(u)`$ 正是分组时的乘积展开。

好行也有占据时，手稿要用同一列的熵同时控制好坏行间的错位和坏行内部的高度损失。以非空行底长为 1、错位单价为 $`\log 2`$ 和 $`1/6`$ 的版本为例，记 $`\rho=1/(12\log 2)`$。若第二层核 $`T_2`$ 在只取坏行并归一化后也不超过相应列熵的 $`C`$ 倍（$`C\gt0`$），则原图列熵 $`\mathcal H`$ 与第二层体积 $`V_2`$ 满足

```math
\mathcal H\ge t V_2+\frac{1-\rho t}{C}T_2,\qquad
0<b\le1,\quad 0\le t\le\min\{(1-b)/\rho,-2\log b\}.
```

**复核要点。** 只把坏行的底测度除以 $`b`$，高度轴不变，所以归一化核是 $`T_2/b`$。全是坏行时只能取 $`t=0`$；没有坏行时两项都为零，无须作除法。分别估计两项，不能保证同一份熵够付两项之和。

<a name="g10"></a>

## G10 · 任意底集上的同时定价，为什么只须查盒子？

**部分重合** · [盒容量公式及二元上界](../teichmuller/all-dimensions/packing/transport-box.md) · [有理网格核验](../teichmuller/all-dimensions/packing/verify_transport_box.py)

[Stoev–Taqqu，第 13 页及式 (4.13)](https://arxiv.org/pdf/1005.4344#page=13)直接给出随机最大值这一步。独立标准 $`p`$-Fréchet 变量乘以非负系数后取最大值，其尺度就是系数向量的 $`\ell^p`$ 范数。$`p\gt1`$ 时可取一阶矩，把幂根写成最大值的平均再除以公共常数。

还要解释**最大值价格下哪个盒能同时匹配全部方向**。对单位方体内正测度的底集 $`E`$，沿第 $`j`$ 轴逐线取 $`B(I)=\int_I u\,du+|I|^2/2`$ 再积分，得 $`\mathcal B_j(E)`$。手稿取边长 $`\beta_j=\mathcal B_j(E)/|E|`$，证明对固定项 $`\lambda\ge0`$、单价 $`T_j\gt0`$ 及独立单位均匀变量 $`U_j`$，有

```math
Z(y)=\left(\lambda^p+\sum_j T_j^p y_j^p\right)^{1/p},
\qquad \frac1{|E|}\int_E Z\ge\mathbb E\,Z((\beta_j U_j)_j).
```

新盒与原集的体积可以不同，但各向投影价格除以体积都不变。边长只由原集决定，故取随机最大值的平均时不用重选盒子。精确的是该文式 (1) 的上确界；两方向时含 $`2.92`$ 的式 (2a) 只给 $`1\lt p\le9.411`$ 的充分上界。

<a name="g11"></a>

## G11 · 五维：跳步带来的三角环，能补给谁？

**仅复核** · [五维主稿 §§2–4](../teichmuller/all-dimensions/packing/five.md) · [四维三角环](../teichmuller/cross-scale/min-coordinate.md) · [四项支付证书](../teichmuller/all-dimensions/packing/five-credit.md)

在五维端点 $`p=R_5`$ 固定法向，若内部四环最小必需量 $`U=0`$，用[原归约](../teichmuller/recursive-transfer/theorem.md)。只有 $`U\gt0`$ 才按它归一化。在[最小量分解 §3](../teichmuller/recursive-transfer/exception.md)中，按四环顺向编号，每份跳步 $`i\to i+2`$ 配成 $`i\to i+2\to i-1\to i`$。固定余下一个自由坐标，就可对这份三角环用辅助指数 13.1 的原核。角度核 $`(1-1/p)[1-(1-v)^p]`$ 的两个因子都随指数非减，且 $`1-1/13.1=121/131\gt1.032\times0.894`$，$`1-1/R_5\lt0.894`$。因此付清三笔原需的折扣角度后，还能把其中一笔的 **3.2%** 留给 $`i-1\to i`$。这不是把实际周长降了 3.2%，也没有改变权表的指数。

记顺向和跳步流量分别为 $`Q_i,J_i`$，四环的 $`U`$ 份流中使用顺向第二堵墙的比例为 $`\beta`$。[左端点余款](../teichmuller/all-dimensions/packing/left-turn.md)与 [G10](#g10) 合用时，按 $`U/Q_i`$ 混合底价，顺向墙所需流量是 $`Q_i-(1-\beta)U`$，跳步墙仍按完整流量 $`J_i`$ 计。容量上界超过 1 时不能截到 1 再算余款；此时只用三角环已足额的分支。[相邻](../teichmuller/all-dimensions/packing/adjacent.md)与[相对](../teichmuller/all-dimensions/packing/rise-next.md)两种分配共用主投影，取凸组合而不直接相加。

**环长限制。** [交换定理 §5](../teichmuller/recursive-transfer/exception.md)比较两个必需环的公共顶点间连边时，两环都须长 $`m=n-1`$。否则补出的短环可能正是要消去的那个环。五维这里用的是 §3 的固定法向分解，不依赖 §5 的“例外法向最多两个”。

<a name="g12"></a>

## G12 · 六维：返回固定面的最后一步能否只按步长计？

**部分重合** · [六维参数与合并](../teichmuller/all-dimensions/local/six-next.md) · [返回边对偶 §1](../teichmuller/all-dimensions/local/six-normal.md)

**不能沿用旧的线性估计。** [高维总页 §2.3](../teichmuller/all-dimensions/local/README.md)把返回步长 $`s\ge0`$ 并入普通上升总长 $`X`$ 后，靠 $`A'\le1`$ 控制增量。六维的正向补差 $`A`$ 末段斜率为 $`1.0472`$。若 $`X/4`$ 已在该段且 $`s\gt0`$，则 $`4A((X+s)/4)-4A(X/4)=1.0472s\gt s`$。

六维专稿保留返回余量 $`J(s)=2(e^s-1)-s`$。用[凸共轭的 Fenchel 不等式，见 Boyd–Vandenberghe §3.3.2](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=108)，对同一斜率 $`a`$ 分别估计至多四个普通正步和返回步。令 $`C(a)=(1+a)\log(1+a)-a`$，$`C_{\mathrm{ret}}(a)=\sup_{s\ge0}(as-J(s))`$，得到

```math
\max_{0\le a\le1.04715}
\{a(X+s)-4C(a)-C_{\mathrm{ret}}(a)\}
\le 4A(X/4)+J(s).
```

共轭不等式是已有工具；手稿还要构造不超过左边的负向补差，并与真实行价相容。六维沿用总页 §2.2 的固定面合并，环内应读六维专稿的比较。旧估计失效不等于盒子失效。

<a name="g13"></a>

## G13 · 所有维数的临界点，单面矩形台阶就能测准吗？

**仅复核（全维等式）** · [全维结论与分档入口](../teichmuller/all-dimensions/local/README.md) · [矩形台阶优化式 (4)](../teichmuller/high-limit/rect-limit.md) · [复算路线](../teichmuller/routes.md#t05)

设 $`1\le p\lt\infty`$，$`a_{ij}\gt0`$。对正有限体积、有限周长集 $`E`$，比较

```math
J(E)=\frac1{|E|}\sum_i\int w_i(x)\,d|D_i\mathbf1_E|,\qquad
w_i(x)=\left(\sum_j a_{ij}|x_j|^p\right)^{1/p}.
```

令 $`p_n`$ 为**每张严格正系数表各有一个全局最优轴平行盒**的最大指数；$`R_n`$ 只允许从最佳盒的一张面向外抬起一块矩形来挑战。手稿的结论是

```math
p_n=R_n\qquad(n\ge3).
```

在端点本身仍有保证。每个超临界指数都有一张严格正表，让一座矩形台阶击败全部盒；并非每张表都失效，也不代表任意竞争者都能换成矩形台阶。比如五维取 9 仍有普遍保证，取 10 已有严格正反例。

**相邻文献的边界。** [Cabré–Ros-Oton–Serra，式 (1.11) 和定理 1.3](https://arxiv.org/pdf/1304.1724#page=7)在凸锥内用同一个位置权计量体积和各向异性周长，法向部分由固定函数决定。这里分母不加权，每个方向还能有不同的位置权。那条 Wulff 形结论不给出上述临界指数。“仅复核”指核对手稿的推理，不对同题先例或优先权作判断。

**复核范围。** 对照[公开研究稿 ac02f75](https://github.com/YueNing0327/math-archaeology/tree/ac02f7569b1d1a807c3309a9e322d4dfc8e819ef/teichmuller)，逐段检查了面片归约、环的适用范围、各档对精确端点的覆盖和超临界反例补正。按 [G11](#g11)、[G12](#g12) 限定的范围读取，未发现推翻等式的证明缺口。原仓程序复跑通过；另以不同算法重算了部分矩形阈值、五维支付与高维标量界。高维尾段靠统一估计，不靠选几个维数外推。

在仓库根目录用 Python 3.11 或更新版本重放原仓证书：

```sh
python -B teichmuller/norm-frontier/verify.py
python -B teichmuller/all-dimensions/local/verify.py --refine 2 --side
```

第二条包含五维主证书。区间程序检验连续参数不等式，有限网格只作排错；两者均不自动验证几何归约。以上是对计算机辅助证明手稿的内部复核，不是外部同行评审或形式化验证。

[返回总表](README.md) · [继续看共同拆环](cycles.md)
