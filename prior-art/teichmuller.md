# 泰希米勒线：旧定理能不能直接回答新问题？

[回到查新总表](README.md) · [原作目录与史料](../teichmuller/catalog.md) · [研究稿入口](../teichmuller/README.md)

这五条路线来自原作、同期书评或后继证明。下面核对的是**改变条件后**的研究问题，不把它们倒推成原作者曾提出的猜想。双点变形和函数重排各分两问。

<a name="t01"></a>

## T01 · 有限误差下，两条斜率能否同时实现？

**部分重合** · [仓库判据，§2–4](../teichmuller/lab/mixed-partials.md)

- [Young 的交换判据，见 Máté 定理 3](https://www.math.purdue.edu/~eremenko/dvi/mixedpartial.pdf#page=3)能处理余项相对距离趋于零的情形。[Edalat–Lieutier–Pattinson，定义 5.3、定理 5.19](https://users.cecs.anu.edu.au/~dpattinson/Publications/ic2013.pdf#page=22)已有矩形值场可积性的闭路检验，处理的是广义梯度包含。
- 本题输入是两个斜率和两个有限误差系数，误差包络要在**整个邻域**成立。目标是直接回答拟合是否可行，以及斜率能否真是原点的两条迭代偏导。弱解的存在不能代替第二个答案。
- **分辨用例：** 两个误差系数均为 1，斜率差的绝对值恰为 $`\sqrt{2}+\log(1+\sqrt{2})`$ 时，拟合可行，真值不可行。若一项预算为零，真值要求两斜率相等。比较端点要看证明，不能把有限位小数当精确值。

<a name="t02"></a>

## T02 · 两个方向分别定价，哪种矩形最省？

**部分重合** · [从斜率到加权周长](../teichmuller/lab/weighted-area.md) · [高维延伸 G01](geometry.md#g01)

[Nozawa，定理 4.4、4.9 及注 4.11](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7180/ojm27_04_04.pdf#page=24)给出带容量限制的连续流与割的对偶。位置和法向规范互为对偶的情形，另见 [Brasco–Franzina，定理 A.4](https://cvgmt.sns.it/media/doc/paper/1907/pstekl_final_rev.pdf#page=27)。

仓库允许两个方向使用不同的、关于坐标轴反射不变的位置范数，面积不加权。要算的是最优长宽比、最小费用和指定条件下的取等形状。写出对偶问题不等于已经算出最优比例。这里和 T01 共享一次极值计算，不据此算成两次独立发现。

<a name="t03"></a>

## T03 · 固定圆周，互换盘内两个对称点

**可推得** · [盘上公式，§2](../teichmuller/symmetric/README.md)

[Farb–Margalit，图 9.14](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf#page=277)说明环域扭转如何下降为盘上半扭。Balogh–Fässler–Platis 的 [Modulus of curve families and extremality of spiral-stretch maps](https://doi.org/10.1007/s11854-011-0007-x)（定义 4、定理 5）处理指定同伦类内的螺旋伸缩极值。

**这里的归约：** 先由两点位置确定覆盖环域的模。交换对应奇数次扭转，最小绝对圈数为 1。用常畸变的螺旋极值解，再验证能降回原盘。这解释了盘上公式的来历；未据此认定旧文已直接刊出相同的输入输出，也不能把交换公式套给任意两点移动。

<a name="t04"></a>

## T04 · 两点移动，怎样同时证明上下界？

**部分重合** · [对称拉开，§5](../teichmuller/symmetric/README.md) · [非对称证书，§2–5](../teichmuller/lab/certify_asym.md)

[Martí-Pete–Shishikura，附录 A 定理 A.1，式 (40)–(42)](https://arxiv.org/pdf/1807.11820#page=30)已有非对称上界中的条带线性插值。[Colbois–El Soufi–Girouard，引理 6.1](https://arxiv.org/pdf/1103.2863#page=13)已有相关圆柱谱权重。

给出一张可行映射只能证明某个预算够用；即便排除了某一种扭转，也不能证明预算对所有扭转都不够。这里另需处理边界残差、标号、换页相容，以及跨扭转类的统一下界。未定位到用这两项旧结果就能直接替代的整套证书。

<a name="t05"></a>

## T05 · 只固定有限个叶子，变形代价还由最难的一层决定吗？

**可推得（渐近首项）** · [尺度树，§3–4](../teichmuller/lab/scale-laws.md)

[Sinha，定义 3.20](https://arxiv.org/pdf/math/0306385#page=10)已有沿树路径乘尺度的参数化。整圈定值可用 T03 的螺旋极值工具，但几个标点不会像整圈一样把盘分开。

对只标叶子、不固定内部中心的版本，可另作如下归约：把各条边的尺度当作独立参数，用[全纯运动延拓，定理 1](https://arxiv.org/pdf/0802.2111#page=2)给同时移动的上界；从子树挑叶子形成交比，用[两次穿孔平面距离](https://arxiv.org/pdf/1802.09137#page=4)和[对数导数界，命题 2–3](https://arxiv.org/pdf/1204.0691#page=7)逐边给下界。两侧得到同一最大边首项，误差为 $`O(T^{-2})`$，其中 $`T`$ 是尺度参数倒数的对数。此处是组合推导，不能替代有限半径下带具体误差的证书。

<a name="t06"></a>

## T06 · 亏格一时，朴素重排一定更好吗？

**直接对应（全称命题的反例）** · [仓库反例，§1–3](../teichmuller/lab/rearrangement.md)

[Miles，2009，第 70–71 页，式 (1.3)–(1.5) 及其后](https://www.acadsci.fi/mathematica/Vol34/vol34pp69-108.pdf#page=2)已经给出旋转一个零点使特征函数增大的例子。原文在有极点时的比较对象不完全一样，但该反例是整函数：没有极点时两套重排一致，特征函数也等于近似函数。**这个子类已足够否定全称说法。**

仓库例子有无限列零点和极点，移动的是一个极点。构造不同，不改变全称命题已有反例的判断。这也不是对原来亏格零定理的反驳。

<a name="t07"></a>

## T07 · 不算完整乘积，能否判定两种排列谁更好？

**部分重合** · [小圆判据，§4](../teichmuller/lab/rearrangement.md)

[Gol’dberg，1960，式 (3)–(5)](https://www.mathnet.ru/eng/ivm2277)已有带符号的逆幂矩和交错扇区。[Miles，1986，式 (1.12)–(1.14)](https://msp.org/pjm/1986/122-1/pjm-v122-n1-p11-s.pdf#page=6)提供傅里叶系数估计；[2009 年论文式 (2.6)](https://www.acadsci.fi/mathematica/Vol34/vol34pp69-108.pdf#page=5)也不只有反例。

**旧界其实能判仓库原例。** 在半径 0.1 的圆上，用系数下界可得一侧至少 0.0025，另一侧的均方根上界小于 0.000711。这是把旧界代入本例的计算。

但要替代 §4，还需对任意指定的典范因子阶数、零极点全在圆外的输入，用一个方向矩及显式余项给出两侧区间，并控制离最优值的差距。两区间重叠时，这一步不作判断。本轮未找到以上保证已被同一判据直接给出。

[返回总表](README.md) · [继续看几何与投影](geometry.md)
