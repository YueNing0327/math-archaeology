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

[返回总表](README.md) · [继续看共同拆环](cycles.md)
