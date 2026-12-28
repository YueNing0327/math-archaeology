# 勒内·加托 · René Gâteaux

[数学考古首页](../README.md) · [原文与整理说明](dilations.md) · [从一个反例读起](cancellation.md)

**两处的函数值和所有阶导数完全相同，附近的曲线也一定相同吗？**

把同一条曲线横向压缩 1 倍、2 倍、3 倍……，按阶乘的倒数加权：

```math
g(x)=\varphi(x)+\frac{\varphi(2x)}{2!}+\frac{\varphi(3x)}{3!}+\cdots .
```

在加托的横带条件下，可以选出同一个核，让和函数在 1 到 1.5 之间恒为零，从 1.5 往右却立刻升起。于是 1.25 和 1.5 两点的泰勒级数都是零：前者确实描述了附近的曲线，后者没有。换到原点，这个和函数的泰勒级数甚至没有正的收敛半径。

## 阅读路线

| 想看什么 | 研究笔记 |
|---|---|
| 高度几乎看不见的一项，为什么会主导第 24 阶导数？ | [伸缩矩、收敛半径和换中心次数](dilations.md) |
| 离开原点，能不能在整段上完全抵消？ | [三个观察点和两种相反结果](cancellation.md) |
| 如何把有限个点的插值，推进到整个区间相等？ | [区间校正引理与自然边界](interval.md) |
| 如何计算校正项？哪些目标不能指定？ | [正定矩阵、网格收敛与导数增长界](construction.md) |
| 周期性为何会阻止整段抵消？ | [同频抵消与局部滤波](periodic.md) |
| 在一个具体例子中，相邻多阶能否同时抵消？ | [任意相位下的短窗证明与有限证书](short-window.md) |
| 每个点、每对相邻阶都能保证有一个大导数吗？ | [原公式的反例](adjacent-counterexample.md) · [替代构造](adjacent.md) · [交互对比](adjacent.html) |

## 区间门槛与位置关联

**能把两段拼起来吗？** 同一条目标曲线，在左段和右段都能精确实现，甚至重叠区已经包含整个非零部分，但找不到一个核同时实现整段。[第三轮：区间门槛](threshold.md)

| 关键问题 | 推导与复算 |
|---|---|
| 只知道导数增长率，能为哪些目标打包票？ | [严格不等式](tilted.md) · [临界值也包括在内](endpoint.md) |
| 为什么门槛不能提高？ | [乘子零点计数](zeros.md) · [单个零点的初步障碍](obstruction.md) · [达到锐界的窗口输运](transport.md) |

**一条具体曲线怎么判？** 必须比较不同位置能否由同一个核产生。有限网格上可检验给定的能量上限；不预设预算的完整判据要用极限，不能只凭有限个点下结论。[第四轮：位置关联](correlation.md)

| 从哪里开始 | 推导与实验 |
|---|---|
| 为什么任取八点都能拟合，九点一起却超过预算？ | [九点换位](nine.md) · [交互实验](nine.html)（下载后离线打开） |
| 不先猜生成函数，怎样只检验曲线的取值？ | [关联矩阵](gram.md) · [不预设大小的极限检验](limits.md) |
| 已知一组上界时，能否用有限组观测反证？ | [联合插值与半正定规划](pick.md) · [频带关联与误差控制](bands.md) |

### 回到伸缩和：拼接与延拓

[第二十一轮：局部能做，为什么拼不起来？](gluing-obstruction.md) 一条正的递增曲线，在两个重叠了 99.9% 的区间上分别能精确生成，并起来却不行。换一组端点导数符号，保留每一阶的绝对值，最大可用解析带宽能恰好翻倍。

| 问题 | 证明与例子 |
|---|---|
| 保留右端，左端能挪多远？ | [显式曲线与端点判据](endpoint_jets.md) · [单侧导数的延拓代价](jet_extension.md) · [内部约束传到端点](endpoint_propagation.md) |
| 能否为同一条曲线给出所有可实现区间？ | [按位置给保证](position_threshold.md) · [所有区间的共同分界](simultaneous_intervals.md) |
| 区间拼接与带宽拼接有何不同？ | [无限开关与拼接障碍](gluing_quotient.md) · [不缩短闭区间的窄带拼合](compatible_strips.md) |
| 每个有限正区间都能做的余弦，为什么整条半直线做不到？ | [求逆、频率与代价](half_line.md) |

### 端点导数：改符号、改大小，还是固定其中几阶？

同样是固定一半导数，锁住全部偶数阶，与每四阶锁住前两阶，能得到不同的延拓代价。先看[四正四负的例子](locked-derivatives.md)。若关心任意导数列，直接看[双弧判据](parabolic_lens.md)：把端点数据变成一个幂级数，考察它能单值全纯延拓到哪里。

| 想比较什么 | 研究笔记与工具 |
|---|---|
| 固定每阶绝对值，代价为何会跳档？ | [第二十二轮：只换正负号](derivative-signs.md) · [周期角度](periodic_sign_angles.md) · [不循环的串](aperiodic_signs.md) · [从导数到真实曲线](analytic_smoothing.md) |
| 不换符号，只改极小的量，结果还稳吗？ | [第二十三轮：只改大小](magnitude-perturbations.md) · [显式微扰曲线](perturbed_curves.md) · [精度与代价](exponential_tolerance.md) · [任意有界串的右极限](right_limits.md) |
| 哪些阶完全不能动？ | [第二十四轮：锁一半导数](locked-derivatives.md) · [两条奇偶链](parity_locks.md) · [周期锁判据](periodic_locks.md) · [稀疏锁位](sparse_locks.md) · [只准动稀疏位置](sparse_free_indices.md) |

## 有限反证：七个位置够不够？

把 129 个读数分在八个小区间。漏掉其中一区，哪怕检查其余 113 处也能过关；每区只取一个，却一定超差。这是一个[有测量误差仍成立的例子](eight-plateaus.md)。它说明**这个例子**需要八处，不等于所有曲线都要八处才能估准到 0.001。

在区间 [1,2]、半带宽与范数预算均为 1 的模型里，要把最坏的低估量限制在 0.001 以内，六点不够，八点足够，七点仍未决。测点可以根据目标挑选，模型可以在这些测点上重新拟合。[第十四轮：整段上界](inner-triangle-bound.md) · [第十五轮：从抽样回到七点问题](unbiased-compression.md)

**目前能保证什么？** 任意八处读数里挑七处，漏差不超过 [0.000900](eight_point_cost.md)；在 [1,2] 内跨度不超过 3/4 的位置上，哪怕读数任意多，也不超过 0.000999688330。对整段连续目标，已证最坏漏差介于 0.00079461811462842009319085 和 0.001050 之间。另有一个位置族已经过线：从九个参考位置中任留七个，另外两处在全段随意移动，真实漏差不超过 0.000998。

| 问题 | 研究笔记与工具 |
|---|---|
| 精确证据为什么可能一个点都省不了？ | [第五轮：反证点数](witness-size.md) · [唯一见证](unique-witness.md) · [分组公式](worst-gap.md) |
| 怎样把任意长的证据压到八处？ | [第六轮：七还是八](seven-or-eight.md) · [八点上界](eight-bound.md) · [压缩算法](eight-algorithm.md) · [示例表](eight_example.csv) |
| 在 17 处等距读数里，七点够吗？ | [第七轮：网格与连续位置](seven-grid.md) · [移位投影](shifted-projection.md) · [网格搬移](grid-transport.md) |
| 如果七点不够，反例会是什么样子？ | [第八轮：同号段](seven-signs.md) · [最坏曲线存在定理](active-set.md) · [两层投影与三割线](three-secants.md) |
| 哪些正负排列还可能漏过千分线？ | [第九轮：两头收紧](sign-runs.md) · [只剩八段或九段](remaining-runs.md) · [七点压缩实例](six-run-compression.md) |
| 任意八处与整条曲线有何区别？ | [第十轮：从八点到整段](global-gap.md) · [任意八点](arbitrary-eight.md) · [跨度至多四分之三](short_mixture.md) · [投影法的限制](hidden_cost.md) |
| 九点相消时，漏掉的长度能算回来吗？ | [第十一轮：多算一根轴](axis-bound.md) · [孤点界](single_outlier.md) · [固定质量双删公式](double-deletion.md) · [正交投影的限制](orthogonal_obstruction.md) · [多点判据](remaining_mass.md) |
| 在高漏差的八个位置之间插点会怎样？ | [第十二轮：插点与聚类](insertion-and-clusters.md) · [固定数据插点](insertion.md) · [重心不动](centroid_splitting.md) · [二阶聚类](quadratic_clustering.md) |
| 能把相邻同号位置直接合并吗？ | [第十三轮：真峰与九段](local-peak-and-nine-runs.md) · [镜像拆分反例](skew_splitting.md) · [任意分裂下的局部峰](weak_peak.md) · [定向消元](oriented_spline.md) |
| 如何把整段上界压到 0.001050？ | [第十四轮：内三角形](inner-triangle-bound.md) · [九点相消](inner_triangle.md) · [八点角度](mass_angles.md) · [内切半径](inradius.md) |
| 不知道箭头朝向，能否先分好组？ | [第十五轮：无偏压缩](unbiased-compression.md) · [无偏删点](unbiased_deletion.md) · [硬保读数](moment_preserving.md) · [方向代价](energy_budget.md) · [双删空球](empty_ball.md) · [任换两个锚](replace_two_anchors.md) |
| 一次删两种，能否比连删两次便宜？ | [第十六轮：直接双删与三锚](direct-double-delete.md) · [协方差界](covariance_bound.md) · [方向证书](directional_certificate.md) · [三个活动位置](three_anchors.md) |
| 原料种数不限，每袋只留 k 种，要付多少均方代价？ | [第十七轮：一般删点界](arbitrary-compression.md) · [证明](lorentz_descent.md) · [取等分类](equality_rigidity.md) · [连续分布](continuous_measures.md) · [有理配方](rational_allocation.md) |
| 不能取等，究竟能省多少？ | [第十八轮：从严格号到余量](quantitative-gaps.md) · [加托曲线](strict_variance.md) · [二阶表](minor_pairs.md) · [单侧方向法](one_sided_price.md) |
| 把极值配重的方向用进几何检验，能排掉什么？ | [第十九轮：移动空球](moving-the-sphere.md) · [双根判据](two_root_test.md) · [人工八列](eight_column_barrier.md) |
| 同一组九点为何能解三道不同的极值题？ | [第二十轮：八点面与交替九点](alternating-nine.md) · [九点合力等于八宽](alternating_width.md) · [最坏分布](optimal_design.md) · [接触区与分组](contact_neighborhoods.md) |

**极值配重的限制。** 对固定有限清单，若最大真差超过 0.001，则每份使它最大的配重，其合成向量长度都小于 [0.001491](tail_accounting.md)。这个数是对潜在反例的限制，不是新的全段漏差上界。[投影差与真差的区别](one_sided_price.md)

## 原始材料

1919 年《法国数学会通报》第 47 卷。研究依据是整理后的刊本，没有把刊本当成未经编辑的手稿。

- [泛函积分与势论，pp.47–70](https://www.numdam.org/item/10.24033/bsmf.994.pdf)：pp.47–48 有 Hadamard 和 Paul Lévy 的说明，pp.67–70 为 Lévy 末注。
- [无穷多个独立变量的函数，pp.70–96](https://www.numdam.org/item/10.24033/bsmf.995.pdf)：p.70 是 Lévy 的整理说明，[pp.94–96 的 §§45–46](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=26) 给出本文研究的构造。

原文提出伸缩和；上面的区间校正、周期障碍及数值构造是沿此问题展开的研究手稿，未经同行评审或形式化验证。

**后续文献。** 查相邻阶抗抵消的先例时，我们核对了 Bernal-González 2008 年论文中的一条实值构造。该目标来自后来的论文，不是加托的命题。见[查新对照 GA01–GA02](../prior-art/gateaux.md)。

## 复算

在仓库根目录运行，Python 3.11 或更新版本，以下命令只用标准库：

~~~sh
python -I gateaux/verify_moments.py
python -I gateaux/verify_filter.py
python -I gateaux/verify_interval.py
python -I gateaux/verify_adjacent.py
python -I gateaux/verify_zeros.py
python -I gateaux/verify_threshold.py
python -I gateaux/verify_correlation.py
python -I gateaux/verify_eight_example.py
python -I gateaux/compress_eight.py gateaux/eight_example.csv --compare
python -I gateaux/verify_seven_grid.py
python -I gateaux/verify_widths.py
python -I gateaux/verify_secants.py
python -I -B -X utf8 gateaux/verify_global_gap.py
python -I -B -X utf8 gateaux/short_mixture.py
python -I -B -X utf8 gateaux/verify_axis_bound.py
python -I -B -OO -X utf8 gateaux/verify_nine_runs.py
python -I -B -OO -X utf8 gateaux/verify_triangle_bound.py
python -I -B -OO -X utf8 gateaux/energy_budget.py
~~~

[第十四轮全段复算](verify_triangle_bound.py)包含 27 项新旧检查。另有[第十五轮整套复算](verify_compression.py)，其中[两处自由移动的区间核验](replace_two_anchors.py)还需要 PowerShell 7（命令名 pwsh）和同目录的 [C# 验证器](replace_two_anchors.cs)。在仓库根目录运行：

~~~sh
python -I -B -OO -X utf8 gateaux/verify_compression.py
~~~

第十六至十八轮：[直接双删复算](verify_double_delete.py) · [一般界与配方](verify_arbitrary_compression.py) · [定量缺口](verify_quantitative_gaps.py)。在仓库根目录运行（第一项另需 PowerShell 7 和同目录的 [C# 文件](three_anchors.cs)）：

~~~sh
python -I -B -OO -X utf8 gateaux/verify_double_delete.py
python -I -B -OO -X utf8 gateaux/verify_arbitrary_compression.py
python -I -B -OO -X utf8 gateaux/verify_quantitative_gaps.py
~~~

第十九至二十一轮：[移动空球](verify_moving_sphere.py) · [交替九点](verify_alternating_nine.py) · [拼接与延拓](verify_gluing.py)。仅需标准库，在仓库根目录运行：

~~~sh
python -I -B -OO -X utf8 gateaux/verify_moving_sphere.py
python -I -B -OO -X utf8 gateaux/verify_alternating_nine.py
python -I -B -X utf8 gateaux/verify_gluing.py
~~~

第二十二至二十四轮：[符号尺](sign_cost.py) · [容差尺](tolerance_cost.py) · [锁位尺](lock_cost.py)。下面三行依次检查四正四负的循环、允许微调的代价区间、每四阶固定前两阶时的结果。后两行中的 0.9 是趋零误差的根极限，不是固定的 90% 误差。锁位从第 0 阶起，1 表示固定，0 表示自由。

~~~sh
python -I -B -OO -X utf8 gateaux/sign_cost.py '++++----'
python -I -B -OO -X utf8 gateaux/tolerance_cost.py '++++----' 0.9
python -I -B -OO -X utf8 gateaux/lock_cost.py 1100 0.9
~~~

整套复算只需 Python 3.10+ 标准库：[符号与角度](sign_cost.txt) · [微扰复算](verify_perturbations.txt) · [锁位复算](verify_locks.txt)。数值核验不替代解析证明。

~~~sh
python -I -B -OO -X utf8 gateaux/sign_cost.py
python -I -B -X utf8 gateaux/verify_perturbations.py
python -I -B -X utf8 gateaux/verify_locks.py
~~~

第五至二十四轮的其他逐项命令在各篇末尾，按文中说明进入 `gateaux` 目录运行。[第十轮全段复算](verify_global_gap.py)与[第十一轮全段复算](verify_axis_bound.py)分别运行七个和八个子检查，并比对随附输出。[五根方案](five-roots.md)与候选搜索另需 NumPy，不参与上述全段上界的验证。[六段候选生成](propose_six_runs.py)会重写候选表，复核时请直接运行 [verify_six_runs.py](verify_six_runs.py)。

- [矩与积分](verify_moments.py)：对照 64 个正阶矩、连续混合的积分余项及插值积。
- [短窗检验](verify_filter.py) · [有理数证书输出](verify_filter.txt)：同时保留绝对值估计失效和通过的参数。
- [区间拟合](verify_interval.py) · [精度与截断对照](verify_interval.txt)：用 3、5、9、17 个网格点分别拟合，另用 32 个点检验。有限点残差不是整个区间的误差上界。
- [相邻两阶](verify_adjacent.py)：核对旧公式的第一阶反例、替代构造的首层网格和后续多层误差界。下载[交互对比](adjacent.html)后可离线打开。
- [乘子零点](verify_zeros.py) · [五个圆盘的证书](verify_zeros.txt)：用整数定点运算和 Rouché 判据逐盘认证。
- [门槛与拼接反例](verify_threshold.py)：核对端点比、重叠范围和逼近指数的严格间隔。
- [九点实验](verify_correlation.py) · [分组结果与整数证人](verify_correlation.txt)：两组网格各检验 511 个非空子集，计入无穷级数截断尾。
