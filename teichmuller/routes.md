# 泰希米勒研究路线：平面变化率、高维临界指数与多洞绕数

[数学考古首页](../README.md) · [作品与工具](README.md) · [34 项原作目录](catalog.md) · [文献对照](../prior-art/README.md)

01 从原作出发。02–05 是由平面围线问题引出的研究笔记。06 另从环域的整数绕数出发。延伸结论不代表泰希米勒原作中的命题。各节的复算命令均从仓库根目录运行。

[01 平面问题](#t01) · [02 高维立方体](#t02) · [03 方向定价](#t03) · [04 共同拆环](#t04) · [05 全维临界指数](#t05) · [06 半圈与多尺度树](#t06)

<a name="t01"></a>

## 01　泰希米勒

[34 项作品和后续证据](catalog.md) · [工具、条件与复算命令](README.md)

| 从哪里开始 | 可复验的问题 |
|---|---|
| [混合偏导的有限误差判据](lab/mixed-partials.md) | 两个斜率分别允许随距离增加的误差。它们能否同时来自同一个函数？ |
| [从斜率到加权周长](lab/weighted-area.md) | 同一个锐常数为什么决定了围住一块地的最低成本？ |
| [非对称双点位移](lab/certify_asym.md) | 单点分别移动所需畸变都小于 2，为什么一起移动却超过 4？ |
| [不同尺度的点簇](lab/scale-laws.md) | 把一组点压缩到一点，哪些约束还会留下可观测的代价？ |
| [重排的反例](lab/rearrangement.md) | 为什么将零极点分到相反方向，在另一类函数上反而更差？ |

### 两个可直接运行的例子

在仓库根目录用 Python 3.11 或更新版本运行，不必安装第三方包。

```sh
python -B teichmuller/lab/mixed_check.py 1 1 2.29 0
python -B teichmuller/lab/mixed_check.py 1 1 2.30 0
```

第一组应返回两次 YES，第二组应返回两次 NO。两个误差系数都为 1 时，分界为 $`\sqrt2+\mathrm{arsinh}(1)`$。这是在指定的**整个邻域误差包络**下判断存在性，不是从几个带噪样本恢复函数。

<a name="t02"></a>

## 02　从正方形到高维立方体

把围线问题改成围住一块立体区域。表面每一小片的成本，按它离原点的距离乘以它在三个坐标平面上的投影面积之和计算。体积相同时，球和立方体谁更省？

在这个计费规则下，**最省的是以原点为中心、面平行于坐标平面的立方体**。三维用欧氏距离，每单位体积，球花 4.5，立方体只花约 3.842368。即使不预先限制形状，若费用不超过 3.843，至少 95.45% 的体积也必须落在指定的等体积立方体内。

[研究说明与适用条件](research-next/README.md) · [任意维证明](research-next/cube-symmetric.md) · [近似最优与形状误差](research-next/cube-stability.md) · [交互页](research-next/cube.html) · [文献对照](research-next/highdim-prior.md)

这是由上一节的平面实验延伸出的研究笔记，不是对泰希米勒原文的转述。位置权有对称性要求，不能把结论套到通常的表面积上。

<a name="t03"></a>

## 03　方向分别定价：长方体何时仍然最省？

把边界刷上不同的漆：每个坐标方向按投影面积收费，各自的位置单价由一组严格正的系数和同一个幂指数决定。这个指数多大时，还能保证每组价格都有一个全局最优的轴平行长方体？

- **三维有精确分界。** 临界指数约为 32.03301528。取 32 仍有保证；取 33，已经能构造出某一组价格，使一座薄台阶比任何长方体都省。不是说每一组价格都会失败。
- **高维极限。** 从[最初的上下界](high-limit/README.md)和[错位费估计](wall-prices/README.md)出发，研究手稿得到 $`p_n`$ 的极限为 $`5.074942517669\ldots`$，与矩形台阶阈值的极限一致；差距是 $`1/n`$ 量级。首项系数见[后续长环证明](all-dimensions/local/README.md)。[极限证明](limit-closure/README.md) · [收敛阶与有限维分界](finite-threshold/README.md)
- **四维。** 在严格正系数的坐标幂根计价模型中，跨尺度分配手稿得到 $`p_4=R_4=13.07625568974118776108\ldots`$，含有理区间证书。此前未解的切向三角环是最后一步。[原先的归约](binary-transfer/four.md) · [四维证明](cross-scale/README.md) · [临界条带互动](cross-scale/contact.html)
- **五维。** [五维证明](all-dimensions/packing/five.md)从跳步对应的三角环中取回余量，补上[原归约](recursive-transfer/README.md)未覆盖的内部四环。研究手稿得到 $`9.410891279546\lt p_5=R_5\lt9.410891279548`$。[早期判据互动](recursive-transfer/faces.html)只演示旧的充分条件。
- **两两投影会漏掉什么？** 每张平面的投影测度都相同，真实费用仍可不同。改用带截线位置的统计量，可以在任意维得到参考盒上取等的下界。[本轮总览](binary-transfer/README.md) · [随机次序引理](binary-transfer/box-kernel.md) · [四维互动实验](binary-transfer/explorer.html)
- **只用盒子，最多多花多少？** 在上述计价模型中，最佳轴平行盒比所有形状的费用下确界最多高 25%，有限指数还有更紧的界。这个保证不要求先求出临界指数。[成本比上界的证明与网格核验](high-limit/box-bound/README.md)

[高维极限与证据](high-limit/README.md) · [三维分界与反例](norm-frontier/README.md) · [线性定价原型](research-next/matrix-balance.md) · [指数分界交互页](norm-frontier/phase.html) · [维数与上界交互页](high-limit/limit.html)

在仓库根目录使用 Python 3.11 或更新版本复算：

```sh
python -B teichmuller/norm-frontier/verify.py
python -B teichmuller/high-limit/entropy_limit.py
python -B teichmuller/high-limit/rect_limit.py
python -B teichmuller/wall-prices/price_constants.py
python -B teichmuller/wall-prices/structure_checks.py
python -B teichmuller/limit-closure/verify.py
python -B teichmuller/finite-threshold/verify.py
python -B teichmuller/binary-transfer/verify.py
python -B teichmuller/cross-scale/verify.py
python -B teichmuller/recursive-transfer/verify.py
```

<a name="t04"></a>

## 04　共同拆环：能否让所有方向同时达标？

从长方体问题得到一张平衡的有向流量表，把它拆成简单环。若只给恰好漏掉一个点的环记账，允许非负实数份额时，任意两组预算都能兼顾，就能兼顾全部。若改为漏掉两个点，结论就不同了。

- **六点实验。** 固定第 6 面，四环按另一个漏点分为五组。一张全正整数表的全部条件恰是 $`t_2+t_4+2t_5\ge1`$，每两组都能清零，三组一起却不行。一般固定面恰须合查 $`\lfloor n/2\rfloor`$ 组。[证明与输入](omit-two/fixed-face.md) · [六点互动](omit-two/fixed-demo.html)
- **整数与分数。** 漏一点时，整数输入总有以半份为单位的总价最优解。漏两点时，最优值可以是任意正有理数，甚至可要求所有非对角流量为正整数。[任意分母构造](omit-two/all-rationals.md) · [模三反例](omit-two/zero.md) · [换环互动](omit-two/exchange.html)
- **直接计算。** 给定一张表，可以找出单独不可免的环，也可以求共同拆法、下界证书和一种最省的补款方案。这里讨论的是环分配，不是六维几何的临界指数。[漏一点总览](simultaneous/README.md) · [漏两点总览](omit-two/README.md) · [计算器与复算命令](omit-two/tools.md)

在仓库根目录复算两轮图论结果，或检查六点预算的三项冲突：

~~~sh
python -B teichmuller/simultaneous/verify.py
python -B teichmuller/omit-two/verify.py
python -B teichmuller/omit-two/diagnose.py teichmuller/omit-two/face-six-proof.json
~~~

<a name="t05"></a>

## 05　全维临界指数：一条长环究竟需要保留多少信息？

[分维证明路线](all-dimensions/local/README.md) · [Lean 主定理](lean/JointEntropy/AllDimensions.lean#L7-L9) · [公理检查](lean/verification.txt#L2111) · [复验说明](lean/README.md)

在第 03 节的加权周长模型中，$`p_n`$ 允许任意形状竞争，$`R_n`$ 只试单面矩形台阶。结合[三维](norm-frontier/critical-exponent.md)、[四维](cross-scale/theorem.md)、[五维](all-dimensions/packing/five.md)和[六维及以上](all-dimensions/local/six-next.md)，研究手稿得到 **所有整数 $`n\ge3`$ 都有 $`p_n=R_n`$**。这是对全部严格正权表的共同保证，不是说每一张表超过门槛都会失效。

- **从高维往下。** [七维证明](all-dimensions/local/seven-next.md)保留好行独占的宽度，得到 $`p_7\approx7.140519780256`$。[六维证明](all-dimensions/local/six-next.md)保留返回边的曲率，用熵与方差共同估计第二层费用，得到 $`7.916330326732\lt p_6\lt7.916330326734`$。
- **从四维往上。** [左端点转账](all-dimensions/packing/left-turn.md)和[相邻两笔](all-dimensions/packing/adjacent.md)提供了四环的支付方式。[盒容量公式](all-dimensions/packing/transport-box.md)将任意底集上的同时定价化为盒子检验；再用三角环留下的 3.2% 角度额度，配合[单行积分包络](all-dimensions/packing/five-envelope.md)及[连续参数证书](all-dimensions/packing/five-credit.md)，去掉了[早期判据](all-dimensions/packing/jump.md)的跳步限制。

- **长环归约。** 保留可用步数，局部只处理截长、错位和两层投影。由此确定 $`n(p_n-p_*)`$ 趋于 $`7.52312042502\ldots`$。[主定理与依赖](all-dimensions/local/README.md) · [截线压缩](all-dimensions/local/shorter.md) · [为什么不能丢掉环长](all-dimensions/local/blocks.md)
- **首次失效。** 指数为 7.91633 时，首次存在一张严格正权表使所有盒都输的维数是 7；指数为 6.70 时是 8，为 5.1 时是 304，为 5.075 时是 130,881。这里比较的是全部有限周长竞争者。
- **独立核对。** [反方构造](all-dimensions/independent/counter-obstruction.md)说明旧规则为何会失败；[整数流试验](all-dimensions/independent/counter-cut.md)只验证指定网格，不替代普遍结论。另一路[八次幂下界](all-dimensions/local/five-backup.md)不参与五维端点证明。
- **五维的其他路线。** [齐次行抽取](all-dimensions/independent/homogeneous.md) · [空线装箱与跨界拼接](all-dimensions/packing/README.md) · [单侧估计的独立核验](all-dimensions/independent/recheck_cone.py) · [固定箱子交互图解](all-dimensions/packing/fixed-box.html)（下载后离线打开）

这是含计算机辅助证明的研究手稿，尚未经同行评审。全维临界指数定理已有独立的 [Lean 4 证明与复验说明](lean/README.md)。区间证书覆盖连续参数；额外的有限抽查只用来排错。在仓库根目录使用 Python 3.11 或更新版本复算：

~~~sh
python -B teichmuller/all-dimensions/packing/verify_five.py --refine 2
python -B teichmuller/all-dimensions/local/verify.py --refine 2 --side
~~~

<a name="t06"></a>

## 06　半圈与多尺度树

[第 15 篇《三圆定理的加强》](catalog.md#paper-15)启发了一个不同的问题：用单值无零点全纯函数拟合每个洞要求半圈的目标模长，最小一致对数误差是多少？不是原三圆定理的直接推广。

- **从两个洞开始。** [周期变分式与电流判据](winding/README.md) · [小洞唯一切换及修正](winding/transition.md) · [双洞实验](winding/index.html)
- **三角形。** [选出一个洞，再换一条边界](winding/triangle.md) · [极限与数值区间](winding/triangle-transition.md) · [三洞实验](winding/triangle.html)
- **任意固定洞数。** [单尺度奇偶平台与最长边规则](winding/cluster.md) · [多尺度最大空隙定理](winding/tree.md) · [十洞的 34 种并列](winding/ten-holes.md) · [十洞实验](winding/tree.html) · [各洞分数不同](winding/fractional.md)
- **真实最优绕数能有多大？** [三洞绕数发散](winding/escape.md) · [固定半径无上界与最小净隙](winding/gap.md) · [固定距离比](winding/dipole.md) · [最佳线性系数](winding/interior.md) · [贴壁反例](winding/wall.md) · [固定半径实验](winding/gap.html)
- **多条缝分别控制。** [共线布局](winding/comb.md) · [显式范围](winding/comb-bound.md) · [太阳形布局](winding/sun.md)
- **可数无穷个洞。** [无限目标与有界条件](winding/infinite.md) · [一个区域内无穷多组绕数并列最优](winding/infinite-choice.md) · [逐层放大](winding/infinite.html)
- **严格指定与有限精度。** [给定无穷整数列](winding/anchor.md) · [焦点校准](winding/anchor-focus.md) · [测量精度与比特数](winding/precision.md) · [混合误差](winding/relative.md) · [精度实验](winding/precision.html)
- **连续变化与跳变。** [四洞绕数阶梯](winding/staircase.md) · [换挡点放大](winding/staircase.html) · [缝底指数](winding/staircase-strip.md) · [保周期转移](winding/transport.md) · [远端稳定性](winding/tail-stability.md)
- **两处独立输入。** [共用边界加法](winding/adder.md) · [五洞刻度与容差](winding/five-adder.md) · [贴壁卫星](winding/satellite-adder.md) · [加法实验](winding/adder.html)
- **乘除与逻辑。** [五洞乘法](winding/multiplier.md) · [同一板的四种刻度](winding/arithmetic.md) · [离线计算器](winding/multiplier.html) · [旋转卫星与整数除法](winding/satellite-product.md) · [双转角与三洞逻辑门](winding/rotor.md)
- **一次优化，多级读数。** [两路汇合](winding/cascade.md) · [任意预定有限深度](winding/cascade-depth.md) · [先加后乘](winding/sum-product.md) · [七洞逻辑](winding/seven-logic.md) · [级联实验](winding/cascade.html)
- **撤掉刻度。** [三洞比较器](winding/comparator.md) · [共线选点](winding/line-selection.md) · [等距环换型](winding/ring.md) · [渐近比例下界](winding/ring-density.md) · [两圈公约数](winding/beat.md) · [刻度的局限](winding/recoding.md) · [圆洞实验](winding/ring.html)
- **从奇环到边缘刻度。** [奇环极限](winding/ring-sharp.md) · [下一阶的精确量级](winding/ring-order.md) · [偏置实验](winding/ring-tilt.html) · [Airy 零点](winding/ring-airy.md) · [加权刻度族](winding/ring-edge-guide.md) · [半格公式](winding/ring-edge-phase.md) · [直线实验](winding/ring-edge.html)

树上的排序公式是精确的；回到等半径洞共同收拢的解析问题，通常只给出首阶渐近。有限多缝的构造让指定绕数严格胜出（整体互补除外）；无限多洞的例子允许不同的绕数同时并列。网格枚举和标量区间不替代一般证明。以下使用 Python 3.11 或更高版本及标准库。HTML 下载后可离线运行。

~~~sh
python -B teichmuller/winding/verify_winding.py --refine 1
python -B teichmuller/winding/verify_triangle.py
python -B teichmuller/winding/verify_tree.py
python -B teichmuller/winding/verify_fractional.py
python -B teichmuller/winding/verify_escape.py
python -B teichmuller/winding/verify_gap.py
python -B teichmuller/winding/verify_comb.py
python -B teichmuller/winding/verify_anchor.py
python -B teichmuller/winding/verify_levels.py
python -B teichmuller/winding/verify_precision.py
python -B teichmuller/winding/verify_staircase.py
python -B teichmuller/winding/verify_five_adder.py
python -B teichmuller/winding/verify_multiplier.py
python -B teichmuller/winding/verify_arithmetic.py
python -B teichmuller/winding/verify_rotor.py
~~~
