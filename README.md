# 数学考古 · Math Archaeology

从历史文献里找可迁移的研究方法。每条路线都分清三件事：作者当年解决了什么，后人接着做了什么，以及我们换个条件后能证明什么。

**[工具查新对照](prior-art/README.md)**　哪些已有直接先例，哪些还需要另证？按具体结论查原文与差别。例如：[已有重排反例，是否已有判别式？](prior-art/teichmuller.md#t07) · [净流相同，为什么费用不同？](prior-art/cycles.md#c02)

## 05　高维临界指数：一条长环究竟需要保留多少信息？

在第 03 节的加权周长模型中，$`p_n`$ 允许任意形状竞争，$`R_n`$ 只试单面矩形台阶。研究手稿得到 **从 6 维起，$`p_n=R_n`$**。结合三、四维结果，一般严格正系数表的精确门槛只剩 **五维** 未定，现有界为 $`R_6\le p_5\le R_5`$。

- **从高维往下。** [七维证明](all-dimensions/local/seven-next.md)保留好行独占的宽度，得到 $`p_7\approx7.140519780256`$。[六维证明](all-dimensions/local/six-next.md)保留返回边的曲率，用熵与方差共同估计第二层费用，得到 $`7.916330326732\lt p_6\lt7.916330326734`$。
- **从四维往上。** [相邻两笔](all-dimensions/packing/adjacent.md)将不同尺度看见的同一处空隙合计，第一笔全付后还能付下一笔的 36%。结合[左端点转账](all-dimensions/packing/left-turn.md)与[四点配比](all-dimensions/packing/thin-ring.md)，[五维跳步判据](all-dimensions/packing/jump.md)覆盖了单位四环加任意正的均匀双向底流，五个自身单价均不受限。

- **长环归约。** 保留可用步数，局部只处理截长、错位和两层投影。由此确定 $`n(p_n-p_*)`$ 趋于 $`7.52312042502\ldots`$。[主定理与依赖](all-dimensions/local/README.md) · [截线压缩](all-dimensions/local/shorter.md) · [为什么不能丢掉环长](all-dimensions/local/blocks.md)
- **首次失效。** 指数为 7.91633 时，首次存在一张严格正权表使所有盒都输的维数是 7；指数为 6.70 时是 8，为 5.1 时是 304，为 5.075 时是 130,881。这里比较的是全部有限周长竞争者。
- **五维的其他路线。** [齐次行抽取](all-dimensions/independent/homogeneous.md) · [空线装箱与跨界拼接](all-dimensions/packing/README.md) · [单侧估计的独立核验](all-dimensions/independent/recheck_cone.py) · [固定箱子交互图解](all-dimensions/packing/fixed-box.html)（下载后离线打开）

这是含计算机辅助证明的研究手稿，未经同行评审或形式化验证。区间证书覆盖连续参数；额外的有限抽查只用来排错。在仓库根目录使用 Python 3.11 或更新版本复算：

~~~sh
python -B all-dimensions/local/verify.py --refine 2 --side
~~~

## 04　共同拆环：能否让所有方向同时达标？

从长方体问题得到一张平衡的有向流量表，把它拆成简单环。若只给恰好漏掉一个点的环记账，允许非负实数份额时，任意两组预算都能兼顾，就能兼顾全部。若改为漏掉两个点，结论就不同了。

- **六点实验。** 固定第 6 面，四环按另一个漏点分为五组。一张全正整数表的全部条件恰是 $`t_2+t_4+2t_5\ge1`$，每两组都能清零，三组一起却不行。一般固定面恰须合查 $`\lfloor n/2\rfloor`$ 组。[证明与输入](omit-two/fixed-face.md) · [六点互动](omit-two/fixed-demo.html)
- **整数与分数。** 漏一点时，整数输入总有以半份为单位的总价最优解。漏两点时，最优值可以是任意正有理数，甚至可要求所有非对角流量为正整数。[任意分母构造](omit-two/all-rationals.md) · [模三反例](omit-two/zero.md) · [换环互动](omit-two/exchange.html)
- **直接计算。** 给定一张表，可以找出单独不可免的环，也可以求共同拆法、下界证书和一种最省的补款方案。这里讨论的是环分配，不是六维几何的临界指数。[漏一点总览](simultaneous/README.md) · [漏两点总览](omit-two/README.md) · [计算器与复算命令](omit-two/tools.md)

在仓库根目录复算两轮图论结果，或检查六点预算的三项冲突：

~~~sh
python -B simultaneous/verify.py
python -B omit-two/verify.py
python -B omit-two/diagnose.py omit-two/face-six-proof.json
~~~

## 素数配对：什么时候只算两两重叠就够了？

把一个偶数写成两个素数之和，不区分次序。先筛掉含小素因子的合数，再用容斥计数。如果只减单项、加回两两交集，什么时候能保证一次不差？

- **计数定理。** 以偶数的立方根为预筛上限就足够。若固定上限，设其后的头两个素数为 $`p,q`$，按本文的左右分侧规则，首次多算的偶数恰为 $`p^2(q+1)`$。[规则、证明和首错复算](prime-pairs/README.md)
- **有限实验。** 从 4 到 10000 的 4999 个偶数，素数对都比预筛后剩下的双半素数对多。这个不等式尚未证明对所有偶数成立，不能据此推出哥德巴赫猜想。[计数恒等式与逐项核对](prime-pairs/balance.md)
- **互质占比。** 不做预筛，把两个半素数相加，能同时约去公因子的表示占多大份额？按文中权重累计，这一份额趋于零，互质部分反而占到几乎全部。[证明与反例族](prime-pairs/coprime-mass.md) · [前人结果对照](prior-art/prime-pairs.md#n04)

## 03　方向分别定价：长方体何时仍然最省？

把边界刷上不同的漆：每个坐标方向按投影面积收费，各自的位置单价由一组严格正的系数和同一个幂指数决定。这个指数多大时，还能保证每组价格都有一个全局最优的轴平行长方体？

- **三维有精确分界。** 临界指数约为 32.03301528。取 32 仍有保证；取 33，已经能构造出某一组价格，使一座薄台阶比任何长方体都省。不是说每一组价格都会失败。
- **高维极限。** 从[最初的上下界](high-limit/README.md)和[错位费估计](wall-prices/README.md)出发，研究手稿得到 $`p_n`$ 的极限为 $`5.074942517669\ldots`$，与矩形台阶阈值的极限一致；差距是 $`1/n`$ 量级。首项系数见[后续长环证明](all-dimensions/local/README.md)。[极限证明](limit-closure/README.md) · [收敛阶与有限维分界](finite-threshold/README.md)
- **四维。** 在严格正系数的坐标幂根计价模型中，跨尺度分配手稿得到 $`p_4=R_4=13.07625568974118776108\ldots`$，含有理区间证书。此前未解的切向三角环是最后一步。[原先的归约](binary-transfer/four.md) · [四维证明](cross-scale/README.md) · [临界条带互动](cross-scale/contact.html)
- **五维。** 对一族可检验的全耦合权表得到精确门槛 $`R_5=9.41089127954693724306\ldots`$。一般五维仍未解决，$`R_5`$ 对它只是上界。[递归与例外方向](recursive-transfer/README.md) · [五面互动](recursive-transfer/faces.html)
- **两两投影会漏掉什么？** 每张平面的投影测度都相同，真实费用仍可不同。改用带截线位置的统计量，可以在任意维得到参考盒上取等的下界。[本轮总览](binary-transfer/README.md) · [随机次序引理](binary-transfer/box-kernel.md) · [四维互动实验](binary-transfer/explorer.html)
- **只用盒子，最多多花多少？** 在上述计价模型中，最佳轴平行盒比所有形状的费用下确界最多高 25%，有限指数还有更紧的界。这个保证不要求先求出临界指数。[成本比上界的证明与网格核验](high-limit/box-bound/README.md)

[高维极限与证据](high-limit/README.md) · [三维分界与反例](norm-frontier/README.md) · [线性定价原型](research-next/matrix-balance.md) · [指数分界交互页](norm-frontier/phase.html) · [维数与上界交互页](high-limit/limit.html)

在仓库根目录使用 Python 3.11 或更新版本复算：

```sh
python -B norm-frontier/verify.py
python -B high-limit/entropy_limit.py
python -B high-limit/rect_limit.py
python -B wall-prices/price_constants.py
python -B wall-prices/structure_checks.py
python -B limit-closure/verify.py
python -B finite-threshold/verify.py
python -B binary-transfer/verify.py
python -B cross-scale/verify.py
python -B recursive-transfer/verify.py
```

## 02　从正方形到高维立方体

把围线问题改成围住一块立体区域。表面每一小片的成本，按它离原点的距离乘以它在三个坐标平面上的投影面积之和计算。体积相同时，球和立方体谁更省？

在这个计费规则下，**最省的是以原点为中心、面平行于坐标平面的立方体**。三维用欧氏距离，每单位体积，球花 4.5，立方体只花约 3.842368。即使不预先限制形状，若费用不超过 3.843，至少 95.45% 的体积也必须落在指定的等体积立方体内。

[研究说明与适用条件](research-next/README.md) · [任意维证明](research-next/cube-symmetric.md) · [近似最优与形状误差](research-next/cube-stability.md) · [交互页](research-next/cube.html) · [文献对照](research-next/highdim-prior.md)

这是由下面的平面实验延伸出的研究笔记，不是对泰希米勒原文的转述。位置权有对称性要求，不能把结论套到通常的表面积上。

## 01　泰希米勒

[34 项作品和后续证据](teichmuller/catalog.md) · [工具、条件与复算命令](teichmuller/README.md)

| 从哪里开始 | 可复验的问题 |
|---|---|
| [混合偏导的有限误差判据](teichmuller/lab/mixed-partials.md) | 两个斜率分别允许随距离增加的误差。它们能否同时来自同一个函数？ |
| [从斜率到加权周长](teichmuller/lab/weighted-area.md) | 同一个锐常数为什么决定了围住一块地的最低成本？ |
| [非对称双点位移](teichmuller/lab/certify_asym.md) | 单点分别移动所需畸变都小于 2，为什么一起移动却超过 4？ |
| [不同尺度的点簇](teichmuller/lab/scale-laws.md) | 把一组点压缩到一点，哪些约束还会留下可观测的代价？ |
| [重排的反例](teichmuller/lab/rearrangement.md) | 为什么将零极点分到相反方向，在另一类函数上反而更差？ |

### 两个可直接运行的例子

在仓库根目录用 Python 3.11 或更新版本运行，不必安装第三方包。

```sh
python -B teichmuller/lab/mixed_check.py 1 1 2.29 0
python -B teichmuller/lab/mixed_check.py 1 1 2.30 0
```

第一组应返回两次 YES，第二组应返回两次 NO。两个误差系数都为 1 时，分界为 $`\sqrt2+\mathrm{arsinh}(1)`$。这是在指定的**整个邻域误差包络**下判断存在性，不是从几个带噪样本恢复函数。

### 怎么读

- 数学推导与代码分开。数值区间验证的是具体计算，样例与浮点图形不能替代证明。单页 HTML 需下载后在本地浏览器打开。
- 历史证据只按已核材料标注。正文未取得时会明确写明评注、书评或同题文献。第三方文献只列出处，不在此仓库转载。
- 研究笔记不作首创声明。“没有查到直接先例”不等于“尚无人研究”。若找到更早的等价结果，应据此修订判断。
