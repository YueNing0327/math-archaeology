# 泰希米勒：从历史问题到可复验的工具

[数学考古首页](../README.md) · [研究路线与复算总览](routes.md) · [文献对照](../prior-art/teichmuller.md)

## 奥斯瓦尔德·泰希米勒 · Oswald Teichmüller

| 研究路线 | 直接入口 |
|---|---|
| [01 原作与平面问题](routes.md#t01) | [作品目录](catalog.md) · [两种误差](lab/mixed-partials.md) · [加权周长](lab/weighted-area.md) |
| [02 从平面到高维](routes.md#t02) | [高维立方体](research-next/README.md) · [近似最优](research-next/cube-stability.md) |
| [03 方向定价](routes.md#t03) | [三维门槛](norm-frontier/README.md) · [高维极限](high-limit/README.md) · [投影错位](wall-prices/README.md) · [收敛证明](limit-closure/README.md) · [有限维分界](finite-threshold/README.md) |
| 03 的跨尺度方法 | [两两投影](binary-transfer/README.md) · [四维](cross-scale/README.md) · [五维](recursive-transfer/README.md) |
| [04 共同拆环](routes.md#t04) | [漏一点](simultaneous/README.md) · [漏两点](omit-two/README.md) |
| [05 全维临界指数](routes.md#t05) | [分维证明](all-dimensions/local/README.md) · [Lean 主定理](lean/JointEntropy/AllDimensions.lean#L7-L9) · [五维证明](all-dimensions/packing/five.md) · [盒容量公式](all-dimensions/packing/transport-box.md) · [最优盒与投影查新](../prior-art/geometry.md) |
| [06 半圈与多尺度树](routes.md#t06) | [双洞判据](winding/README.md) · [三洞相变](winding/triangle.md) · [最大空隙定理](winding/tree.md) · [十洞实验](winding/tree.html) · [无限多洞](winding/infinite.md) · [绕数查新](../prior-art/winding.md) |

后续的高维几何、拆环与临界指数按问题的来源归入此组，并非泰希米勒原作中的结论。

**研究手稿更新。** 五维的矩形台阶门槛约为 9.410891279547。结合其他维数，[手稿](all-dimensions/packing/five.md)得到所有 $`n\ge3`$ 的普遍临界指数都等于相应的矩形台阶门槛。该结论已完成 [Lean 4 形式化证明](lean/README.md)，可直接查看[全维定理](lean/JointEntropy/AllDimensions.lean#L7)和[核验记录](lean/verification.txt#L7974)。手稿尚未经同行评审。[复算命令与证据范围](routes.md#t05)

[34 项作品与后续证据](catalog.md)按全集编号列出德文原题、卷页、版本差异、实际核读材料及后续研究。这里将文献事实、由此提出的数学问题和数值验证分开；以下结果不代表发现遗稿，也不作优先权认定。

## 从一个问题开始

| 想检查什么 | 推导 | 离线交互 | 文献边界 |
|---|---|---|---|
| 两种局部变化率能否来自同一个函数？ | [误差锐界与取等](lab/mixed-partials.md) · [加权等周问题](lab/weighted-area.md) | [斜率与围线](lab/mixed.html) | [16、21、26：定义和近邻结果](notes/mixed-prior.md) |
| 钉死圆周后，同时挪动两个点比逐点挪动难多少？ | [对称情形](symmetric/README.md) · [非对称算例](lab/certify_asym.md) | [双点变形](symmetric/calculator.html) | [20、31：任务来源与相关算法](notes/prior-art.md) |
| 相邻标点缩进同一小团，约束是否消失？ | [多尺度点簇与有限树](lab/scale-laws.md) | [近点放大镜](lab/scales.html) | [23：高阶标记与有限采样](notes/jets-prior.md) |
| 旧的零极点重排规则能否直接搬到高亏格？ | [局部反例及余项界](lab/rearrangement.md) | — | [第 17 篇](catalog.md#paper-17) · [第 33 篇](catalog.md#paper-33) |
| 每个洞各欠半圈，先两两抵消总是最好吗？ | [单尺度奇偶规律](winding/cluster.md) · [十洞反例](winding/ten-holes.md) | [双洞](winding/index.html) · [三洞](winding/triangle.html) · [分团与绕数](winding/tree.html) | [第 15 篇](catalog.md#paper-15)的延伸问题 |
| 三个洞就能迫使最优绕数任意大吗？ | [固定半径与缝宽](winding/gap.md) · [线性最佳系数](winding/interior.md) · [贴壁反例](winding/wall.md) | [固定半径实验](winding/gap.html) | 自设的逼近问题 |
| 可以分别指定多少条缝？同一布局里能有无穷多种选择吗？ | [有限多对](winding/comb-bound.md) · [无限域并列最优](winding/infinite-choice.md) | [逐层放大](winding/infinite.html) | 有限指定与无限并列是两个结论 |
| 能强迫一整列绕数严格最优吗？测量时能读出多少？ | [无穷列校准](winding/anchor.md) · [有限精度容量](winding/precision.md) | [指定绕数](winding/anchor.html) · [精度与比特](winding/precision.html) | 须区分读数误差和加工偏差 |
| 为什么离 11 极近，整数最优却是 10？ | [四洞绕数阶梯](winding/staircase.md) · [窄缝指数](winding/staircase-strip.md) | [换挡点放大](winding/staircase.html) | 固定两对镜像洞，只调一条缝 |
| 只动两个输入洞，固定输出洞能读出乘积吗？ | [加法构造](winding/adder.md) · [五洞乘法](winding/multiplier.md) · [四种刻度](winding/arithmetic.md) · [三洞逻辑门](winding/rotor.md) | [加法实验](winding/adder.html) · [五洞计算器](winding/multiplier.html) | 预定有限量程，输入是位置 |
| 一次优化能把上一步的整数传给下一步吗？ | [两路汇合](winding/cascade.md) · [有限深度](winding/cascade-depth.md) · [先加后乘](winding/sum-product.md) · [七洞逻辑](winding/seven-logic.md) | [级联实验](winding/cascade.html) | 专门构造，不是任意两块板都能互插 |
| 撤掉输入刻度，还会出现什么规律？ | [从整数到读数](winding/intrinsic.md) · [奇数环同号边](winding/ring-density.md) · [两圈公约数](winding/beat.md) | [一圈与两圈](winding/ring.html) | 区分最优排列与对它的读法 |
| 奇环最优值怎样靠近 1/16？哪些边缘会出现 Airy 零点？ | [奇环修正量级](winding/ring-order.md) · [边缘刻度的判据](winding/ring-edge-guide.md) | [偏置与跳跃](winding/ring-tilt.html) · [近邻排斥](winding/ring-edge.html) | 区分全体冠军、构造词与直线模型 |

HTML 是不依赖服务器的单页工具。下载后用浏览器打开，保留目录结构以便同时查阅推导。多数页面的可调读数是浮点估算；双点默认例、有限精度码表和四洞换挡页另有脚本核验的区间或整数证书。

## 怎样复验

在本目录（`teichmuller/`）执行下列命令。Python 3.11 或更高版本，只用标准库。推导中的短命令则以各自脚本所在目录为起点。

### 1. 比较两个斜率

```sh
python -B lab/mixed_check.py 1 1 2.29 0
python -B lab/mixed_check.py 1 1 2.30 0
python -B lab/mixed_check.py 0 1 1 0
python -B lab/mixed_check.py
```

参数依次为两个误差预算与两组斜率。前三行依次返回 YES/YES、NO/NO、YES/NO，分别判断“作为拟合系数”和“还须是真实混合偏导”是否存在满足条件的函数。UNRESOLVED 指区间精度不足。最后一行自检 36 个构造、3032 个采样点及 9 个越界拒绝例。有限采样仅作检错；结论依赖整个邻域的误差假设与解析证明。

### 2. 对称双点

```sh
python -B symmetric/verify_twopoint.py
python -B symmetric/solve_symmetric.py 1/5 2/5
python -B symmetric/solve_symmetric.py 1/3 1/2
python -B symmetric/solve_symmetric.py 1/2 4/5
python -B symmetric/solve_symmetric.py --boundary-floor 1/2 4/5
```

第一行核验半径 $1/4$ 到 $1/2$ 的固定算例，所得区间向外取整为 $[1.528298,1.528313]$。通用脚本先用浮点数选系数，再用独立区间运算验证。第四行是**预期失败**：单叶性充分条件未通过，返回 NO CERTIFICATE（退出码 1）；第五行不改候选系数，只改用边界上的导数下界，得到较宽的有效区间。不要把验证失败当成无解。

### 3. 非对称双点

```sh
python -B lab/pair_motion.py
python -B lab/pair_motion.py 0.25 0 -0.25 0 -0.20 0.10 0.35 0.15
python -B lab/certify_asym.py
```

第一行跑 6 个示例；第二行按顺序输入两个源点、两个目标点的实部和虚部，只做浮点筛查。第三行独立验证第二行的固定算例，给出 $4.064015155746\le K_*\le5.231315448392$。严谨的数值包围依赖正文的几何论证，并未证明区间的任一端就是最优值。

## 史料边界

[1982 年全集目录](https://d-nb.info/810993449/04)和[1992 年评述](https://irma.math.unistra.fr/~schappa/NSch/Publications_files/1992_Teichm.pdf#page=18)用于对齐编号。已取得 7 篇德文全文及 9 篇逐文评注，二者重叠 1 篇；其余 27 篇德文原文仍待补。第 16、21、26 篇依据同期书评及勘误说明，非德文全文校勘。优先补充的材料是这三篇与第 23 篇。所有第三方资料均通过公开书目、原刊或作者链接引用，不在此目录转载。
