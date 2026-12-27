# 工具查新对照

[数学考古首页](../README.md) · [加托线](gateaux.md) · [泰希米勒线](teichmuller.md) · [最优盒与投影](geometry.md) · [共同拆环](cycles.md) · [素数配对](prime-pairs.md)

**给前人同样的输入，能否直接拿到我们需要的答案？** 每行只判一个具体功能。点编号看原文、定理位置和差别，点工具名看仓库里的证明或实验。

例如，Miles 早已有[重排反例](teichmuller.md#t06)，不代表他已经给出[小圆判别式](teichmuller.md#t07)。同样，六点图的[净流模三判据](cycles.md#c01)确实已有，但[两张净流相同、费用不同的表](cycles.md#c02)说明它不能替代逐边定价。

| 判定 | 怎么读 |
|---|---|
| **直接对应** | 换记号、代参或常规计算，就能得到这一行的结论或更强保证。 |
| **可推得** | 用已有结果可以推到，但要补上表中指出的归约。推导不算作原文已发表的表述。 |
| **部分重合** | 旧工具覆盖某一步、特例或较弱保证，还不能替代整项功能。 |
| **未见同题** | 在本次查过的资料中未定位到同条件、同保证的结果。不是首创认定。 |

## 加托线

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [GA01](gateaux.md#ga01) | [任意相位的短窗抗抵消](../gateaux/short-window.md) | 部分重合 | 相邻阶比较与有限插值已有；指定频块的无限尾项和同频碰撞须另控。 |
| [GA02](gateaux.md#ga02) | [每点、每对相邻阶的实值构造](../gateaux/adjacent.md) | 部分重合 | Bernal-González 已提出目标；[刊载配方的反例](../gateaux/adjacent-counterexample.md)与替代证明分开核对。 |

## 泰希米勒线

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [T01](teichmuller.md#t01) | [有限误差相容性](../teichmuller/lab/mixed-partials.md) | 部分重合 | Young 的交换判据、区间场闭路检验；另问临界处拟合与真值是否分开。 |
| [T02](teichmuller.md#t02) | [双位置权的最优矩形](../teichmuller/lab/weighted-area.md) | 部分重合 | Nozawa 的流割对偶；最优比例及取等条件另算。 |
| [T03](teichmuller.md#t03) | [盘内对称换点](../teichmuller/symmetric/README.md) | 可推得 | 半扭提升与螺旋极值；还需在原盘确定模和扭转类。 |
| [T04](teichmuller.md#t04) | [双点移动的双侧证书](../teichmuller/lab/certify_asym.md) | 部分重合 | 条带插值已有；构造一张映射不能排除所有更优映射。 |
| [T05](teichmuller.md#t05) | [有限叶子点簇的渐近首项](../teichmuller/lab/scale-laws.md) | 可推得 | 全纯运动与交比距离；需处理内部中心未固定的尺度树。 |
| [T06](teichmuller.md#t06) | [亏格一朴素重排会失败](../teichmuller/lab/rearrangement.md) | 直接对应 | Miles 的整函数反例已否定全称说法。 |
| [T07](teichmuller.md#t07) | [小圆上的重排判别式](../teichmuller/lab/rearrangement.md) | 部分重合 | Gol’dberg 的方向矩、Miles 的旧界能判原例；一般显式误差另查。 |

## 最优盒与投影

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [G01](geometry.md#g01) | [对称权下的立方体锐界](../teichmuller/research-next/cube-symmetric.md) | 部分重合 | 盒积分已有；算出立方体的价钱不等于证明它最省。 |
| [G02](geometry.md#g02) | [线性权下的盒内求解](../teichmuller/research-next/matrix-balance.md) | 直接对应 | 取对数变量后就是经典矩阵平衡。 |
| [G03](geometry.md#g03) | [三维面上矩形判据](../teichmuller/norm-frontier/signed-bridge.md) | 部分重合 | Kleinberg–Tardos 的外包矩形法；连续变价和贴底入口另证。 |
| [G04](geometry.md#g04) | [不可见球洞的配对](../teichmuller/binary-transfer/invisible-holes.md) | 可推得 | 离散断层成像的交替顶点；相同平移球可连法向配对。 |
| [G05](geometry.md#g05) | [四维误差的两组离散极值分布](../teichmuller/binary-transfer/minimax-four.md) | 直接对应 | Klein–Metsch 已有同一对分布；连续盒公式另证。 |
| [G06](geometry.md#g06) | [随机次序投影核](../teichmuller/binary-transfer/box-kernel.md) | 部分重合 | 排序概率、有效长度和相切构造已有；还需参考盒覆盖不等式。 |

## 共同拆环

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [C01](cycles.md#c01) | [六点净流模三判据](../teichmuller/omit-two/zero.md) | 直接对应 | Locke–Witte 的 Möbius 梯判据，重编号后权重也相同。 |
| [C02](cycles.md#c02) | [三对三逐边定价](../teichmuller/omit-two/bipartite.md) | 未见同题 | 同一净流可能对应不同费用；目标是七项闭式与整拆规则。 |
| [C03](cycles.md#c03) | [最省名单最多四种环](../teichmuller/omit-two/active.md) | 可推得 | 环多面体的面与周期分层；对全部实数最优解取并。 |
| [C04](cycles.md#c04) | [必需名单及取等结构](../teichmuller/omit-two/forced.md) | 部分重合 | Chaty 的独立环结构与詹兴致的边数界；必需朝向另证。 |
| [C05](cycles.md#c05) | [固定面合查阶](../teichmuller/omit-two/fixed-face.md) | 未见同题 | Helly 型框架已有；具体阶恰为点数的一半向下取整。 |
| [C06](cycles.md#c06) | [全局合查与最小超支](../teichmuller/omit-two/upper.md) | 未见同题 | 小支撑证书已有；另证至多 n−1 组及无穷族取等。 |
| [C07](cycles.md#c07) | [分母与整份上整](../teichmuller/omit-two/single.md) | 部分重合 | 运输表交换已有；单对精确上整与全正表构造另证。 |
| [C08](cycles.md#c08) | [短记忆闭走](../teichmuller/omit-two/walks.md) | 部分重合 | 肾脏交换的闭走拆短、路径禁环已有；这里还要保住各组预算。 |

## 素数配对

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [N01](prime-pairs.md#n01) | [立方根预筛后二阶计数](../goldbach/README.md) | 可推得 | Meissel–Lehmer 的截点与二阶容斥；需分侧计命中。 |
| [N02](prime-pairs.md#n02) | [固定筛深的首次多算](../goldbach/README.md) | 未见同题 | 截断误差已知；首个发生错误的偶数依赖标签规则。 |
| [N03](prime-pairs.md#n03) | [预筛后素数对是否总更多](../goldbach/balance.md) | 未见同题 | 向量筛给出下界，不保证严格为正。**猜想，未证。** |
| [N04](prime-pairs.md#n04) | [双半素数表示的互质权重占比](../goldbach/coprime-mass.md) | 可推得 | 相同权重的一维总量已有；累计占比及其余量阶还需按共同素因子估计。 |

## 怎样补充或推翻一条判断？

首轮整理：2026-12-27，依据 12 月 26–27 日的查新记录，对照[研究稿版本 24dae54](https://github.com/YueNing0327/math-archaeology/tree/24dae544a3555118e9fc0496f816ca447e3047e8)。未列入的研究结果不作判断。例如 C05、C06 的实数结论不代表一般整数版也已查清。

找到更早的结果，欢迎[提交线索](https://github.com/YueNing0327/math-archaeology/issues/new)或直接修改对应页。最有用的格式是：

> 条目编号 · 文献与年份 · 定理或页码 · 如何把输入对应起来 · 能得到哪项保证 · 还需哪些假设

新工具先写清输入、输出和适用范围，再给出最接近的来源。发现更强的先例时，更新对应条目和总表，保留原编号，并注明改变判断的证据。**已有公开先例、作者是否独立发现、本仓库证明是否正确，是三个不同的问题。**
