# 工具查新对照

**[三线增量查新 · a39f9dc](a39f9dc/README.md)**　[加托：保矩删点](a39f9dc/check-g11-15.md) · [肯普：Segre 截面](a39f9dc/check-k-segre.md) · [泰希米勒：多重 ζ](a39f9dc/check-t-zeta.md)

[数学考古首页](../README.md) · [肯普连杆](kempe.md) · [观测盲点](observability.md) · [加托线](gateaux.md) · [泰希米勒线](teichmuller.md) · [半圈与绕数](winding.md) · [最优盒与投影](geometry.md) · [共同拆环](cycles.md) · [素数配对](prime-pairs.md)

**给前人同样的输入，能否直接拿到我们需要的答案？** 每行只判一个具体功能。点编号看原文、定理位置和差别，点工具名看仓库里的证明或实验。

例如，Miles 早已有[重排反例](teichmuller.md#t06)，不代表他已经给出[小圆判别式](teichmuller.md#t07)。同样，六点图的[净流模三判据](cycles.md#c01)确实已有，但[两张净流相同、费用不同的表](cycles.md#c02)说明它不能替代逐边定价。

| 判定 | 怎么读 |
|---|---|
| **直接对应** | 换记号、代参或常规计算，就能得到这一行的结论或更强保证。 |
| **可推得** | 用已有结果可以推到，但要补上表中指出的归约。推导不算作原文已发表的表述。 |
| **部分重合** | 旧工具覆盖某一步、特例或较弱保证，还不能替代整项功能。 |
| **未见同题** | 在本次查过的资料中未定位到同条件、同保证的结果。不是首创认定。 |
| **仅复核** | 只核对仓库中的推导或计算，查新未定。不能据此判断是否已有同题先例。 |

## 肯普连杆

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [K01](kempe.md#k01) | [单个加角器与纯镜射](../kempe/return-law.md) | 直接对应 | Abbott 的二重覆盖；Bergman 的交换群奇偶闭包。 |
| [K02](kempe.md#k02) | [指定绕法的最少回态与末端分类](../kempe/return-law.md) | 部分重合 | 构件的双覆盖不决定共享半角网络的最优回态数。 |
| [K03](kempe.md#k03) | [自由绕圈的角差分组](../kempe/return-law.md) | 直接对应 | Bujtás–Tuza 的超星减色数就是原图最小顶点覆盖数。 |
| [K04](kempe.md#k04) | [低阶绕数检验的失效点](../kempe/moments.md) | 部分重合 | 二元低阶矩的支撑下界已有；最优子空间的半秩差距另算。 |
| [K05](kempe.md#k05) | [四杆笔尖的单侧校正](../kempe/straight/README.md) | 部分重合 | 直线逼近已有；侧杆不等长时要求挪一次笔尖且整窗不越线。 |
| [K06](kempe.md#k06) | [带公差的双圆共用轨道](../kempe/straight/README.md) | 未见同题 | 倒数配平不保证终点可行值能延伸成整批尺寸的共用椭圆弧。 |
| [K07](kempe.md#k07) | [行程图的环符号与装法数](../kempe/cognates/README.md) | 可推得 | 割设计与切换类计数已有；需补根式归约和漏类见证。 |
| [K08](kempe.md#k08) | [可达分支的最低误判次数](../kempe/cognates/README.md) | 部分重合 | 方向切换与偶度判据已有；共根时还要删可翻臂并换算测距次数。 |
| [K09](kempe.md#k09) | [肘间平方距离的全部线性关系](../kempe/cognates/README.md) | 部分重合 | Ivory 给四环等距，不给常系数关系空间的完整维数。 |
| [K10](kempe.md#k10) | [矩形网格的最少换装数](../kempe/cognates/budget.md) | 未见同题 | 差分矩阵与插值已有；同一排表须覆盖所有行列对，五列另有例外。 |
| [K11](kempe.md#k11) | [九臂抗丢行：共用或独立刻度](../kempe/cognates/fourteen.md) | 部分重合 | 独立代表和满火花框架已有；原三表每遍上限分别为 14、17。 |
| [K12](kempe.md#k12) | [九矩形筛选三装法](../kempe/cognates/triples/classes.md) | 部分重合 | Segre 格的四类线已有；两项有理余量影响满秩与每遍 18 行的可达性。 |
| [K13](kempe.md#k13) | [原三装法的连续盲点](../kempe/cognates/continuous.md) | 部分重合 | 消去截距后是 E 最优设计；指定三条行程的紧上下界另证。 |
| [K14](kempe.md#k14) | [固定中心的双翻谱与等权行数](../kempe/cognates/transfer.md) | 直接对应 | Freise–Schwabe 交互项谱直接代参；等权达到 1 对应强度 4 正交表。 |
| [K15](kempe.md#k15) | [公共曲线的维数与平均界](../kempe/cognates/triples/universal.md) | 可推得 | 低秩逼近给出通式；至少 23 种装法还依赖指定曲线的误差证书。 |
| [K16](kempe.md#k16) | [整族弱方向与单组联合设限](../kempe/cognates/triples/proof.md) | 可推得 | 分别用余维相交和半正定对偶；两种证书的取点量词不同。 |
| [K17](kempe.md#k17) | [自由三表与必含全正的最优组合](../kempe/cognates/triples/README.md) | 未见同题 | 须分开胜者下界与所有竞争组的连续上界；不限于 37 个姿态。 |
| [K18](kempe.md#k18) | [临界点的反向分支与中点解码](../kempe/random-lamp.md) | 直接对应 | 归一化后是两支反向的广义 Lüroth 编码。 |
| [K19](kempe.md#k19) | [随机钟的同清单排序锐界](../kempe/random-lamp.md) | 部分重合 | 区间分离已有；越界须用同一清单构造翻转。 |
| [K20](kempe.md#k20) | [半圈积分核与有理求积](../kempe/lamp-link.md) | 直接对应 | 泊松核去常数再缩放；末杆报时用有理 Gauss–Chebyshev 求积。 |
| [K21](kempe.md#k21) | [首两格交换的最佳参数](../kempe/lamp-link.md) | 可推得 | 控制论的一阶逼近投影给出同一标量目标。 |
| [K22](kempe.md#k22) | [整串排序门槛与首对交换最灵敏点重合](../kempe/lamp-link.md) | 未见同题 | 指定核、指定首换、任意长两种零件的交替排序；不是一般识别的门槛。 |
| [K23](kempe.md#k23) | [相位恢复与预选频率最少数](../kempe/phase-fit.md) | 部分重合 | 正负半平面分根法已有；下界还要保持混合权正和总时间分布不变。 |
| [K24](kempe.md#k24) | [换序、校准与总时间换权](../kempe/tilt.md) | 部分重合 | 翻转、正交系与指数换权有前身，不自动给出读序算法。 |
| [K25](kempe.md#k25) | [固定时刻与指数闹钟的间距差](../kempe/lamp-gap.md) | 未见同题 | 同清单比较最难分的两种排列；不保留响铃时间。 |
| [K26](kempe.md#k26) | [两档交替标记的有限长度锐界](../kempe/span.md) | 未见同题 | 六格开始有跨度限制，锐界趋向 9；同一门槛迁移到汇总钟。 |

## 观测盲点

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [O01](observability.md#o01) | [两表分离全部复相关](../kempe/cognates/transfer.md) | 部分重合 | Czerwiński 已用两个观测量分时辨认；这里共扫功率，且相位只能取通道差。 |
| [O02](observability.md#o02) | [重复斜率的最少相位表](../kempe/cognates/transfer.md) | 部分重合 | Edmonds 的划分定理覆盖计数；各块共用通道相位仍须证明同时满秩。 |
| [O03](observability.md#o03) | [中心取样的二次相位表](../kempe/cognates/transfer.md) | 直接对应 | Iosue 等定理 2.7 已写出同一组角度；16 路还可取 256 张表。 |
| [O04](observability.md#o04) | [固定响应所需表数量级](../kempe/cognates/transfer.md) | 可推得 | 分段常数逼近加低秩误差界即得平方量级；精细衰减界另算。 |
| [O05](observability.md#o05) | [共同证书的逐矩阵谱函数](../kempe/observability/certificate.md) | 直接对应 | Lo–Popescu 式 (7) 归一化后同式；还原每张表的迹后才能优化。 |
| [O06](observability.md#o06) | [共同上界的最坏倍率](../kempe/observability/gap.md) | 未见同题 | 球面投影因子已有；还要分别优化两种响应、重排预算并构造逼近族。 |
| [O07](observability.md#o07) | [Gram 森林的最少支撑保证](../kempe/observability/forest.md) | 部分重合 | Fiedler 给树型单根条件，不给最优支撑或每种含环图样的反向构造。 |
| [O08](observability.md#o08) | [单位树的单中心公式](../kempe/observability/tree.md) | 直接对应 | Fiedler 的树方差公式换算总预算即得。 |
| [O09](observability.md#o09) | [树上自由先验与多中心](../kempe/observability/tree.md) | 部分重合 | Miclo 固定树生成元；这里同时选先验和边预算，中心可在边内。 |
| [O10](observability.md#o10) | [一般图的回路数上界](../kempe/observability/cycles.md) | 可推得 | 在 O09 上逐条删边交错；固定切口和改用删点数另证。 |
| [O11](observability.md#o11) | [单环最优断边数](../kempe/observability/cycles.md) | 部分重合 | 环上重根的奇偶位置已知；为何最优时必遇重根以及恰断几边另证。 |
| [O12](observability.md#o12) | [固定段和的半圈判据](../kempe/observability/half-turn.md) | 可推得 | 把 E 最优证书写在各段斜坡上，再用 Tanigawa 的有符号环补全。 |
| [O13](observability.md#o13) | [跨段配重和临界唯一性](../kempe/observability/half-turn.md) | 部分重合 | 反周期不等式已有；Gram 解唯一不等于预算唯一，改进配方另证。 |
| [O14](observability.md#o14) | [均匀开链与五点拟合](../kempe/observability/geometry.md) | 部分重合 | 主成分下界和拉直上界已有；取等区间与五点极端折线另证。 |
| [O15](observability.md#o15) | [热环等距布点与短延迟反例](../kempe/observability/field.md) | 部分重合 | 观测区域和周期势的目标不同；较密等距网选子集已有先例。 |

## 加托线

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [GA01](gateaux.md#ga01) | [任意相位的短窗抗抵消](../gateaux/short-window.md) | 部分重合 | 相邻阶比较与有限插值已有；指定频块的无限尾项和同频碰撞须另控。 |
| [GA02](gateaux.md#ga02) | [每点、每对相邻阶的实值构造](../gateaux/adjacent.md) | 部分重合 | Bernal-González 已提出目标；[刊载配方的反例](../gateaux/adjacent-counterexample.md)与替代证明分开核对。 |
| [GA03](gateaux.md#ga03) | [正伸缩的共同中心半径](../gateaux/dilations.md) | 可推得 | 系数乘矩后，用高次范数极限和 Cauchy–Hadamard 公式。 |
| [GA04](gateaux.md#ga04) | [最少换中心次数](../gateaux/dilations.md) | 可推得 | 原刊已有统一余量和线段分步；取最小整数才是追加的一步。 |
| [GA05](gateaux.md#ga05) | [免验矩的余弦探针](../gateaux/dilations.md) | 直接对应 | 归一化后是特征函数；偶阶差分与解析带判据已有。 |
| [GA06](gateaux.md#ga06) | [连续混合的截断误差](../gateaux/dilations.md) | 可推得 | 特殊函数余项已有；再用一次 Jensen 得下界。 |
| [GA07](gateaux.md#ga07) | [正区间校正与整段恒零](../gateaux/interval.md) | 未见同题 | 同类卷积满射不直接给出宽带校正，更不自动保留指定自然边界。 |
| [GA08](gateaux.md#ga08) | [周期核的局部导数下界](../gateaux/periodic.md) | 部分重合 | 伸缩级数已有；任意相位、同频碰撞与任意短区间的下界另需处理。 |
| [GA09](gateaux.md#ga09) | [阶乘伸缩和的 Mellin 符号](../gateaux/zeros.md) | 直接对应 | 同一算子与符号均已出现；全轴反演不等于局部实现。 |
| [GA10](gateaux.md#ga10) | [复乘子在移动圆盘中的零点计数](../gateaux/zeros.md) | 可推得 | 均值定理找边界峰值，再用 Sjöstrand 计数；不是只看零点是否存在。 |
| [GA11](gateaux.md#ga11) | [门槛常数与 Specht 比](../gateaux/threshold.md) | 直接对应 | 数值恰为 Specht 比的倒数；两道优化题的目标函数不同。 |
| [GA12](gateaux.md#ga12) | [区间统一保证的锐界及等号](../gateaux/threshold.md) | 未见同题 | 稍大区间控制导数，在指定区间用同一个核实现；常数再提高就有反例。 |
| [GA13](gateaux.md#ga13) | [固定频谱权的有符号联合检验](../gateaux/gram.md) | 直接对应 | 秩一核代入 Aronszajn 包含定理；不只适用于有限个测点。 |
| [GA14](gateaux.md#ga14) | [换掉生成核，整段输出不变](../gateaux/gram.md) | 未见同题 | 短时 Fourier 衰减已有；周期核也能换成有平方可积频谱的核，须另证。 |
| [GA15](gateaux.md#ga15) | [分层极限能否消出矛盾](../gateaux/limits.md) | 可推得 | 共同谱表示成立后，用 Pták 的对偶闭性判据分离矛盾点。 |
| [GA16](gateaux.md#ga16) | [多带共用取值的联合插值](../gateaux/pick.md) | 部分重合 | 单带是 Pick 插值，拆账是下确界卷积；各带共用一张表和截尾控制另查。 |
| [GA17](gateaux.md#ga17) | [逐带实现后拼出一个公共核](../gateaux/bands.md) | 未见同题 | 同一大区间上各窄带分别可做，结论只到严格内区间。 |
| [GA18](gateaux.md#ga18) | [九点换位的能量增长阶](../gateaux/nine.md) | 可推得 | 缩点核矩阵展开配合八阶差分给出负十四次方；具体预算间隔另算。 |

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

## 半圈与绕数

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [W01](winding.md#w01) | [单环半圈的一致误差](../teichmuller/winding/README.md) | 直接对应 | Nakazi 已算出圆环商距离；覆盖提升只判能否精确开方。 |
| [W02](winding.md#w02) | [双洞两类绕数与多洞变分式](../teichmuller/winding/README.md) | 可推得 | Kato 的调和长度极值和 Bedford 的实同调半范数；再用对称、奇偶与整格最小化。 |
| [W03](winding.md#w03) | [双洞全间距唯一切换](../teichmuller/winding/transition.md) | 未见同题 | 双孔势矩阵已有；小洞从近接到贴壁只换一次，还须控制外圆通量和过渡区导数。 |
| [W04](winding.md#w04) | [三洞的内外临界点计数](../teichmuller/winding/triangle.md) | 直接对应 | Alessandrini–Magnanini 的边界半权计数取四条边界即可；不指定变号位置。 |
| [W05](winding.md#w05) | [正三角形三洞的两处分界](../teichmuller/winding/triangle-transition.md) | 未见同题 | 小洞先换绕法，再换变号所在的边界；内分界有精确式，外分界在大洞时可消失。 |
| [W06](winding.md#w06) | [单尺度奇偶平台与最长边规则](../teichmuller/winding/cluster.md) | 部分重合 | 单环界已有；合并各圈的均值下界、保留距离常数项后才能选出特殊洞。 |
| [W07](winding.md#w07) | [多尺度洞域到等高树](../teichmuller/winding/tree.md) | 部分重合 | 小孔对数矩阵和共同祖先核已有；一致误差双侧界与交换极限、最小化另证。 |
| [W08](winding.md#w08) | [排序表的最优前缀](../teichmuller/winding/tree.md) | 直接对应 | Grinberg–Petrov 的加权超度量贪心；对应辅助能量的增量，不直接最小化极差。 |
| [W09](winding.md#w09) | [不同根总量的叶势分离](../teichmuller/winding/tree.md) | 直接对应 | Murota 的层状凸函数与 Murota–Shioura 的整数交换式给出两倍树高下界。 |
| [W10](winding.md#w10) | [最大空隙与全部最优根总量](../teichmuller/winding/tree.md) | 可推得 | 由前缀和总量分离补出固定中心公式；不列尽同总量的全部叶配置。 |
| [W11](winding.md#w11) | [十洞五对的全部首阶赢家](../teichmuller/winding/ten-holes.md) | 未见同题 | 等深分界上共 34 种；异深指定例有 8 种。首阶并列不等于有限尺寸平局。 |

## 最优盒与投影

| 对照 | 仓库工具或结论 | 判定 | 最接近的前例与差别 |
|---|---|---|---|
| [G01](geometry.md#g01) | [对称权下的立方体锐界](../teichmuller/research-next/cube-symmetric.md) | 部分重合 | 盒积分已有；算出立方体的价钱不等于证明它最省。 |
| [G02](geometry.md#g02) | [线性权下的盒内求解](../teichmuller/research-next/matrix-balance.md) | 直接对应 | 取对数变量后就是经典矩阵平衡。 |
| [G03](geometry.md#g03) | [三维面上矩形判据](../teichmuller/norm-frontier/signed-bridge.md) | 部分重合 | Kleinberg–Tardos 的外包矩形法；连续变价和贴底入口另证。 |
| [G04](geometry.md#g04) | [不可见球洞的配对](../teichmuller/binary-transfer/invisible-holes.md) | 可推得 | 离散断层成像的交替顶点；相同平移球可连法向配对。 |
| [G05](geometry.md#g05) | [四维误差的两组离散极值分布](../teichmuller/binary-transfer/minimax-four.md) | 直接对应 | Klein–Metsch 已有同一对分布；连续盒公式另证。 |
| [G06](geometry.md#g06) | [随机次序投影核](../teichmuller/binary-transfer/box-kernel.md) | 部分重合 | 排序概率、有效长度和相切构造已有；还需参考盒覆盖不等式。 |
| [G07](geometry.md#g07) | [固定面检验与一般形状](../teichmuller/high-limit/cut-prices.md) | 部分重合 | 超水平集分层已有；单向入口、坐标面项及回到一般有限周长集另证。 |
| [G08](geometry.md#g08) | [生成树配平随机行](../teichmuller/high-limit/threshold.md) | 可推得 | 马尔可夫链树公式加行独立性；先使同一盒最优，再对各行取平均。 |
| [G09](geometry.md#g09) | [好坏行的联合熵分配](../teichmuller/all-dimensions/local/eight.md) | 部分重合 | 条件分组已有；用同一列熵同时控制组间错位与组内高度损失另证。 |
| [G10](geometry.md#g10) | [多方向投影的盒容量](../teichmuller/all-dimensions/packing/transport-box.md) | 部分重合 | Fréchet 最大值表示已有；要用同一个盒匹配各向投影且平均底价不升。 |
| [G11](geometry.md#g11) | [五维三角环余量与四点拼接](../teichmuller/all-dimensions/packing/five.md) | 仅复核 | 3.2% 只计一笔角度；交换定理的邻边结论限于两个均长 n−1 的必需环。 |
| [G12](geometry.md#g12) | [六维返回边的对偶费用](../teichmuller/all-dimensions/local/six-normal.md) | 部分重合 | 凸共轭已有；六维不能沿用斜率至多 1 的旧估计，须保留返回边曲率。 |
| [G13](geometry.md#g13) | [全维最优盒临界指数](../teichmuller/all-dimensions/local/README.md) | 仅复核 | 从三维起，手稿给出全形状与矩形台阶门槛相等，含端点；结论针对全部正表的共同保证。 |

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

肯普连杆、观测盲点、半圈与绕数，以及加托线、最优盒与投影的补充条目，对照[研究稿版本 ac02f75](https://github.com/YueNing0327/math-archaeology/tree/ac02f7569b1d1a807c3309a9e322d4dfc8e819ef)。

找到更早的结果，欢迎[提交线索](https://github.com/YueNing0327/math-archaeology/issues/new)或直接修改对应页。最有用的格式是：

> 条目编号 · 文献与年份 · 定理或页码 · 如何把输入对应起来 · 能得到哪项保证 · 还需哪些假设

新工具先写清输入、输出和适用范围，再给出最接近的来源。发现更强的先例时，更新对应条目和总表，保留原编号，并注明改变判断的证据。**已有公开先例、作者是否独立发现、本仓库证明是否正确，是三个不同的问题。**
