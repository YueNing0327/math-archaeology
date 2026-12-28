# 沿曲线降秩：算出同一条曲线，能不能连续地换掉算法？

[一圈归位，两圈复原](loop.html) · [先试四个根的碰撞](switch.html) · [连续选择的主定理](continuous.md) · [一帧和两帧之间](signals.md) · [回到 Kempe](../README.md)

**[继续：秩与记忆怎样兑换？](memory.md)**　[调根数算最少状态](memory.html) · [两张实验台，各自不需要记忆，一起用却需要](tori.html)

**[给矩阵限速：抹掉一圈记忆要多久？](speed.md)**　[在原六次式上调节速度](speed.html) · [一次就能回来，为何反而要分成很多次？](free.html)

**把目标停住，最短路还是要反复换组。**　[一个中转位怎样逼出任意多次换组](relay.md) · [两矩阵只差百万分之六，实际至少走直线距离的 816 倍](pinch.md)

**[两次能到，最短路却要 100 次](counter.html)**　[三十次整系数实例](register.md) · [碰撞簇的精确上限](capacity.md) · [二进制进位的长度证书](counter.md)

**[从计数器到任意有限状态机](state-machine.md)**　[喂一串字母，看分岔和汇合](machine.html) · [双向通道如何选出方向](ports.md)

**[哪些距离表能精确装进同一张多项式？](metric.md)**　[自己画图，找出阻碍](metric.html) · [为什么最短路过秩二点必须换惯性](cone.md)

**[把秩上限从三放到四，距离表反而少了](four.md)**　[拖动点比较](four.html) · [平面五点的完整分类](five.md) · [单纯形的近最省次数](simplex.md)

**[三维有八张表示，就能补齐十张](three.md)**　[点选六个根的十种分组](three.html) · [四维最多十二张](dozen.md) · [把多项式去掉以后](abstract.md)

**[矩形矩阵的孤立低秩解有多少？](isolated.md)**　不限制行列数，允许相切，固定秩时总次数至多为 $\exp(O_r(\sqrt k))$。另有[只用初等工具的一阶版本](blocks.md)。

**[一次测试最少会惊动多少个分组？](segres.md)**　从两束根到任意两组一般位置的超平面；[割线指标问题的原文，§5](https://arxiv.org/pdf/2003.08481#page=21)。

**[没有分组，最后一刀还能留下多少点？](nonsplit.md)**　[没有秩一方程的十点例](nonsplit-example.md) · [首个非零矩](moment.md) · [逐点梯度限制](polar.md) · [第二方程界](codim.md) · [已证范围](budget.md) · [用两条方程构造最后一刀](pencil-cut.md)

**同一张抛物线上，有些四次读数可以用三张不同的秩二矩阵算出来。** 当两个实根相撞，再变成共轭复根，碰撞后却只剩一张。如果起初选的不是这一张，读数一直平滑，负责计算的矩阵却不得不跳变。

[打开实验](switch.html)，先选一组配对，再选一对相邻的根相撞。九种组合中三种接得上，六种接不上。试着换一个初始配对：总有某条路线会逼它跳变。

**更接近 Kempe 的是另一个例子：连碰撞都没有，为什么还会换支？** [拖动六个根](loop.html)，观察目标系数走完一圈后，矩阵中的同一格从 49 变成 9。再走一圈才回到 49。换另一种初始配对，只会把两个数颠倒。

## 1　从两根杆到一张矩阵

[Kempe 原文第 214–215 页](https://dynref.engr.illinois.edu/aml_PLMS-1875-Kempe-213-6.pdf#page=2)把待画的点和负责检验方程的点分开。沿着这条线，[幂次传递器](../observability/flat.md)里出现了一件事：我们不必复制整张矩阵，只需让它在极小向量真正走过的轨迹上给出相同读数。这里把这个问题拆出来研究，不把下列矩阵结果归给 Kempe。

设 $v(t)$ 是一列已知信号，原读数为 $v(t)^\top A v(t)$。找一张常实对称矩阵 $H$，使

$$
v(t)^\top H v(t)=v(t)^\top A v(t)\qquad\text{对整条轨迹成立}.
$$

我们不要求 $H=A$。若 $H$ 秩为 $r$，把它按谱分解，就能用 $r$ 个线性读数的带符号平方相加。若要求模拟方差，就不能用负号。若多个任务要共享读头，代价又要另外算。

## 2　核心分界：能做一次，和能做成旋钮

先看 $v=(1,t,\ldots,t^d)^\top$，目标为任意次数不超过 $2d$ 的一元实多项式。允许正负号，零输入取零矩阵。表中是保证处理**所有**目标所需的最小秩上限：

| $d$ | 每个目标单独选 | 选出的矩阵随目标连续 | 要求选法线性 |
|---|---:|---:|---:|
| 1 | 2 | 2 | 2 |
| 2 | 2 | 3 | 3 |
| 偶数，至少 4 | 2 | 3 | 4 |
| 奇数，至少 3 | 2 | 4 | 4 |

- [完整证明与算法](continuous.md)：连续改成全局 Lipschitz，连续一栏的答案不变。偶数情形不用解根，按系数迭代，$j$ 轮后误差至多为原系数绝对值和的 $4^{-j}$。[可用的构造代码](select_rank.py)。
- **多要一秩不是挑剔精度。** $d\ge3$ 时，若比连续所需的上限少一秩，在全部单位输入上，最坏误差甚至不能严格优于恒输出零。[奇数证明](odd.md)利用奇次实式总有实零点；[偶数证明](even.md)把实根分组按定向相消。$d=2$ 是真正的例外：[在指定的商范数下](quartic.md)，连续秩二的最坏误差可任意接近 $1/2$，却不能达到。
- **输入范围很重要。** 若只处理非负多项式，连续的两平方表示已经足够。若只跟一条指定的路径走，也不一定会碰到全局障碍。这里的连续是对最终矩阵的要求，并不额外要求连续标记因子或特征向量。

### 如果保证所有根都不相撞

设 $2d$ 次实二元式中有 $2r$ 个单实根和 $s$ 对非实共轭根，$d=r+s$，含射影无穷远点。现在只在这个区域里连续调节。答案又变了：

- [二秩最少回态数](returns.md)：当 $r=1,d$ 为奇数，跟随全部闭路恰有 $\binom{d-1}{(d-1)/2}$ 种可能终态。$d=11$ 时是 252 种，不是说某一条闭路需要走 252 圈。
- [多加一秩就能抹去记忆吗？](chambers.md) 上述 252 种状态可以用三秩全部消掉。但当 $r>0$ 为偶数、$s>r$ 为奇数时，三秩仍然不够。最小的例子是四个实根、三对非实根的十次式。证明把正负特征方向记成一张图，再看两种可以交换顺序的运动在树上能否同时实现。

### 如果允许系统记住来路

[有限覆盖上的状态数定理](memory.md)给出完整的二、三、四秩对照。例：有 4 个实根和 9 对非实根的二十二次式，二秩最省要 252 种状态，三秩降到 2，四秩降到 1。三秩那一位必须能区分实根的轮转。如果禁止纯实轮转改变状态，最优值会从 2 变成 **126**，不只是多用一位。

| 换一种问法 | 入口 |
|---|---|
| 什么才算记对了？状态很多能弥补记错吗？ | [状态刚性](rigidity.md) · [改用非实点作标记](marked.md) |
| 22 次式恰有两个实根时，9、30、252 分别在数什么？ | [谁先挑路，谁先装机器](period.md) |
| 路线已经给定，只在短时间内多用一秩够不够？ | [最少升秩窗口与六次式的一圈复位](fiber.md) |
| 如果给矩阵限速，哪一刻换组最划算？ | [起点处的最短曲线](sextic-distance.md) · [整圈估价](turn.md) · [不停钟的执行方案](moving.md) |
| 目标在动时，顺着换与逆着换代价一样吗？ | [高速下的第二项](second-order.md) · [有限速度的四次式](clock.md) |
| 最少次数与最短总时间能相差多远？ | [指定初值的六次式](detour.md) · [任意初值与指定时机](free.md) |
| 多对根同时靠近，最短路还要绕吗？ | [把碰撞附近的距离算成一张有限图](cluster.md) |
| 目标静止时，直线距离能预报真实行程吗？ | [两窗可达，最短路却要任意多窗](relay.md) · [任意次数的幂次损失](pinch.md) |
| 固定多项式次数，最短路能被迫换多少次？ | [指数增长和模型内精确上界](capacity.md) · [不同窗口预算的价格](register.md) |
| 不告诉矩阵终点，只给一串输入，能不能让它读对？ | [有外部读数检查的状态机](state-machine.md) · [整数实例](machine-aba.json) |
| 能把任意地点间的距离写进矩阵吗？ | [精确判据、任意精度构造和次数下界](metric.md) · [三叶星反例](star.json) |
| 放开到秩四，哪些距离仍能做到？ | [弦长判据与星形的最佳逼近](four.md) · [任意单纯形](simplex.md) · [正单纯形的有限参数](simplex-check.md) |
| 四张表示能摆成什么形状？ | [正方形最低次数](square.md) · [无三点共线](quadrilateral.md) · [三点共线加一个线外点](wing.md) |
| 为什么平面最多五点，而且必须排成两条射线？ | [平面上界](plane.md) · [经过一点的三点线](pencil.md) · [五点定理](five.md) · [任意调角](lens.md) |
| 在给定仿射维数里能摆下多少张表示？ | [三维十点刚性](three.md) · [含三点线至多七点](arms.md) · [四维十二点](dozen.md) · [八次式的五维十七点](octic.md) |
| 去掉多项式，哪些现象还在？ | [方向避开低秩](abstract.md) · [六维细化](abstract-six.md) · [任意矩形截面的总次数](isolated.md) · [分块法](blocks.md) |
| 要几次测试才能认出任意一种分组？ | [逐阶插值秩、消去权和锐界](interpolation.md) · [最小非零支撑](segres.md) |
| 为什么把两个各自能做的实验放到一起，会变得做不到？ | [双环面和系数容差](tori.md) |
| 为什么只记录零直线，绕数会差一倍？ | [Vassiliev 作者稿的一个细节](zero-lines.md) |

## 3　什么时候还可以压，什么时候必然失效？

| 改动 | 结论 |
|---|---|
| 换成任意一条实解析轨迹 | [先数乘积](classification.md)。$m$ 个独立坐标的两两乘积张成空间若恰好是 $2m-1$ 维，每个读数都可压到秩二；若更多，几乎所有读数都不能。 |
| 漏掉一个内部幂次 | [缺项分类](gaps.md)。$d\ge3$ 时最坏恰需三秩，唯一例外是 $(1,t,t^3,t^4)$，最坏恰需四秩。 |
| 抛物线变成 $z=t^2+\epsilon t^3$ | [误差的首项](drift.md)。任何非零漂移都破坏精确降秩，但若按新轨迹重新选两路，整段最坏最优误差是三阶而非一阶。 |
| 许多任务共用线性读头 | [预装还是后装](shared.md)。最高七次时，五个混合读头就能解码全部十四次输出，纯单项式至少要六个。 |
| 坚持矩阵系数有理 | [四倍角反例与修补](arrow.md)。旧传递器的一项导数没有有理秩二表示；添加在参考弧上不贡献目标留数的极点，却能为每个偶数倍恢复有理秩二。 |

## 4　换到热环：通道必须从头一起演化

在 $n=2K+1$ 维实傅里叶频带上，初始温度有不确定性。现在不要求恢复整个协方差，只要求在规定的时空位置复现温度方差。每一路是一份确定初态，按同一个热方程演化，最后把输出平方相加。

- 只看一个时刻，最坏恰需两路。两帧分别算都很容易；但要求**同一组初态**精确地通过任意两个不同时刻，最坏要 $\Theta(\sqrt n)$ 路。匀速绕行的探头沿一条连续时间轨迹，反而可能把全部 $n$ 路都辨认出来。[热环证明与九维反例](signals.md)
- 若允许固定逐点相对误差 $0<\epsilon<1$，从任意两帧到全部时空，最坏同为 $\Theta_\epsilon(\log n)$。两帧时间差可以随带宽缩小，困难的初态也允许依时间差选择。[反向热流与实零点](signals-uniform.md)
- 这依赖纯相对误差：目标为零就必须恰好为零。若初态能量有界、测量有固定正延迟，且改用固定绝对误差，所需路数可以不再随带宽增长。

## 5　复算和边界

仓库根目录，Python 3.11+，只用标准库：

~~~sh
python -B kempe/curve-rank/select_rank.py
python -B kempe/curve-rank/returns.py
python -B kempe/curve-rank/memory.py
python -B kempe/curve-rank/period.py
python -B kempe/curve-rank/fiber.py
python -B kempe/curve-rank/sextic_distance.py
python -B kempe/curve-rank/turn_bounds.py
python -B kempe/curve-rank/turn_floor.py
python -B kempe/curve-rank/moving.py
python -B kempe/curve-rank/second_order.py
python -B kempe/curve-rank/clock.py
python -B kempe/curve-rank/detour.py
python -B kempe/curve-rank/free.py
python -B kempe/curve-rank/cluster.py
python -B kempe/curve-rank/relay.py
python -B kempe/curve-rank/counter.py
python -B kempe/curve-rank/register.py
python -B kempe/curve-rank/ports.py
python -B kempe/curve-rank/state_machine.py
python -B kempe/curve-rank/metric.py
python -B kempe/curve-rank/four.py
python -B kempe/curve-rank/three.py
python -B kempe/curve-rank/arms.py
python -B kempe/curve-rank/dozen.py
python -B kempe/curve-rank/census4.py
python -B kempe/curve-rank/abstract.py
python -B kempe/curve-rank/interpolation.py
python -B kempe/curve-rank/blocks.py
python -B kempe/curve-rank/isolated.py
python -B kempe/curve-rank/segres.py
python -B kempe/curve-rank/nonsplit.py
python -B kempe/curve-rank/budget.py
python -B kempe/curve-rank/pencil_cut.py
python -B kempe/curve-rank/simplex.py
python -B kempe/curve-rank/plane.py
python -B kempe/curve-rank/pencil.py
python -B kempe/curve-rank/square.py
python -B kempe/curve-rank/quadrilateral.py
python -B kempe/curve-rank/wing.py
python -B kempe/curve-rank/lens.py
python -B kempe/curve-rank/pinch.py
python -B kempe/curve-rank/tori.py
python -B kempe/curve-rank/quartic.py
python -B kempe/curve-rank/drift.py
python -B kempe/curve-rank/gaps.py
python -B kempe/curve-rank/shared.py
python -B kempe/curve-rank/arrow.py
python -B kempe/curve-rank/signals.py
~~~

这是研究手稿。乘积空间的最小维数、非负二元式的分解、乘法映射的拓扑度和预装字典的最大秩背景都有前人结果，各篇在使用处列出。这里独立推导的是选择规则的代价、容差、缺项及热演化等具体问题，未作排他性优先权判断。脚本核对有限例子和代数恒等式，不能替代全称证明。

[最初的回态问题](../return-law.md)只数不同终态，不计沿途代价。现在能分清能不能回、至少换几次、限速后最少占用多久。还有个空缺：[六次式的整圈估价](turn.md)把最佳时刻压到了半圈附近，但最佳点是否正好在半圈？ 还有一个独立问题：在全实单根、系数归一的 $2d$ 次式上，[指数 $1/(d-1)$ 的内外距离比较](pinch.md)能否做到？
