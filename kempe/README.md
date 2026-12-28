# 画完一圈以后：Kempe 连杆里的两种翻转

[史料与原页](sources.md)　·　[两根输入杆：拖动看复位](return.html)　·　[九臂试验台：切换装法](cognates/nine.html)　·　[连杆查新](../prior-art/kempe.md)　·　[仓库总览](../README.md)

**[找回利金 1877 年的机械求根札记](liguin.md)**　[试着调一格](slots.html) · [为什么多一格反而少调半台](slots.md) · [半径与量程的最优交换](slot-range.md) · [保留纵坐标，一次定位单错](slot-fault.md)

**[求根机上另一根杆，恰好是校准用的钟](slot-clock.md)**　同一个比例既决定调槽公式，又决定另一根杆的瞬时转速。按那根杆的转角加权，多个误差就能分别读出。

**[各格比例不同，首杆计时，末杆报时](unequal.md)**　[试试换装](unequal.html) · [为什么换序可能完全看不见](exchange.md) · [漏记一次，怎样读回比例和顺序](read-order.md) · [只装一半就要用，怎样设计](early-stop.md)

**[只摆一个姿态，改一处认两格](chord-probe.md)**　[动手：把弦放回圆上](chord.html) · [只看横坐标](projection.md) · [两档同时装，六格为何能完全装反](two-level.md) · [每一种格数的锐界](span.md)

**[换成一串随机等待：把总时间折回来](reflected-wait.md)**　同一条弦怎样从平均读数里找出慢站？[混合了几种速度，要测几个频率？](phase-fit.md) · [把读数加起来，反而应该换一只钟](shared-clock.md)

**[只改一只钟，能不能找回顺序？](skew-clock.md)**　[八站全频碰撞](skew-collision.md) · [两只钟的首选检验](double-skew.md) · [从 Esscher 1932 到总时间换权](tilt.md) · [留一个折点，从两头读整串](edge-clock.md)

**[只剩一盏灯，什么时候看？](lamp.html)**　[固定时刻的临界点](one-lamp.md) · [随机闹钟的逐位读法](random-lamp.md) · [为什么一个有阶乘，另一个没有](lamp-gap.md)

**[从随机闹钟回到连杆：一次扫角只留一个数](lamp-link.md)**　两种零件、任意长度，怎样挑一把横坐标刻度？旧的第一谐波读不出的两种装配，换刻度就能分开。 · [读序工具查新 K18–K26](../prior-art/kempe.md#k18)

**[走错支后，速度和加速度全能接上](toggle/README.md)**　[七杆的四、五、六、八阶](toggle/contact.md) · [怎样摆点才对转动最敏感](toggle/plate.md) · [单位球里的五点定理](toggle/five.md)

**[继续深挖行程图](cognates/next.md)**　为什么可以任丢五行，测起来仍不稳？[原三种装法的连续极限](cognates/continuous.md) · [任意矩形的换装预算](cognates/budget.html) · [向单探测器干涉测量迁移](cognates/transfer.md)

**[把连杆拿掉：批量寻找观测盲点](observability/README.md)**　同样十二个站、两条额外信息，为什么排成链必须跳过两条边，接成环却每条边都要测？[动手分预算](observability/chain.html) · [树上多中心定理](observability/tree.md) · [共同证书的最坏误差](observability/gap.md) · [观测查新](../prior-art/observability.md)

**[Lean 形式化：显式谱体的极边界](lean/fawzi-polar/README.md)**　从[圆接触](observability/contact.md)出发，研究 Fawzi–Safey El Din 的显式构造问题。[A 路：平方网格](lean/fawzi-polar/Fawzi/RouteA.lean) · [B 路：秩簇投影](lean/fawzi-polar/Fawzi/RouteB.lean) · [核验记录](lean/fawzi-polar/verification.txt)

**[沿曲线降秩：读数归位，矩阵为什么没有回来？](curve-rank/README.md)**　六个根没有相撞，走完一圈，矩阵的一格却从 49 变成 9。第二圈才复位。[无碰撞的两圈实验](curve-rank/loop.html) · [根相撞时的跳变](curve-rank/switch.html) · [最少回态数](curve-rank/returns.md) · [热环方差的通道压缩](curve-rank/signals.md)

十九世纪的难题是让笔尖走对。这里把笔尖遮住，改看另外两件事：**输入已经归位，背后的机构还记得走过哪条路吗？某个关系试遍了整段运动，换个装法还能相信吗？**

这两件事方向相反。第一件事里，我们要消除多余的翻转；第二件事里，我们得故意翻几根杆，才能查出一个貌似永远成立的关系是假的。共同的办法是先标出哪些量在翻转下变号，再问哪些变号能一起发生。第一条线的翻转是沿路连续发生的；第二条线中有些翻转恰恰非得重新装配才行。

## 最值得先看的反例

两点之间接四条各有一个肘的折臂，再用第五条限制两点能拉开多远。四个肘都朝上时，有两段肘间距离一样长。**从这个装法出发，把能走的姿态全部走遍，仍然分不出两段距离。** 拆开翻转第一肘，在相同端距 6 下，两段距离的平方却从同为约 4.47 变成约 57.28 和 4.47。

问题不在采样密度。把每条折臂画成一条连接“最短伸距平方”和“最长伸距平方”的边，四条臂刚好画出一个环。第 5 条把会让它们翻肘的端点挡住了。这个环不仅解释反例，还能算出**最低几次的关系会骗过试验**。[行程图判据、证明与杆长](cognates/README.md)

### 把反例反过来用：设计一个能查出问题的试验

对任意一套行程上下限排成完整三乘三网格的九臂机构，每个姿态读全部 36 个肘间平方距离。若要检验它们之间所有带常数项的常系数一次关系，**3 种装法、37 个姿态必要且足够**，且两个下界能同时达到。只用两种装法，哪怕每种都测完整个开区间，也必有非零关系漏检。这里一次装法指各肘朝向固定，不是一个采样点。

- [打开九臂试验台](cognates/nine.html)：端距平方保持 46，先选第 5、6 肘，依次切到 0、6、11 号装法。只翻一肘时，平方距离从约 1.38 增到 78.64；两肘同时翻又回到 1.38。可导出全部 37 行浮点数据。
- [试验排法与证明，第 5 节](cognates/design.md)：三乘三网格用函数空间证明 37 个姿态存在。给出的整数杆长实例还同时把端距种数压到了 13，用整数乘积和严格误差界证满秩，不靠浮点秩。若允许系数随端距平方任意有理变化，改用整段检验；一次、二次、三次及以上所需的最少装法分别为 **3、11、16**。
- **能迁移的部分。** 只有几路距离可读时，另画一张测量图，两图合用就知道最早可能漏检的次数。对完整的 $r\times s$ 行程网格、两边均至少 2、读全部肘距的平方，允许有理配重的一次关系只用 $\max(r,s)$ 种装法就够，而且最优。网格指端值的组合，不是把实体机构摆成方阵。

## 从 Kempe 的加角器，到整台机器的最低成本

计算同一个方向 $\theta+2\phi$，两根输入同时转一圈。按“倍角再相加”接，辅助杆走了一圈半；先反射 $\theta$ 得 $-\theta$，再关于 $\phi$ 反射，就全回来了。[离线互动页](return.html) 展示角度关系；[实际定长边表的坐标复算](bars.md) 中，默认姿态甲 39 个点有 18 个没回来，乙 30 个点全部回来，输出始终一样。

**怎样知道改到头了？** 把每个频率的奇系数挑出来，必要时补一个固定参考，使总数为奇。给输入分组，要求每个频率在各组内两两消去后只剩一项。再看每一组输入在允许的绕法上有哪些奇偶差，相互独立的差有几位，最优接法就需要记住几位。我们证明了下界，也给了用共用半角杆接到下界的办法。

| 想弄清什么 | 去哪里看 |
|---|---|
| 任意多输出、可有反馈的有向角网络，最少有几种回态？允许误差时丢哪几项？ | [回态定律与均方误差公式](return-law.md) |
| 带撑、平移、共线时，辅助点会不会偷偷多出状态？ | [从角关系到杆件](bars.md) |
| 输入只是合矢量末端的多项式，能否不展开就算成本？ | [三杆以上的奇偶分类与两杆六次例外](endpoint.md) |
| 任意两条回路都能分别兼顾，所有回路能不能共用？ | [七方向反例，以及单个频率就能让二阶检验任意低估](moments.md) |

这里的最优性针对**所有装配都要给对读数**的镜射、固定相移与有向半角网络，不是任意平面机构的杆数下界。若允许挑好初始分支且不问其他分支，反例表明成本可以完全消失。

## 第三条线：杆做得不一样长，只挪笔尖行不行？

Kempe 讲义里的 4:5:2 四杆只画近似直线。把两根侧杆做成不等长，要求笔尖仍在中央碰线，且在短杆角度正负 90° 的整个范围里不落到线下。可行时笔位是唯一的。推广到两个移动圆心后，允许设置的上、下界乘积固定，像一个反演器。用这个性质可设计达到最大容许幅度的椭圆轨道。还得到反例：两种尺寸各自都能做到 1，共用一条轨道只能做到 0.96211 到 0.96212 之间。[单侧校正、整段证明与反例](straight/README.md)

## 原文和这里的推导怎么分？

[顺着原文追溯](sources.md)：1876 年论文 p. 213 的脚注把人带回 1874 年署期的六杆接法，后者末节又指回 1872 年求方程实根的构想。另一路从 1878 年共轭四件机构图 9 出发。单个加角器的双覆盖、纯反射的奇偶闭包、三元超图的顶点覆盖等式、Ivory 共焦等距都有前人直接结果。各文分别列了出处与差异。

这是一组研究手稿。这里给出的新提问和独立推导尚未做穷尽性优先权核查，也未经同行评审。计算机辅助的整数证明、有限抽查、浏览器演示和实体试验是四件事；本轮没有造实物。

## 复算与换题

在仓库根目录，用 Python 3.11 或以上运行，不需第三方包。各个 HTML 下载后本地打开即可。

~~~sh
python -B kempe/verify.py
python -B kempe/bar_check.py
python -B kempe/slots.py
python -B kempe/slot_fault.py --self-test
python -B kempe/slot_clock.py
python -B kempe/unequal.py
python -B kempe/unequal_clock.py
python -B kempe/clock_trigger.py
python -B kempe/fixed_angle.py
python -B kempe/one_missing.py
python -B kempe/read_order.py
python -B kempe/blind_chain.py
python -B kempe/early_stop.py
python -B kempe/chord_probe.py
python -B kempe/projection.py
python -B kempe/two_level.py
python -B kempe/span.py
python -B kempe/reflected_wait.py
python -B kempe/phase_fit.py
python -B kempe/wait_gain.py
python -B kempe/skew_clock.py
python -B kempe/skew_collision.py
python -B kempe/tilt.py
python -B kempe/edge_clock.py
python -B kempe/one_lamp.py
python -B kempe/random_lamp.py
python -B kempe/lamp_gap.py
python -B kempe/lamp_link.py
python -B kempe/toggle/contact.py
python -B kempe/toggle/plate.py
python -B kempe/cognates/verify.py
python -B kempe/cognates/design.py
python -B kempe/cognates/finite.py
python -B kempe/straight/verify.py
~~~

[求解器](solve.py) 每个 `--target` 给一行净整数频率，每个 `--loop` 给一条输入绕数生成元，省略绕数即独立自由旋转。下例要 $\theta_1+\theta_2$ 和 $\theta_2+\theta_3$，只要求同绕时复位。输出 1 种回态，但用此接法允许各自自由转则有 4 种。删掉 `--loop 1 1 1` 改按独立旋转优化，会得到 2 种而非 4 种。

~~~sh
python -B kempe/solve.py --target 1 1 0 --target 0 1 1 --loop 1 1 1
python -B kempe/cognates/verify.py 5,4 6,5 6,3 7,4 6,1
~~~

`groups` 是分组，0 是固定参考。`half_axes` 的每对指一根共用半角杆；每个配方从 `start` 出发，`add_pair` 每对加两角之和，`add_twice` 每项 `[i,h]` 加 $2h\theta_i$。搜索每遇到一个不合格奇集，至少得合并它的某两个奇块；只试涉及前两个奇块的配对就够，因为至多有一个奇块能单独留下。合并不会降低已经产生的秩，故可剪枝。最坏仍为组合搜索，宜用于小问题。第二条命令按每臂一对杆长，输出单支与整条连通分支的诊断。
