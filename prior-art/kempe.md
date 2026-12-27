# 肯普连杆：输入归位、关系成立、测得稳定，是三件事

[回到查新总表](README.md) · [肯普线索与原页](../kempe/sources.md) · [研究入口](../kempe/README.md) · [九臂装法图](../kempe/cognates/triples/README.md)

**回态**问输入绕一圈以后，内部角还可能在哪些位置。**换装**则是主动翻转若干肘，重做一遍试验。一次装法可在整个行程上取很多姿态。以下分别比较精确判定和带误差时的分辨能力，不把理论响应当作仪器精度。

<a name="k01"></a>

## K01 · 加角器的两种朝向与纯镜射的奇偶限制

**直接对应** · [角运算](../kempe/return-law.md) · [带撑实现](../kempe/bars.md)

[Abbott，命题 3.7，p. 38](https://web.mit.edu/tabbott/www/papers/mthesis.pdf#page=38)已说明：两个镜射器相接构成加角器，删掉半角节点的投影是二重覆盖。只允许镜射 $`2a-b`$ 时，[Bergman，§8 式 (8.2)](https://math.berkeley.edu/~gbergman/papers/inv_qndl.pdf#page=15) 的交换群结果给出相同的闭包条件：以零角为参考，整数系数中至多一项为奇数。

这是单个构件和纯镜射的结论。多根半角杆可共用，不能把所有二重选择简单相乘。

<a name="k02"></a>

## K02 · 指定一组绕法，整台网络最少有几种回态？

**部分重合** · [回态定律 §§1–4](../kempe/return-law.md) · [末端多项式分类](../kempe/endpoint.md) · [有限复核](../kempe/verify.py)

与 [K01](#k01) 不同，允许有向半角、固定相移与反馈；要求全输入域、所有装配都给出指定方向或余弦线性读数。仓库把净频率补成系数和为一的向量，要求每个频率恰有一块的系数和为奇数。对每个合格分组，在允许绕数的模二空间上计算同块坐标差的秩，最小秩为 $`c`$ 时，最少回态为 $`2^c`$。下界须管住任意网络，上界须造出共享半角树。容许误差时，按每个输入的最坏装配平方误差再作均匀平均，§4 用符号正交性把最低损失化成不合格频率的能量和。若准许先挑对一个装配分支，下界不再适用。

[Kempe，1876，图 5–6，pp. 214–215](https://dynref.engr.illinois.edu/aml_PLMS-1875-Kempe-213-6.pdf#page=2)给出两杆末端的坐标代入，不是最少回态分类。对至少三根正长杆独立绕圈，偶部非常数、仅奇部非线性、仿射三种情形的指数依次是 $`n-1,n-2,0`$；等长两杆则有六次非径向例外。它们是对指定多项式读数的要求，不是对其零集的要求。

<a name="k03"></a>

## K03 · 自由绕圈，目标全是两两角差

**直接对应（分组问题）** · [回态定律 §3 例二](../kempe/return-law.md)

把每条目标边 $`ij`$ 变成三元集合 $`\{0,i,j\}`$。恰有一块为奇，等价于不允许三点全异色。[Bujtás–Tuza，§4.2 命题 12](https://arxiv.org/pdf/1310.7964#page=14)给出这种共同含中心的超图的减色数，正是去掉中心后原图的最小顶点覆盖数。**这是回态指数，不是回态数。** 五元集合分成 $`2+1+1+1`$ 虽有同色对，却还剩三块奇数，不能照搬。

<a name="k04"></a>

## K04 · 两两绕数检验最早何时失效？

**部分重合** · [低阶检验与反例](../kempe/moments.md)

将一个增广奇集的线性签名再补上它们的和，按模二抵消重复项。若所有不超过 $`h`$ 阶的矩都为零，非空剩余支撑至少有 $`2^{h+1}`$ 个点。这是 [Ravagnani，《Coding Theory》推论 6.8、定理 6.9，印刷页 67](https://a.ravagnani.win.tue.nl/coding%20th/Coding_theory_notes.pdf#page=68) 中二元 Reed–Muller 对偶与最小距离的应用。故二阶检验首个可能漏掉的奇集大小是七，三维二元立方体去掉原点即给例子。

另一个问题是**要舍掉多少个绕数方向**。支撑下界本身不判定最优子空间；研究稿另列十一点时根空间已通过但半秩仍少算一位、十三点时可少算两位的单奇集例子。这里的点数不是杆数。

<a name="k05"></a>

## K05 · 四杆笔尖只挪一次，整段都不越线

**部分重合** · [单侧校正 §§1–2、5](../kempe/straight/README.md) · [有理比较](../kempe/straight/verify.py)

[Donelan–Scott，§1](https://homepages.ecs.vuw.ac.nz/~donelan/papers/rip4b.pdf#page=1) 已区分局部拐点和全程直线逼近；[VDI 2728 第 2 部分，公开预览 pp. 2–3](https://www.vdi.de/fileadmin/pages/vdi_de/redakteure/richtlinien/inhaltsverzeichnisse/2355834.pdf#page=2)讨论对称直线导引。这里允许两侧杆不等长，要求中央碰线且高度始终不低于中央，不限制向上偏多少。

底座长 4、短杆长 2、短杆偏角不超过 90 度时，设 $`p=(L_l^2-L_r^2)/36`$、$`q=|p|`$，中央高度 $`h`$ 为正。研究稿由中央导数锁定唯一笔位，再给出整窗充要条件 $`(h/4+q)^2+q^2\le1`$。角窗再扩大时，只查中央和两端会漏掉越线。

<a name="k06"></a>

## K06 · 两圆心轨道可以重选，一批尺寸能否共用？

**未见同题** · [最优椭圆与共用轨道 §§2–4](../kempe/straight/README.md)

这一步放开 [K05](#k05) 中的四杆轨道。给定圆心纵向偏移 $`w`$，两圆半中心距平方相对中央的缩量 $`t`$ 有上下两界，乘积为 $`h^2w^2`$。倒数配平和一维区间求交是初等步骤。关键是容许逐点倍数扰动时，把终点可行值 $`T`$ 按 $`T(w/W)^2`$ 延至全程，并在最大幅度 $`W`$ 达到上界。

对多边形内一批尺寸，每件能各自校正笔位，但须共用标称轨道。还要证明只查顶点的终点区间是否相交即可。上述直线导引文献未给出这套带公差的同轨判据；它不保证任意给定轨道可行。

<a name="k07"></a>

## K07 · 最短混淆字与全次数所需的环符号数

**可推得** · [行程图 §3](../kempe/cognates/README.md) · [有限枚举](../kempe/cognates/verify.py)

行程图把每条臂的最短、最长伸距平方连成一条边。对端值根作解析延拓，绕过一个根就反转相应顶点的所有关联边。至此，[Aoki–Hibi–Ohsugi，命题 2.5、定理 2.6](https://arxiv.org/pdf/1302.2882#page=12)的割设计给出基本环的符号关系；[Solé–Zaslavsky，定理 8](https://people.math.binghamton.edu/zaslav/Tpapers/cas.sidma1994.pdf)给出带标号图的切换类数。若独立环数为 $`b`$，类数就是 $`2^b`$。这是类数，不是单个类里的符号表数。

要把它读成检测任意次数假关系的最少装法数，还须证明一类测遍开行程就够，且漏一类时能用基本环的符号积构造只在该类非零的关系。只测一次关系时不要求遍历全部类。

<a name="k08"></a>

## K08 · 测遍一条可达分支，最低几次会认错？

**部分重合** · [行程图 §§2–3](../kempe/cognates/README.md) · [测量限制](../kempe/cognates/design.md)

[同端并臂的根式表示](https://bnaskrecki.faculty.wmi.amu.edu.pl/rigidity/book/concept-k2m-configuration-genus.html)在二次式两两互素时研究构形曲线；这里恰要保留共根。[Sitharam 等，定义 4、定理 7–8](https://arxiv.org/pdf/1112.6008#page=8)研究定向区间与极端构形，其一般性条件排除了多对相邻杆同时共线。[Neves，定义 2.2 后](https://www.mat.uc.pt/preprints/ps/p2031.pdf)已有奇指数边集之差是否形成偶度图的同类判据。

仓库区分固定符号和走遍连续分支。共同最短伸距为正时，后者先删去能在共同端点变平的臂，再求最短环长 $`g`$。允许端距平方的有理函数配重，最早误判的次数为有向面积量 $`g/2`$、全体肘间平方距离 $`\lceil g/4\rceil`$；无环则无此误判。这里另需可翻臂独立换向及距离与面积量两两乘积之间的换算。

<a name="k09"></a>

## K09 · 四环等距能否穷尽所有常系数关系？

**部分重合** · [全部关系 §4](../kempe/cognates/README.md)

[Akopyan–Izmestiev，定理 2.3](https://arxiv.org/pdf/1903.04929#page=4)的 Ivory 引理已经给出共焦格两条对角线等长。固定两端时，杆长之和与差分别给出共焦椭圆和双曲线，四环上的正向等距是直接应用。

在无重边、长杆同端且所有肘同侧的分支上，仓库还把所有肘间平方距离的常系数线性关系分类。维数是四环数，再加每对同侧顶点的共同邻点数超过 2 的部分之和。要排除遗漏，须按奇端值集分组，再用共同端值的一次插值；一条 Ivory 等距式不够。

<a name="k10"></a>

## K10 · 矩形网格至少要换几种装法？

**未见同题** · [换装定理](../kempe/cognates/budget.md) · [五列例外](../kempe/cognates/five.md) · [两行另表](../kempe/cognates/two-rows.md)

取完整 $`r\times m`$ 行程网格，$`3\le r\le m`$，长杆同端。测全部肘间平方距离的一次关系，权重与截距是端距平方的至多 $`p`$ 次多项式。一般尺寸的最少装法数为

```math
\max\{1+\lceil\log_2m\rceil,\ m-\lfloor m/(p+2)\rfloor\},
```

但 $`m=5,p=3`$ 须另判：三行且可自选首装时 4 种够，指定首装全正则要 5 种；四行、五行均要 5 种。

[Colbourn 等，定理 2.2](https://www.uni-due.de/imperia/md/content/members/van_tran/cmtwnew.pdf#page=3)已用有限域乘法表生成差分矩阵；[Gallivan 等，式 (1.5)](https://perso.uclouvain.be/paul.vandooren/publications/GallivanVV04.pdf#page=2)给出单侧切向插值的形式。这里要求同一张表同时服务所有行对与列对，既消除矩形冲突又保证带端值的插值单射，还须控制剩余有理项。无冲突不自动保证任意尺寸满秩。

<a name="k11"></a>

## K11 · 九臂共用刻度与独立取点，容量为什么不同？

**部分重合** · [独立配额](../kempe/cognates/quotas.md) · [同步删行](../kempe/cognates/fourteen.md) · [整数实例](../kempe/cognates/fourteen.py)

[Rado 独立代表定理，Schrijver 推论 41.1c](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-41%3AMatIntersection.pdf#page=3)可直接处理各装法独立选点时的配额：按配额复制各候选集，再验各子族的秩。要求 42 行任留 37 行都独立，即 [Alexeev–Cahill–Mixon，p. 4](https://arxiv.org/pdf/1110.3548#page=4)讨论的满火花框架（full spark）抗任意 5 行丢失。

原九臂固定三种装法，规范化掩码为 0、160、207。要求三遍等量且任留 37 行独立，每遍独立选位置最多 17 个，三遍共用同一套刻度则最多 14 个。后者每个位置同时决定三行，不能直接套独立选点的结论。脚本核对一套 42 行表的 850,668 种删法；一般位置的存在性和第 15 个共用刻度必失败要看证明。

<a name="k12"></a>

## K12 · 允许改选三张表，哪些能排除所有精确假关系？

**部分重合** · [三表分类](../kempe/cognates/triples/classes.md) · [系数展开与枚举](../kempe/cognates/triples/classes.py)

[Saniga 等，§3.1 表 2](https://arxiv.org/pdf/1403.6714#page=5)已有二元三乘三 Segre 格的 35 条普通 Veldkamp 线及四类分类。格的几何类型不直接给出测量秩：根式相消后，还有两个有理系数能把某些关系分开。

在原九臂整数尺寸下，九个小矩形中不能有三遍都正的，三遍都负的至多两个。由此 2,763,520 组中有 720,896 组整段满秩。改选装法且各遍独立选点时，8,192 组可把 [K11](#k11) 的每遍 17 个提高到 18 个。不是三遍共用 18 个刻度，也不说明这些表最稳。

<a name="k13"></a>

## K13 · 固定三种装法，为什么测遍全程仍不稳？

**部分重合** · [连续行程证明](../kempe/cognates/continuous.md) · [整段证书](../kempe/cognates/continuous.py)

九臂的 36 路平方距离按中心处变号幅度归一化，行权非负、总和为一。单位系数组合允许另调截距，最小均方根残差记作 $`\gamma`$。设 $`z`$ 为加权截距列、$`X`$ 为其余加权列，行均乘权重的平方根。则

```math
\gamma^2=\lambda_{\min}\big(X^\top X-X^\top z(z^\top z)^{-1}z^\top X\big).
```

这正是消去干扰参数后做 E 最优设计，参见 [Rosa–Harman，p. 6 的 Schur 补](https://arxiv.org/pdf/1504.06079#page=6)与 [Dette–Grigoriev，定理 2.1](https://arxiv.org/pdf/1403.3805#page=5)。对 [K11](#k11) 的原三表，仓库另给 37 个姿态的严格下界和一条覆盖三段连续行程的统一弱方向，将任意取点及行权下的最优响应夹在 $`3.18\times10^{-10}`$ 与 $`3.27\times10^{-10}`$ 之间。这不是对所有三表的上界。

<a name="k14"></a>

## K14 · 每次反装两个肘，为什么响应恰为这个数？

**直接对应（固定中心的交互项谱）** · [九臂双翻，§5](../kempe/cognates/transfer.md)

全正一行，反装每一对各一行。把每行和整体反号的镜像各给原权重一半，所有两肘符号积不变，正好可用 [Freise–Schwabe，pp. 6–7、附录 A 引理 3–5](https://arxiv.org/pdf/1811.12853#page=6)的三块谱。设臂数 $`N\ge4`$，$`m=\binom N2`$，全正权为 $`w`$，其余等分。任意 $`j`$ 个不同肘的符号积期望为 $`1-2(1-w)j(N-j)/m`$。代入 $`j=2,4`$，扣掉截距即得

```math
\gamma^2=\frac{1-w}{m}\min\{16w(N-2)^2,\ 4(N-4)^2,\ 16\}.
```

九臂 37 行等权给 $`4/\sqrt{37}`$，只优化这组行权时取 $`w=1/49`$。另问固定中心、等权达到 1 的最少行数，固定末肘朝上后相当于八列强度 4 的二水平正交表。[Eendebak–Schoen，pp. 4、17](https://publications.tno.nl/publication/34619670/cUY9LF/eendebak-20126-twolevel.pdf#page=17)给出七列已需 64 行、八列有 64 行表。不能据此推出变端距或不等权也至少要 64 行。

<a name="k15"></a>

## K15 · 一条公共曲线，能给所有选表方案设上界吗？

**可推得（维数与平均界）** · [公共曲线引理](../kempe/cognates/triples/universal.md) · [宽度复算](../kempe/cognates/triples/universal.py)

消去截距可抵消的一次项后，常项与二次项共占至多两维。若用 $`k`$ 维空间逼近公共曲线，一致误差为 $`\Delta_k`$，则 $`T`$ 种符号变换后的合并近似秩至多为 $`2+kT`$。权重总和为一，由 [Eckart–Young–Mirsky 定理的 Frobenius 范数形式](https://math.ucla.edu/~njhu/notes/nla/eig/svd/)或在正交补内平均，得 $`(34-kT)\gamma^2\le\Delta_k^2`$，只在 $`34-kT\gt0`$ 时有用。除以剩余维数后是均方保证，不自动给同一个逐点方向。

真正用到杆长的是对这条曲线构造足够紧的近似证书。仓库由此得到达到 [K14](#k14) 等权双翻响应至少要 23 种装法；37 种足够，未证明 23 种足够。

<a name="k16"></a>

## K16 · 给一整族装法设限，和逐组设限有什么差别？

**可推得（证书原理）** · [连续排除 §§2–4](../kempe/cognates/triples/proof.md)

**整族。** 若差异仅为 $`r`$ 条齐次兼容条件，预留 $`r+1`$ 个独立弱方向，任何一组条件的核都与该子空间非平凡相交。这是 [Bernstein 宽度不超过 Gelfand 宽度，Vasil’eva §1 式 (1)](https://arxiv.org/pdf/1610.09495#page=2)中的维数论证。还须控制所有线性组合的联合残差和系数长度。九臂共同翻转只改变根式的符号；吸收一次项后剩两条约束，故用三方向。

**单组。** 令 $`Z`$ 为见证向量的外积和，$`D`$ 为截距位为零、其余为一的对角阵。按 $`\mathrm{tr}(DZ)=1`$ 归一，若加权信息阵 $`M`$ 满足 $`M\succeq tD`$，则 $`t\le\mathrm{tr}(MZ)`$。这是 [Dette–Grigoriev，备注 2.1 式 (2.6)](https://arxiv.org/pdf/1403.3805#page=5)中半正定对偶的自由截距版本。这里可以先给行权再选方向，不保证同一条关系在所有点都弱。

**网格与连续行程。** [Vianello，§1.1 式 (10) 后引 Ehlich–Zeller](https://www.math.unipd.it/~marcov/pdf/bern.pdf#page=4)给出的 Chebyshev–Lobatto 网格保峰因子 $`\cos(80\pi/(2N))`$ 比稿中 80 次多项式用的二阶下界更强；端点去根、逼近尾项与整数舍入仍须分别核算。

<a name="k17"></a>

## K17 · 允许任意取点和配权，哪三种装法最稳？

**未见同题** · [三张装法与编码](../kempe/cognates/triples/README.md) · [连续比较](../kempe/cognates/triples/proof.md) · [下界复算](../kempe/cognates/triples/lower.py) · [上界复算](../kempe/cognates/triples/check.py)

固定同一九臂尺寸、[K13](#k13) 的归一化和自由截距。以下为各组分别优化全部采样位置与非负行权后的上确界，数字均以 $`10^{-9}`$ 为单位。每张以第九肘朝上的掩码表示，忽略三张的次序。

| 选表范围 | 胜出掩码 | 本组严格下界 | 其余组严格上界 | 本组严格上界 |
|---|---|---:|---:|---:|
| 任意三张 | 45、197、212 | 3.963 | 3.961 | 3.975 |
| 必含全正 | 0、29、215 | 1.999 | 1.950 | 2.020 |

[K16](#k16) 的旧原理不保证能找到足够紧的证书。稿中先按相对翻转分成 7,424 族，7,415 族整族排除，余下 9 族分成 2,048 组分别设限；必含全正的比较另验。两组胜出方案的下界分别用 [98 个姿态](../kempe/cognates/triples/winning.csv)和 [80 个姿态](../kempe/cognates/triples/all-up.csv)。[另给的 37 行方案](../kempe/cognates/triples/minimal37.csv)只证响应超过 $`3.839\times10^{-9}`$，不是固定 37 行时的最优性证明，也不推及其他杆长。

**复核范围。** 三份有限表各复算 37 个顺序主子式；[全体证书](../kempe/cognates/triples/certificates/all.jsonl.gz)和[全正证书](../kempe/cognates/triples/certificates/anchor.jsonl.gz)分别覆盖 720,896 和 1,536 组，无遗漏、无重复。另抽验两包中网格分母至少 2,048 的全部 15 条记录和一条分母为 512 的整族记录。抽验不等于逐条重算全部网格点积。完整命令见[复算说明](../kempe/cognates/triples/README.md)。
