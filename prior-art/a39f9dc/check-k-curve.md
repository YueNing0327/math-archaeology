# 肯普 curve-rank｜工具查新续页

[三线查新汇总](README.md) · [对应研究目录](../../kempe/curve-rank/README.md) · [核对版本](https://github.com/YueNing0327/math-archaeology/tree/a39f9dca497f1f1e9c501c6ca8ef594b488120ce/kempe/curve-rank)

按 38696be、d3351bc 指定线索，对照 [a39f9dc 快照目录](../../kempe/curve-rank/README.md)，接 [核维与降秩背景](README.md#earlier-k)；未单独复原两次提交的差异。下列文件名均指该目录下同名 Markdown。只检索工具和可直接导出的结论，不审证、不判首创。页码按 PDF；“未见同题”只限列出的文献和本次检索。

## 热核与预装读头

* **shared §§3–4｜同款，实整数版可短推。** [Larson pp.2–3 猜想 1.1、定理 1.2 及先例清单](https://arxiv.org/pdf/1711.04906#page=2) 已覆盖一般有理曲线、二次限制。亏格 0、射影维数 r−1、次数 d，拉回为 Sym² W → S₂d，最大秩就是 min{r(r+1)/2,2d+1}。达满的子式是整系数非零多项式；整数格 Zariski 稠密，故可取整数头。r−1<3 的达标小次数 d=1,2 直接取全基。这里是**存在**一套 W 适用所有输出，不是所有 W 都适用。具体整数搜法及例表不由存在定理逐项给出。
* **shared §§1–3｜部分重合。** 看完 s 路再选 W 是要求给定子空间包含在 W² 中，非最大秩问题。Grassmann 图册加二次解码参数计数给 r(d+1−r)+s·r(r+1)/2 ≥ s(2d+1)；代 r=3,s=2 后 d≥5 一般不够，逐路分解给四头，故此段可短推。两点拼接恒等式由互素二元式唯一分解和维数直接得；选择共轭点或同号实点使两个目标同时模 q 匹配，以及六次式两路最坏三头、三路最坏四头，未见同题。检索过 binary forms simultaneous decomposition、square of polynomial subspace；限制为共同纯幂或每路单一乘积都不是这里的任意二次解码。
* **signals §§3–5｜下界模板同款，具体热核部分未见同题。** [Scheiderer §3 pp.6–7，命题 3.3 前及推论 3.4](https://arxiv.org/pdf/1603.05430#page=6) 已用“零点迫使所有平方项进入消失空间，乘法单射锁死 Gram 矩阵”。旧例是平面一般点；这里零点全在初帧，初帧上乘法本身不必单射，靠后帧热演化的乘积子式补足。不能以旧例推出任意两帧 Θ(√n)，也不能把 L 帧 Θ(√(nL)) 写成任意时刻：固定互异正比 bᵢ，时刻 0、δbᵢ，剔除有限个正 δ，2≤L≤K+1。分帧分别分解不保同一初态。
* **signals §§7–8、signals-uniform｜部分重合。** [Goemans–Williamson 引理 3.2，pp.7–8](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf#page=7) 已有随机超平面割开概率等于夹角除 π；对方向折线求和，再用三角多项式零数，即稿中单帧角长界。全时空 JL 上界与逆热余切方程见前查 §22；球装填本身也非新。检索 heat flow covariance、trigonometric SOS length、zero strip shrinking，未锁定相同的**插值核内全实单根方向**，使任意正间距下第一帧锁空间而后帧指定样点贡献精确为零。下界是固定 ε∈(0,1)，每个 n 和 t>0 可另取 X，常数不依赖 t；不是同一 X 抵抗所有 t，更不是允许绝对噪声。逆热到达时间常数的最早出处未核。

## 覆盖与选路

* **returns、zero-lines、chambers、memory、tori｜部分重合。** [Gram Spectrahedra 命题 4.1，p.14](https://arxiv.org/pdf/1608.00234#page=14) 明用无序根平分计数，原命题取正式；实变号时秩二必不定，差平方分解直接改成各自共轭稳定的两束。[Vassiliev 作者稿 §2 Main example pp.2–3](https://arxiv.org/pdf/1407.7230#page=2) 确把零直线映射列为同伦等价的一步；[Kallel 命题 2.5，p.10](https://arxiv.org/pdf/0904.1024#page=10) 的盘纤维是**配置到圆**，不能顺带消掉式的正负：一个实根轮转过基点一次翻号，保号需两格。只对照作者稿，期刊版、勘误未核。[Banerjee–Chen 定义 2.1、命题 2.4，pp.4–5](https://arxiv.org/pdf/2101.03824#page=4) 的有限覆盖选取模型同款，允许不同状态给相同输出；不等于局部开覆盖数。未见由此已有正负方向图、可交换运动在树上提升及秩三最少层数/双环面容差的组合。
* **rigidity、marked、period｜同款子工具。** [Lin 定理 3.1(a)，p.31](https://arxiv.org/pdf/math/0404528#page=31) 给 s≠4、t<s 时 Bₛ→Sₜ 像循环，稿里 t 是实轮转循环数，不是总状态数。[Deléglise–Nicolas–Zimmermann §1.1，pp.1–2](https://arxiv.org/pdf/0803.2160#page=1) 是置换最大阶及渐近。两者均不给特定覆盖可用性、非实标记最小代价；先给闭路再挑分组与先装好再取最坏闭路不可互换。逐个小次数、素数区间例外未核。
* **fiber、speed、moving、second-order、clock、sextic-distance、turn、detour、free｜部分重合。** [Mielke–Rossi–Savaré 式 (3.8)，p.14](https://arxiv.org/pdf/0910.3360#page=14) 有冻结时刻、对过渡曲线积分再取下确界的定价法；非按秩三占时、给定外部时钟且硬限速。一般满射微分取光滑右逆、沿合同流搬运、按时间动态规划均可复用；关键是单根使两个互素分量组合张满、保持秩并双向控速。未见同题给 Lipschitz 目标 τ(V)=D/V+O(V⁻²)，或 C¹ 时在所有一阶最优时刻和最短路上再优化的二阶项。四次式有限速度、六次式弧长常数未逐个核先例；半圈恰最优仍是稿列问题。

## 静止纤维、外部输入与距离

* **cluster、relay、register、capacity、counter、pinch｜部分重合。** [Wang §1 pp.1–2](https://arxiv.org/pdf/1703.04466#page=1) 已区分先长度后段数和反序；该文按直线段，稿按两次秩二接触之间的开窗口。[Kerner–Pedersen–Ruas pp.2、§4](https://arxiv.org/pdf/1703.04520#page=2) 涵盖对称秩层、闭包及横截线性空间情形；不能当作固定仿射读数趋近判别式时的一致常数。无弦路、进位计数不是新工具；未见同题的是把近重根的低价层和边价一并控制，使**每条**最短路照序穿过指数多个窗口。碰撞模型内上限不外推到任意纤维；全实单根归一族的猜测指数未核成已知定理。
* **ports、state-machine｜抽象计价同款，几何实现未见同题。** [Statistical Natural Language Processing §4.1 pp.2–3，路径权与热带半环](https://cs.nyu.edu/~mohri/pub/appcowC4.pdf#page=2) 已有逐边相加、同词各路径取最小；把合法转移等价、非法转移加罚可直接保留并列最优。反过来在**一个静止读数、秩≤3、一个固定标量头**里做出这些费用，并以每字母五段外加秩二检查给方向，不是加权自动机定理。倒放检查可原价倒走，非自主单向机构。整数逐字预算适用任意词；总价全词且全部合法分支打平用实系数微调；整数总价只给预定长度内排非法。
* **cone、metric｜部分重合。** 锥截面方向的角长上界同上引随机超平面法：二元二次式每半圈至多两次变号，另有正测度球冠全不切，故严格小于 2π。Schur 补坐标与同惯性捷径还要固定读数仍横截；换惯性必要非充分。[Mercourakis–Vassiliadis 定理 2 证明 pp.4–5](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc1802/mercoura.pdf#page=4) 已有连续调价、不动点修正为等距的工具，但非此处带三角等号的低秩纤维。无权图的转弯图是邻域补图，二染色等价邻域两团覆盖可短推；未见同题将任意有限度量的精确实现归结为每中心转弯图二分，并以同一个 f 实现可调端口。任意逼近允许 f 随精度改变。
* **four、simplex、simplex-check｜可短推与未见同题分开。** 两端秩二的线段秩≤4，读数线性，故内距等于弦长；[Dokmanić 等 p.5](https://arxiv.org/pdf/1502.07541#page=5) 的双中心 Gram 半正定判据直接给欧氏必要性。三叶星不缩短时三对叶距平方和至少 12，而至多 3 倍叶到中心距离平方和，故伸长≥2/√3；平面正三角形加中心给欧氏等号。**同一多项式下**三叶星取等另依赖 quadrilateral 的四点构造，不是欧氏等号自动保证。任意欧氏点组加独立小扰动可由单纯形精确实现推出任意逼近；未见同题的是全实单根、同一 f 的秩二解精确装入任意给定单纯形的构造与次数。平面及更高仿射相关布局另线查，不从欧氏性推出精确可装。
