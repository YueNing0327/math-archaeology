# 什么时候“盒子里答对”能推出全域达标？

**[打开离线实验](index.html)** · [全部半径算法](radius.py) · [独立验算](independent.py) · [Lean 回执](verification.json)

一个网络在每个坐标都介于 −100 和 100 的**整块区域**内都答对，出了这个范围却一路错下去。另一个网络在**所有整数输入**处都答对，在 1/2 处却错 1。只增加零散测试不能可靠排除这些情形。

这件工具反过来问：给定一个具体网络和容差，究竟可以放心用到多大的输入？它一次计算半径从零到无穷的**精确最坏误差曲线**，给每一段返回达到极值的输入。不同于只知道“存在一个反例”，可以直接构造它。

## 用法与例子

Python 3.11+，只用标准库。输出到新 JSON 后可以单独验算。

```sh
python -I -B radius.py examples/late.json --radii 100 102 --tolerances 0 1 > result.json
python -I -B independent.py examples/late.json result.json
python -I -B radius.py examples/cross.json --radii 1/3 5 --tolerances 7
```

| 输入 | 最坏误差曲线或结果 |
|---|---|
| [延迟失效](examples/late.json) | E(R)=max(0,R−100)。容差 1 时整盒有效半径恰为 101；输入 (102,0) 就错 2。|
| [整数全对](examples/knife.json) | E(R)=min(1,max(0,4R−1))。所有整数点都对，但 1/4 到 3/4 之间出现尖峰。|
| [误差有限但不为零](examples/biased.json) | 输出 max(x₁−3,x₂+2)，全域最坏误差为 3；去偏置预算 9 只是安全上界。|
| [六段切换](examples/cross.json) | 依次出现斜率 1、17、5、1、0、3。半径 3 到 14/3 进入平台，之后再次增长。|
| [分数权重](examples/base.json) | 斜率最终为 8，指定容差 100 时可用半径恰为 225/16。|
| [宽度不足](examples/weak.json) | E(R)=R。第二隐藏层只有 1 个神经元，任何偏置都不能把误差控制在有限范围。|
| [全域精确](examples/exact.json) | E(R) 恒为 0。|

使用自己的网络时，设输入维数 n≥1，隐藏层宽度 p、q。按示例给出 `inputs`、`W`（p×n）、`a`（p）、`U`（q×p）、`b`（q）、`v`（q）和 `c`（标量）。权重用整数或十进制、分数字符串，如 `"1.25"`、`"-3/7"`，不接受二进制浮点数。每层先做仿射运算，再逐项取正部 σ(t)=max(0,t)。输出层不截断：

> F(x) = v · σ(U σ(Wx+a)+b) + c；目标 M(x)=maxᵢ xᵢ。
>
> E(R) = max { |F(x)−M(x)| : 每个 |xᵢ|≤R }。

- `curve` 每一段都用精确有理数。半径 R 在 `start` 与 `stop` 之间时，误差为 `slope × R + intercept`，一个最坏输入为 `x0 + R × x1`，`sign` 给出高估或低估的方向。相邻段在端点都有资格；切换最坏输入时，即便公式没变也可能另起一段。
- `slope` 是最终斜率，`leading_witness` 是去偏置后使误差达到该斜率的单位盒输入。`global_error` 为 null 表示无界，`exact` 表示全域零误差。`obstruction` 只报原研究台三条宽度必要条件是否有一条失败，未失败不等于达标。
- `tolerances` 每项分别给出有效半径集合：空集、从 0 到 `last` 的闭区间、或全部。若不是全部，还给直接违反该容差的输入。附带的 `gate.test_radius` 是**足以判定全域达标**的保守盒半径，不是最大安全半径。
- 脚本面向小型有理网络，不是抽样或黑箱测试。激活分区和射线数最坏可呈指数增长。主程序限制 n≤10，`--limit` 控制工作量（默认 3,000,000），超限即报未完成。独立程序枚举所有激活模式，另有较小工作预算；它接受的规模可能更小。

## 第一层融合：从射线到网络宽度

令 F₀ 是把 a,b,c 都清零后的主部。两个研究台原来各有一份消偏置定理，在**已经精确实现**最大值的前提下得 F₀=M。[宽度台原文](lean/Conjectures/ReluMaxWidth/BiasRemoval.lean)不限制 n，[人工智能基础台原文](lean/Conjectures/AiFoundations/ReluBiasRemoval.lean)要求 n≥2，参数次序也不同；两条均经真实调用[对齐](lean/Asymptotic.lean#L202)。此次进一步放松前提。

利用 σ 的 1-Lipschitz 性与非负齐次性，取

> C = |c| + Σⱼ |vⱼ| ( |bⱼ| + Σᵢ |Uⱼᵢ| |aᵢ| )。

所有 x 和 t≥0 都满足下式，详见 [sandwich](lean/Asymptotic.lean#L109)：

> −C ≤ |F(tx)−tM(x)| − t |F₀(x)−M(x)| ≤ C。

于是对 n≥1，以下三条[相互等价](lean/Asymptotic.lean#L146)：

1. F₀=M 恒成立。
2. F 在**全空间**的绝对误差有某个有限上界。成立时 C 就是一个上界。
3. 对每个方向 x、每个 ε>0、每个实数 R，都能找到某个 t>max(0,R) 使 |F(tx)−tM(x)|≤tε。只要求任意远处**偶尔**能通过，既不要求同一 t 适合所有方向，也不要求原始误差有统一上界。

若仅主部 F₀ 对输入置换不变，第 3 条只需考察坐标非降序的方向；不假定带偏置的 F 对称。证明先固定有序方向，用上式得到对应的精确主部，再调用 [ReluSortedSectorTransfer](lean/Conjectures/AiFoundations/ReluSortedSectorTransfer.lean)。接着把该主部作为宽度台三条原定理的共同输入，得到 [sorted_width](lean/Asymptotic.lean#L182)：

- n≥4 时，p ≥ C(n,2)−⌊4n/3⌋，这里 C(n,2) 是组合数；见 [FirstLayerQuadratic](lean/Conjectures/ReluMaxWidth/FirstLayerQuadratic.lean)。
- n≥1 时，2q ≥ n+2；见 [SecondLayerLinear](lean/Conjectures/ReluMaxWidth/SecondLayerLinear.lean)。
- n≥10 时，2q ≥ n+4；见 [SecondLayerSaturation](lean/Conjectures/ReluMaxWidth/SecondLayerSaturation.lean)。

如果不假定对称，则仍可用全方向版本。违反任一宽度条件，必有 x 使 δ=|F₀(x)−M(x)|>0；任何 t>(E+C)/δ 都在这条射线上超差，见 [obstruct](lean/Asymptotic.lean#L189)。上面三条数值界来自原台，这里证明的是**迁移到更弱的条件**，不是改进其常数。

## 第二层融合：把无限半径化成两根射线

加入齐次高度 z≥0 和半径 r，令输入满足 |xᵢ|≤r。把偏置全乘 z，偏差记为 w。z=1 时是现实网络，z=0 时是无偏置主部。初始锥由一条 (1,0,0) 射线和所有 (0,1,±1,…,±1) 射线生成。按最大坐标、第一层正负号、第二层正负号依次切开。只须在锥的生成元上检查符号。人工智能基础台的 [ReluConeActive](lean/Conjectures/AiFoundations/ReluConeActive.lean) 和 [ReluConeInactive](lean/Conjectures/AiFoundations/ReluConeInactive.lean) 在这里逐层合用，得到[双层带高度插值](lean/Cone.lean#L30)：同一小锥上网络输出和有符号误差都随非负组合线性变化。

**为什么切分没有漏？** 父锥的两个子锥分别保留符号合适的原极射线。新极射线必在切平面上；若它所在的父锥最小面维数大于 2，切一刀后仍至少二维，不可能成为极射线。故只须再取二维面上符号相反的两条极射线与切面的交线。每步锥均有尖点，仅在两侧严格有点时才切；父锥两条极射线共同取等的所有不等式决定容纳它们的最小面。当且仅当该面没有第三条极射线时，它才是二维面。这正是程序的约束位图判定。`--dense` 不作这一消减，可能保留冗余射线。

固定 R 后，点的组合系数 tᵢ≥0 只受两条等式约束：Σ tᵢ zᵢ=1，Σ tᵢ rᵢ=R。令 dᵢ=rᵢ−Rzᵢ。单根 dᵢ=0 的射线可直接使用；其余只需考察 dᵢ>0、dⱼ<0 的对。对非负候选误差上界 E，每对只需满足

> |dᵢ wⱼ − dⱼ wᵢ| ≤ E ( dᵢ zⱼ − dⱼ zᵢ )。

理由是不论取哪个符号 s=±1，令 gᵢ=s wᵢ−E zᵢ。这些条件保证能找到 μ 使 gᵢ≤μdᵢ 对所有 i 成立：正 d 给出下限，负 d 给出上限，零 d 单独处理。乘 tᵢ 求和，右端恰为零。这样**所有**可行点都被控制，并且每个非退化候选都真的可由这两根射线组合出来。见 [balanced_le](lean/TwoRays.lean#L16)、[PairTest.bound](lean/TwoRays.lean#L63) 和 [Supports.sound](lean/TwoRays.lean#L93)。

当 R 变化时，组合系数在一段区间上是 R 的仿射函数。两根正高度射线给出线段；正高度射线和零高度射线给出半无限段。单根可行射线是这些段的端点，因为全维小锥内必有另一根不同半径比的射线。对两种误差符号和所有小锥取上包络，就得到**所有 R** 的最坏绝对误差。输出还保留一组随 R 仿射变化的最坏输入作为下界证书。

## 第三层：有限盒什么时候足够大？

以下给一条不必预知整个折线的**充分检测半径**。这是纸面推导，Lean 已证[有间隔时的单射线检测](lean/TwoRays.lean#L126)，未把克拉默法则及全部分区算法声称为形式化结果。

逐层用最小公分母 d₁,d₂,d₃ 清分母。记 D=d₁d₂d₃，第一层整数参数 W′=d₁W、a′=d₁a，第二层 U′=d₂U、b′=d₁d₂b。于是整数输入的无偏置输出乘 D 为整数。令 H≥1 是所有切面输入系数的绝对值上界，B≥0 是高度系数的绝对值上界。可分别取：

- H 为 1、所有 |W′ᵢₖ| 和所有 Σᵢ|U′ⱼᵢ W′ᵢₖ| 中的最大值。
- B 为 0、所有 |a′ᵢ| 和所有 |b′ⱼ|+Σᵢ|U′ⱼᵢ a′ᵢ| 中的最大值。

记 Δ 是无偏置网络在单位盒上的最坏误差。由上面的夹逼式，|E(R)−RΔ|≤C。一旦 Δ>0，在单位盒的某个顶点（指**分区后**的顶点，不只原立方体顶点）取到 Δ。正齐次性迫使它至少有一个坐标为 ±1。可选择包含该单位坐标行的 n 条独立等式；按这一行展开，整数行列式绝对值至多 K=(n−1)! Hⁿ⁻¹。克拉默法则给出 Δ≥1/(D K)，所以 R>DK(E+C) 必超差。

若 Δ=0，z=0 的射线都不产生偏差。每个小锥的 z=1 截面上，所有误差都可由正高度极射线对应的有限顶点控制。这些顶点是 (x,r) 空间中 n+1 条独立约束的交点，右端受 B 控制，系数受 H 控制，非零整数行列式绝对值至少 1。故半径不超过 V=(n+1)! Hⁿ B。

**结论。** 对任意容差 E≥0，令 R★=max(V,⌊DK(E+C)⌋+1)，则全域误差≤E 当且仅当半径 R★ 的整个盒子上误差≤E。盒子虽是连续集，也只需验有限的分区顶点。R★ 往往远非最小，依赖具体权重和 E；它不是“固定盒子对任何网络都够大”的说法。

## 验收

```sh
python -I -B examples.py
python -I -B test_radius.py
python -I -B verify.py --project PATH_TO_LEAN_PROJECT --compare verification.json
node test_web.cjs
```

- [独立检查器](independent.py) 不导入主算法。它列举所有激活模式及赢家，解每套 n 条顶点约束，算出随 R 移动的候选顶点和有效半径区间；在交叠区间的两端或无穷斜率检查上界，另验报告的最坏输入确实逐段达到它。连小锥划分方法也不同。它主要认证误差曲线及查询，检测半径只核对该实例的判定结果，并不独立认证所有辅助元数据。
- [测试回执](tested.json)：3,005 组输入，24,599 组激活／赢家组合、78,035 项可行顶点、3,957 段误差曲线。含形状 (1,1,1)、(2,1,1) 所有参数取 −1、0、1 的 729+2,187 组网络，82 个固定种子有理例及 7 个演示。另有 802 次保留全交线的对照、6 个损坏证书与 10 个错误或超限输入。网页在 1366、375、320 三档宽度实测，[浏览器回执](web.json)。
- Lean 4.36.0，Mathlib 固定 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。[8 份上游原文](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures)按[许可](../../licenses/Apache-2.0.txt)保留。11 个模块从空目录编译、各自经 leanchecker 回放，538 个声明含定义和自动生成项，35 条指定证明体直接引用，公理不超出 propext、Classical.choice、Quot.sound。[核验脚本](verify.py) 需有编译好的 Mathlib 项目；网页和计算器不需要 Lean，只有浏览器复测需要 Node、Playwright、Chrome。
- Lean 证明的是一般射线判据、宽度下界迁移、有符号生成元的插值和两射线充分性。具体网络如何切锥、覆盖是否完整、数值实例与有限检测半径由上述几何论证和独立算法核对；没有把运行 Python 升格为内核验证。
