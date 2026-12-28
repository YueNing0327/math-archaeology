# 数学考古｜三条线的 GitHub 增量查新

[查新总表](../README.md) · [数学考古首页](../../README.md)

[版本 a39f9dc](https://github.com/YueNing0327/math-archaeology/tree/a39f9dca497f1f1e9c501c6ca8ef594b488120ce) · [文件与提交清单](check-a39f9dc.csv) · [对照范围](https://github.com/YueNing0327/math-archaeology/compare/6a94c21...a39f9dc)

以最近一次跨线对照 6a94c21 为基线，至 a39f9dc 共 29 次提交，涉及 2,621 个变更路径，内含 479 个 Markdown、1,523 个 Lean 文件。按第一项实质提交归组，清单保留各文件涉及的提交；文件数不等于定理数。此前的查新按主题摘述，其余按数学主张补查。程序、数据和交互页随命题归组，不评软件本身；排版、许可证、索引不计数学成果。没有重跑全仓、复判证明或认定优先权。

## 哪些结论有前身，哪些需要另证

1. **加托十五轮，命题和构造都要分开。** [保矩删点式 (2)](../../gateaux/moment_preserving.md) 的统一上界和锐性已见 [Wang–Li 定理 1](https://arxiv.org/pdf/2611.15247v1#page=4)。将论文的 k,m,d 替换为仓库的 m,k,r−1，就得到 (m−k)/[(m−r)(k−r+1)]。全 1 行是差一维的原因。连[调和上界及首碰射线](https://arxiv.org/pdf/2611.15247v1#page=18)也有先例。别把整个保矩法列作首次提出；保留无需极小极大、直接构造同一分布的实现、逐实例取等和下游加托核界的比较。
2. **加托十六至十八轮。** [Acevedo 等定理 4.6](https://arxiv.org/pdf/2612.26932#page=28) 已给相同逆谱水平线判据。谷峰比较可短推。不能因此否定任意协方差谱的比值上界或实际目标的数值证书。两篇预印本分别在 2026-11-11、12-16 公开，早于所查 12-28 提交，仅比较公开顺序。
3. **加托最新三轮。** 九维去八维的最坏平均平方误差是 E 最优设计；不是说九个具体接触点与八宽等式都能直接得到。纯 Gevrey 2 的延拓损失 2 也有旧例，但仓库权重开 k 次根后相差无界的对数因子，不能靠固定重标直接移植。逐区间可解与全半线可解之间的缺口仍值得单列。
4. **肯普。** [Jorgenson 猜想 5.8](https://arxiv.org/pdf/2003.08481#page=23) 是前人提问，不是他已证明的定理。[本稿](../../kempe/curve-rank/nonsplit.md) 对非分裂也适用，较小边 m≤4、两边均 5 或 n≥m·2^m（n≥m）等范围有结论；小侧≤2 的关键支撑步骤可从已有理论推得。其余所列范围未定位等强证明。不要写成全猜想已解。非分裂六点存在性有量子信息先例。
5. **泰希米勒。** [Rubei 定理 11](https://arxiv.org/pdf/1712.09940#page=5) 能推出严格重刻度判据；不等于实际圆域里所有最优解都必须执行指定操作。奇环的几何平均比较已有，最差点目标不同。加权 Airy 前沿与固定输入多重 ζ 需要分开；全空间降深度至权 29 可利用 [Naef–Willwacher](https://arxiv.org/pdf/2508.08081#page=2) 等短推，30–37 未找到同范围证书。此处说的是降深度上界，不等于具体四列的深度下界。实际值的负向结论依赖外部 Hoffman 基结果，详见专项。

## 逐组原文与差异

| 研究线 | 专项记录 |
|---|---|
| 加托 | [第 5 轮](check-g5.md) · [6–10 轮背景](#earlier-g) · [11–15 轮](check-g11-15.md) · [16–18 轮](check-g16-18.md) · [19–21 轮](check-g19-21.md) |
| 肯普 | [观测与核维](#earlier-k) · [补热核、状态机和限速](check-k-curve.md) · [秩四、分组插值与 Segre](check-k-segre.md) · [利金与换支、机械读序](check-k-slot.md) · [已上库 K18–26](../../prior-art/kempe.md#k18) |
| 泰希米勒 | [绕数和五洞算术](#earlier-t) · [级联和双环](check-t-cascade.md) · [奇环](check-t-odd.md) · [Airy 与加权前沿](check-t-front.md) · [欧拉刻度、多重 ζ 和锯齿](check-t-zeta.md) |

## 肯普等待链的补查

- [偏钟](../../kempe/skew-clock.md)、[八站](../../kempe/skew-collision.md)、[双钟](../../kempe/double-skew.md)：[Kulkarni 的多元相型奖励模型](https://econpapers.repec.org/article/inmoropre/v_3a37_3ay_3a1989_3ai_3a1_3ap_3a151-158.htm) 可取两组非负在站奖励，先得前缀和、后缀和，再作线性差。这只覆盖生成读数，不给汇总后的逆序判别。未见偏比 1/2 时单步两端跨度 25 与 4、偏比在 [0.4999,0.5001] 每个值分别可造八站全频同声、倒数双钟六站恢复的同条件组合。不能把单步假候选当作全频碰撞。
- [总时长换权 §4](../../kempe/tilt.md)：[乘法型 Cauchy–Pexider 经典方程](https://arxiv.org/pdf/1203.5370#page=1) 是去掉原密度后的核心。全空间非零条件不能原样套到半轴和有零点的权，稿中连续边缘、原点正值和平移把问题化为连续指数方程。消去其余指数等待可逐层用 (R_a f)'=a(R_a f−f) 反演。因此“只要保一对独立就只能指数换权”判为可短推，不说旧文直接研究了本题。最小加速量另需连杆跨度定理。
- [期限折点](../../kempe/edge-clock.md)：k 个独立指数等待在小区间的概率首项为速率乘积乘 x^k/k!，是单纯形体积。每剥一站的密度递推也是一阶卷积求导。专用之处是截止权使端点外贡献为零、两端导数跳跃可依次剥离；只用这些跳跃和清单时 a+b≥N−1 的充要性未见同题。不是所有采样法共同的必要条件。补检索词包括 Coxian identification、MPH* reward projection、weighted simplex、alternating renewal、Pexider、residual duration。

## Lean 与材料状态

- [肯普 Fawzi 形式化](../../kempe/lean/fawzi-polar/README.md)：[圆接触路线](../../kempe/lean/fawzi-polar/Fawzi/RouteA.lean)、[秩簇路线](../../kempe/lean/fawzi-polar/Fawzi/RouteB.lean) 对应 [原题](https://arxiv.org/pdf/1705.06996#page=9)。此前存在性不能当成已有显式构造。补检索未见其他同题形式化，未独审所有 Lean 辅助引理的文献优先权。
- [全维端点](../../teichmuller/lean/JointEntropy/AllDimensions.lean#L7) 已有 all_dimensions 和 pStar_eq_R。旧 [G13](../../prior-art/geometry.md#g13) 的“非形式化”只描述当时复核，不再代表最新材料。[Cabré 等定理 1.3](https://arxiv.org/pdf/1304.1724#page=7) 的体积与周长权不等于本题依方向改变的位置权。未见同款，不据此判定最早证明。未在本轮从头回放。
- 专项报告中标记的原刊缺页、未覆盖子问题、外部输入依赖均保留。快照后新增的提交不自动算入本次。

## 前期结果的文献背景

<a name="earlier-g"></a>

### 加托第六至十轮

正交情形的稀疏范数见 [Argyriou 等，定义 2.1、命题 2.1](https://arxiv.org/pdf/1204.5043#page=5)。允许同一坐标分配给多个潜在组的范数框架见 [Obozinski 等，式 (5)](https://arxiv.org/pdf/1110.0413#page=6)。交替消点中的差商权重见 [DLMF 3.3.35](https://dlmf.nist.gov/3.3.E35)。这些结果不能直接给出[本核的八点误差上界](../../gateaux/eight-bound.md)，也不能把有限网格结论当作全区间结论。

<a name="earlier-k"></a>

### 肯普观测、核维与沿曲线降秩

[观测查新](../observability.md)与[曲线研究目录](../../kempe/curve-rank/README.md)按问题分开。正半定 Gram 表示和同一多项式的不同表示见 [Gram Spectrahedra §4.1](https://arxiv.org/pdf/1608.00234#page=14)。逐点可选不等于可以连续选取，更不等于满足闭路、限速和记忆条件。另见[指定第二小特征值的构造](../../kempe/observability/balance.md)与[圆接触](../../kempe/observability/contact.md)：一般谱影的代数次数不能直接给出指定实点对圆的高阶接触。

<a name="earlier-t"></a>

### 泰希米勒绕数、几何输入与五洞算术

[前期对照](../winding.md)中的周期可实现性与全局最优性不同。固定周期的实现可参看 [Hara，引理 3](https://doi.org/10.1017/S0027763000016317)，边界度数关系见 [Rodiac–Ubillús，命题 1.1](https://arxiv.org/pdf/2011.02992#page=2)。[小孔超导体的整数选择](https://arxiv.org/pdf/1701.01534#page=12)已有按孔位分别取整的模型；这不直接给出两个输入移动、一个独立内孔不动的[加法器](../../teichmuller/winding/five-adder.md)。

比例运算见[《几何原本》VI.12](https://mathcs.clarku.edu/~djoyce/java/elements/bookVI/propVI12.html)，平方差转乘法见 [Quarter Squares，第 102 页](https://www.kappamuepsilon.org/Pentagon/Vol_10_Num_2_Spring_1951.pdf#page=38)。二元真值表按一个输入拆成两列是标准的 Shannon 展开。[同板算术](../../teichmuller/winding/arithmetic.md)要区分的是预定有限量程、独立输入刻度和全部最优解的读数；乘法直接读，除法取高位，加减扣固定偏置。单板四则运算并不自动提供级联，见[级联专项](check-t-cascade.md)。
