# 加托 16–18 轮查新｜5febdac

[三线查新汇总](README.md) · [对应研究目录](../../gateaux/README.md) · [核对版本](https://github.com/YueNing0327/math-archaeology/tree/a39f9dca497f1f1e9c501c6ca8ef594b488120ce/gateaux)

对象：a39f9dc 中 5febdac（提交日 2026-12-28）新增的 gateaux/ 三篇总文及 22 篇分文；程序、参数表和输出按对应命题归组。只比文献，不作证明核验、复跑或优先权裁决。**直接撞题的是逆谱判据，不是整个无偏压缩定理。**

## 原论文对照

1. **直接对应，最重要。** [Acevedo、Blekherman、Debus、Lee、Riener，原稿时间](https://arxiv.org/abs/2612.26932) 2026-12-16，早于这次提交，不据此判断内部推导时间。[§4，特别是 Thm 4.6，PDF p.28](https://arxiv.org/pdf/2612.26932#page=28) 令 d=s，ω=(l₁,…,lₙ₋₁,−1)，Pᵢ=(−1)ⁱeᵢ(ω)，eₛ(ω)=0；G(n,s)=(sI−11ᵀ)/(s−1)，分母吸入对角缩放，缩放的正负号由正交相似消去。其 F(t)=t^(s−n)∑_{i≠s}sPᵢt^(n−i)/(s−i) 正是仓库 Laurent 原函数（允许加常数）。存在水平线与正半轴图像交 n 次、按重数计 ⇔ 对角合同可实现。比较交替谷峰是此判据的**短推**，不是仅同用秩一更新。两个不同正值各重至少二且无其他正值时，两处临界高度必须相同而中间严格单调，亦**短推**。[Thms 4.9、4.13，pp.30–33](https://arxiv.org/pdf/2612.26932#page=30) 已否定 n≥5、2≤s≤n−2 一律可实现；反例族不必同一组数。四取二全可实现更早见 [Blekherman 等，预印本 附录 A 四阶讨论 pp.18–19](https://arxiv.org/pdf/2012.04031#page=18)（新论文 p.4 指明刊本 Thm 8.2）。文献没有从无偏袋费用推出合同问题。
2. **直接对应矩阵步骤，有前提。** [Blekherman 等，预印本 Thm 2.3，p.6](https://arxiv.org/pdf/2012.04031#page=6)（刊本 Thm 2.8 范围参见 Acevedo 等 p.2）此处只用其 2<s<n−1 的情形，即可逆、s 局部半正定、全部 s 阶主子式零矩阵的对角合同正规形；[Acevedo 等 Prop 4.10，pp.31–32](https://arxiv.org/pdf/2612.26932#page=31) 覆盖 s=2 且恰一负根。仓库刚性引理已知恰一负根、可逆且 s 阶主块奇异，于是各该块半正定（交错给出其第二小根严格正），可直接套用；Ap=−1、p>0 再定同号。**不可倒用**：一般界只知非负稀疏向量上二次型非负，不知各主块在任意符号上半正定。
3. **无偏问题已有；迹界可短推，谱比未见同题。** [Barnes 等，摘要及 §I](https://arxiv.org/pdf/2402.14925#page=1) 已有 E Q=p、支撑限制及期望损失优化；置换不变/可加损失不覆盖任意非对角 Gram，且一般向量不必逐次是概率。[Zhang，附录 G，Thm G.1、Lemma G.2 及证明 pp.33–35](https://arxiv.org/pdf/2608.30254#page=33) 明列单袋、证明有逐步无偏鞅。[Wang–Li，Thm 1 p.4、Cor 3 p.5](https://arxiv.org/pdf/2611.15247#page=4) 对同一随机概率向量还能逐次保持指定线性统计，以 Loewner 序控制剩余协方差。取无保护、n 个原子得 Vₖ≤(n−k)trΣ/[k(n−1)]；先保均值拆成至多 d+1 点再平均可把 n 换成 d+1（d=rankΣ，k≤d+1）。等谱时恰是 Fₖ=eₖ/eₖ₋₁；非等谱不等价，如 (5,2,2)、k=2 仅给 3 而非 8/3。保护某些方向后取迹也是另一族上界，未见给出逐谱 Fₖ。仓库也未宣称同一分布同时实现各二次型的 Loewner 保证。
4. **直接对应的通用工具。** [Marcus–Lopes，Thm 1，PDF p.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B44E1547BD743EB783244B170DBEF1F3/S0008414X00044667a.pdf/div-class-title-inequalities-for-symmetric-functions-and-hermitian-matrices-div.pdf#page=2) 正向量上相邻比值的超可加及比例取等，经齐次性即凹性；见 [Sra，§2 (2.1)](https://arxiv.org/pdf/1803.10141#page=1)。[LeadCache 附录 §12 Algorithm 4，p.6](https://papers.nips.cc/paper_files/paper/2021/file/2387337ba1e0b0249ba90f55b2ba2521-Supplemental.pdf#page=6) 明列 Madow 系统抽样：累计分段、一个均匀起点加连续整数、固定大小且指定入选边际。不是仓库从接触条件求这些边际及二次重加权的公式。
5. **仅历史线索。** [Gâteaux 1919，印刷 pp.94–96，§§45–46](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=26) 不给带号 Hilbert 单位模型、七点重拟合或本文常数。下列“未见同题”指在相关检索和上述原文内未找到，不等同已证首创。

## 16｜direct-double-delete.md

- covariance_bound.md、centering.md：对 n≤k+2 的 Vₖ≤Fₖ、可见帽/遮挡拆分、任意方向价格的零中心单袋检验（允许改形状）、不能实现的满秩谱即使任增点数也不能逼近，**未见同题**。与 3 部分重合；切面凹性见 4；Cₖ²−‖μ‖²≤Vₖ 是 Jensen 短推。不能实现与不能逼近不是同一结论。
- two_point_spectrum.md、tangency.md：§5 水平线、四到二满谱与五到三 (1,1,2,2) 不可达的矩阵部分见 1；任意 n 的二点袋方向价格充要、四到二截断价格公式、五到二指定谱 1/80000 缺口、全切触族转分袋、两块方向必要式及九取七值 1 的实例，**未见同题**。一般逆谱判据不直接提供费用分离常数。
- odd_cycle.md、large_cap.md：固定形状朝向的活动帽奇环加树有限检验、外球心及内闭域漏检四面体，**未见同题**；图方程奇环定解本身为线性消元，不能替代排除二分分量或大帽遮挡论证。
- directional_certificate.md、drop_axis.md、three_anchors.md（double_energy、fixed_two_step_limit、three_anchors）：**未见同题**。对照 3、5：逐点平方证书开根 0.00234306，固定两步及凸组合下限 >0.0023517，逐份长度门槛 0.002245；舍轴 14×10⁻⁶、≤九同号段 √480×10⁻⁶ 及二阶矩限制；六锚固定、两处全段、第三处仅 [62,64] 时 0.000998。不是全段新界。

## 17｜arbitrary-compression.md

- lorentz_descent.md、three_point_bags.md：**部分重合 2、3；未见同题**的是任意有限清单、逐坐标无偏、任意 k、全谱相邻比值上界，以及洛伦兹选面/二维正性递归、三点袋角度扰动证明。低秩逐袋保均值可由有限线性约束极点短推，k=1 是恒等式。
- equality_rigidity.md：§3 矩阵刚性、§5 逆谱、§4 系统抽样分别见 2、1、4。**未见同题**：费用等号迫使去重后恰为单纯形、空球居中、接触到全主子式零、最优袋和总配重分类、只删一项另案、真费用同时取等的正交条件、§6 自由入选边际参数化与给定 p 的根式检验（含 (2,1,1,1)/5 反例）。六取三两三角形为该构造例。
- continuous_measures.md：**部分可短推**。给定有限版，紧支撑上离散化、取分布弱极限即可保留全体连续函数无偏及非严格界；无限支撑、k≥2 且秩≥k 时必严格不是极限自动给出。**未见同题**。一般随机求积全史未能核定；[Migliorati–Nobile，Thm 1、导言 pp.2–3](https://arxiv.org/pdf/1812.07761#page=2) 的有限空间精确性不等同此处平均测度加谱比上界。
- sparse_witness.md、rational_allocation.md、adaptive_pricing.md（含 adaptive_allocation、cycle_24）：对照 3，**未见同题**。带价格单袋 n−k 步、朴素 O(kn⁴) 算术及多项式位长；廉价袋转整套余量、2nL² 次调用加标签修正；有理精确 ≤n 袋型、枚举面或自适应补列免列小面有限停。≤n 列本身是线性消元短推；不代表整套多项式时间或最优。24 环 5/48 对最优 1/24 为特定算例。

## 18｜quantitative-gaps.md

- strict_variance.md、minor_pairs.md：对照 1–3、5，**未见同题**。带号互异曲线 2≤k≤n−2 的弦证严格性；一般单纯形测试袋抵消及球心椭球、双删二阶表给正余量；九点两袋 5:6 得 0.000992673497。固定九位置不限制正质量时比值上确界仍为 1，是已得单删取等加趋零质量的短推；越线受限紧集上统一缺口另论。
- quantitative_rigidity.md：**定性禁谱部分可短推 1；未见同题**的是从近等到二阶子式绝对值和控制、近正规形及 (2,2,1,1) 三点袋相对 12/13 的显式折扣（≤五种 <99.9%，任意有限种 ≤99.999%）。不能把前文献的不可达说成这些折扣。
- empty_ellipsoid.md、two_constants.md（projected_trace、residual_price）、one_sided_price.md：**未见同题**。千倍单位下逆迹平方根 >2.053 与残差平方 ≤0.195+0.006‖Yp‖²；九独立列 P₀ 空椭球排到 0.002000；任意有限清单 P≥P₀ 的单侧改价排到 0.001990。只限最大差越线时的极值配重，P=I 亦然，不能换成逐份保证。全段旧界 0.001050 未改。

检索线：unbiased/protected sparsification、simplex skeleton sparsification、weighted k-point mean、approximate Carathéodory、randomized cubature/recombination、k-locally PSD / locally singular / diagonal congruence、tangent simplex、Marcus–Lopes、systematic sampling、Gâteaux dilations / seven-point uniform error。检索摘要曾错配 arXiv 号，逆谱只按可打开且标题、正文、版本页相符的 2612.26932 引用。未覆盖未公开手稿及所有异名文献。
