# 全维临界指数：形式化验收表

**n ≥ 3 的全部端点已闭合。** [Problem.lean](JointEntropy/Problem.lean) 定义命题，[AllDimensions.lean](JointEntropy/AllDimensions.lean) 给出证明 `Teichmuller.all_dimensions`。`pStar_eq_R`、`boxWins_iff_le_R`、`defeat_above_R` 分别提供临界值、闭区间判别及超临界严格反例。

## 量词和几何对象

- n 为整数，n ≥ 3。坐标空间是 `Fin n → ℝ`，Lebesgue 测度。p 取有限实数，p ≥ 1；幂根内的 aᵢⱼ 每一项（含对角）严格正，不预设平衡或归一化。
- `Region n` 是正有限体积、Lebesgue 可测（允许零集修改）的集合，携带各方向指标分布导数的有限符号测度。对每个紧支撑 C¹ 测试函数检验分部积分。用符号测度的总变差逐向积分真实位置权，再除以体积。费用取扩展非负实数，允许无穷。不预先排除无界、非凸、不连通、投影有孔或不对称的集合。
- `IsBox` 允许任意平移、正边长和零测修改。`BoxWins n p` 的顺序是每张严格正表存在该表的一只盒，对所有竞争者都最优。`Defeat n p` 要求存在一张严格正表和同一个竞争者，严格击败该表的所有盒。仅在某个盒附近找到下降方向还不够。
- [Rectangle.lean](JointEntropy/Rectangle.lean) 的 `RectTest` 用所有 0 < v ≤ 1，分界 2^(2−m)，m=n−1。除上确界相等外还要求两个最大元、完整闭初段以及每个严格超临界 p 的反例，不能拿小数近似替换端点。

## 全维共同部分

| 层 | 已经在 Lean 内完成 | 仍需什么 |
|---|---|---|
| 几何定义 | [Problem](JointEntropy/Problem.lean)：原始目标；[DerivativeUnique](JointEntropy/DerivativeUnique.lean)：测试函数唯一决定符号测度，模零不改费用 | 不使用光滑性或有界性预筛 |
| 真实盒 | [BoxRegion](JointEntropy/BoxRegion.lean)：分部积分与两面总变差；[FaceFormula](JointEntropy/FaceFormula.lean)：实际面积；[BoxParam](JointEntropy/BoxParam.lean) 与 [BestBox](JointEntropy/BestBox.lean)：中心化、比值紧性、最佳盒达到 | 这里只是盒类的极小值 |
| 矩形 | [RectOpt](JointEntropy/RectOpt.lean) 两支最小值、[RectWidths](JointEntropy/RectWidths.lean) 长环全部宽度与 AM–GM、[RectThreshold](JointEntropy/RectThreshold.lean) 真正的最大值和闭初段，含 v=1 与 n=3 空和 | 这是标量侧，不把它定义成几何侧 |
| **上界** | [above_rectangle](JointEntropy/Upper.lean#L19)：n≥3、p>R n → Defeat n p | **完整成立，无额外前提** |
| 光滑到任意形状 | [FromSmooth](JointEntropy/FromSmooth.lean#L69) 的 `from_smooth` 和 `boxWins_of_smooth`：卷积、梯度、截断和无穷费用分支 | 已把充分条件进一步降到单位面，见下两行 |
| 从最优盒取平衡流 | [FlowBalance](JointEntropy/FlowBalance.lean#L62) 的 `box_min_iff_balance` 和 `exists_balanced_scale`：对所有 p≥1，真边际矩阵平衡当且仅当相应半宽最小化盒目标 | 由严格正表推得新表，不要求原表已平衡 |
| 单位面到原问题 | [UnitFaces](JointEntropy/UnitFaces.lean#L49) 的 `sharp_of_balanced_unit`：对 1<p≤R n 只需平衡表、单位面、非负 C¹ 测试 | 这是**充分条件**。网格→光滑已经证明；须给出各维网格实费下界 |
| 正象限网格到一般区域 | [boxWins_of_cuts](JointEntropy/CutFinish.lean#L42) 从所有等分网格并的真实正端墙费判据推出原问题，含零测边界 | 仅为充分性，无须假设先有稳定性或最优形状的光滑性 |
| **下界基点** | [linear_wins](JointEntropy/Linear.lean#L103)：每个正维数在 p=1 时，严格正表对所有有限周长竞争者有最优盒 | 已脱离额外假设，不含其他 p |
| **真实端点** | [BoxClosed](JointEntropy/BoxClosed.lean) 的成功集闭性、[Critical](JointEntropy/Critical.lean) 的 `geometric_greatest`、`pStar_bounds`、`above_geometric` | 得到 1 ≤ pStar n ≤ R n 和实际最大元，初段性另证 |
| **完整闭初段** | [StableFinish](JointEntropy/StableFinish.lean)：`defeat_raise`、`boxWins_down` 和 `boxWins_iff_le_pStar`。所有 n≥3、p≥1：BoxWins n p 当且仅当 p≤pStar n | **无额外假设**。这里是 pStar，不是 R |
| 总命题 | [sharp_iff_endpoint、sharp_iff_equal](JointEntropy/StableFinish.lean)：SharpIn n ↔ BoxWins n (R n) ↔ pStar n = R n | 四、五维的矩形临界端点见下表；[bounds_to_six](JointEntropy/HexFinish.lean) 给出 R₆ ≤ pStar n ≤ R n |

### 指数传递：不交换最小化与平均

对应 [threshold.md §§2–4](../high-limit/threshold.md)。仅针对本题的有限实指数与严格胜负，不声称已证整篇 Γ 的定量不等式。这里换了两处证明：

1. [StableDefeat](JointEntropy/StableDefeat.lean) 从严格反例得到有限一阶矩及最优半宽 s。[StablePotential](JointEntropy/StablePotential.lean) 解有限维线性方程：对平衡边际 Q 给各行加 Σⱼ Qᵢⱼ(vⱼ−vᵢ)，把盒与竞争者的费用差均摊成每行都严格为正的数。这让不同的行可以各自选样。[StableStationary](JointEntropy/StableStationary.lean)、[StableBalance](JointEntropy/StableBalance.lean) 在选样后取严格正的平稳向量并重定价，势差求和消失，同一半宽重获最优；没有把对随机行的最小值放进期望。
2. 对 1<p<q，θ=p/q。在 [StableProduct](JointEntropy/StableProduct.lean) 每列用 N 个独立 Pareto 变量之和乘 N^(−1/θ)，全程只有有限乘积测度。[StableLimit](JointEntropy/StableLimit.lean)、[StableMoment](JointEntropy/StableMoment.lean)、[StableConvergence](JointEntropy/StableConvergence.lean) 先算拉普拉斯变换，再用核的可积控制证明 1/q 阶矩的极限；并不假设 Pareto 一阶矩存在。[StableDraw](JointEntropy/StableDraw.lean) 的极限是同一正数乘原始 p 权。[StableFaces](JointEntropy/StableFaces.lean) 用双面均值减原面均值重写真边际；[StableAverage](JointEntropy/StableAverage.lean) 和 [StableGains](JointEntropy/StableGains.lean) 处理所有实面积及竞争者总变差积分。选严格正报价时取 N>0，所得表每项严格正。p=1 用独立线性证明。

### 下界的共同几何归约

1. [FlowDefs](JointEntropy/FlowDefs.lean) 从最佳居中盒半边长 s 得到新表 a′ᵢⱼ=aᵢⱼ(sⱼ/sᵢ)ᵖ；[FlowScale](JointEntropy/FlowScale.lean) 证明新表仍严格正、单位盒费用等于原盒费用。边际来自单位面上 a′ᵢⱼ|xⱼ|ᵖ wᵢ(x)^(1−p) 的真实平均，去掉自环。[EdgeMean](JointEntropy/EdgeMean.lean) 证 Fᵢ=Gᵢ+Σⱼqᵢⱼ；[LogAverage](JointEntropy/LogAverage.lean) 用凸割线控制差商积分，得到对数半宽微分。各坐标导数为流入减流出，反向则由逐行支撑线相加。
2. [AngularDefs](JointEntropy/AngularDefs.lean) 的物理面测试中，法向用径向导数，切向用加权绝对导数加两道真实端墙费。[RayFTC](JointEntropy/RayFTC.lean)、[RayMerge](JointEntropy/RayMerge.lean) 和 [AngularBound](JointEntropy/AngularBound.lean) 证明沿活动坐标的外射线变差可以同时支付墙与法向积分，不在零处假设可导。[ConePartition](JointEntropy/ConePartition.lean)、[ConeSlice](JointEntropy/ConeSlice.lean)、[Angular](JointEntropy/Angular.lean) 按 |xᵢ|/sᵢ 严格最大者分锥，平局集零测，对截面积分再合回全空间。
3. [FaceScale](JointEntropy/FaceScale.lean) 与 [FacePullback](JointEntropy/FacePullback.lean) 按 xⱼ=(t/sₖ)sⱼyⱼ 拉回测试函数，t<0 交换两墙，雅可比只出现一次并相消。实际集合 E 未被作变换。这样 `boxWins_of_balanced_unit` 不需要事先证明有限周长集的对角坐标变换律，也不需要竞争者的对称性。

4. [FlowSettlement](JointEntropy/FlowSettlement.lean#L59) 的 `PriceSafe.settle` 逐行使用积分下界，先把边费减去真实 Fᵢ，再用同一 L 的环账求和。没有将墙的积分下界强化为逐点下界。[LayerRows](JointEntropy/LayerRows.lean#L34) 在有符号单位面及 0<t<u(x) 上使用原始面积×dt，`faceLayers_mass` 算出其总质量，`unitFaces_of_rows` 从这些行不等式推出光滑测试。每行的 `rowInvoice` 都使用同一族长度。这是可选的连续接口；现在已有以下网格入口。
5. [CutDefs](JointEntropy/CutDefs.lean) 明确定义格墙：每格只看与右邻格的跳变，最右格与外面的零比，零坐标端不收墙。面上权重是实际积分。[CutCoarea](JointEntropy/CutCoarea.lean) 将任意格函数的超水平集逐一积分，[CutDifference](JointEntropy/CutDifference.lean) 用中值定理和紧集一致连续性控制内部差商，[CutLast](JointEntropy/CutLast.lean) 计算最后一层的外墙，[CutVariation](JointEntropy/CutVariation.lean) 取极限。最后 [CutSigned](JointEntropy/CutSigned.lean) 在所有正负象限上相加，测试函数可不对称。因而不再需要在每个连续超水平集上构造可测的最优价格。

### 上界反例的证据链

1. [violating_widths](JointEntropy/RectWidths.lean#L152) 从 p>R n 得到一组真实不等式严格违反的宽度。[LongLimit](JointEntropy/LongLimit.lean#L169) 对耦合常数 c=0 求导，其导数的形状函数 K 在厚度 d=0 处的导数为 p v (B−hₚ(v))<0。先选 d>0 再选 c>0，无须交换两个极限。
2. [LongBox](JointEntropy/LongBox.lean) 用真实长环权、凸切线和对数比求和证明稀疏非负表下任意平移盒的统一下界，中心单位盒取等。无需假设最优盒一定唯一。
3. [Strip](JointEntropy/Strip.lean) 在正面只抬一块条带。其余坐标用居中区间，第一自由坐标取 (1−v,1)。[FaceCancel](JointEntropy/FaceCancel.lean) 扣去旧面，[Attach](JointEntropy/Attach.lean#L102) 给真实并集区域、有限一阶矩、体积与严格费用差，不把侧面同向合并当成多付一遍的收入。
4. [Weights](JointEntropy/Weights.lean) 给第一矩有限时的加正扰动连续性。固定这一个区域，给整张表每项加同一个正数，所有盒的费用不降，严格差仍保留。故最终表严格正，量词顺序与原稿一致。

## 维数分支与审计采用情况

| 范围 | 已证 | 未闭合 |
|---|---|---|
| [三维](../norm-frontier/box-phase.md) | [ThreeFinish](JointEntropy/ThreeFinish.lean) 的 `sharp_three`、`pStar_three` | **无额外假设**，用真正的 R₃，无需小数近似，也不含原稿另述的唯一性与稳定性 |
| [四维](../cross-scale/theorem.md) | [QuartFinish](JointEntropy/QuartFinish.lean) 的 `sharp_four`、`pStar_four`，含跨尺度三角环 | 无 |
| [五维](../all-dimensions/packing/five.md) | [FiveTransfer](JointEntropy/FiveTransfer.lean#L602) 的 `fixed_normal_transfer`、`minimum_four_mass`、`forced_transport`，含 U=0；[five_transfer_at_face](JointEntropy/FlowSettlement.lean#L92) 接到任意指定法向和真边际；[FiveJump](JointEntropy/FiveJump.lean) 前驱三角分配；[FivePacking](JointEntropy/FivePacking.lean#L395) 的 `pack_actual` 等 ；[真实边际](JointEntropy/PentCreditActual.lean)、[短行归约](JointEntropy/PentShortRows.lean)、[零尾长归约](JointEntropy/PentTailFinish.lean) 与 [总入口](JointEntropy/AllDimensions.lean) 的 `sharp_five` | 无 |
| [六维](../all-dimensions/local/six-next.md) | [SixCycles](JointEntropy/SixCycles.lean) 同一斜率先付返回对偶，再由 [six_concrete_balanced](JointEntropy/SixEnvelope.lean#L342) 实例化。[six_safe](JointEntropy/FlowSettlement.lean#L48) 接到真实边际，[six_of_layers](JointEntropy/LayerRows.lean#L77) 将几何目标归约到逐行层积分界。按 审计 §1.2（本地审计笔记），没有在 M=1.0472 时用 A′≤1 或把 4A((X+s)/4) 先放宽。[SixAbsorb](JointEntropy/SixAbsorb.lean#L37) 保留 +u，`six_small` 证 0<z≤.75 对应标量项 | [HexFinish](JointEntropy/HexFinish.lean) 的 `sharp_six` **无额外假设**，见下文 |
| [七维](../all-dimensions/local/seven-next.md) | [SevenBounded](JointEntropy/SevenBounded.lean#L55) §2、[FirstCorrected](JointEntropy/FirstCorrected.lean#L94) 的 9/8、[LargeBudget](JointEntropy/LargeBudget.lean) 从 (4) 到 (1)、[Window](JointEntropy/Window.lean) 闭盒核验规则、[SevenTail](JointEntropy/SevenTail.lean) z≥20 的实际平片预算（含 b=0,1） | 已接入 [SeptFinish](JointEntropy/SeptFinish.lean)，完整 SharpIn 7 |
| 八、九维 | 联合熵分配、端点增量、环工具 | 已接入 [OctFinish](JointEntropy/OctFinish.lean)、[NineFinish](JointEntropy/NineFinish.lean)，完整 SharpIn 8、9 |
| [十维](../all-dimensions/local/ten.md) | [ten_range](JointEntropy/TenRange.lean#L299) 以 412 个相邻闭段和小宽度对数界证明 6.208≤R₁₀，另有严格上界 R₁₀<6.21；[mid_budget_ten_endpoint](JointEntropy/MidBudgetWindow.lean#L37) 在 R₁₀ 核销 79/1705 盒和两尾 | [sharp_ten](JointEntropy/DecFinish.lean) **已无条件证明**。采用十维变曲率及平移补偿，未套用 n≥11 原价 |
| **十一维起** | 采用 unified_mid（本地审计笔记），[mid_of_layers](JointEntropy/LayerRows.lean#L82) 接通真边际的环账与逐行层积分归约；153/573 盒与两尾、末端线、第一层和联合熵、全高度真实平片、补偿压底、投影界、多坐标法向及实际合并行已核验 | **已无条件通过** [sharp_from_eleven](JointEntropy/RampFinish.lean)：任意自然数 n≥11 的完整 SharpIn n，含端点、闭初段与所有超临界的真反例 |

### 五维最后一步：零尾长的连续参数证书

[早列](JointEntropy/PentZeroEarly.lean) 和 [晚列](JointEntropy/PentZeroLate.lean) 分开证明。极小投影和近单位投影的小角度情形分别用[解析下界](JointEntropy/PentZeroTails.lean)及[小角度界](JointEntropy/PentZeroSmall.lean)。其余范围共八带，叶盒数为 209、165、3447、290、231、277、11、1014，共 5644 个。计数仅针对零尾长部分。

[Python 生成器](make_pent_zero.py) 只提议切点，复验不依赖 Python 浮点结果。Lean 用[定点检验](JointEntropy/PentZeroDefs.lean)和 `decide +kernel` 检查整数条件；[切线证明](JointEntropy/PentZeroLine.lean)、[连续盒语义](JointEntropy/PentZeroSound.lean)及[覆盖证明](JointEntropy/PentZeroApply.lean) 将结论推到整个闭盒。分片源码已随项目提供，复验时无需重新生成。

## 十一维起统一路线核对

本地只读复跑 `python -B ..\threshold-audit\mid\unified_mid.py`，另用下列 Lean 实现核验关键接口。不把 Python 的 assert 或输出作为公理。**没有发现需要退回分档的矛盾**；仍需区分单线、单片和任意维度总体结论。

1. **指数与维数。** [MidRange](JointEntropy/MidRange.lean) 的 `five_le_R` 用矩形末宽优化和四段有理切线替代 500 片；`mid_range_table` 覆盖 r=n−2≥9，最后一档 r≥121 没有上限。以 [RectContact](JointEntropy/RectContact.lean#L100) 的 `rect_contact` 与 `R_strictAntiOn` 验证真实接触与严格递减。数值档的上端不是 R n。
2. **法向末端线。** [MidNormalShort](JointEntropy/MidNormalShort.lean) 用精确折点与导数比较；[MidNodes](JointEntropy/MidNodes.lean) 用整数幂证十档、32 个节点、两种价格共 640 个严格不等式。每段由 [MidChord](JointEntropy/MidChord.lean) 的曲率上界 16 和步长 .01 保住 .0038 余量。[MidTerminal](JointEntropy/MidTerminal.lean) 拼接短、中、长三段；[MidIrregular](JointEntropy/MidIrregular.lean#L197) 把它推广到任意可测单位截线（含零长），不假设前缀极小值存在。多坐标及任意可测面片的 (N) 见第 8 项。
3. **折点与环。** [MidPrice](JointEntropy/MidPrice.lean) 实证 M=.377、K=.153、t₀=.21 的实际最小价，含 t≥2.3 的分支、全局半凹性及两侧斜率次序，不把折点当成可微点。[MidFirstSlope](JointEntropy/MidFirstSlope.lean) 以分段解析式代替 800 小片；[MidCompression](JointEntropy/MidCompression.lean) 证明三种格对的代数条件、前缀切换跳量、64 片实际积分、成本 <1.432709 和可取 1.45。[compress_sort](JointEntropy/CompressSort.lean#L149) 已从一般超模集函数推出有限行的积分压底不等式，允许并列、空行和负边际。实际超模性与移动量见第 7 项。
4. **端点与熵。** [MidShare](JointEntropy/MidShare.lean) 分开 A₀=2log2/.173、A=11.48、Λ=.818A，α=.52；[MidEntropy](JointEntropy/MidEntropy.lean) 使用指数 6 的 .777 证书，.777×5.21/5=.809634<.81，b≥1/4 时保留 .654≥.65。这里不需要 .775284724 的更紧比较；.78 则不够。[mid_first_corrected](JointEntropy/MidFirstCorrected.lean#L107) 证明了真正 d=.173 的 9/8 第一层修正熵界，通式覆盖 1/6≤d≤.173。[MidOverlap](JointEntropy/MidOverlap.lean)、[MidKernel](JointEntropy/MidKernel.lean) 已把两支交叠和 T₂≤5.21 V₂ 接回有界可测原行。
5. **连续区间与尾部。** [MidShortTail](JointEntropy/MidShortTail.lean) 在 0<z≤1/2、[MidTallTail](JointEntropy/MidTallTail.lean) 在 z≥32 证明两档对应的标量条件。[MidBridge](JointEntropy/MidBridge.lean) 证明物理系数和变换后公式一致、两套有限区间验算规则成立。[MidShare](JointEntropy/MidShare.lean) 的 `mid_dyadic_cover` 证明变换后的 x 落在 30 个初始闭段中。[MidBudget](JointEntropy/MidBudget.lean) 与 [MidBudgetWindow](JointEntropy/MidBudgetWindow.lean) **已核销全部 2510 个闭盒和无穷尾**，无证书前提。中段在 p∈[5,6.07] 用 M=.377、损失 1.45；十维在 p∈[6.208,6.21] 用 M=.431、损失 1.38。两套比较均覆盖全部 z>0、0<b≤1。z=2.05 处两支都给出。b=0 时不使用对数判据。
6. **平片与投影。** [mid_tall_endpoint](JointEntropy/MidPlane.lean#L107) 对 n≥11、p=R n、z≥2.05 和归一化有界可测原行成立，b 由几何量定义且可为 0 或 1。面积价格使用 [MidPriceArea](JointEntropy/MidPriceArea.lean) 的原图修正长度对数比。固定平片取 z→∞，[mid_projection](JointEntropy/MidProjection.lean#L48) 推出 C(H)≤1+b²，不以小高度结果为前提。这还不是带权高维积分的所有投影式。
7. **小高度的精确剩余项。** [MidFrozen](JointEntropy/MidFrozen.lean) 定义压到底但冻结原纵向标签的费用。横截删层由 [MidDeleteAxis](JointEntropy/MidDeleteAxis.lean) 控制，纵向差额由 [MidDeleteData](JointEntropy/MidDeleteData.lean) 控制。[mid_delete](JointEntropy/MidDelete.lean#L12) 在实际图上结算删层；[MidDeleteRow](JointEntropy/MidDeleteRow.lean) 用联合熵标量核给出端点弦估计，无需额外假定二阶导数连续。写 Δ=C(H)−`frozenPrice`(H°)−1.45V₂，[mid_short_error](JointEntropy/MidShortPlane.lean#L43) **无压底前提**证明 X+hΔ≥0；X 是 [lower-small 式 (1)](../all-dimensions/local/lower-small.md) 的真实平片余量，参数按十一维起统一档。[mid_plane_of_compression](JointEntropy/MidShortPlane.lean#L98) 以 Δ≤0 为接口，现在该条件已经消去。
   - [CompPhi](JointEntropy/CompPhi.lean) 直接取连续的所需曲率，64 段阶梯只作积分上界。对实际集合的交、两个差集按整块填充：[CompDelta](JointEntropy/CompDelta.lean) 用并交前缀证错位费次模性，三角点确定的仿射费用在第四角高估错位费。[CompModel](JointEntropy/CompModel.lean) 用半凸右导数的下界建模，允许该下界为负；[CompRectangle](JointEntropy/CompRectangle.lean) 与 [total_supermod](JointEntropy/CompSupermod.lean#L41) 由此得到补偿总价的超模性，不数折点，也不对最优前缀选取求导。
   - [CompApprox](JointEntropy/CompApprox.lean) 同时逼近原图和压底图，[CompContinuum](JointEntropy/CompContinuum.lean) 用有限行排序后取极限，[CompClip](JointEntropy/CompClip.lean) 单独截断冻结标签，只需按行长加权可积。[CompMotion](JointEntropy/CompMotion.lean) 计算单向移动量；[mid_compression](JointEntropy/CompFinish.lean#L66) 由此证明 Δ≤0。[mid_plane](JointEntropy/CompFinish.lean#L87) 覆盖全部 5≤p≤6.07、r≥9、z>0；[mid_plane_endpoint](JointEntropy/CompFinish.lean#L98) 代入所有 n≥11 的真实指数 R n。没有压底、数值或熵假设。

8. **法向 (N)。** 直接证明 [actual.md 式 (5)](../all-dimensions/local/actual.md#L90) 所需上界，不使用相邻违序块平均算法。对所有二值网格并选收益最大、再取格数最少者。若一轴有相邻的 10，在该对切片同时比较把违序处改成 00 与 11。[GridAdjacent](JointEntropy/GridAdjacent.lean#L125) 保证本轴代价之和不增，横轴由次模性，法向密度由单调性。[GridScore](JointEntropy/GridScore.lean#L134) 与 [GridExtrema](JointEntropy/GridExtrema.lean#L65) 推出极值可取上集。对补下集，[GridDecorrelate](JointEntropy/GridDecorrelate.lean#L54) 用同线两两交换逐轴重采样，始终使用原截长。积分是每格真实积分，不是格点采样。
   - [GridApprox](JointEntropy/GridApprox.lean) 和 [GridInvoiceLimit](JointEntropy/GridInvoiceLimit.lean) 扩到任意可测面片；[mid_normal](JointEntropy/GridNormal.lean#L59) 证 1<p≤R(r+2)、r≥9，允许任意底维、任意非负系数，保留 qHat 而不是放宽成 q。[normal_physical](JointEntropy/GridPhysical.lean#L23) 通过带符号盒面的真实面均值换算回正表，再放宽到真实边际。[CutSettlement](JointEntropy/CutSettlement.lean#L45) 在相同修正截长上支付法向行并合入环账。
9. **第二层投影** [paths.md §4 (9)](../all-dimensions/local/paths.md)。[KernelProjection](JointEntropy/KernelProjection.lean) 的 `second_projection` 不要求 (N)，允许任意有限底维、任意非负格高和空底集，常高给出 `pure_projection`。用有限排列计数和 [Gamma 混合](JointEntropy/KernelLaplace.lean) 比较反序乘积，随后沿真高度积分并扣除截长损失。每格均为实际积分，不是格中心近似。
10. **两层费用合回原图。** [TransferPlane](JointEntropy/TransferPlane.lean) 双轴伸缩，面积、二层积分、体积项同乘 a²，基长为零另证。[TransferLedger](JointEntropy/TransferLedger.lean) 沿同一底图扫描。[TransferMean](JointEntropy/TransferMean.lean) 先乘列权再积分，避免对裸系数假定可积。[TransferRow](JointEntropy/TransferRow.lean) 的 `two_bills` 无条件支付两账间的差，V₂ 全行只计一次；[TransferSecond](JointEntropy/TransferSecond.lean) 以 0.52 份高度 11.48v 配 0.48 份零高度，零高投影由 [TransferZero](JointEntropy/TransferZero.lean) 的一致扰动估计得到。`transfer_row` 使用第一投影条件。
11. **固定面合并。** [MergeMean](JointEntropy/MergeMean.lean)、[MergeMono](JointEntropy/MergeMono.lean) 证明 G′−G=2qᵢₖ+Σ(qᵢⱼ−q′ᵢⱼ) 及各边方向；[MergeRebate](JointEntropy/MergeRebate.lean) 证第一层归纳用的 (1−θ)q̂′≤q̂。[MergeGaps](JointEntropy/MergeGaps.lean) 取最末占据格及其下方最末空格的跳跃，保证两墙不同。[MergeCollect](JointEntropy/MergeCollect.lean) 收取真实端墙费。[MergeInvoice](JointEntropy/MergeInvoice.lean) 在同一个原网格上逐格求和，核对 mᵈ，以两次删轴的同序性保留未合并边。
12. **压底图第一投影。** 对应 [paths.md §§1–3 (5)](../all-dimensions/local/paths.md)，[first_projection](JointEntropy/RampFinish.lean) 证明 [FirstProjection](JointEntropy/TransferDefs.lean) 在任意等分网格、任意非负系数、任意不超过 1 的格高成立。维度归纳中保持价格参数 r 不变，要求 r≥9，1<p≤R(r+2)，不要求归纳中的底维等于 r。
   - [RampDefs](JointEntropy/RampDefs.lean) 同步截断网格区间和列高，允许零长。对每条底线按其有限个不同高度切层。固定一层，截长 V 增大时前缀罚费不减；[RampPrice](JointEntropy/RampPrice.lean) 只在右侧局部上界冻结罚费，保留分母增长。[RampSlope](JointEntropy/RampSlope.lean) 与 [RampBand](JointEntropy/RampBand.lean) 使 log(V/t) 与 δ/V 在新旧列之间抵消。对高度求和，新列本身至多 t，旧列总共至多 t；另计顶面法向项。[RampPlane](JointEntropy/RampPlane.lean) 得到整片右上界，零截长不求对数导数。
   - [RampRoot](JointEntropy/RampRoot.lean) 和 [RampPay](JointEntropy/RampPay.lean) 分开支付活动顶面和新切向面，允许同时移动多个坐标。[RampScaledTests](JointEntropy/RampScaledTests.lean) 把 (N) 与纯投影用回截断格，不要求截点有理。[RampWall](JointEntropy/RampWall.lean) 在每个切向面并轴，使用低一底维同一个几何命题而非低维临界指数定理，保留 q̂ 的准确缩放和余量符号。用 [RampDini](JointEntropy/RampDini.lean) 在有限格点和高度以外用右上切线比较，结合连续性，[RampClaim](JointEntropy/RampClaim.lean) 从 0 推至 1。
13. **整条下界闭合。** [MergeFinish](JointEntropy/MergeFinish.lean) 的 `tangential_of_first` 归还真实切向行，`equality_of_first` 证明端点相等。[StableFinish](JointEntropy/StableFinish.lean) 把端点升级为整段；[RampFinish](JointEntropy/RampFinish.lean) 将第一投影代入，得到 `Teichmuller.sharp_from_eleven`。只有 n≥11 一条前提，既不用几何条件接口作假设，也不把脚本的成功当数值证明。

### 十维：真端点与变曲率

1. [TenTariff](JointEntropy/TenTariff.lean) 定义 1.431 的切线价和原稿给出的非二次熵对偶。[TenContact](JointEntropy/TenContact.lean) 在 [.1138,.1142] 由介值定理构造导数相同的宽度；[TenSupport](JointEntropy/TenSupport.lean) 证对数宽度下凹性。[TenTerminal](JointEntropy/TenTerminal.lean) 在该点只使用真实矩形不等式，故不必先假设两曲线接触或证明接触点唯一。长段 [TenLong](JointEntropy/TenLong.lean) 用 12 个闭片逐片比较仿射支。[TenDual](JointEntropy/TenDual.lean) 的 T 严格递增，实际 q 和 T(q) 用于 [TenDualCycle](JointEntropy/TenDualCycle.lean)。
2. 弦价的最大曲率 .32 不能套 1/4 的旧常数。[TenIrregular](JointEntropy/TenIrregular.lean) 以 ξ=1 分开比较导数。[DecNormal](JointEntropy/DecNormal.lean) 在全可测面片上保留合并轴价格。[TenReserve](JointEntropy/TenReserve.lean)、[TenRampSlope](JointEntropy/TenRampSlope.lean) 验证切向导数的保留量。[DecRampClaim](JointEntropy/DecRampClaim.lean) 复用移动网格、核投影与右上切线法，给出十维价的第一投影。
3. [TenCompCurve](JointEntropy/TenCompCurve.lean) 与 [TenCompModel](JointEntropy/TenCompModel.lean) 用斜率余量的指数比较推进曲率模型。[TenMixed](JointEntropy/TenMixed.lean) 覆盖放宽的中间斜率 [−1,.431]。[TenStair](JointEntropy/TenStair.lean) 核验 64 段上界，[TenCompRange](JointEntropy/TenCompRange.lean) 证明平移后退款 ≤1.355 V₂，进入小段时放宽至 1.38 V₂。[TenCompFinish](JointEntropy/TenCompFinish.lean) 接上冻结标签排序与所有正高度，不以压底比较为前提。
4. [DecRow](JointEntropy/DecRow.lean) 和 [DecMerge](JointEntropy/DecMerge.lean) 在十维新价、同一真实图上结算。[DecFinish](JointEntropy/DecFinish.lean) 证明 `sharp_from_ten`，利用环长上界也覆盖 3≤n≤10 的 1≤p≤R₁₀，后者不是 四、五维的尖锐端点。

### 七至九维：常数、折点和证书

- **九维。** [NineRange](JointEntropy/NineRange.lean) 从真实窄支和闭宽度段得到 6.409 ≤ R₉ ≤ 6.410；[NineTerminal](JointEntropy/NineTerminal.lean) 用驻点方程选斜率，不假设接触等式。[PairRectangle](JointEntropy/PairRectangle.lean) 的三角点比较、[PairSort](JointEntropy/PairSort.lean) 的单向错位收费和 [LowCompression](JointEntropy/LowCompression.lean) 一起控制真实移动量 min(l,12 log 2 · v)。[NineBudget](JointEntropy/NineBudget.lean) 用 45+928 个闭盒及两侧解析尾部，折点 1/(12 log 2)，分界 2.3，误差系数 .16，第二层熵常数 .841。证明所需的是上述 R₉ 窗口，不声称把联合预算上界放到 6.42。
- **八维。** [OctRange](JointEntropy/OctRange.lean) 证明 6.696 ≤ R₈ ≤ 6.697。[OctTerminal](JointEntropy/OctTerminal.lean) 用真实端点；[OctDrop](JointEntropy/OctDrop.lean) 证明所需的 .27，不把手稿更强的 .259 作为输入。[OctSmall](JointEntropy/OctSmall.lean) 第一段并不假设凹性，[OctChord](JointEntropy/OctChord.lean) 先减去 .045hlx²，端点预扣 .006hv。大段 [OctOverlap](JointEntropy/OctOverlap.lean) 用 .89 和全比例联合熵界，两支见 [OctLarge](JointEntropy/OctLarge.lean)。[OctBudget](JointEntropy/OctBudget.lean) 覆盖分界 2.5、42+502 个闭盒及两侧尾部。
- **网格到原问题。** [NarrowRampClaim](JointEntropy/NarrowRampClaim.lean) 在 d=1/6 错位价下作首层投影归纳；[NarrowMerge](JointEntropy/NarrowMerge.lean) 把行费、固定面和环接回网格。有限取值只用于网格截线，不限制最终的 BV 集合。[NineFinish](JointEntropy/NineFinish.lean)、[OctFinish](JointEntropy/OctFinish.lean) 的 `sharp_nine`、`sharp_eight` 都不带价格假设。
- **七维法向。** [SeptRange](JointEntropy/SeptRange.lean) 保留窄支和 v=1/16 分界，证明 7.140 ≤ R₇ ≤ 7.141；[SeptTerminal](JointEntropy/SeptTerminal.lean) 用真实 R₇ 确定补差。[SeptIrregular](JointEntropy/SeptIrregular.lean) 保留高段斜率项，[SeptReserve](JointEntropy/SeptReserve.lean) 用解析退费证明第一层。
- **七维小段。** [SeptSort](JointEntropy/SeptSort.lean) 的不等长配对不除以空差集长度；[SeptMargin](JointEntropy/SeptMargin.lean) 把缺失层与多余层放在同一个背景比下比较，[SeptDirect](JointEntropy/SeptDirect.lean) 从冻结标签恢复第一层。折点为 1/(1+12 log 2)，**不是**八九维的折点。弦误差 .025hv、删点退费 .20h 分别见 [SeptSmallChord](JointEntropy/SeptSmallChord.lean)、[SeptKneeRow](JointEntropy/SeptKneeRow.lean)。[SeptSmallBudget](JointEntropy/SeptSmallBudget.lean) 核销 0<z≤1/2 和 81 个闭盒至 2.65。
- **七维大段。** [SeptWindow](JointEntropy/SeptWindow.lean) 证明无额外项和有好行返还两种检查。由 [SeptFund](JointEntropy/SeptFund.lean) 在 13 个比例区间、1106 个闭盒上选分界，覆盖 2.65≤z≤20，复用 [SevenTail](JointEntropy/SevenTail.lean) 处理 z≥20。[SeptSheet](JointEntropy/SeptSheet.lean) 处理空第二层，再用 [LargeBudget](JointEntropy/LargeBudget.lean) 与 §2 式 (3)。η=0 是无穷分界的编码，此时 R₂=1、H₂=0、D₀ 的第二项显式为零。
- **七维接回。** [AdaptiveIncome](JointEntropy/AdaptiveIncome.lean) 下界与 [AdaptiveCash](JointEntropy/AdaptiveCash.lean) 的实际支付上界使用同一个被积量；[AdaptiveMean](JointEntropy/AdaptiveMean.lean) 在取平均之前逐线选 η，不要求该选择可测，不交换最大值和积分。[SeptFinish](JointEntropy/SeptFinish.lean) 将 `funded` 实例化到 `sheet_of_funding`，经 `Adaptive.face_cuts_of_tests` 得无条件的 `sharp_seven` 和按维数合并的 `sharp_from_seven`。同时 `wins_to_seven` 给出 3≤n≤7、1≤p≤R₇ 的保证。

区间提示可用 `python -B make_nine.py --emit`、`python -B make_oct.py --emit`、`python -B make_sept.py --emit`、`python -B make_sept_tall.py --emit` 重生成；普通构建不需要这些脚本。矩形分段另见 [NineRangeCells.py](NineRangeCells.py)、[OctRangeCells.py](OctRangeCells.py)、[SeptRangeCells.py](SeptRangeCells.py)。

### 六维：同一斜率支付返回边

- **端点与法向。** [HexRange](JointEntropy/HexRange.lean) 的 `lower_test` 用 0.111255 与 0.111257 两处支撑线，结合 `six_upper` 得 7.91633 ≤ R₆ < 7.916331。[HexTerminal](JointEntropy/HexTerminal.lean) 在实际分界处用精确矩形判据；[HexNormal](JointEntropy/HexNormal.lean) 证明任意可测面片法向界。[HexReserveMid](JointEntropy/HexReserveMid.lean) 在中间 974 段证明退费；[HexFirst](JointEntropy/HexFirst.lean) 和 [RefinedMerge](JointEntropy/RefinedMerge.lean) 接回真实配对背景。六维不使用 A′≤1：六环的返回对偶与上升边用同一斜率，见 [SixCycles](JointEntropy/SixCycles.lean)。
- **z≤0.75 与空层。** [HexSmallDefs](JointEntropy/HexSmallDefs.lean) 的 `Energy` 保留 y≤−log ℓ 及真实偏差，`energy_tail` 保留 +u。[HexEmpty](JointEntropy/HexEmpty.lean)、[HexOriginal](JointEntropy/HexOriginal.lean)、[HexSmall](JointEntropy/HexSmall.lean) 处理零层、原宽度和排序支付。最终 [HexWindows](JointEntropy/HexWindows.lean) 将真实平片归约到短窗和大窗。
- **0.75<z≤2.78。** [HexEvalDuel](JointEntropy/HexEvalDuel.lean) 的 `raw_bound` 处理封顶的两支，含 u=0 和乘子零；[HexGeoChord](JointEntropy/HexGeoChord.lean) 对每个闭盒固定同一面片，三次弦误差明确计算。[CellsHexGeo](JointEntropy/CellsHexGeo.lean) 的 `safe_row` 在 1,367 盒上核销 22 行的 n=0、9 两端；[HexGeoTails](JointEntropy/HexGeoTails.lean) 截去无界 y、t 尾部。[HexEvalSlope](JointEntropy/HexEvalSlope.lean) 用斜率 0、0.5、1.0472，另收 0.038 弦误差。[HexEvalSeries](JointEntropy/HexEvalSeries.lean) 以 2、2.4、3、5、7、10、12 为折点，k≥12 单独证尾界；[HexEvalWindow](JointEntropy/HexEvalWindow.lean) 的 `short_window` 在 19 个高度闭区间接入 19×2×7×48=12,768 项对偶检查。先对 (1+g)D 保持仿射再插值，非独立取积。
- **z≥2.78。** [HexLaw](JointEntropy/HexLaw.lean) 与 [HexKernelPay](JointEntropy/HexKernelPay.lean) 处理带原子的有限高度分布；八行精细核用 2,507 闭区间。[HexHigh](JointEntropy/HexHigh.lean) 在 30 个比例段、1,760 个闭盒覆盖至 20，[HexLargeTail](JointEntropy/HexLargeTail.lean) 对 z≥20 证明解析尾界。[HexLargeFinish](JointEntropy/HexLargeFinish.lean) 和短窗在 z=2.78 重叠。
- **无条件结论。** [HexFinish](JointEntropy/HexFinish.lean) 的 `sharp_six`、`sharp_from_six`、`pStar_eq_R_from_six` 已不含任何预算或认证假设。`wins_to_six` 同时处理 3≤n≤6、1≤p≤R₆。`all_iff_two_endpoints` 明确指出只剩四、五维的端点，不是对这两个端点的证明。

可选重生成：`python -B make_hex_geo.py`、`python -B make_hex_eval.py`、`python -B make_hex_kernel.py --emit`、`python -B make_hex_high.py --emit`、`python -B HexReserveCells.py --emit`。这些脚本仅输出待检的 Lean 源，普通构建不使用脚本，更不依赖它们给出的真假判断。

### 三维：带符号的面片桥

1. [ThreeSplit](JointEntropy/ThreeSplit.lean) 和 [ThreeCost](JointEntropy/ThreeCost.lean)：若投影中间有空行，沿此行把网格面片分成两个格数严格较小的面片；实际墙费与格上和都精确相加，没有假设连通。投影无孔时，[ThreeMargin](JointEntropy/ThreeMargin.lean) 分格验证法向与两次单格增量扣除后余量非负，可以补成长方形。
2. [ThreeFence](JointEntropy/ThreeFence.lean) 对每条实占线离散分部求和。扣除权的单格增量后，碰底方向至少剩一笔底价，不碰底至少剩两笔。[ThreeBridge](JointEntropy/ThreeBridge.lean) 将矩形检验推广到任意网格面片。
3. [ThreeSide](JointEntropy/ThreeSide.lean) 用凸增量、合并行和常高投影（含高度零）证明 box-phase.md (2)。[ThreeNormal](JointEntropy/ThreeNormal.lean) 在 (3) 直接用原始前缀核，初始区间核费为零，其他情形不超过末端核。[ThreeCycles](JointEntropy/ThreeCycles.lean) 按同一张平衡表处理两个方向的三环；[ThreeFinish](JointEntropy/ThreeFinish.lean) 回到真正的加权周长和所有允许的竞争者。只使用 `RectTest 3 (R 3)`，不靠预设 32.033… 的区间。

### 有限证书怎么检查

[make_cells.py](make_cells.py) 只生成切分树和对数上下端猜值，输出保存在 [CellsEleven](JointEntropy/CellsEleven.lean) 与 [CellsTen](JointEntropy/CellsTen.lean) 所导入的 Lean 源文件。普通构建不执行生成器。Python 的浮点对数不参与可信证明。

- [IntervalOps](JointEntropy/IntervalOps.lean) 用缩放因子 10⁴² 的带符号整数，对乘、除等定向舍入；[IntervalExp](JointEntropy/IntervalExp.lean) 从 1+u≤exp u 出发，连续 66 次向下取整平方得下界，负指数取倒数给上界。每一对数猜值都要经逆向指数检查；分母、底数或界不合格会使检查失败。
- [IntervalCover](JointEntropy/IntervalCover.lean) 从双子节点检查恢复完整闭盒，共用边界不遗漏。[IntervalEnvelope](JointEntropy/IntervalEnvelope.lean) 检查两个仿射端点、截断驻点及符号条件；[IntervalShort](JointEntropy/IntervalShort.lean) 和 [IntervalTall](JointEntropy/IntervalTall.lean) 将一盒真值推回盒内所有实参数。所有具体检查是 `decide +kernel`，没有用外部计算替代公理检查。
- 可选重新生成：`python -B make_cells.py --emit`，之后 `python -B verify.py --prepare` 再完整构建。普通复现只需下面的严格构建。

## 重现与信任边界

[根文件](JointEntropy.lean) 汇总定理类型与公理检查；[核验记录](verification.txt) 保存各文件哈希、编译和逐模块内核回放。命令、依赖和版本见 [README](README.md)。本次续验在同一隔离构建目录中按源码和依赖哈希复用已通过的对象，更新根文件后重查所有列出的公理。所有脚本只在本工程内写入。公开定理的数量不是“全维完成百分比”。
