# 泰希米勒线 · Lean 4

**所有整数 n ≥ 3 的临界指数定理已经证明。** [Teichmuller.all_dimensions](JointEntropy/AllDimensions.lean#L7) 证明 [原命题](JointEntropy/Problem.lean) `AllDimensions`，没有附加几何或数值假设。对每个 n ≥ 3，`pStar n = R n`；在 p ≥ 1 内，盒胜出当且仅当 p ≤ R n。临界值取到，超过临界值则有严格反例。

最短调用方式：

```lean
import JointEntropy.AllDimensions
#check Teichmuller.all_dimensions
#check Teichmuller.pStar_eq_R
#print axioms Teichmuller.all_dimensions
```

[三维](JointEntropy/ThreeFinish.lean)、[四维](JointEntropy/QuartFinish.lean)、[五维及总入口](JointEntropy/AllDimensions.lean)、[六维起](JointEntropy/HexFinish.lean)；详见[精确定义与分层验收](ALL_DIMENSIONS.md)。

## 全维推进

[最佳盒与平衡流](JointEntropy/FlowBalance.lean#L62) 和 [从单位面推回原问题](JointEntropy/UnitFaces.lean#L49) 已证明。未假设原始表已平衡。[网格面片判据的充分性](JointEntropy/CutFinish.lean#L42) 已接回一般有限周长集。

[十维与十一维起的标量预算](JointEntropy/MidBudgetWindow.lean) 已覆盖实际矩形临界指数和所有正相对价。2510 个闭盒由整数区间运算在 Lean 内核核销。十一维起，[全高度真实平片](JointEntropy/CompFinish.lean#L98)、[补偿压底](JointEntropy/CompFinish.lean#L66)、[面片投影](JointEntropy/MidProjection.lean#L48) 和 [任意可测面片的法向估计](JointEntropy/GridNormal.lean#L59) 已通过。又证 [第二层投影](JointEntropy/KernelProjection.lean)、[两层费用合并](JointEntropy/TransferRow.lean) 和 [真实固定面归约](JointEntropy/MergeFinish.lean)。[压底图第一投影](JointEntropy/RampClaim.lean) 已完成维度归纳，代入得到 [十一维起的完整 SharpIn](JointEntropy/RampFinish.lean)，包括 `pStar_eq_R_from_eleven` 和 `boxWins_from_eleven`。其余几何步骤和各维证明详见 [验收表](ALL_DIMENSIONS.md)。

## 联合熵

原联合熵引理：[JointEntropy.joint_bounded](JointEntropy/Bounded.lean#L47)，对应 [joint.md (1)](../all-dimensions/local/joint.md#L9) 的两步不等式。这里的熵指几何截长熵。

## 七维：0.90 与好行独占宽度

[seven-next-scale.md §4](../all-dimensions/local/seven-next-scale.md#L134) 的第二层界在整个实数区间 **1 < p ≤ 7.141** 成立。两条几何结论都用 d = 1/6，ρ = 1/(12 log 2)。数值不是外部假设。

- [`seven_second_bounded`](JointEntropy/SevenBounded.lean#L23) 同时输出 **T₂ ≤ 0.90 ℋ**，以及 b > 0 时的 **T₂/b ≤ 0.90 ∫ H(u) dx**。前式含 b = 0，此时所有正高度层的长度为零。后式 u 是条件坏行律 `badLaw` 下的占比。
- [`seven_next_bounded`](JointEntropy/SevenBounded.lean#L55) 是 [seven-next.md §2 (3)](../all-dimensions/local/seven-next.md#L76) 的几何入口。行底集 D 可测、长度 1、包含在 (0,S) 内，行在 (0,R) 内，关联集乘积可测。取 0 < b ≤ 1、0 < L ≤ Lstar、h₂ ≥ 0、0 < N ≤ L − 0.90 h₂。P = min{L(1−b),N}，J = min{−2L log b,P/ρ} 在定理中定义；E 对应手稿的 E₀，满足 0 ≤ E ≤ (P−ρ J)/(1+2ρ)。

令 W 为好行长度在原行测度下的积分。结论为

$
L_*\mathcal H^* - h_2 T_2 \;\ge\; J V_2 +
\operatorname{goodCredit}(b,E,W) - E\int_{\rm bad}(l-2v).
$

`goodCredit` 在 b < 1 时是 bEW/(1−b)，在 b = 1 时按定义为零；后一分支还从参数推出 P = J = E = 0，不抽取好行。三个行积分均使用原始长度测度。好行贡献可以写成行长而不必选取其前缀端点。

**0.90 从哪里来。** 复用原指数 6 的证明，令整数上界为 7。[`exists_maxLaw_eight`](JointEntropy/MaxLaw.lean#L98) 改为八行取最大，[`layer_bound_seven`](JointEntropy/Layer.lean#L145) 的系数为 6/7。Hahn 分解给出 α+7β ≤ 7ν，从而 A+7B ≤ 6q 和相应的补集界。列成本分点改成 1/32 和 6/7。[`m7_bound`](JointEntropy/Numeric.lean#L122) 在闭区间上证 m₇(q)/2 ≤ 0.879 H(q)，再经 [集合成本](JointEntropy/SetCost.lean#L156) 与 [配对积分](JointEntropy/Pair.lean#L75) 得到 [`second_bound_seven_base`](JointEntropy/Second.lean#L80)。p≤7 用单调性；p≥7 用 Bernoulli 证明 mₚ/(p−1) ≤ m₇/6。[放大到 7.141](JointEntropy/Scale.lean#L120) 的上界是 0.879 × 6.141/6 = **0.8996565 < 0.90**，不除以熵，所以涵盖熵为零。没有使用或重证原脚本更紧的 0.876562380。

**修正熵。** [`correctedEntropy_eq_area`](JointEntropy/Corrected.lean#L128) 给出原图上的 −log Lⱼ 面积积分。横截 A 的修正长度采用 [budget.md 的定义](../all-dimensions/local/budget.md#L13)，空截面另列。[精确恒等式](JointEntropy/Corrected.lean#L106) 为 ℋ* = ℋ + 横截错位费的积分，因此最终入口不要求传入 ℋ* ≥ ℋ。

式 (3) 需要所列预算参数。现已向下游接通 z≥20 的实际平片预算，见 [SevenTail.lean](JointEntropy/SevenTail.lean)；其余相对价范围仍需补证。

## 联合熵引理的核验范围

行空间 `(Y, δ)` 是任意概率空间，实轴上的行族为 `I : Y → Set ℝ`。手稿中可取非空原行底集 D 上的长度测度，D 长为 1。**代码的 δ 是行测度，不是手稿的错位费。** 关联集 `{(y,x) | x ∈ I y}` 乘积可测，有共同的 R ≥ 0 使每行在 (0,R) 内。这对应 [有界正象限平片](../limit-closure/alternate.md#L20)，包括网格并。允许有原子的行测度，不要求每行连通，不假设存在最优前缀或可测的最优端点。

取 c = log 2，ρ = d/(2c)，`1/6 ≤ d ≤ 0.173`，`1 < p ≤ 6`。小数是精确有理数。

- `height d (I y)` 是 v(y)：对所有实数 s ≥ 0 取 `c |I y ∖ (0,s)| + d |(0,s) ∖ I y|` 的下确界，再除以 2c。差集长度用全实轴 Lebesgue 测度。
- `b = δ{v > 0}`，要求 `1/2 ≤ b ≤ 1`；V₂ = ∫_{v>0} v dδ。β(x) = δ{y : x ∈ I y}，ℋ = ∫ℝ H(β(x)) dx。
- `rawT2 b p δ v` 是 [paths.md §4 式 (8)](../all-dimensions/local/paths.md#L139) 的无封顶高度核：令 ℓ(t) = δ{v > t}，在 t > 0 上积分 ℓ(t) hₚ(ℓ(t)/b)。零层长的乘积是 0。`kernel p q` 是 mₚ(q) = (1−1/p)(1−q)(1−(1−q)ᵖ)。
- `price b` = C_b = −2 log b，`keep d b` = κ_b = 1−ρ C_b。输出 **ℋ ≥ C_b V₂ + (κ_b / 0.78) T₂ ≥ C_b V₂ + ((1−d) / 0.78) T₂**。

主入口不假设行比较、第二层估计或数值证书。不声称涵盖无共同上界的行族，也未证明如何从仅对完成化测度可测的等价类选取乘积可测代表。

## 重跑

实测：Windows，Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`），Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在 PowerShell 7、Python 3.12 标准库环境中：

```powershell
# 从仓库根目录开始；先安装 elan、Git、Python 3 和 PowerShell 7
Set-Location teichmuller/lean
lake update
lake exe cache get
pwsh -NoProfile -File .\verify.ps1
```

Windows 下，[verify.ps1](verify.ps1) 默认使用 `lean --print-prefix` 定位工具链，并从 `.lake/packages` 加载依赖。可用 `-LeanBin` 和 `-Packages` 指定已准备好的环境。脚本检查 Lean 版本、Mathlib 提交、编译警告、公理清单和逐模块回放，全部通过才刷新 [verification.txt](verification.txt)。

[JointEntropy.lean](JointEntropy.lean) 集中列出 `#check` 和公开定理的 `#print axioms`。另用 `leanchecker -v JointEntropy.<模块名>` 逐文件分进程，在各自的导入环境中重新检查项目声明（总数以 verification.txt 末段为准，根文件只含导入和打印检查）。这是同一内核的回放，不是独立实现的另一套内核，也不从空环境重验 Mathlib。

## 手稿 → 定理

以下定理均在 `JointEntropy` 命名空间内。只需标量核心时 `import JointEntropy.Core`，原联合熵几何版用 `import JointEntropy.Bounded`；七维用 `import JointEntropy.SevenBounded`。

| 对照 | Lean 入口 | 结果与边界 |
|---|---|---|
| [eight.md §1](../all-dimensions/local/eight.md#L20) 的 G | [Core.lean](JointEntropy/Core.lean#L45)：`H_core`、`G_core`、`continuousOn_G` | 闭单位方形；H(0)=0，G(0)=0，G(1)=1，不拿 Lean 的 0/0 当延拓值 |
| 两种差集分开计价 | [Column.lean](JointEntropy/Column.lean#L9)：`column_weighted`、`column` | 前者取 K=C h₂，得 [seven-next.md §2 (2)](../all-dimensions/local/seven-next.md#L53)；取 L=1、J=t、P=ρt、K=1−ρt 得 eight (2) |
| joint (2)、两端系数 | [Price.lean](JointEntropy/Price.lean#L52)：`price_bounds`、`joint_column`、`keep_endpoint_bounds` | t=−2 log b，恢复 H(b) 项；125/117、827/780 已验。逐列最优性见 [`g_one_necessary`](JointEntropy/Core.lean#L124)，不推出积分最优 |
| 从集合差到行比较 | [Prefix.lean](JointEntropy/Prefix.lean#L103)：`prefixHeight_sub_le'`；[Measurable.lean](JointEntropy/Measurable.lean#L114)：`initialHeight_measurable`；[Restrict.lean](JointEntropy/Restrict.lean#L54)：`bounded_displacement_div` | 逐一比较同一候选前缀后取下确界；从左逼近开区间，用有理端点证可测。超出 R 的前缀可以截断 |
| joint §3 的两行平均 | [Overlap.lean](JointEntropy/Overlap.lean#L97)：`overlap_pair`；[Allocation.lean](JointEntropy/Allocation.lean#L33)：`integrate_column`、`allocation` | 使用同一对行的两个有向差，Fubini 和可积性均进证明 |
| joint §3 的一个 b | [Condition.lean](JointEntropy/Condition.lean#L39)：`bad_data`、`good_data`、`mixture`、`rawT2_eq`；[Layer.lean](JointEntropy/Layer.lean#L42)：`T2_div`、`T2_normalize` | 只归一化行测度；高度、列坐标不变。b=1 时 t=0，不构造好行概率 |
| joint §2 的 0.78 | [Second.lean](JointEntropy/Second.lean#L69)：`second_bound` | 从坏行内部的逐对几何估计推出 T₂/b ≤ 0.78 ∫ H(u)，适用 0 ≤ ρ ≤ 1/8，1 < p ≤ 6。见下方证明方法 |
| joint (1) | [Joint.lean](JointEntropy/Joint.lean#L70)：`joint_entropy`、`joint_initial`；[Bounded.lean](JointEntropy/Bounded.lean#L47)：`joint_bounded` | 依次为给定行比较、由有限列测度上的初始区间推出行比较、回到全轴集合差与截长 |
| eight §1 (1)、(3) | [Joint.lean](JointEntropy/Joint.lean#L23)：`joint_of_second`、`full_allocation`；[Eight.lean](JointEntropy/Eight.lean#L11)：`eight`、`eight_reserve` | 0<b≤1；0≤t≤min{(1−b)/ρ,−2 log b}。任意 C 的归约明确要求归一化第二层界。实际常数 0.78（p≤6）和 [0.89（p≤6.70）](JointEntropy/Scale.lean#L107) 已从行比较得到。式 (3) 用 ℋ*≥ℋ |
| seven-next §2 (3) | [Seven.lean](JointEntropy/Seven.lean#L136) → [SevenRows.lean](JointEntropy/SevenRows.lean#L35) → [SevenBounded.lean](JointEntropy/SevenBounded.lean#L55) | `seven_next` 保留通用的条件归约；`seven_raw` 代入已证的 0.90；`seven_next_bounded` 从实际前缀错位和修正熵推出式 (3) |

## 与原稿不同的两处证明

**标量。** 对固定 b，令 F(u)=H(1−b+bu)−b(1−b)(1−u)−b²H(u)。在 0<u<1 上
F′(u)=b[b log u−log(1−b+bu)] ≤ 0，由 log 凹性即得。F 在闭区间连续，F(1)=0。所得无除法版可以直接用在列上；只在 b>0 且 u<1 时才约去 b(1−u)，其余分支直接计算。另由 x ≤ G(x) ≤ 1 夹逼验证左极限。无需预设幂级数或对端点求导。

**第二层。** 以下是 [lower-second.md §§1–2](../all-dimensions/local/lower-second.md) 在 P=6 时的一条替代证明，不需要预设按高度排序后有均匀秩，也不调用 Python 数值证书。

1. 在条件坏行律 ν 下抽七行，择高度最高的一行（平局保留前者），记其分布为 ξ。[MaxLaw.lean](JointEntropy/MaxLaw.lean#L17) 证 ξ ≤ 7ν，ξ(S) ≤ 1−(1−ν(S))⁷，对高度超水平集取等。由 m₆(q)=(5/6)(1−(1−q)⁷−q)、核单调性和分层积分，[`layer_bound`](JointEntropy/Layer.lean#L135) 得 T₂/b ≤ (5/6)(∫v dξ−∫v dν)。
2. [Split.lean](JointEntropy/Split.lean#L73) 把 ξ−ν 分成不交的 α−β，使 α+6β≤6ν。给定列 S、q=ν(S)，令 A=(5/6)α(S)、B=(5/6)β(S)，两边总质量乘 5/6 后都是 M。[Pair.lean](JointEntropy/Pair.lean#L75) 归一化两边，代入有向行比较后得到列成本 A(1−B/M)/2 + ρ B(1−A/M)。M=0 时另证两个差测度均为零。
3. [SetCost.lean](JointEntropy/SetCost.lean#L138) 用 Hahn 正集 D 上的 S∩D 和 (Sᶜ∩Dᶜ)ᶜ 夹住 S；由核凹性得 min(A,M−B) ≤ m₆(q)。[Cost.lean](JointEntropy/Cost.lean#L97) 分点改取 1/32、5/6，以 A+6B ≤ 5q 和补集版控制两端。中段用 max{B/8,M/10,min(A,M−B)/2} 控制成本。
4. [Numeric.lean](JointEntropy/Numeric.lean#L115) 证整个 [0,1] 上 m₆(q)/2 ≤ 0.78 H(q)。q>0 时，除以 q 后左边为 (5/12)∑ᵢ₌₁⁶(1−q)ⁱ，是凸多项式；右边用 −log q ≥ log k+1−kq。按共用切线证书分段，每段验证两端即覆盖整个区间，同一证书得到 0.777，q=0 单列。这不是采样，也未声称验证更紧的 0.775284724 或最优性。

上述分段切线同时用于指数 7，此时左端改为 (3/7)∑ᵢ₌₁⁷(1−q)ⁱ，右端常数为 0.879。


## 构建与检查方式

`verify.ps1` 调用 [verify.py](verify.py)。依赖图从各 Lean 文件的 import 语句产生。默认在新目录逐文件执行 `lean -DwarningAsError=true -o <输出> <源码>`，并以逐模块 `leanchecker -v` 回放。只在需要续跑本机**自己生成**的中断构建时加 `-Resume <本工程构建号>`：按工具链、依赖版本、源码及导入模块的编译物哈希检查复用；不接受外部提供的进度文件作为信任根。增加、删除模块或改公开定理名时先执行 `python -B verify.py --prepare` 重新生成根审计文件，再验证。正式复现建议不传 `-Resume`。执行期间不要编辑待验模块；源码变化会使本轮验收失败，不刷新总记录。
