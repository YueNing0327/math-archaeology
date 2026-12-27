# Fawzi–Safey El Din：显式谱体的极边界

[仓库首页](../../../README.md) · [肯普线](../../README.md) · [圆接触构造](../../observability/contact.md)

这项工作源于肯普线的圆接触构造。A 路把局部接触转化为极体边界的次数下界，B 路独立使用对称秩簇投影。两路共用定义，分别通过 Lean 内核检查。合并记录覆盖 128 个模块、708 项公开定理检查。

题目：[原文 §5，第 9 页，Explicit example](https://arxiv.org/pdf/1705.06996#page=9)。按[第 1–2 页的定义与定理 1](https://arxiv.org/pdf/1705.06996#page=1)，下表的 `d` 可以是**任意**在真实极体边界上消失的非零实多项式的总次数，也可以取其中最小者。矩阵阶数是 `m`，不是自由坐标数。两条路线各自独立给出肯定构造，不涉及顶点数或首创性。

| 定理入口（前缀 Fawzi.） | 参数 | 结论 |
|---|---|---|
| [A.verifiedOrig](Fawzi/RouteA.lean#L29) | a ≥ 1，m = 12a + 2 | d ≥ 2^(a²) |
| [A.verifiedInt](Fawzi/RouteA.lean#L36) | a ≥ 1，m = 12a − 2 | d ≥ 2^(a²)，单块，整系数 |
| [A.all_orders_original](Fawzi/RouteA.lean#L43) | m ≥ 14 | d^625 ≥ 2^(m²) |
| [A.all_orders_integer](Fawzi/RouteA.lean#L50) | m ≥ 10 | d^441 ≥ 2^(m²) |
| [B.verified](Fawzi/RouteB.lean#L43) | m ≥ 15，h = ⌊m/4⌋ | d^8 ≥ 2^(m²)，整系数，无补块 |
| [B.exact_branch](Fawzi/RouteB.lean#L17) | 0 < h，2h < m，q = 2h，r = m − q | 有一个由实系数定义的复不可约分支，次数恰为下式；对整张边界只是下界 |

$$
D(q,r)=\prod_{1\le i\le j\le r}\frac{q+i+j-1}{i+j-1}.
$$

例如 m = 15 时，q = 6、r = 9、自由坐标数为 75，乘积为 564243782648。这个数字只是有理数算术示例，通用证明不依靠有限抽查。

## 目标与非空真

[Common.lean](Fawzi/Common.lean) 的 `Verified` 同时要求：

1. 行列指标的基数为 m；实常量矩阵及各方向阵对称；集合恰等于仿射矩阵半正定的所有坐标。
2. 集合 S 紧，0 属于其内部。
3. `HasEquation S`，即存在非零实多项式在 `frontier (polar S)` 上恒零。`polar` 逐点要求内积 ≤ 1；`frontier` 是实坐标的拓扑边界。
4. `DegreeBound S test` 对所有这样的多项式断言 `test P.totalDegree`。

[Minimum.lean](Fawzi/Minimum.lean#L23) 从上述结论取实际最小次数。没有约定空集的“最小值”。

[Dual.lean](Fawzi/Dual.lean#L110) 从双极和紧的归一化 PSD 迹截集取得每个真实边界点的接触证书。若不存在非零方程，坐标作为边界上的函数代数无关。[GenericPoint.lean](Fawzi/GenericPoint.lean) 取与非零坐标多项式不相交的素理想，转到域并延拓各坐标偏导。[KKTEquation.lean](Fawzi/KKTEquation.lean#L141) 对互补式 M(x)Z = 0 施加这些代数导子，得 c·Dx = 0；再对 c·x = 1 求导，迫使 x 的每个坐标都为 0，矛盾。这不要求最优解随边界点光滑变化，也没有把原论文引理 2 加作公理。

## A：从费用到全空间方程

- [AGrid](Fawzi/AGrid.lean) 和 [APencilDefs](Fawzi/APencilDefs.lean) 定义行优先平方网格和两版 LMI；`Sym2` 为每个对称元对只保留一个参数。两版参数数目分别是 10a²−a+3 和 10a²−a+1，见 [ADimension](Fawzi/ADimension.lean)。[AGridInteger](Fawzi/AGridInteger.lean#L199) 给出 §7 版的逐项整数见证和绝对值界 N+2，N = 6a−1；[APadding](Fawzi/APadding.lean) 直和恒等阵，不改变 S。
- [ABody](Fawzi/ABody.lean) 由原点正定、无非零可行射线给出紧性和内点。[ALocal](Fawzi/ALocal.lean#L31) 以严格导数控制随参数变动的两点差，[AMinimum](Fawzi/AMinimum.lean#L18) 将逆函数定理落实到 Schur 余量。无需假设特征值可微。[ASchur](Fawzi/ASchur.lean) 用矩形积的迹循环证两块等迹，而非直接引用谱函数结论。
- [AGridError](Fawzi/AGridError.lean)、[ATail](Fawzi/ATail.lean)、[AGridTail](Fawzi/AGridTail.lean#L117) 处理早项抵消、尾项吸收和 a² 次平方。[AValue](Fawzi/AValue.lean#L49) 对**整个**可行切片证明最小费用；[AChartOrig](Fawzi/AChartOrig.lean) 和 [AChartInt](Fawzi/AChartInt.lean) 证明局部换元与唯一最高点，整系数版本不假定全局缩放系数为正。
- 设 D = 2^(a²+1)。[ASupport](Fawzi/ASupport.lean#L203) 对实际 S 的支撑函数证明支撑差严格为正且为 O(|t|^D)，并在真实极边界上给出径向点。[ALeading](Fawzi/ALeading.lean#L204) 另证两版支撑差首项分别为 (3/8)(2t)^D、8(t/2)^D。总次数下界只需严格正和上界。
- [ACircleRoute](Fawzi/ACircleRoute.lean#L47) 在 P(pe+qf+τw) 中选 P(w) ≠ 0 的方向，取 τ 的最低非零系数，不假定直接限制 P(pe+qf) 非零。以扰动方向的真实支撑值归一化，取极限得这个非零平面多项式在极弧消失。[ACircle](Fawzi/ACircle.lean#L237) 显式除尽圆因子，由 t 和 −t 排除余式恒零；清分母后的非零一元式次数至多 2d。[AOrder](Fawzi/AOrder.lean#L53) 由消失阶得 D ≤ 2d。另保留 [ATransverse](Fawzi/ATransverse.lean#L47) 的等价证明：齐次化后分别取横向变量和支撑差的最低非零幂。

## B：从反对角线到一个分支的精确次数

[BPencil](Fawzi/BPencil.lean#L12) 使用从 0 开始的行列下标，所以矩条件的底数为 min(i,j)+1。删去第一个反对角线元，`PencilIndex` 的 none 表示中央投影阵；再加一层 Option 的 none 才表示常量阵。以 ℤ 定义后映入 ℝ 或 ℂ，复配对是双线性迹，不取共轭。

1. [BKernel](Fawzi/BKernel.lean) 用最早非零反对角线、Vandermonde 矩条件与三角子阵证明核中非零矩阵秩 > 2h。[BCompression](Fawzi/BCompression.lean) 逐线解外围项，得到中央压缩及其无迹版同构。[BPencilExact](Fawzi/BPencilExact.lean) 核对投影核和迹切片。[BBody](Fawzi/BBody.lean) 给出实际谱体。
2. [BPatch](Fawzi/BPatch.lean#L14) 在外框架附近的实 Gram 参数上解可逆线性系统，得到半正定互补见证及法线唯一性。只断言这一开片的归一化像在真实极边界。[BDensity](Fawzi/BDensity.lean) 从实开片推广到全复对称秩锥；[BBoundaryRelation](Fawzi/BBoundaryRelation.lean#L35) 将任一整张边界方程带负号齐次化。
3. [BFinitePencil](Fawzi/BFinitePencil.lean#L24) 与 [BProjectiveChart](Fawzi/BProjectiveChart.lean#L87) 证明仿射和逐射影图的有限模性质。[BPencilClosed](Fawzi/BPencilClosed.lean#L77) 给出闭像；[BRealEquation](Fawzi/BRealEquation.lean) 给出实系数的复不可约齐次生成方程。由法线消去全部原像及高秩核，[BBirational](Fawzi/BBirational.lean#L26) 在稠密开集给出有理逆及射影唯一性；没有断言处处单射。
4. [BHilbert](Fawzi/BHilbert.lean) 对有限模生成元统一清分母，以固定次数位移夹逼 Hilbert 函数。[BPreserveCount](Fawzi/BPreserveCount.lean) 将像方程次数识别为最大标准支撑集的数目。[BBranch](Fawzi/BBranch.lean#L176) 同时证明实边界复消失理想的极小素性和零集的极大不可约性。[BBranchPatch](Fawzi/BBranchPatch.lean#L83) 证明该片的复闭包正是此分支。

### 没有把对称秩簇次数公式当作前提

[BRankDegree](Fawzi/BRankDegree.lean#L50) 以坐标环 Hilbert 函数的归一化首项表述未投影秩簇的次数，n = m(m+1)/2 − r(r+1)/2 > 0，首项为 D(q,r)/(n−1)!。证明分三步：

- 支撑集中不许有 q+1 个行、列同时严格增加的位置。[BStraighten](Fawzi/BStraighten.lean) 用子式展开得到张成；[BIndependent](Fawzi/BIndependent.lean) 把单项式按反链着色，代入 UUᵀ，以固定端点下的最小配对代价证明独立性。按支撑集数正指数，最高次只由大小 n 的集合贡献。
- [BPaths](Fawzi/BPaths.lean)、[BHoles](Fawzi/BHoles.lean) 将最大集合变成逐层路径，再读出空缺行的交织数组。[BGT](Fawzi/BGT.lean) 逐行求和，化为 Pascal 矩阵的子式和。
- [BDetDegree](Fawzi/BDetDegree.lean) 给出这个和关于 m 的多项式次数上界 r(r+1)/2，在 m=r 时为 1。[BWRoots](Fawzi/BWRoots.lean#L82) 用外代数有序乘积的奇偶递推和双向差分，证明在 ±a（0 ≤ a < r）的根重数至少为 ⌈(r−a)/2⌉。零点只计一次。归一化后由 [BRootProduct](Fawzi/BRootProduct.lean) 得三角乘积；[BProduct](Fawzi/BProduct.lean) 证明等价的二项式公式及 m ≥ 15 的八次幂下界。

## 核验及复现

Lean 4.36.0，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。下面从仓库根目录开始，在已安装 elan、Git 和 Python 3.10+ 的环境中准备依赖并核验。首次运行需要下载对应的 Lean 及 Mathlib 缓存。

~~~sh
cd kempe/lean/fawzi-polar
lake update
lake exe cache get
python -B verify.py --jobs 5
~~~

只检查一条路线时加 `--a` 或 `--b`。Windows 上也可在工程目录用 PowerShell 7 运行 `.\verify.ps1 -Jobs 5`。脚本默认用当前工具链的 bin 和工程下的 `.lake/packages`；已有匹配版本的依赖时，可跳过两条 Lake 命令，用 Python 参数 `--packages`、`--bin` 或 PowerShell 参数 `-Packages`、`-LeanBin` 指定位置。仓库内三份记录来自 Windows；为便于核对其中的 SHA-256，保留 Lean 源码原始换行符。重新核验会更新对应记录，构建标识可不同。

不传 `-Resume` 时新建空的 `.build/<标识>`。单验可用 `.\verify.ps1 -Route A -Jobs 5` 或 `.\verify.ps1 -Route B -Jobs 5`。同一工程内续跑可用 `-Resume` 加启动时打印的 32 位构建标识；只复用本次工程中源文件、依赖对象和对象摘要均匹配的编译与回放记录。修改定理列表后先执行 `python -B -X utf8 verify.py --prepare` 重建合并入口；单验加 `--a` 或 `--b`。

| 范围 | 可检查的 Lean 入口 | 类型、公理、内核回放、源码 SHA-256 |
|---|---|---|
| A 单独 | [AuditA.lean](AuditA.lean) | [verification-A.txt](verification-A.txt) |
| B 单独 | [AuditB.lean](AuditB.lean) | [verification-B.txt](verification-B.txt) |
| 合并 | [AuditAll.lean](AuditAll.lean) | [verification.txt](verification.txt) |

[verify.py](verify.py) 检查两方向没有交叉导入。源模块以 `lean -DwarningAsError=true` 编译，审计入口展开目标定义，对公开定理执行 `#check`、`#print axioms`，仅准许 `propext`、`Classical.choice`、`Quot.sound`。每个工程模块分别用 `leanchecker -v 完整模块名` 回放，含汇总入口。不要以 `Fawzi` 为唯一回放参数：该参数是模块前缀，会把全部子模块再一次性加入队列。三份记录来自同一独立构建目录，复用了已检查且摘要匹配的对象；并非三次重编译整个 Mathlib。回放使用 Lean 自带内核和已编译依赖，不是第三方内核的从零重建。

**结论范围**：A、B 各自主定理均只要求表中的整数范围。没有需要额外几何假设才能兑现的目标，也没有用测试样例代替通项证明。不声称 B 的整个边界只有该分支、投影处处单射、所有 PSD 像都在边界，或 A、B 的整体下界一定取等。
