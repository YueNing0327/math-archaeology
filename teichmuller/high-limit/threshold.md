# 每一维都存在真正的临界指数

**结论。** 固定维数，若某组费用使一个非盒形状严格胜过全部轴平行盒，那么改用任意更大的位置指数，都能找到一组费用保留这种失败。允许改变费用系数，但不必改变这个竞争形状。反例也能向更高维传递。因此每一维的普遍成立范围确实是一个**包含端点的初段**，而非若干算例之间的插值。

难点在于，各行价格取平均后，最优盒的边长比通常会变。这里用有向生成树重新配平每次抽到的价格，使最优盒始终相同。整个论证不交换平均和最小值。

## 1. 模型与主定理

设 $`n\ge2`$，每个 $`b_{ij}\gt0`$。给第 $`i`$ 个方向的位置权

```math
w_i^{p,b}(x)=\|(b_{ij}x_j)_{j=1}^n\|_p,\qquad 1\le p\le\infty.
```

有限 $`p`$ 时这相当于把根号内的系数写成 $`A_{ij}=b_{ij}^p`$；$`p=\infty`$ 时取 $`\max_j b_{ij}|x_j|`$，**不是**把固定的 $`A_{ij}`$ 直接开无穷次根。对 $`0\lt|E|\lt\infty`$ 的有限周长集，记

```math
J_w(E)=\frac1{|E|}\sum_i\int w_i\,d|D_i\mathbf1_E|,\qquad
C(w)=\inf_{B\text{ 为轴平行盒}} J_w(B).
```

等比例放缩不改变单位成本。我们衡量：若强制使用盒子，比允许任意形状最多贵多少？

```math
\Gamma_n(p)=\sup_{b,E}\frac{C(w^{p,b})}{J_{w^{p,b}}(E)}.
```

只取有限费用的竞争者即可。分母为正：例如 $`J_w(E)\ge\sum_i b_{ii}`$，用 $`\int |x_i|\,d|D_i\mathbf1_E|\ge |E|`$ 即得（见[线性权证明 §2](../research-next/matrix-balance.md)）。盒子本身给 $`\Gamma_n(p)\ge1`$。下文证明盒内下确界必达到，所以“对每组正系数，总有一个全局最优盒”等价于 $`\Gamma_n(p)=1`$。

**定理。** 约定 $`1/\infty=0`$。若 $`1\le p\le q\le\infty`$，则

```math
\boxed{1=\Gamma_n(1)\le\Gamma_n(p)\le\Gamma_n(q)
\le n^{1/p-1/q}\Gamma_n(p),\qquad
\Gamma_n(p)\le\Gamma_{n+1}(p).}
\qquad (1)
```

因此存在 $`p_n\in[1,\infty]`$，普遍成立的指数恰为 $`[1,p_n]`$，且

```math
p_2=\infty,\qquad 32.03301528061119\lt p_3<32.03301528061120,\qquad
p_2\ge p_3\ge p_4\ge\cdots,\qquad
p_{\mathrm{ent}}\le p_{\mathrm{lim}}:=\lim_{n\to\infty}p_n\le p_{\mathrm{rect}} .
```

其中左端 $`p_{\mathrm{ent}}\approx3.55132`$ 来自另证的[截长熵下界](entropy-limit.md)。右端 $`p_{\mathrm{rect}}`$ 是长环矩形台阶能辨出的门槛，见 §7。**上界不等于已证的极限值。** 另一个推论是：对低于临界点的每个指数 $`1\le p\lt p_n`$，每组严格正系数都具有唯一性和定量稳定性（§8）。初段的闭性本身不推出端点唯一。

## 2. 归一化与边际流，不要求每次抽样都光滑

暂允许每行是任意对逐个坐标变号不变的连续半范数，包括零行。盒子平移后的成本关于平移量凸且偶，故只需看居中盒。设半边长 $`s_i=e^{v_i}`$。以 $`U_j`$ 表示独立的 $`[0,1]`$ 均匀变量。第 $`i`$ 行对单位盒成本的贡献及其对数边际为

```math
F_i(w_i)=\mathbb E_U w_i(U)\big|_{U_i=1},\qquad
Q_{ij}(w_i)=\mathbb E_U w_i(U)\big|_{U_i=U_j=1}-F_i(w_i)\quad(j\ne i),
\qquad Q_{ii}=0.
```

竖线表示将指定变量固定为 1，再对其余变量取平均。一般盒的单位成本为

```math
\Phi_w(v)=\sum_i\mathbb E_U w_i((e^{v_j-v_i}U_j)_j)\big|_{U_i=1}.
```

每个半范数在正象限逐坐标非减（由反射对称和凸性），故 $`\Phi_w`$ 凸，$`Q_{ij}\ge0`$。对 $`v_j`$ 求偏导时，第 $`i\ne j`$ 行的相关积分是 $`L^{-1}\int_0^L f(t)\,dt`$，其中 $`L=e^{v_j-v_i}`$；对 $`\log L`$ 求导正是端点值减平均值。偏导连续；第 $`i`$ 行对 $`v_i`$ 的偏导是所有其他偏导之和取负。于是

```math
\text{单位盒在盒中最优}\quad\Longleftrightarrow\quad
\sum_{j\ne i}Q_{ij}=\sum_{j\ne i}Q_{ji}\quad\text{对每个 }i.
\qquad (2)
```

这个公式对最大值权和零行也成立，且每个边际**对本行价格线性**。严格正系数、有限指数时，每条非对角边都严格正。此时以及严格正的最大值权情形，若限制 $`\sum_i v_i=0`$，则 $`\Phi_w`$ 强制趋于无穷：最大、最小坐标之差趋于无穷时，取最小坐标为行、最大坐标为列，该行至少为 $`\tfrac12(\min b_{ij})e^{\max v-\min v}`$。故最优盒存在。

取原来的一组最优半边长 $`s`$，令 $`D=\mathrm{diag}(s)`$，把形状换成 $`D^{-1}E`$，权换成 $`w_i(Dx)/s_i`$。体积与总成本同除以 $`\det D`$，因为第 $`i`$ 个方向的投影面积换元因子是 $`\det D/s_i`$。可逆对角换元保持每个对角幂范数类，也保持所有盒的集合。以下在归一坐标工作；最后可把权反变换，回到原竞争者。

## 3. 生成树配平引理

设单位盒对确定权 $`w`$ 最优，边际矩阵 $`\bar Q`$ 的非对角元严格正。每行给定一个随机非负半范数 $`W_i`$，满足逐坐标反射不变，$`\mathbb E W_i(x)=w_i(x)`$。**不同行独立抽取**；一行内可相关。写 $`Q_{ij}=Q_{ij}(W_i)`$。由 §2 及 Fubini，$`\mathbb E Q=\bar Q`$。

对每个顶点 $`i`$，令

```math
\tau_i(Q)=\sum_{\mathcal T\to i}\prod_{(a\to b)\in\mathcal T}Q_{ab}.
```

这里每棵树的边都朝根 $`i`$，根无出边，其他每个顶点恰有一条出边，沿边最终到根。

**第一件事：每次抽样后，$`\widetilde W_i=\tau_i(Q)W_i`$ 都以单位盒为最优盒之一。** 只须证

```math
\tau_i(Q)\sum_{j\ne i}Q_{ij}=\sum_{j\ne i}\tau_j(Q)Q_{ji}.
```

左侧给一棵朝 $`i`$ 的树添一条从 $`i`$ 出发的边，得到一个含 $`i`$ 的唯一有向环。删去该环上指向 $`i`$ 的边 $`j\to i`$，得到朝 $`j`$ 的树以及被删的边，恰为右侧。反向删去 $`i`$ 的出边即可复原。配对保持权重。再用 (2) 即证，即使有些行的乘数为零也没问题。

**第二件事：配平后的期望恰为原权乘一个公共正数。** 每棵树不使用根的行，并且对其余行各恰用一条边。行独立性给出

```math
\mathbb E\tau_i(Q)=\tau_i(\bar Q),\qquad
\mathbb E[\tau_i(Q)W_i(x)]=\tau_i(\bar Q)w_i(x).
```

对正的平衡流 $`\bar Q`$，上述树恒等式把每个 $`\tau_i(\bar Q)`$ 写成其他根的树和的严格正加权平均。取最大者即知所有根相等，记为 $`\tau\gt0`$。这里只用各行的一阶矩，不需要高阶矩。同理，

```math
\mathbb E C(\widetilde W)=\mathbb E\sum_iF_i(\widetilde W_i)=\tau C(w),
\qquad
\mathbb E J_{\widetilde W}(E)=\tau J_w(E).
\qquad (3)
```

第一式的要害是**每次已在同一个单位盒取到下确界**。若只对未经配平的抽样价格取平均，通常只有 $`\mathbb E\inf_v\Phi_W(v)\le\inf_v\mathbb E\Phi_W(v)`$，方向不够。

由 (3)，任意 $`\lambda\gt0`$ 若满足 $`C(w)\gt\lambda J_w(E)`$，就存在一次抽样满足 $`C(\widetilde W)\gt\lambda J_{\widetilde W}(E)`$。若随机行属于较高指数类，乘上标量后仍在该类或其非负退化情形。最后如何恢复全部严格正系数见 §5。

## 4. 为什么低指数的价格可以逐行混合出来？

### 4.1 有限 $`1\lt p\lt q\lt\infty`$

写 $`\theta=p/q\in(0,1)`$，$`a=1/q\lt\theta`$。先构造正随机变量 $`S`$ 满足
```math
\mathbb E e^{-t S}=e^{-t^\theta}\qquad(t\ge0).
```
为使归一化透明，令 $`I_r=\int_0^\infty(1-e^{-u})u^{-1-r}\,du`$，$`0\lt r\lt1`$ 时有限且严格正。取测度 $`\nu(dx)=I_\theta^{-1}x^{-1-\theta}\,dx`$ 于正半轴。对每个二进区间 $`[2^m,2^{m+1})`$，独立抽取均值等于区间 $`\nu`$ 质量的 Poisson 个点，给定数量后各点独立，服从该区间上归一化的 $`\nu`$。令 $`S`$ 为全部点之和。

大于等于 1 的点总数期望有限，小于 1 的点之和期望也有限，所以 $`S\lt\infty`$ 几乎必然。在单一区间 $`A`$ 上对点数求和得
```math
\mathbb E\exp\Big(-t\sum_{x\in A}x\Big)
=\exp\Big(-\int_A(1-e^{-tx})\,\nu(dx)\Big).
```
有限区间相乘、再取极限，指数为 $`-t^\theta`$。让 $`t\to\infty`$ 还得 $`\mathbb P(S=0)=0`$。

对非负 $`X`$，换元和 Tonelli 给出
```math
\mathbb E X^a=I_a^{-1}\int_0^\infty (1-\mathbb E e^{-tX})t^{-1-a}\,dt .
```
故 $`m_a=\mathbb E S^a\in(0,\infty)`$（零点可积因为 $`a\lt\theta`$）。对独立副本 $`S_j`$ 及常数 $`c_j\ge0`$，Laplace 变换为 $`\exp(-t^\theta\sum_j c_j^\theta)`$，因此
```math
\mathbb E\Big(\sum_j c_j S_j\Big)^a
=m_a\Big(\sum_j c_j^\theta\Big)^{a/\theta}.
```
将 $`c_j=b_{ij}^q|x_j|^q`$ 代入，独立复制到每行，得到所需表示
```math
W_i(x)=m_a^{-1}\Big(\sum_j S_{ij} b_{ij}^q |x_j|^q\Big)^{1/q},
\qquad \mathbb E W_i(x)=w_i^{p,b}(x).
```

### 4.2 两个例外端点

若 $`1\lt p\lt q=\infty`$，取独立的 $`Z_{ij}`$，分布 $`\mathbb P(Z\le z)=\exp(-z^{-p})`$（$`z\gt0`$）。尾概率不超过 $`z^{-p}`$，故 $`0\lt\mathbb E Z\lt\infty`$。分布函数直接相乘可知 $`\max_j b_{ij}|x_j|Z_{ij}`$ 与 $`w_i^{p,b}(x)Z`$ 同分布；除以 $`\mathbb E Z`$ 即可。

若 $`p=1\lt q\le\infty`$，取 $`B_i=\sum_j b_{ij}`$，以概率 $`b_{ij}/B_i`$ 抽中坐标 $`j`$，使用单坐标价格 $`B_i|x_j|`$。这是任一 $`q`$ 的退化对角行，期望正好是原行。此处不能误用均值发散的端点稳定分布。

## 5. 指数单调、正系数和闭端点

对 $`1\le p\lt q\le\infty`$，将任意低指数表和竞争者按 §2 归一，再用 §3、4。若原比值大于 $`\lambda`$，就得到不低于同一严格目标的高指数样本。为排除退化，给样本每个尺度系数加 $`\varepsilon\gt0`$，零行也这样做。盒费逐个不降，下确界也不降。固定形状的单位费用增加至多
```math
\frac{\varepsilon}{|E|}\sum_i\int\|x\|_q\,d|D_i\mathbf1_E|<\infty,
```
并随 $`\varepsilon\downarrow0`$ 趋零，有限性来自原**严格正**低指数表对欧氏范数的控制。故能保留严格胜差。特别地，最大值行虽然可能出现零边际或树和为零，也不构成障碍。取上确界得 $`\Gamma_n(p)\le\Gamma_n(q)`$。

另一方向只需在**相同的尺度系数**下比较：
```math
w_i^{q,b}\le w_i^{p,b}\le n^{1/p-1/q} w_i^{q,b}.
```
所以 $`C(w^{q,b})\le C(w^{p,b})`$ 且 $`J_{w^{q,b}}(E)\ge n^{1/q-1/p}J_{w^{p,b}}(E)`$，得到 (1) 中的上界。[正线性权定理](../research-next/matrix-balance.md)给 $`\Gamma_n(1)=1`$，于是
```math
1\le\Gamma_n(p)\le n^{1-1/p}.
```
$`\log\Gamma_n`$ 关于 $`1/p`$ 是 Lipschitz 函数，常数至多 $`\log n`$。故成立侧是闭初段，若 $`p_n`$ 有限则失效侧是 $`(p_n,\infty]`$。这不代表某份固定价格表的最优形状必随指数单调。

同样的树证明还给出一个方便的量词加强：允许各行有不同指数 $`p_i\le q`$，只要每行的指数有限、系数严格正，归一后各平均边际就都为正；逐行混合到共同 $`q`$ 即得比值仍至多 $`\Gamma_n(q)`$。若期望价格可按行表示为可积的 $`q`$ 阶对角权（允许非负退化）混合，独立抽取各行，只要期望价格控制欧氏范数且归一后的平均边际严格正，也成立。

## 6. 向更高维传递：不要漏掉新端面的矩

先说明计算 $`\Gamma_n(p)`$ 可只取有界竞争者。若 $`J_w(E)\lt\infty`$，对几乎每个 $`R\gt0`$，$`E_R=E\cap B_R`$ 有限周长且
```math
P_w(E_R)\le P_w(E)+L R\,\mathcal H^{n-1}(E\cap\partial B_R),
\qquad P_w(E)=|E|J_w(E)
```
其中 $`L`$ 只依赖权。理由是以径向截断乘 $`\mathbf1_E`$，截断在半径 $`R`$ 内为 1，在 $`[R,R+\delta]`$ 线性降到零。BV 乘积估计和加权变差下半连续性，配合球坐标下的一维 Lebesgue 微分定理，给出上式；同样对无权变差可得有限周长。球面截量按半径可积，故可取 $`R_\ell\to\infty`$ 使 $`R_\ell\mathcal H^{n-1}(E\cap\partial B_{R_\ell})\to0`$（反之与 $`\int^\infty dR/R=\infty`$ 矛盾）。又 $`|E_{R_\ell}|\to|E|`$，任何严格比值目标都能保留。

现取有界 $`E`$，在新维使用 $`E\times[-1,1]`$。旧行不计新坐标，新行暂取零；这些退化权下，竞争体及每个盒的单位费用都恰等于原 $`n`$ 维对应值。逐个尺度系数补 $`\varepsilon`$，盒费不降，竞争体费用收敛，因为它有界且有限周长。因而 $`\Gamma_{n+1}(p)\ge\Gamma_n(p)`$。若只需传递失效而非比值，也可让新行先取 $`|x_{n+1}|`$，两边同加 1。

## 7. 已知位置与高维极限

1. **二维。** [面上分配引理](../norm-frontier/hall-bridge.md)在 $`n=2`$ 时每面只有一个切向方向，投影底空间是一个点。最优盒归一后，整面总量相等，源密度非负，故任意正测度子集所需不超过该点的全部容量。于是 $`p_2=\infty`$，最大值权也成立。最大值权下不保证唯一。
2. **三维。** [正面证明](../norm-frontier/box-phase.md)与[临界指数及反例](../norm-frontier/critical-exponent.md)给出上面的 $`p_3`$。结合指数和维数单调，所有 $`n\ge3`$ 的 $`p_n`$ 都有限，在 $`p=\infty`$ 均存在严格正系数反例。
3. **任意高维。** 递减有下界，故极限 $`p_{\mathrm{lim}}=\inf_{n\ge2}p_n`$ 存在，而且是“每个有限维数都保证盒子最优”的最大指数，端点同样成立。

为说明上界，取
```math
h_p(r)=(1-1/p)\frac{1-r}{r}\big[1-(1-r)^p\big],\qquad
p_{\mathrm{rect}}=\sup\{p\ge1:\ h_p(r)\le\log(2/r)\ \text{对所有 }0\lt r\le1\}.
```
[长环台阶 §4](../norm-frontier/long-cycle.md)证明：若有 $`r`$ 严格违反此条件，某个有限维度已有严格反例；故 $`p_{\mathrm{lim}}\le p_{\mathrm{rect}}`$。对固定 $`0\lt r\lt1`$，$`h_p(r)`$ 对 $`p`$ 连续严格递增，成立集合闭；长环的有理检验给 $`5\le p_{\mathrm{rect}}\lt6`$，更精细的数值见[矩形台阶的极限](rect-limit.md)。这个下端 **5 只约束矩形台阶判据**，并不证明 $`p_{\mathrm{lim}}\ge5`$。确定极限还需独立正面或更强反例。

## 8. 较低指数的稳定性：给各行留出一份相同的价格

设 $`1\lt p\lt p_n`$，选有限 $`p\lt q\lt p_n`$，仍在最优盒已归一的坐标中。§4.1 的随机行可写成
```math
W_i(x)=\left(\sum_j T_{ij}|x_j|^q\right)^{1/q},
\qquad T_{ij}=m_a^{-q}b_{ij}^q S_{ij}.
```
关键是：每个 $`T_{ij}`$ 的分布在 $`[1,2]`$ 上都支配某个正数倍的 Lebesgue 测度。下面给出原因，不需引用稳定密度的正性定理。

固定常数 $`c\gt0`$，看 $`cS`$。把 §4.1 的点一起乘以 $`c`$，强度变为 $`c^\theta\nu`$。取充分小的截断 $`\delta=c2^{-m}\lt1/2`$，使小于 $`\delta`$ 的点之和期望低于 $`1/4`$；则小点和 $`Z\le1/2`$ 的概率至少一半。另一侧点数独立，均值 $`\Lambda=c^\theta\nu([\delta,\infty))\lt\infty`$。恰有一个大点且落入 $`dx`$ 的概率为 $`e^{-\Lambda}c^\theta\nu(dx)`$（对其所在区间求和即可）。给定 $`Z\le1/2`$，欲使总和落在 $`[1,2]`$，相应的大点位置在 $`[1/2,2]`$，其上该密度有正下界。故对所有可测 $`A\subset[1,2]`$，$`\mathbb P(cS\in A)\ge c_0|A|`$，其中 $`c_0\gt0`$。

利用行内独立性及只有有限多行，各行向量 $`(T_{ij})_j`$ 的分布都支配同一份 $`\epsilon`$ 倍的 $`[1,2]^n`$ 均匀分布。取 $`\epsilon\gt0`$ 严格小于可用份额，余下仍有正份额。定义
```math
v(x)=\int_{[1,2]^n}\Big(\sum_j t_j|x_j|^q\Big)^{1/q}\,dt.
```
$`v`$ 是置换和变号对称的范数。各行减去 $`\epsilon v`$ 后，余权仍是正系数 $`q`$ 行的可积混合（剩余概率归一化后把总质量乘回价格）。其平均边际严格正；共同对称项自身平衡，故余权仍以单位盒为最优盒。由 §3、5 和 $`\Gamma_n(q)=1`$，**余权在全部形状中也以单位盒最优**。

两部分的最优盒相同，所以费用超额可以相加。令 $`Q`$ 为归一化后与 $`E`$ 等体积的居中立方体，$`\alpha=|E\triangle Q|/|E|`$。用[对称位置权的稳定性估计](../research-next/cube-stability.md)得
```math
\boxed{
J_w(E)-C(w)\ \ge\ \epsilon\big[J_{(v,\ldots,v)}(E)-C(v,\ldots,v)\big]
\ \ge\ \epsilon\,\frac{v(1,\ldots,1)}{n}\,
\frac{(n-1)\alpha^2}{4n(1+\alpha/2)^{1/n}}.}
```
换回原坐标，$`Q`$ 换成对应的最优长方体，$`\alpha`$ 不变。若 $`p=1`$，直接从每行扣去同一份 $`\epsilon\|x\|_1`$，取 $`\epsilon\lt\min b_{ij}`$；余权仍是正线性表，按[线性权定理](../research-next/matrix-balance.md)处理即可。这也覆盖假如某个 $`p_n=1`$ 的情形。

所以低于临界点的每个指数都具有定量稳定性，系数可依赖于维数、指数和该组价格。临界点若不能再选更大的成立指数，这一减法不能直接使用；例如三维端点的稳定性依赖[另外的双环余量论证](../norm-frontier/box-phase.md)，不是连续性自动赠送的。
