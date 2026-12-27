# 全维临界指数：真实门槛等于矩形台阶门槛

**对每个整数 $`n\ge3`$，都有 $`p_n=R_n`$，且临界值能取到。** 也就是说，给定 $`p\ge1`$，要判断是否每张严格正权表都存在全局最优轴平行盒，只需检查单面矩形台阶。超过门槛，就存在一张正权表和一个比所有盒都更优的竞争者。这不表示每张表的最强竞争者都是台阶。

全维定理已通过 **Lean 4 形式化验证**；研究手稿尚未经同行评审。这里研究的是原始加权周长，不是把每条边换成与权表无关的最低报价后的强化问题。

## 全维证明路线：三条低维分支和一条高维分支

[共同上界](../../lean/JointEntropy/Upper.lean)排除所有超过矩形门槛的指数。反方向只需证明在门槛处盒仍能胜出，再用[指数向下传递](../../lean/JointEntropy/StableFinish.lean)覆盖从 1 到门槛的整个区间。端点证明按下表分成四支，**最后一行覆盖从 6 起的所有整数，没有维数上限**。

| 维数 | 手稿与关键方法 | Lean 定理 | 机器核验 |
|---|---|---|---|
| 3 | [带符号的面片桥](../../norm-frontier/critical-exponent.md) | [`sharp_three`](../../lean/JointEntropy/ThreeFinish.lean#L52) | [公理记录](../../lean/verification.txt#L7843) |
| 4 | [跨尺度三角环](../../cross-scale/theorem.md) | [`sharp_four`](../../lean/JointEntropy/QuartFinish.lean#L7) | [公理记录](../../lean/verification.txt#L7010) |
| 5 | [三角环余量转移、盒容量与四项支付](../packing/five.md) | [`sharp_five`](../../lean/JointEntropy/AllDimensions.lean#L11) | [公理记录](../../lean/verification.txt#L2112) |
| 6 及以上 | [高维统一估计与六维端点](six-next.md) | [`sharp_from_six`](../../lean/JointEntropy/HexFinish.lean#L12) | [公理记录](../../lean/verification.txt#L3621) |

**四支如何合并？** 先合并 3 维、4 维和所有 6 维及以上的结论，[将全维命题归约到五维端点](../../lean/JointEntropy/QuartFinish.lean#L12-L22)。五维的[早列](../../lean/JointEntropy/PentZeroEarly.lean)与[晚列](../../lean/JointEntropy/PentZeroLate.lean)估计补上最后一支，得到 [`all_dimensions`](../../lean/JointEntropy/AllDimensions.lean#L7-L9)。[原命题](../../lean/JointEntropy/Problem.lean) · [全维公理记录](../../lean/verification.txt#L2111) · [复验说明](../../lean/README.md)

**五维的主证与备线。** [主证](../packing/five.md)把每条跳步对应的三角环余量转给前驱，再用[盒容量](../packing/transport-box.md)与[四项支付](../packing/five-credit.md)达到临界值。手稿给出的数值范围是 $`9.410891279546\lt p_5\lt9.410891279548`$。[八次幂保证](five-backup.md)是独立的较弱结论，不是五维端点证明。[旧跳步判据](../packing/jump.md)的边际比例条件不再需要；[反方构造](../independent/counter-obstruction.md)说明为什么不能忽略三角环余量。

## 高维方法的演变：从 304 维降到 6 维

箭头表示**统一估计适用的最低维数**，不是只证明箭头两端。例如，304 → 17 表示证明已覆盖所有 $`n\ge17`$，自然包括 18 到 303 维。最后一步 7 → 6 把最低维数降到 6；3、4、5 维另见上表。各档都用本页 §§2.2–2.3 合回原问题。

| 最低维数的变化 | 新增工具 |
|---|---|
| [304 → 17](lower.md) | 删层两个端点的准确对数、按同一对行控制第二层损失 |
| [17 → 15](fifteen.md) | 按矩形接触点取切线，第二层辅助图独立换尺度 |
| [15 → 13](thirteen.md) | [变曲率报价](thirteen-normal.md)、[好坏行联合熵](joint.md) |
| [13 → 12](twelve.md) | [补偿压底](compensated.md)：允许原价并交有误差，按实际移动体积结算 |
| [12 → 11](eleven.md) | 同一条线的远、近端点先合计，第二层支付倍数提高 2 |
| [11 → 10](ten.md) | [平移辅助斜率](ten-compression.md)，利用幂变量的凹性转移端点增量 |
| [10 → 9](nine.md) | [跨层配对](nine-marginal.md)将添加与删除的边际直接相减，每移动一次只扣一笔 |
| [9 → 8](eight.md) | 随坏行比例分配交叠和高度损失，改用三个局部端点和可控弦误差 |
| [7 维法向](seven-normal.md)与[第一层投影](seven-rebate.md) | 保留新线未用的余量来支付旧线导数 |
| [8 → 7](seven-next.md) | [逐片选择积分分界](seven-next-scale.md)，小段[直接和第一层配对](seven-next-small.md)，大段保留好行独占的宽度 |
| [7 → 6](six-next.md) | 保留[返回边曲率](six-normal.md)，用[原图与第一层的边际配对](six-small.md)和[第二层的熵与方差](six-large.md)分两段支付。可[单独复算](verify_six.py)。 |

**哪些尝试没有走通？** 以下限制针对特定估计方法，不是原问题的反例，也不是尚未证明的维数。

- [12 维的方法限制](twelve-barrier.md)：任意冻结标签超模会强迫斜率上限；这不是原问题的反例
- [9 维的方法限制](nine-barrier.md)：前后各加一格，消去任意只看长度和错位比例的同次补偿；不判定九维的真实门槛
- [7 维的方法限制](seven-barrier.md)：即使混合任意多组第二层尺度，分离估计仍可能过松；不是几何反例

## 原始问题与记号

以下保留原版推导。第 1 节中的 8001 和 304 是早期方法的适用起点，不是全维定理的限制。

对严格正系数 $`a_{ij}\gt0`$，共同指数 $`p\ge1`$，在 $`\mathbb R^n`$ 中令
```math
w_i(x)=\left(\sum_j a_{ij}|x_j|^p\right)^{1/p},\qquad
J(E)=\frac1{|E|}\sum_i\int w_i\,d|D_i\mathbf1_E|.
```
竞争者是正有限体积、有限周长的集合，不假设凸、对称、连通或投影无孔。$`p_n`$ 是对**每张**正系数表都存在一个全局最优轴平行盒的最大指数。记 $`m=n-1`$，$`R_n`$ 是使以下比较对所有 $`0\lt v\le1`$ 成立的最大指数：
```math
h_p(v)=(1-1/p)(1-v)[1-(1-v)^p]/v\ \le\
B_m^*(v)=
\begin{cases}
m[(4/v)^{1/m}-1]-1,&v\le2^{2-m},\\
(m-1)[(2/v)^{1/(m-1)}-1],&v\ge2^{2-m}.
\end{cases}
```
右边来自[矩形台阶优化式 (4)](../../high-limit/rect-limit.md)。符号 $`B_m^*`$ 不同于下文的负向补差 $`B`$。

## 1. 原版主结论与读法

```math
\boxed{\qquad p_n=R_n\qquad(n\ge304).\qquad}
```

先给出一条不依赖超模压缩的证明，覆盖 $`n\ge8001`$；再用一个局部并交引理把起点降到 304。两个数是证明可用的起点，不是猜测在这些维度发生相变。更低的起点见页首各档。

做法并非把高维形状限制成有限张图。**有限的是查账规则，保留的实参数是截长、错位量与可用步数。** 用固定指数 6 统一支付任意长的位置环不可能，甚至只扣一条边也不行，见[凸起箱体反例](blocks.md)。所以在长环上把单个大的下降均摊到至多 $`n-2`$ 个普通上升，按这个步数决定小坡度窗口。整条证明只使用以下几种局部操作。

| 部件 | 需证内容 |
| --- | --- |
| [法向与环](actual.md) | 用修正长度记一根线，保留法向损失的准确系数；对任意环只比较全部上升与全部下降。 |
| [两个投影估计](paths.md) | 第一层靠近零的上升按完整指数计；第二层改按固定底截长结账，防止同一笔余量用两次。 |
| [原形状上的两层合计](budget.md) | 每张二维截片只须查好行和坏行，后者又只查两个端点。给出 $`n\ge8001`$ 的证明。 |
| [缩短所需环长](shorter.md) | 先冻结纵向报价，做横截面的并交压缩。仅替换小相对高度的误差估计；大高度用同一标量判据。 |

## 2. 用同一套价格覆盖一个维度的所有环

取 $`p=R_n`$。由[矩形极限](../../high-limit/rect-limit.md)与[两个有理见证](actual.md) §2，$`m\ge303`$ 时 $`5.0749\lt p\lt5.1`$，而 $`m\ge8000`$ 时还满足 $`p\lt5.076`$。上界反例对每个 $`p\gt R_n`$ 已由矩形构造给出，且[指数单调性](../../high-limit/threshold.md)允许从端点向下推。因而正向只需这个 $`p`$。

[归一化](../../high-limit/rect-limit.md)后最佳盒为单位盒。固定面 $`x_k=1`$，$`S\subset(0,1)^m`$ 是任意二进网格并，$`V=|S|`$，沿切向 $`i`$ 收的正端点总费为 $`W_i`$。按自身坐标 $`U_i=1`$、其余坐标独立单位均匀取
```math
F_i=\mathbb E w_i(U),\quad G_i=\mathbb E\partial_iw_i(U),\quad
q_{ij}=\mathbb E U_j\partial_jw_i(U)\ (i\ne j),\quad q_{ii}=0.
```
则 $`F_i=G_i+\sum_j q_{ij}`$，且 $`q`$ 流入流出平衡。[面片判据](../../high-limit/cut-prices.md)给出的充分目标是
```math
\int_S\partial_k w_k+\sum_{i\ne k}W_i\ge V\sum_i F_i .\qquad (1)
```

用[法向与环 §1](actual.md)的 $`A,B`$，置 $`\Psi(u)=1+u+A(u)-B(-u)`$。在 $`S`$ 的每条非空截线 $`I`$ 上取
```math
L(I)=|I|\exp[-\delta(I)/|I|],\quad
\delta(I)=\inf_{s\ge0}\left[(\log2)|I\setminus(0,s)|+\tfrac16|(0,s)\setminus I|\right].
```
过当前点的修正截长为 $`L_i`$，另定 $`L_k=1`$。其中 $`|I|/2\le L(I)\le |I|`$。记 $`C_{ij}=\int_S\Psi(\log(L_j/L_i))`$（只用于自由方向）。在不同方向上取价时，始终用同一个原始 $`S`$ 的截线。

### 2.1 两层预算的适用范围

法向条件 (N) 对任意合并行由 [actual.md §3](actual.md) 给出。因此 [paths.md](paths.md) 的第一层与第二层可以同时用于[两层预算](budget.md)。这里没有假定高维定理在低一维已经成立；合并归纳只用于压底图的一条行不等式。

* $`m\ge8000`$ 时，$`A',B',B`$ 的上界分别为 $`5/m,6/m,8/m`$，均不超过 $`1/1000`$，直接用 [budget.md](budget.md) 即可。
* $`m\ge303`$ 的加强版仅使用 $`p\in[5.0749,5.1]`$。保持预算 §1 不变，$`z\le2.7`$ 整段替换成[并交估计](shorter.md)，$`z\ge2.7`$ 用预算 §3 的同一证明，改 $`\lambda=1/50`$。后者只要求 $`A',B'\le\lambda`$、$`B(t)\le\lambda(t-1)_+`$，由 $`6/303\lt1/50`$ 及 $`B|_{[0,1]}=0`$ 即得；不需要 $`\sup B\le\lambda`$。

加强版的大高度证书为 [verify_large.py](verify_large.py)。在 $`2.7\le z\le64`$ 用 283 个闭区间，每段同时覆盖完整指数范围。预算 (7) 的三式左减右下界分别大于 $`0.0498,\ 6.3\cdot10^{-9},\ 1.48`$，所需正性也逐段核验。$`z\ge64`$ 时用预算 §4 相同的 $`X,Y`$ 界，仍有 $`.999\lt D_0\lt1.001,\ H'\lt.021,\ h_2\lt.064,\ M\gt.892`$。第二式在 $`k\gt0`$ 时除去 $`\alpha D_*\tau`$ 后，余量大于 $`.998\cdot1.978-1.02\cdot2\cdot.81\gt0`$，第一、三式直接代入这些界。几何部分常数 $`4.1`$ 与 $`21/16`$ 的覆盖范围是 $`p\le5.1`$，未外推旧证书。

故无论哪条路径，对未钉住的齐次行都已得到预算 (1) 以及投影上界 $`C_{ij}\le M_j(D)+M_j(E)`$。

### 2.2 把固定坐标并回每一条实际行

写 $`w=w_i`$，$`i\ne k`$。记 $`D,E`$ 为非空及非初始 $`i`$ 线的底集，$`N=|D|+|E|`$。对合并行 $`w'(x,y)=w(x,x,y)`$（先后两坐标是 $`i,k`$），用撇号标记重新计算的量。令 $`\theta=a_{ik}/(a_{ii}+a_{ik})`$，则每个正端点 $`x`$ 都有
```math
w(x,1,y)\ge (1-\theta)w'(x,y)+\theta w'(1,y).
```
对第一项用预算定理，第二项在 $`D,E`$ 上各用一遍[纯投影下界](paths.md)式 (9)（常高度 1 时 $`T_2=0`$）。因此
```math
W_i\ge G'_i V+\theta G'_i(N-V)+\sum_{j\ne i,k}q'_{ij} C_{ij}.
```

这里 $`\theta G'_i\ge G'_i-G_i=2q_{ik}+\sum_{j\ne i,k}(q_{ij}-q'_{ij})`$，各差非负，见[合并式](../../finite-threshold/ramp-projection.md) §5。由 $`V\le N,\ C_{ij}\le M_j(D)+M_j(E)\le N`$（底截长至多 1），以及 $`\int_S 1/L_i\le N`$（好线取 1，坏线至多 2），得到同一条真实行的整体下界
```math
W_i\ge G_i V+\sum_{j\ne i,k}q_{ij}C_{ij}+q_{ik}\int_S 2/L_i.\qquad (2)
```
不需要对不同出边分别挑选有利的整行分解。

### 2.3 环上结算

扣除 $`F_i V`$，法向行用 (N)，再将 $`\widehat q_{kj}`$ 放大为 $`q_{kj}`$（损失非负）。由 (2)，每单位流可用的积分被积项为
```math
\begin{array}{c|c}
 i,j\ne k & u+A(u)-B(-u)\\
 i=k & -1+u-B(-u)\\
 j=k & 2e^u-1
\end{array}
\qquad u=\log(L_j/L_i).
```
在每个面片点，沿环的 $`u`$ 之和为零。环若经过 $`k`$，首末两边的常数相消；回到 $`k`$ 的那步 $`s\ge0`$ 还多给 $`2(e^s-1)-s\ge s`$。不经过 $`k`$ 时取 $`s=0`$。其余正步合计 $`X`$，负步绝对值为 $`t_i`$。除去全零的情形，普通正步至多 $`r=n-2`$ 个。由 $`A`$ 凸、$`A(0)=0,\ A'\le1`$，
```math
\sum_i B(t_i)\le r\sum_i A(t_i/r)
\le rA((X+s)/r)\le rA(X/r)+s\le\sum_{\rm 普通正步} A(u)+s.
```

第二步用非负轴超可加性，末步用补零和 Jensen，详见[环引理](actual.md) §4。逐点求和的是**已经成立的各行积分下界**，不是把原始端点费改成逐点不等式。按平衡流拆成简单环再积分，得到 (1)。由面片判据回到一般集合，证明完毕。

## 3. 低维的共同保证和高维推论

**整个 $`1\le p\le5.1`$ 区间。** 还可直接证明 $`p_{303}\ge 5.1`$。这里把物理维数定为 303，但补差函数的尺度参数仍取 $`m_{\mathrm{aux}}=303`$，仅把 [actual.md §1](actual.md) 中 $`r`$ 改为实际普通正步上限 $`301`$。这个调整不需要再做一遍预算证明：

* $`R_{303}\gt5.100050574584\gt5.1`$，故 §2 中用末宽 1 作比较时，$`r=301`$ 正好对应真实矩形的 301 个内部比值。这里不需要 $`R_{304}\ge5.1`$。
* 负向补差仍从 1 起算、在 $`[2.3,3.9]`$ 全开。将数值代回，$`303\cdot3.9\lt4\cdot301`$，$`303(23/13)^2\lt4(301-3.9)`$，$`303(3.9)^2\lt16(301-3.9)`$，且 $`303\cdot3.9/(301-3.9)\lt6`$、$`303/(301-3.9)\lt4`$。故法向证明、$`B',B''`$ 与 $`B`$ 上界以及 $`B(t)\le rA(t/r)`$ 全部保留。正向 $`A`$ 未变。
* 两层预算只用这些函数界和 $`p`$ 的区间，合并行也不改参数。按 $`r=301`$ 结算，得到 303 维结论；再用维数单调性推到更低维。

因此对任意维数 $`n\ge3`$，$`\min(5.1,R_n)\le p_n\le R_n`$。在 $`p\le5.1`$ 范围内，哪一维首次出现某个严格正反例，均与矩形门槛吻合。

**真实收敛首项。** [矩形极限 §4](../../high-limit/rect-limit.md)的展开现可直接用于 $`p_n`$：
```math
p_n=p_*+\frac{A_*}{n-2}+O((n-2)^{-2}),\qquad
7.52312042502<A_*<7.52312042503 .
```
其中 $`5.0749425176690577\lt p_*\lt5.0749425176690578`$。特别地 $`\lim n(p_n-p_*)=A_*`$。原先[收敛阶结果](../../finite-threshold/rate.md)只给出两侧同阶。

**固定 $`p=5.075`$ 的首次失效维数。** 有理区间计算给出 $`R_{130880}\gt5.075\gt R_{130881}`$。两维均在证明范围内；再用 $`p_n`$ 随维数不增，得到：直到 130,880 维，每张严格正系数表都保证有一个全局最优盒；第 130,881 维开始存在某张表让所有盒都输。这里的“首次”针对全部竞争形状，不再局限于只抬一块矩形。

## 4. 复核与限制

在本目录运行[复算入口](verify.py)，只用 Python 标准库。两条命令都包括上路各档、十二、九、七维的方法限制及[五维主证书](../packing/verify_five.py)。第二条另加密区间，重放五维备线、历史充分条件和反方核验。

~~~sh
python -B verify.py
python -B verify.py --refine 2 --side
~~~

* 七维正向证明使用[原法向](verify_seven_normal.py)、[第一层退费](verify_seven_rebate.py)、[第二层熵界](verify_lower_second.py)、[小段](verify_seven_next_small.py)和[大段](verify_seven_next.py)，两条命令均覆盖。[另一组拼接负价](seven-next-normal.md)只在旁支复算，不与主证的小段估计混用。
* 原 304 维证明需 [verify_actual.py](verify_actual.py)、[verify_paths.py](verify_paths.py)、[verify_shorter.py](verify_shorter.py)、[verify_large.py](verify_large.py)；[verify_slope.py](verify_slope.py) 是另一条较长维数起点的复算。依赖的旧定理与旧程序按各节链接保留。其中 [ramp_constants.py](../../finite-threshold/ramp_constants.py) 提供定向舍入的整数区间运算。
* [位置环的上限](blocks.md)与[统一单线势](entropy.md)是独立的旁支，不参与 $`p_n=R_n`$ 的正向推导。不能把真实行的结论反推为所有先前的较低报价都成立。
* 有理区间证书用于覆盖连续标量区域。脚本还包含有限形状或环上的数值对照；这部分只用于排错，不能替代全称命题。这里也没有证明所有临界形状的唯一性。
