# 整段做不到时，多少个点足以证明？

[加托研究入口](README.md) · [数学考古首页](../README.md) · [第八轮结论](seven-signs.md)

沿用[关联矩阵](gram.md)的固定半宽 Hilbert 模型。这里计的是一份反证里需要列出的点数，**不是**事先不知曲线、只能黑箱问值时找到那些点的查询次数。目标只须连续，不要求导数界。

## 1　量词与结论

设 $`I=[l,r]\subset(0,\infty)`$，$`L=r-l>0`$。固定 $`d>0`$，取 $`p_d(t)=d e^{-2d|t|}`$。实 Hilbert 空间 $`\mathcal H`$ 由满足 $`f(-t)=\overline{f(t)}`$ 的 $`L^2(p_d\,dt)`$ 元素构成，配实内积。令

```math
U_x(t)=\sum_{n\ge1}\frac{e^{-intx}}{n!},\qquad
(Af)(x)=\langle f,U_x\rangle .
```

这样 $`Af(x)=\sum_{n\ge1}F(nx)/n!`$，其中 $`F(z)=\int e^{itz}f(t)p_d(t)dt`$。预算 $`R>0`$ 是**范数**的上限；[九点换位](nine.md)中的能量上限对应 $`R^2`$。本篇不对这个球另加自然边界条件。

给定 $`h\in C(I,\mathbb R)`$，定义

```math
D(h)=\min_{\|f\|\le R}\max_{x\in I}|h(x)-Af(x)|,\qquad
D_m(h)=\max_{\substack{X\subset I\\1\le |X|\le m}}
\min_{\|f\|\le R}\max_{x\in X}|h(x)-Af(x)|.
```

这是残差，不是前几轮的归一化导数增长率。两个最小值均达到：闭球弱紧，逐点取值弱连续，误差下半连续。外层最大值也达到，允许 $`m`$ 元组中测点重合即可；因为对整个预算球，$`|Af(x)-Af(y)|\le R\|U_x-U_y\|`$，右侧随 $`|x-y|\to0`$ 一致趋零。

**通用上界。** 当 $`m\to\infty`$，固定 $`I,d`$，对所有连续目标一致有

```math
0\le D(h)-D_m(h)
\le R\exp\!\left[-\left(\sqrt{2\pi d/L}-o(1)\right)\sqrt{m\log m}\right].
\tag{1}
```

若 $`D(h)\ge \tau+\epsilon`$，其中 $`\tau\ge0,\epsilon>0`$，令 $`s=\log(R/\epsilon)`$。当 $`\epsilon/R\downarrow0`$，至多

```math
\left(\frac{L}{4\pi d}+o(1)\right)\frac{s^2}{\log s}
\tag{2}
```

个点足以使最小残差**严格大于** $`\tau`$。因此任意一个预算内的核，都会在所列点中的至少一点超出容许误差。式 (2) 是充分点数，不宣称前面的常数已经最优。精确有限参数可用第 3、4 节的不等式，不必猜 $`o(1)`$。

**固定一条曲线。** 若 $`h`$ 和 $`R`$ 固定且 $`D(h)>0`$，(1) 中的指数系数可从 $`\sqrt{2\pi d/L}`$ 提高到 $`2\sqrt{2\pi d/L}`$，但此时阈值和前因子可依赖 $`h`$。若 $`D(h)=0`$，所有 $`D_m(h)`$ 自然都为零。

## 2　先压缩位置响应，不压缩目标

取维数不超过 $`q`$ 的子空间 $`V\subset\mathcal H`$，正交投影 $`P`$，记

```math
\delta=\sup_{x\in I}\|(1-P)U_x\|.
```

则

```math
\boxed{D(h)-D_{q+1}(h)\le R\delta.}\tag{3}
```

关键在于逼近的是 $`x\mapsto U_x`$，这与 $`h`$ 无关。

**直接证法。** 每组至多 $`q+1`$ 点都可用预算球中的某个 $`f`$ 拟合到 $`D_{q+1}`$。将其换成 $`Pf`$，范数不增，各点误差至多再加 $`R\delta`$。于是 $`V`$ 内预算球与各点条件 $`|h(x)-Af(x)|\le D_{q+1}+R\delta`$ 的交集，任取 $`q+1`$ 个都有公共点。有限维 Helly 定理给任意有限组条件有公共点；预算球在 $`V`$ 中紧，所以全部条件有公共点。这给出 (3)。

**保留正交余量的证法。** 记把 $`f`$ 限于 $`V`$ 所得的整段最小残差为 $`D_V\ge D`$。若 $`D>0`$，则存在至多 $`q+1`$ 个点的实符号测度 $`\mu`$，总变差至多 1，使

```math
D_V=\int h\,d\mu - R\|P u\|,\qquad u=\int U_x\,d\mu(x).
\tag{4}
```

一个有限维证明如下。取 $`V\times\mathbb R`$ 内点集 $`\{(\pm P U_x,\pm h(x)):x\in I\}`$ 的凸包，同一对取同号。凸包紧，且

```math
D_V=\max_{(v,b)\ {\rm 在凸包中}}\left(b-R\|v\|\right).
```

确实，任意 $`b-R\|v\|`$ 不超过每个预算内 $`f\in V`$ 的最大误差；反向若凸包不交开凸集 $`b>\lambda+R\|v\|`$，分离超平面可写作 $`b-\langle f,v\rangle=c`$，其中 $`\|f\|\le R`$ 且 $`c\le\lambda`$。这是因为开凸集向上无界且投影覆盖 $`V`$，否则无法分离。于是 $`D_V\le\lambda`$。取 $`\lambda`$ 为右端最大值即可。

最大点位于 $`b-\langle f_*,v\rangle=D_V`$ 的支撑面上（$`f_*`$ 为限制问题最优解），此面维数至多 $`q`$。按有限维凸包定理，至多 $`q+1`$ 个原点就能表示它；等价地，有更多点时可沿仿射相关关系调整权重直至有一个权重变零。把符号还原即为 (4)。

在同组测点上用整个 Hilbert 球，误差至少 $`\int h\,d\mu-R\|u\|`$。由此

```math
D-D_{q+1}\le R(\|u\|-\|Pu\|)
\le \min\left(R\delta,\ \frac{R\delta^2}{\|u\|+\|Pu\|}\right),
\tag{5}
```

分母为零时只用第一项。第一项是 (3)，第二项来自勾股恒等式。

**为何固定 $`h`$ 时分母有正下界？** $`A(\mathcal H)`$ 在 $`C(I)`$ 中稠密：若有限实测度 $`\nu`$ 消掉它，则 $`\int U_x(t)d\nu(x)=0`$ 在 $`L^2(p_d\,dt)`$ 中成立。由连续性对所有实 $`t`$ 成立。在 $`t=0`$ 逐阶求导（$`x`$ 有界，阶乘尾可和），给出 $`\int x^k d\nu=0`$ 对全部 $`k\ge0`$ 成立，因共因子 $`(-i)^k M_k\ne0`$，这里 $`M_k=\sum_{n\ge1}n^k/n!`$。多项式稠密故 $`\nu=0`$，再用连续函数空间的对偶与分离即得。

故可取一个不受预算限制的 $`f_0`$ 使 $`\|h-Af_0\|_\infty<D/2`$。由 (4)，$`\int h\,d\mu\ge D`$，于是 $`\|f_0\|\|u\|\ge\int Af_0\,d\mu>D/2`$。这样 (5) 给

```math
D-D_{q+1}\le (2R\|f_0\|/D)\,\delta^2 .
\tag{6}
```

若另外知道一组目标及其共同近似成本，也可在那一组内统一使用此改进。

## 3　便于代数验算的上界：分段 Chebyshev 插值

取整数 $`J,k\ge1`$。把区间等分成 $`J`$ 段，每段取 $`k`$ 个第一类 Chebyshev 多项式的根，仿射映到该段。令 $`V`$ 是这 $`Jk`$ 个位置的 $`U_x`$ 所张成的空间。

第 $`k`$ 阶特征导数存在于 Hilbert 范数中，且

```math
\sup_x\|\partial_x^k U_x\|
\le M_k\,\frac{\sqrt{(2k)!}}{(2d)^k}
\le k!\,M_k/d^k.
```

第一步用 $`|\partial_x^k U_x(t)|\le M_k|t|^k`$ 和指数权的偶矩，第二步用 $`\binom{2k}{k}\le4^k`$。对每个单位向量同 $`U_x`$ 的内积做标量插值，取上确界就得到向量余项界。每段节点多项式的上确界模为 $`2(L/(4J))^k`$，故

```math
\boxed{D-D_{Jk+1}\le2R M_k\left(\frac{L}{4dJ}\right)^k.}\tag{7}
```

这些插值节点只用于划定 $`V`$，**反证中的点不要求是这些节点**。若需更紧的有限界，(7) 右侧还可以乘 $`\sqrt{\binom{2k}{k}}/2^k`$，即在导数估计中不放宽最后一步。

**手算例。** 若 $`L=d=R=1`$，取 $`J=3,k=6`$。因 $`M_6=203e`$，

```math
D-D_{19}\le\frac{406e}{12^6}<0.00041.
```

故整段最佳误差若至少为 0.001，就存在至多 19 个点使最佳误差仍大于 0.00059。这里没有假定 $`h`$ 光滑，也没有预先指定这 19 个点。

对 $`k\ge1`$，$`M_k=eB_k`$，其中 $`B_0=1`$、$`B_{k+1}=\sum_{j=0}^k\binom kj B_j`$，由 $`\sum_{n\ge1}e^{nt}/n!=e^{e^t}-1`$ 即得。若只做有理数判定可用 $`M_k<3B_k`$。选

```math
k=\max\left(1,\left\lceil\tfrac12\log(4R/\epsilon)\right\rceil\right),
\qquad J=\left\lceil\frac{e^2 L M_k^{1/k}}{4d}\right\rceil,
```

则 (7) 至多 $`\epsilon/2`$。由 $`M_k^{1/k}\sim k/(e\log k)`$（见[第一轮](dilations.md)），点数主项是 $`\frac{eL}{16d}s^2/\log s`$。下一节把这个系数再降下来。

## 4　更紧的上界：按输出频率截断，再做周期展开

取任意 $`a>0`$、正整数 $`k\ge2`$、整数 $`J\ge0`$，写

```math
P_0=L+4a,\qquad \omega=2\pi/P_0,\qquad
0<\Lambda<\omega(J+1),\qquad W=\omega(J+1)-\Lambda .
```

定义

```math
Q_d(\Lambda)=\sum_{n\ge1}\frac{e^{-d\Lambda/n}}{n!},\qquad
E=2\frac{L+2a}{P_0}
\left(\frac{k}{aW}\right)^k\left(1+\frac{W}{\omega(k-1)}\right).
```

则

```math
\boxed{D-D_{2J+2}\le R\big[Q_d(\Lambda)+(e-1)E\big].}\tag{8}
```

$`Q_d`$ 截到 $`n=N`$ 后，尾和不超过 $`(N+2)/[(N+1)(N+1)!]`$，故上式也能作有限数值核对。

### 4.1　先截 $`n|t|`$，而不是单独截 $`n`$ 或 $`|t|`$

在 $`U_x(t)`$ 的第 $`n`$ 项只留 $`|t|\le\Lambda/n`$。该项删去部分的 Hilbert 范数恰为 $`e^{-d\Lambda/n}/n!`$，从而总误差至多 $`Q_d(\Lambda)`$。剩下的每一项作为位置 $`x`$ 的函数，其频率模都不超过 $`\Lambda`$。

令 $`x=x_0+z`$，$`x_0=(l+r)/2`$，$`|z|\le L/2`$。取 $`[-a/k,a/k]`$ 上均匀概率密度 $`b`$，令

```math
\theta=\mathbf1_{[-L/2-a,L/2+a]}*b^{*k}.
```

它在 $`[-L/2,L/2]`$ 上恒为 1，支于 $`[-P_0/2,P_0/2]`$。取 $`\widehat\theta(\xi)=\int\theta(z)e^{-i\xi z}dz`$，可由卷积直接算得

```math
|\widehat\theta(\xi)|\le(L+2a)\min\left(1,\frac{k}{a|\xi|}\right)^k .
```

对每个实 $`u`$，$`|u|\le\Lambda`$，将 $`\theta(z)e^{-iuz}`$ 在长 $`P_0`$ 的区间上作周期展开，系数为

```math
b_j(u)=\widehat\theta(u+\omega j)/P_0,\qquad j\in\mathbb Z .
```

级数绝对收敛，且在所需区间上和为 $`e^{-iuz}`$。若 $`|j|=J+1+r`$，$`r\ge0`$，则 $`|u+\omega j|\ge W+\omega r`$。故删去 $`|j|>J`$ 的一致误差至多

```math
2\frac{L+2a}{P_0}\left(\frac{k}{a}\right)^k
\sum_{r\ge0}(W+\omega r)^{-k}
\le E ,
```

其中用积分界住首项之后的尾。

### 4.2　维数只算一次

把 $`u=nt`$ 代入。将所有保留倍数的同一模式先相加，令

```math
V_j(t)=\sum_{\substack{n\ge1\\n|t|\le\Lambda}}
\frac{e^{-int x_0}}{n!} b_j(nt).
```

则 $`U_x`$ 与 $`\sum_{|j|\le J}e^{i\omega j z}V_j`$ 的 Hilbert 距离至多 $`Q_d(\Lambda)+(e-1)E`$，因为 $`p_d`$ 的积分为 1。这里复杂度不是“保留倍数个数乘以模式数”。由于 $`V_j(-t)=\overline{V_{-j}(t)}`$，实空间里只需

```math
V_0,\qquad V_j+V_{-j},\qquad i(V_j-V_{-j})\quad(1\le j\le J)
```

共 $`2J+1`$ 个向量。代入 (3) 得 (8)。

### 4.3　主指数与点数常数

首先有

```math
\log Q_d(\Lambda)=-(\sqrt{2d}+o(1))\sqrt{\Lambda\log\Lambda}.
\tag{9}
```

为看清常数，令 $`n_0=\sqrt{2d\Lambda/\log\Lambda}`$，$`S=\sqrt{d\Lambda\log\Lambda/2}`$。当 $`u=n/n_0\in[1/3,3]`$ 时，

```math
d\Lambda/n+\log(n!)=S(u+1/u+o(1))
```

一致成立，因 $`n_0\log n_0\sim S`$。该段有 $`O(n_0)`$ 项，取离 $`n_0`$ 最近的整数给匹配下界。$`n<n_0/3`$ 的总量至多 $`(e-1)e^{-3S}`$，$`n>3n_0`$ 的和由阶乘尾给 $`e^{-3S+o(S)}`$ 的上界。于是 (9) 成立。

取充分大的 $`m`$，置

```math
J=\left\lfloor\frac{m-2}{2}\right\rfloor,\quad
a=\frac L{\log m},\quad W=\frac{m}{L\log m},\quad
k=\lfloor aW/e\rfloor,\qquad\Lambda=\omega(J+1)-W .
```

则 $`2J+2\le m`$，$`\Lambda\sim\pi m/L`$，$`\log E\le-k+O(\log m)`$，而 $`k\sim m/(e\log^2m)\gg\sqrt{m\log m}`$。所以 (9) 控制了 (8) 的主指数，得到 (1)。把同一逼近误差代入 (6) 即得固定目标的两倍指数系数。

最后若 $`m\sim C s^2/\log s`$，$`s=\log(R/\epsilon)\to\infty`$，则 $`\sqrt{m\log m}\sim\sqrt{2C}\,s`$。任取 $`C>L/(4\pi d)`$，(1) 的右边最终小于 $`\epsilon/2`$，故 $`D(h)\ge\tau+\epsilon`$ 必有 $`D_m(h)\ge\tau+\epsilon/2>\tau`$。这就是 (2) 的上界含义。

## 5　存在、找出、验算不是一件事

1. **只要存在间隔，反证就能压短。** 以上只需要控制算子自身。对于不在误差球里的给定曲线，若已知间隔下界，可用 (7) 或 (8) 事先规定反证最长要列多少位置。
2. **位置可以依赖目标。** 若只有任意连续黑箱的有限问值，没有连续模，不能保证有限步找到那些位置。让程序在零函数上查询至停止，在未询问的一个开区间内添上高度大于 $`R(e-1)+\tau+\epsilon`$ 的光滑峰，程序得到一模一样的答案；而全部预算内输出的绝对值均不超过 $`R(e-1)`$。即使允许预先指定任意有限个导数读数，这个反例仍成立。
3. **知道连续模时可先找后压。** 若给定 $`h`$ 的连续模 $`\omega_h`$，取填充距离 $`\rho`$ 的有限网格，则连续误差与网格最佳误差相差至多 $`\omega_h(\rho)+Re\rho/(\sqrt2d)`$，因为 $`\sup\|U_x'\|\le M_1/(\sqrt2d)=e/(\sqrt2d)`$。把此项和 (7) 或 (8) 的压缩误差都控制在 $`\epsilon/3`$ 内，再对这个有限网格应用第 2 节，即有一个不超过规定点数的子集能证明残差大于 $`\tau`$。最朴素的办法是穷举子集；这不是效率保证。
4. **拿到候选以后，只需检验一组带符号的数。** 对候选点集 $`X`$ 和任意实向量 $`c`$，令 $`G_X=(\langle U_{x_i},U_{x_j}\rangle)_{ij}`$。若

```math
|c^\mathsf T h_X|>R\sqrt{c^\mathsf T G_X c}+\tau\|c\|_1 ,
```

则预算内不可能把各点都拟合到误差 $`\tau`$。反过来，若该有限问题的最小误差严格大于 $`\tau`$，对预算球输出加上误差盒作有限维凸分离就得到这种向量。严格间隔允许把系数取为有理数并作向外取整。若点值另含已知误差 $`\eta_i`$，右侧再加 $`\sum|c_i|\eta_i`$ 即可稳健地否证。

本篇只给上界，不把精确误差零间隔的有限可判性、黑箱查询复杂度、或渐近最优常数当作已证结论。
