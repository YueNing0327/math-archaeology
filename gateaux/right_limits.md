# 改动逐阶趋零，最多能把代价降到哪里？

[固定正负号的分类](derivative-signs.md) · [两条射线各转一半](double_rotation.md) · [允许固定误差](error_window.md)

反复写四正四负，精确照抄时代价是 $`\sqrt2`$，允许误差趋零后降至 $`4-2\sqrt2`$。若正负串从任何一项开始都不循环，两者却同为 2。以下给任意有界实串的精确公式，并证明存在一条达到它的真实曲线。

## 1　先固定量词

沿用[端点判据 §2](endpoint_jets.md)，记

```math
 M_k=\sum_{n\ge1}n^k/n!,\qquad
 D_E(f)=\limsup_{k\to\infty}\left(\frac{\sup_E|f^{(k)}|}{k!M_k}\right)^{1/k},
 \qquad
 J(c)=\inf_{f^{(k)}(0)=k!M_k c_k}\inf_{a>0}D_{[-a,a]}(f).
```

此文 $`J`$ 的输入简记为**归一化后**的系数，内层只取函数光滑的闭邻域。若统一另乘 $`d^k`$（$`d>0`$），将 $`f(x)`$ 换成 $`f(dx)`$，结果乘 $`d`$。

将单向有界串 $`s=(s_k)_{k\ge0}`$ 向左平移到任意远的位置，逐位取极限，得到它的**右极限**

```math
 u_j=\lim_{\nu\to\infty}s_{n_\nu+j}\quad (j\in\mathbb Z),\qquad n_\nu\to\infty.
```

有限多个 $`j`$ 一起取，再对角化，故右极限总存在。将每个双向有界串 $`u`$ 看成圆周分布

```math
 S_u=\sum_{j\in\mathbb Z}u_j e^{ij\theta},\qquad
 \langle S_u,\phi\rangle=\sum_j u_j\widehat\phi(-j),
 \qquad \widehat\phi(j)=\frac1{2\pi}\int_0^{2\pi}\phi(\theta)e^{-ij\theta}d\theta .
```

测试函数光滑时系数绝对可和。某段弧上分布为零，是指对所有支于该弧的测试函数配对为零。令 $`K(s)`$ 为全部右极限分布的支集之并的闭包。

**定理（右极限公式）。** 置 $`L(\theta)=2/(1+|\sin\theta|)`$。有

```math
 \boxed{\quad \min_{c_k-s_k\to0}J(c)=\max_{\theta\in K(s)} L(\theta)=:D_* .\quad}        \tag{1}
```

空集的最大值取 0。这只在 $`s_k\to0`$ 时发生：否则能在第 0 位取到非零右极限。最小值可由一条在实轴上光滑、离零实解析的函数达到，并且它在全实轴的 $`D`$ 不超过 $`D_*`$。任意有限多个低阶导数可以再指定，加多项式即可。

## 2　下界：被延拓穿过的弧上，所有右极限都得消失

若 $`c-s\to0`$，两列的右极限相同。取 $`D>J(c)`$，由[端点变换](vertical_boundary.md)和[相邻比 §3](moment_ratios.md)，

```math
 A(z)=\sum_{k\ge0}m_k c_k z^k,\qquad
 m_k=\frac{M_k}{k!}\int_0^\infty u^k e^{-e^u}\,du\sim1/k
```

能延拓到 $`|z|+|\operatorname{Im}z|<2/D`$。于是 $`L(\theta)>D`$ 的任何点附近都能跨单位圆延拓。用[不循环文 §5](aperiodic_signs.md)的短证：将边值乘 $`e^{-in\theta}/m_n`$，在该弧上对测试函数分部积分两次，极限为零；而第 $`j`$ 个系数为 $`m_{n+j}c_{n+j}/m_n`$，沿右极限子列趋于 $`u_j`$，并有 $`C(1+|j|)`$ 的共同上界（负指标越界补零）。故每个 $`S_u`$ 在该弧都为零。令 $`D\downarrow J(c)`$ 即得下界。

$`D_*=0`$ 时取零函数。$`D_*=2`$ 时直接取 $`c=s`$，按[两侧各自延拓](jet_extension.md)把导数列向左右各做一次，得统一率至多 2 的双侧函数；如需在全轴统一可用[离点解析](analytic_smoothing.md)再处理。以下只看 $`1\le D_*<2`$。

## 3　先切角度，不能一刀切到底

将 $`s`$ 负指标补零，记分布为 $`S`$。设 $`K=K(s)`$，对每个整数 $`j\ge1`$，选实光滑偶窗 $`\chi_j`$，在 $`K`$ 邻域恒为 1，支于 $`L<D_*+\eta_j`$，其中 $`\eta_j\downarrow0,\ D_*+\eta_1<2`$。这是可能的，因为实串的 $`K`$ 关于 $`\theta\mapsto-\theta`$ 对称。令

```math
 v_{j,k}=\langle S,\chi_j(\theta)e^{-ik\theta}\rangle .
```

对每个固定 $`j`$，$`v_{j,k}-s_k\to0`$：否则取差额不趋零的一列平移，再取右极限 $`u`$，极限差为 $`\langle S_u,\chi_j-1\rangle=0`$，矛盾。这里可以过极限，因为 $`\widehat\chi_j`$ 绝对可和。取递增整数 $`K_j\to\infty`$，使 $`k\ge K_j`$ 时 $`|v_{j,k}-s_k|\le1/j`$。注意没有假设不同 $`j`$ 的收敛一致。

**为什么不直接让 $`j=j(k)`$？** 那样切换会破坏导数之间的关系。要在同一个积分内换窗，让积分的第 $`k`$ 阶矩自己选择适合的窗。

## 4　把各档嵌进同一个连续矩

设 $`p=3/2`$，取 $`R_j\ge1`$ 递增至无穷。用主支幂，置

```math
 G_j(z)=e^{-(z/R_j)^p},\qquad W_1=G_1,\qquad W_j=G_j-G_{j-1}\quad(j\ge2).
```

在正轴，$`W_j\ge0`$ 且 $`\sum W_j=1`$。在 $`|\arg z|\le\pi/4`$ 的扇形内，$`(z/R_j)^p`$ 的实部至少为 $`\cos(3\pi/8)|z/R_j|^p`$。所以对 $`j\ge2,\ 0\le m\le2`$，

```math
 |(z\partial_z)^m W_j(z)|\le C\min(1,(|z|/R_{j-1})^p).                 \tag{2}
```

每个固定 $`j`$ 还在无穷远有 $`C_j e^{-c_j |z|^p}`$ 的界。取 $`A_j=1+\|\chi_j\|_{C^2}`$，则 $`|v_{j,k}|+|s_k|\le C_s A_j`$；取 $`R_{j-1}`$ 充分大使

```math
 A_j(1+K_j)^2 R_{j-1}^{-p}\le2^{-j}\qquad(j\ge2).
```

这是先定全部 $`K_j,A_j`$，再逐一选半径。

令 $`N_k=\int_0^\infty u^k/\Gamma(1+u)\,du`$，$`N_{j,k}`$ 为同一积分再乘 $`W_j(u)`$。由[连续矩比较](lattice_error.md)，$`N_k/M_k\to1`$。定义

```math
 c_k=M_k^{-1}\sum_{j\ge1}N_{j,k}v_{j,k}.
```

若 $`k<K_j`$ 且 $`j\ge2`$，则

```math
 \frac{N_{j,k}}{M_k}(|v_{j,k}|+|s_k|)
 \le C_s A_j R_{j-1}^{-p}(1+k)^2\le C_s 2^{-j}.
```

因为 $`u^p\le 1+u^2`$ 且 $`N_{k+2}/M_k=O((1+k)^2)`$；后一式由 $`M_{k+2}/M_k=O((1+k)^2)`$（[相邻比 §1](moment_ratios.md)）及连续矩比较。对每个固定 $`j`$，$`N_{j,k}/M_k\to0`$，可先在有界区间用 $`M_k^{1/k}\to\infty`$，再用 $`W_j`$ 衰减。故有限档贡献趋零；高档中 $`k<K_j`$ 的用可求和尾，$`k\ge K_j`$ 的用 $`1/j`$ 与 $`\sum_j N_{j,k}=N_k`$。于是 $`c_k-s_k\to0`$。

## 5　旋转后合成一条函数，达到等号

在各窗支集附近，分上下两个半圆选 $`\varepsilon=\pm1`$ 和 $`|\beta|\le\pi/4`$ 使 $`e^{i(-\theta+2\beta)}=i\varepsilon`$，$`\beta`$ 在每个半圆都是斜率 $`1/2`$ 的仿射函数。记 $`q=\cos\beta=L(\theta)^{-1/2}`$。所有窗共同避开实轴两方向，因此没有分支接缝。仿照[双旋转 §2](double_rotation.md)，置

```math
 f(x)=\operatorname{Re}\sum_{j\ge1}
 \left\langle S,\chi_j(\theta)e^{2i\beta}
 \int_0^\infty
 \frac{W_j(u e^{i\beta})}{\Gamma(1+u e^{i\beta})(e^{i\beta}-i\varepsilon ux)}
 \,du\right\rangle .                                                \tag{3}
```

验证以下三点。

**收敛和求导。** $`|\langle S,\phi\rangle|\le C_s\|\phi\|_{C^2}`$ 由两次分部积分得出。对固定实数 $`x`$，分母最后一项的模至少为 $`q`$。对 $`x`$ 求 $`k`$ 阶导数，最后一项变为

```math
 \frac{k!(i\varepsilon u)^k}{(e^{i\beta}-i\varepsilon ux)^{k+1}} .
```

再求至多两阶角导数，只多常数乘 $`(1+k)^2`$，因 $`q\ge1/\sqrt2`$。倒 Gamma 及其前两阶角导数统一有界于

```math
 C(1+u)^4\exp[-q u\log u+C u].
```

零点附近直接用解析性；无穷远用扇形 Stirling 和复角半径 $`(1+u)^{-2}`$ 的柯西估计，主指数只变有界量。由 (2)，带窗及其角导数的因子之和至多
$`C(A_1+\sum_{j\ge2} A_j u^p R_{j-1}^{-p})\le C'(1+u^p)`$。故每个固定阶在整条实轴上绝对一致收敛，包括分布配对所需的角导数。对每个非零实点，在足够小的复邻域中最后分母模一致不小于常数乘 $`1+u`$（极点射线离实轴至少 $`\pi/4`$），积分局部一致全纯；取实部后实解析。

**给出所需导数。** 在 0 代入上式，将各档 $`u^k W_j(u)/\Gamma(1+u)`$ 旋转回来。原点小弧因 $`W_j`$ 有界而消失，无穷远大弧由上面的指数控制。每个角度的导数恰为 $`k!e^{-ik\theta}N_{j,k}`$，故 $`f^{(k)}(0)=k! M_k c_k`$。$`v_{j,k}`$ 为实，因为 $`s`$ 实且窗实偶。

**统一增长率。** 每个固定档由 $`e^{-c_j u^p}`$ 使归一化增长率为零：相应 $`u`$ 矩的 $`k`$ 次根为 $`O_j(k^{1/p})=o(M_k^{1/k})`$，可留一半衰减作积分、余下取极大。对 $`j\ge j_0\ge2`$ 的尾，$`q\ge q_0=(D_*+\eta_{j_0})^{-1/2}`$。合并上面的控制量，导数模至多

```math
 C(1+k)^2 k! q_0^{-k-3}
 \int_0^\infty u^k(1+u)^6 e^{-q_0 u\log u+C u}du.
```

由[双旋转 §3](double_rotation.md)的矩估计，除以 $`k!M_k`$ 的根上极限至多 $`q_0^{-2}`$。令 $`j_0\to\infty`$ 得 $`D_{\mathbb R}(f)\le D_*`$，全程只用 (3) 这一条函数。结合第 2 节，(1) 成立并且是最小值。

## 6　怎样用

- **最终周期。** $`K`$ 就是周期部分的非零 Fourier 频率（按上述约定反号；实串对称无影响）。若离实轴最近的角为 $`\vartheta`$，则允许误差趋零的最低代价为 $`2/(1+\sin\vartheta)`$，而不是[精确照抄时的分段值](vertical_boundary.md)。此时不必用第 4 节逐档拼合：直接用 $`c_k=s_k N_k/M_k`$ 即够，有限前缀随意改。
- **非最终周期的有限字母串。** 若 $`K`$ 留有任何开弧，则[过去决定未来](aperiodic_signs.md)的右极限论证会迫使最终周期。因此 $`K`$ 是整圆，代价为 2。特别地，正负号不循环时，所有趋零的幅度误差都无法压低原价。
- **缓慢变幅。** 若 $`s_k=\cos(k\theta+\log(k+1))`$，$`0<\theta<\pi`$，右极限都是 $`\cos(j\theta+\alpha)`$，因为固定 $`j`$ 时对数差趋零。故 $`K=\{\theta,-\theta\}`$，虽不需限于有限字母仍有明确最优值。这是对允许 $`o(1)`$ 改动的结论，不宣称精确输入必定同价。

若 $`s_k=\pm1`$，任何达到 (1) 的 $`c`$ 最终有相同符号；改有限前缀即可处处同号并把全程误差压到任意预先指定的正上限以内。这里尚未限制误差趋零的速度，对有限相位和及有根极限的误差表，见[次指数问题](subexponential_tolerance.md)和[指数精度的完整公式](exponential_tolerance.md)。
