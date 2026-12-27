# 倾斜的区间校正：区间越短，充分常数越接近 1

[加托研究入口](README.md) · [数学考古首页](../README.md) · [区间门槛总述](threshold.md)

本线第三轮推演。承接[区间校正的对偶证明](interval.md)和[从存在到构造](construction.md)。这里给出一个只依赖**两端点比值**的显式充分常数；这里先证明严格不等式；另见[等号情形](endpoint.md)和[不能提高的证明](transport.md)。

## 1. 结论

写

```math
T f(x)=\sum_{n\ge1}\frac{f(nx)}{n!},\quad
M_k=\sum_{n\ge1}\frac{n^k}{n!},\quad
D_J(h)=\limsup_{k\to\infty}
\left(\frac{\|h^{(k)}\|_{L^\infty(J)}}{k!M_k}\right)^{1/k}.
```

设 $`I=[l,r]`$，$`0<l<r`$，正紧区间 $`J`$ 的内部包含 $`I`$，$`h`$ 在 $`J`$ 的邻域光滑。令

```math
A=\log l,\quad B=\log r,\quad \Delta=B-A,\qquad
\alpha=\frac{\Delta}{1-e^{-\Delta}},\qquad C_\Delta=\alpha e^{1-\alpha}.
```

**定理。** 给定带半宽 $`d>0`$，若

```math
\boxed{d\,D_J(h)< C_\Delta,}
```

则有 $`f`$ 在 $`|\operatorname{Im}z|<d`$ 上有界全纯，使 $`Tf=h`$ 于整个 $`I`$。也可另选 $`f`$ 属于第 7 节的 Hilbert 空间，因而能用嵌套网格的最小范数插值构造。实目标可取实轴实值的解。

**保留加托的两条自然边界。** 若 $`D_J(h)<C_\Delta`$，取略大于 1 的 $`d`$ 仍有 $`dD_J(h)<C_\Delta`$。用上轮种子 $`\varphi_0(z)=e^{-z^2}\sum_{j\ge1}e^{-j!}\cos(j!z)`$。$`D_J(T\varphi_0)=0`$，故对 $`h-T\varphi_0`$ 应用定理。所得 $`\varphi=\varphi_0+f`$ 在每条闭子带 $`|\operatorname{Im}z|\le q<1`$ 上有界，两条自然边界仍在，且 $`T\varphi=h`$ 于 $`I`$。

**短区间。** $`C_\Delta<1`$，且 $`C_\Delta=1-\Delta^2/8+O(\Delta^4)`$。所以只要 $`D_J(h)<1`$，在 $`J`$ 内任意一点附近取一段充分短的正区间，都能找到加托条件内的一个核。这里换区间可以换核；没有用一条局部结论拼成全区间结论。

## 2. 单斜率背后的代价

对频率 $`t`$ 记 $`R=|t|`$，定义

```math
s(R)=\sqrt{R\log(e+R)},\qquad s=s(R),\qquad b=R/s
```

（$`b`$ 只在 $`R`$ 足够大时使用）。有 $`b\log b/s\to1/2`$。在 $`y=\log x`$ 坐标，用幂函数 $`(z/b)^\zeta`$ 试探，其中 $`\operatorname{Re}\zeta\approx as`$，$`\operatorname{Im}\zeta\approx t`$，固定 $`a>0`$。第 $`n`$ 项的伸缩倍数写成 $`u=n/b`$；其代价指数为

```math
\frac1s\log\left(\frac{u^{as}}{n!}\right)
=a\log u-\frac{u}{2}+o(1).
```

峰在 $`u=2a`$，峰值 $`p(a)=a\log(2a)-a`$。因此只需在 $`v=z/b`$ 约为 $`2a e^y`$ 的地方逼近幂函数。这里 $`v^{as}`$ 的增长是 $`a\log v`$，振荡 $`v^{it}`$ 在带内的额外代价是 $`d/v`$，均按 $`s`$ 为单位。扣去峰值后应付的总价为

```math
a y+a+\frac{d e^{-y}}{2a}.
```

最后一式是 $`y`$ 的凸函数，最大值在端点。记

```math
c_d(a)=\max_{y=A,B}\left(ay+a+\frac{d e^{-y}}{2a}\right).
```

下面证明，只要存在 $`a>0`$ 和 $`c>c_d(a)`$ 使

```math
D_J(h)<\min_{A\le y\le B}\frac{2 e^{-y}}{(c-ay)^2},
\tag{1}
```

则可完成校正。因为 $`c-ay>0`$，可直接逐点比较。令

```math
a_*^2=\frac{d(e^{-A}-e^{-B})}{2(B-A)} .
```

此时端点费用相等，且对每个 $`y\in[A,B]`$，$`c_d(a)-ay`$ 都在 $`a_*`$ 取最小值：$`a<a_*`$ 时主导端点为 $`A`$，导数 $`A-y+1-d e^{-A}/(2a^2)<0`$；$`a>a_*`$ 时主导端点为 $`B`$，导数 $`B-y+1-d e^{-B}/(2a^2)>0`$。在 $`a_*`$ 处，$`c_d(a_*)/a_*=A+1+\alpha`$。使 $`(c_d(a_*)-a_*y)e^{y/2}`$ 最大的是 $`y_*=A+\alpha-1\in(A,B)`$。故 (1) 右边在 $`a=a_*`$、$`c\downarrow c_d(a_*)`$ 时趋于 $`e^{-y_*}/(2a_*^2)=C_\Delta/d`$。上面的短区间展开来自 $`\alpha=1+\Delta/2+\Delta^2/12+O(\Delta^4)`$。

## 3. 分窗测量与无损的目标估计

令 $`\mu`$ 是 $`I`$ 上有限个点质量的任意复线性组合，$`M(\zeta)=\int x^\zeta d\mu(x)`$。固定一个很小的 $`\delta>0`$，在对数坐标用有限个 $`4/3`$ 阶 Gevrey 窗 $`\chi_j`$ 作分割，在 $`[A,B]`$ 上和为 1，每个支在 $`[y_j-\delta,y_j+\delta]`$，$`y_j\in[A,B]`$。另取 $`\rho_j`$ 为 1 于前一窗的支集，支在 $`[y_j-2\delta,y_j+2\delta]\subset\log J`$。这些窗可由[上轮第 2 节](interval.md)的阶跃之差构造。记

```math
\mu_j=\chi_j(\log x)\mu,\quad M_j(\zeta)=\int x^\zeta d\mu_j(x),
\quad A_j=c-ay_j,\qquad
L=\max_{j,t}e^{-A_j s(|t|)}|M_j(it)|.
```

各 $`A_j>0`$，故非零 $`\mu`$ 有 $`0<L<\infty`$，最大值达到。要证

```math
L\le C E,\qquad
E=\sup_{\|f\|_{H^\infty(|\operatorname{Im}z|<d)}\le1}
\left|\int Tf\,d\mu\right|.
\tag{2}
```

先看它为何足够。记 $`\widehat U(t)=\int e^{-ity}U(y)dy`$。直接反演给出

```math
\left|\int U(\log x)d\mu_j(x)\right|
\le \frac{L}{2\pi}\int |\widehat U(t)|e^{A_j s(|t|)}dt .
\tag{3}
```

对 $`U_j(y)=\rho_j(y)h(e^y)`$，有

```math
\limsup_k\left(\frac{\|U_j^{(k)}\|_\infty}{k!M_k}\right)^{1/k}
\le e^{y_j+2\delta} D_J(h).
\tag{4}
```

证明时先不乘窗。取 $`D'>D_J(h)`$，$`V=e^{y_j+2\delta}`$。链式法则给出第 $`k`$ 阶归一化上界

```math
C\sum_{m=1}^k \binom{k-1}{m-1}(VD')^m\frac{M_m}{M_k}.
```

固定 $`0<\eta<1/2`$。$`m\le(1-\eta)k`$ 部分的 $`k`$ 次根趋零，因 $`M_k^{1/k}\sim k/(e\log k)`$。其余部分用 $`M_m\le M_k`$、$`\binom{k}{k-m}\le(e/\eta)^{\eta k}`$，取根上极限至多 $`(e/\eta)^\eta\max(VD',(VD')^{1-\eta})`$。先令 $`\eta\downarrow0`$ 再令 $`D'\downarrow D_J(h)`$，没有固定常数损失。乘窗也不增加根上界，因为窗自身的归一化导数取根趋零，且 $`M_i M_{k-i}\le M_0 M_k`$（同增幂函数协方差非负）。由乘积法则对两列几何上界卷积即得 (4)。

按 (1) 取 $`\delta`$ 足够小，可选 $`B_j>e^{y_j+2\delta}D_J(h)`$ 使 $`\sqrt{2/B_j}>A_j`$。由分部积分、(4) 以及 $`(k!M_k)^{1/k}\sim k^2/(e^2\log k)`$，取 $`k=\lfloor s(|t|)/\sqrt{2B_j}\rfloor`$，得

```math
|\widehat U_j(t)|\le C_j\frac{B_j^k k!M_k}{|t|^k}
\le \exp\{[-\sqrt{2/B_j}+o(1)]s(|t|)\}.
```

最后一步用 $`\log k\sim(\log |t|)/2`$。所以 (3) 右端有限，求和有 $`|\int h\,d\mu|\le C_h L`$。若 (2) 成立，由上轮有限点分离和正规族论证即得 $`Tf=h`$ 于 $`I`$。

## 4. 让两个峰在同一个位置有效

下面证明 (2)。固定 $`a,c,A,B,d`$，先选各窗宽，再让频率增大。小窗宽等参数可以影响常数因子和频率门槛，不能偷偷改变以 $`s`$ 为单位的主指数。

**窗的估计。** 置 $`\gamma=3/4`$。沿用上轮对 Gevrey 窗的估计：紧支 $`4/3`$ 阶窗乘一个在支集的固定复邻域上模不超过 $`K`$ 的全纯函数，其 Fourier 变换模至多 $`C K e^{-c_1|\xi|^\gamma}`$。$`s(t)/t`$ 在正轴上递减，因此 $`s`$ 次可加，且 $`s(t)=o(t^\gamma)`$。用 $`\rho_j`$ 截断后在离支集不超过 $`\delta`$ 的小邻域估计 $`e^{\sigma y}`$，再用 (3) 及频移，得

```math
|M(\sigma+i\tau)|\le C_\delta L
\max_j\exp\{ A_j s(|\tau|)+\sigma y_j+3\delta|\sigma|\}.
\tag{5}
```

在被积式中另乘一个固定 $`4/3`$ 阶窗，只会改变常数因子；若一族窗在各 $`\rho_j`$ 支集上导数界统一，也有同样结论。实部的系数 $`3\delta`$ 来自复邻域大小，不取决于导数界常数。

**从局部峰到全局峰。** 设 $`L`$ 在 $`(j,t)`$ 达到，$`R=|t|\to\infty`$。取 $`\sigma_0=as`$，$`W=s^{3/2}=o(R)`$。由 Fourier 反演，

```math
M_j(it)=\frac{1}{2\pi}\int_{\mathbb R}
\widehat{\chi_j e^{-\sigma_0\,\cdot}}(\xi)\,
M(\sigma_0+i(t+\xi))\,d\xi .
```

第一因子模至多 $`C_\delta e^{-\sigma_0 y_j+2\delta\sigma_0-c_\delta|\xi|^\gamma}`$。由 (5) 和次可加性，$`|\xi|>W`$ 的尾部相对于 $`L e^{A_j s}`$ 趋于零，因为 $`W^\gamma=s^{9/8}\gg s`$。故存在 $`|t'-t|\le W`$ 使

```math
|M(as+it')|\ge L\exp\{(c-2a\delta-o(1))s\}.
\tag{6}
```

注意 $`W`$ 不必小于 $`s`$；只需它是 $`o(R)`$。因而 $`s(|t'+O(s)|)=s+o(s)`$。

**伸缩乘数。** 设

```math
G(\zeta)=\sum_{n\ge1}\frac{(n/b)^\zeta}{n!},\qquad
p(v)=v\log(2v)-v,\quad v>0.
```

若 $`\sigma/s=v`$ 在正紧区间内，则一致地有

```math
\sum_{n\ge1}\frac{(n/b)^\sigma}{n!}=\exp\{[p(v)+o(1)]s\}.
\tag{7}
```

在 $`u=n/b`$ 落在固定正紧区间时，单项对数除以 $`s`$ 为 $`v\log u-u/2+o(1)`$，其最大值在 $`u=2v`$。这一区间有 $`O(b)`$ 项；很小的 $`u<1/U`$ 用 $`(e-1)U^{-\sigma}`$，很大的 $`u>U`$ 用首项和相邻比 $`e^{\sigma/(Ub)}/(Ub)=o(1)`$（$`U`$ 取足够大）。由此亦得：对每个固定 $`\eta>0`$，当 $`|v-a|`$ 足够小且 $`|\log(u/(2a))|>\eta`$ 时，所有这些项的和至多 $`\exp\{[p(a)-\kappa_\eta]s\}`$，其中 $`\kappa_\eta>0`$。

令 $`\zeta_0=as+it'`$，固定很小的 $`\epsilon>0`$。在圆盘 $`|\zeta-\zeta_0|\le\epsilon s`$，由 (5) 和 (7) 有

```math
\begin{aligned}
\log|M(\zeta)/L|&\le [c+O(\delta+\epsilon)+o(1)]s,\\
\log|G(\zeta)|&\le [p(a)+O(\epsilon)+o(1)]s .
\end{aligned}
```

这里和下文的 $`O(\delta+\epsilon)`$ 可取只依赖已固定 $`a,c,A,B`$ 的系数。沿此圆盘的竖直直径，在 $`|\tau-t'|\le\epsilon s/16`$ 内某点 $`\zeta_1=as+i\tau`$ 有 $`\log|G(\zeta_1)|\ge[p(a)-o(1)]s`$。具体地，令 $`N`$ 是 $`n^{as}/n!`$ 最大指标，$`N\sim2ab`$。先把 $`G(as+i(t'+w))`$ 乘 $`e^{-iw\log(N/b)}`$，再对 $`w`$ 作总质量 1 的对称三角窗平均，支在 $`[-\epsilon s/16,\epsilon s/16]`$。指标 $`N`$ 的项完整保留，其他 $`n\le2N`$ 的总相对模至多

```math
C\sum_{n\ne N}\frac{N^2}{(\epsilon s)^2(n-N)^2}=o(1).
```

这是因为三角窗的变换在非零频率 $`\xi`$ 处至多 $`C/(\epsilon s|\xi|)^2`$，而 $`|\log(n/N)|\ge|n-N|/(2N)`$。$`n>2N`$ 用相邻项比的几何尾，亦为 $`o(1)`$。最大项本身由 (7) 的证明具有所需指数。

**共同下界。** 在大圆盘上用 (6) 和次调和面积均值：$`M`$ 的上述对数上界减实际对数是非负量，其面积平均至多 $`[O(\delta+\epsilon)+o(1)]s`$。在以 $`\zeta_1`$ 为中心、半径 $`\epsilon s/4`$ 的小圆盘上平均至多再乘 16。$`G`$ 在小圆盘上以 $`\zeta_1`$ 为中心作同样估计。两个损失相加，必有同一个 $`\zeta=\sigma+i\tau`$ 满足

```math
|M(\zeta)G(\zeta)|\ge
L\exp\{[c+p(a)-O(\delta+\epsilon)-o(1)]s\},\qquad
|\sigma-as|\le\epsilon s,\quad |\tau-t|\le W+\epsilon s.
\tag{8}
```

这一步保留了主指数常数；若直接从实部 0 的峰跳到 $`as`$，面积比较会损失固定倍数的 $`s`$。

## 5. 截断试探函数，保住临界带宽成本

**先截空间。** 固定 $`\eta>0`$ 很小，取 $`\chi(v)`$ 在 $`v>0`$ 为紧支 $`4/3`$ 阶窗，等于 1 于

```math
\log v\in[\log(2a)+A-2\eta,\ \log(2a)+B+2\eta],
```

支集在两侧再扩大 $`\eta`$ 的区间内。取 $`H(v)=\chi(v)v^\zeta`$，负半轴延为零。若 $`|\log(u/(2a))|\le\eta`$，则 $`\chi(ux)=1`$ 于 $`I`$。其余指标的截断误差在与 $`\mu`$ 配对后，按 (5) 用 $`1-\chi(ue^y)`$ 作附加窗。它在各固定 $`y`$ 窗上的导数界对 $`u`$ 一致，因为仅为对数坐标上的平移。故由 (7) 后的严格尾界，

```math
\left|\sum_{n\ge1}\frac{\int H(nx/b)\,d\mu}{n!}-M(\zeta)G(\zeta)\right|
\le C_{\eta,\delta} L
\exp\{[c+p(a)-\kappa_\eta+O(\delta+\epsilon)+o(1)]s\}.
\tag{9}
```

这里先固定 $`\eta`$，再把 $`\epsilon,\delta`$ 取得远小于 $`\kappa_\eta`$。

**频率必须分块截，不能把最大的幅度和最大的频率相乘。** 将 $`\chi`$ 细分成有限个 $`4/3`$ 阶窗 $`\chi_k`$，每个支于 $`[v_k^-,v_k^+]`$，$`v_k^+/v_k^-\le e^\eta`$，记 $`H_k(v)=\chi_k(v)v^\zeta`$。取低通窗 $`\theta_k(\xi/R)`$ 在
$`|\xi|\le(1+\eta)R/v_k^-`$ 为 1，在 $`|\xi|\ge(1+2\eta)R/v_k^-`$ 为零。定义整个函数

```math
J_k(w)=\frac1{2\pi}\int e^{iw\xi}\theta_k(\xi/R)\widehat H_k(\xi)d\xi,\qquad
f(z)=\sum_k J_k(z/b).
```

由 $`\|\widehat H_k\|_\infty\le C_\eta(v_k^+)^\sigma`$，

```math
\begin{aligned}
\|f\|_{H^\infty(|\operatorname{Im}z|<d)}
&\le C_\eta R\max_k
\exp\left(\sigma\log v_k^++\frac{d(1+2\eta)R}{b v_k^-}\right)\\
&\le\exp\{[p(a)+c_d(a)+O(\epsilon+\eta)+o(1)]s\}.
\end{aligned}
\tag{10}
```

第二步使用 $`R/b=s`$，并在紧区间上比较 $`a\log v+d/v`$ 与其在 $`v=2a e^y`$、$`A\le y\le B`$ 上的最大值。常数因子 $`C_\eta R`$ 的对数为 $`o(s)`$。

**为何允许如此贴近的截频。** 当 $`|\xi|\ge(1+\eta)R/v_k^-`$，因 $`|\tau|/R\to1`$，相位变换
$`w=v-(\tau/\xi)\log v`$ 在 $`[v_k^-,v_k^+]`$ 上的导数严格大于一个只依赖窗的正常数。该变换为实解析单调映射，在此紧集上逆函数有统一的局部复邻域和解析导数界：参数 $`\tau/\xi`$ 落在紧集，且导数统一离开零，用局部解析反函数定理及有限覆盖即可。换元后 $`\widehat H_k(\xi)`$ 是一个紧支窗的普通 Fourier 变换；新振幅为 $`\chi_k(v(w))v(w)^\sigma v'(w)`$。解析复合、柯西估计与分部积分给

```math
|\widehat H_k(\xi)|\le C_\eta\exp(C_\eta s-c_\eta|\xi|^{3/4}).
\tag{11}
```

虽然振幅依赖 $`\xi`$，但 Gevrey 导数界除整体因子 $`\exp(C_\eta s)`$ 外是统一的。这里若只用 $`|\xi|\ge C R`$ 的粗界，会在 (10) 中丢掉关键常数。

**全部伸缩倍数的频率尾。** 具体地，对所有 $`u=n/b>0`$，

```math
\left|\int(J_k-H_k)(ux)d\mu(x)\right|\le C L e^{-c'R^{3/4}} .
\tag{12}
```

证明如下。由 (3) 及[上轮第 2 节的振荡估计](interval.md)，
$`|\int e^{i\omega x}d\mu|\le CL e^{C s(|\omega|)}`$：对局部化的 $`e^{i\omega e^y}`$，$`|\xi|\le C(1+|\omega|)`$ 直接取模，外部用 $`\exp(-c|\xi|^{3/4})`$。故 $`u`$ 有固定上界时，(11) 直接给 (12)。若 $`u`$ 超过足够大的固定常数，则 $`ue^y`$ 在各 $`\rho_j`$ 支集上距 $`H_k`$ 支集至少 $`c u`$。由 $`J_k=H_k*(R\check\theta_k(R\,\cdot))`$，$`|\rho_j(y)J_k(ue^y)|\le C R e^{Cs-c(Ru)^{3/4}}`$，这也控制其 Fourier 变换在 $`|\xi|\le C'Ru`$ 的加权积分，因为 $`s(C'Ru)=o((Ru)^{3/4})`$。更高频使用 $`J_k`$ 的带限表示和同一振荡估计，得 $`C R e^{Cs-c|\xi|^{3/4}}`$，亦压住加权尾。由 (3) 完成证明。

## 6. 收束及低频

为避免依赖倒置，先固定满足 (1) 的 $`a,c`$；取 $`\eta`$ 使 (10) 的 $`O(\eta)`$ 小于 $`(c-c_d(a))/4`$；再取 $`\epsilon,\delta`$ 足够小，使 (1) 对各局部目标留下正的 Fourier 余量，且 (8)–(10) 中与 $`\epsilon,\delta`$ 有关的总损失小于 $`\min(\kappa_\eta,c-c_d(a))/4`$。这可行，因为涉及 $`\delta,\epsilon`$ 的线性主指数常数有统一上界。最后才取 $`R`$ 足够大。

将 (12) 按 $`1/n!`$ 求和并合并各小窗，配合 (8)–(10)，有

```math
E\ge \frac{|\int Tf\,d\mu|}{\|f\|_{H^\infty}}
\ge L\exp\{[c-c_d(a)-O(\epsilon+\delta+\eta)-o(1)]s\}
\ge L .
```

对剩余的有界频率，反设 (2) 不成立，取 $`\mu^{(k)}`$ 满足 $`L=1,\ E\to0`$。最大点的频率序列有界。由 (5)，取子列使 $`M^{(k)}`$ 局部一致收敛到一个整函数。用上轮第 5 节的高斯 $`e^{-v z^2}`$ 逐个 $`v>0`$ 测试，$`y`$ 紧区间上 $`\operatorname{Re}(e^{2y})`$ 在小复邻域有正下界；故用各 $`\rho_j`$ 和 (3) 仍得对 $`k`$ 一致的配对上界 $`C e^{-c_1 v}`$。在 $`v`$ 上乘 $`v^{p-1}`$ 积分、支配收敛，得极限整函数在每个 $`-2p`$（$`p>0`$）处为 0，故恒零。

为什么这也排除了**分窗**的有界频率峰？因为

```math
M_j^{(k)}(it)=\frac1{2\pi}\int\widehat{\chi_j}(\xi)M^{(k)}(i(t+\xi))d\xi.
```

由 (5) 和窗的 $`e^{-c_\delta|\xi|^{3/4}}`$ 衰减，右边在 $`t`$ 的每个紧集上一致趋零。窗的数目有限，故与 $`L=1`$ 矛盾。这证明 (2)，由第 3 节结论完成有界全纯版本。

## 7. Hilbert 版本与适用边界

在[上轮 Hilbert 构造](construction.md)中换成密度 $`p_d(t)=d e^{-2d|t|}`$，其积分为 1。表示核变成 $`4d^2/(4d^2+(z-w)^2)`$（$`w`$ 实）。空间中的函数在每条严格更窄的闭带上有界，不要求整个开带上的统一界。

将 (2) 中 $`E`$ 的测试球换成此 Hilbert 单位球，只需重新估计两类测试函数。低频每个固定高斯仍属于该空间。高频 $`J_k(z/b)`$ 的范数平方为

```math
\frac{b}{d(2\pi)^2}\int |\widehat H_k(\xi)\theta_k(\xi/R)|^2 e^{2d|\xi|/b}d\xi .
```

故 (10) 中的 $`C_\eta R`$ 换成 $`C_{\eta,d}\sqrt{bR}`$ 即可，主指数完全相同。所有误差控制仍然适用。于是 (2) 成立，同一嵌套网格正交投影论证给出在该 Hilbert 范数中收敛的解。

**单斜率法与单零点法的区别。** 归一化到 $`d=1`$，上面要一条直线 $`c-ay`$ 点态不低于 $`a+e^{-y}/(2a)`$；后者虽不低于 $`m(y)=\sqrt 2 e^{-y/2}`$，除切点外却严格更大。不能仅把 $`c-ay`$ 换成连接 $`m(A),m(B)`$ 的弦，就断言 (10) 原样成立。这里的短区间充分常数不等于用这条弦推得的必要门槛。

[窗口输运](transport.md)补上与本篇常数相等的不可提高方向，[等号校正](endpoint.md)证明临界值也包括在统一保证内。
