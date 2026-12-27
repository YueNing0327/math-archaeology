# 等号处能否选同一个核？沿曲线反演与变权构造

[加托研究入口](README.md) · [数学考古首页](../README.md)

[第三轮总述](threshold.md) · [倾斜校正的严格不等式版本](tilted.md)

**要补的缺口。** 当目标恰好卡在临界值，对每个较窄的带分别求出一个解并不够。那些解可能不相容，范数也可能无界。这里用一个随频率变化、但对全部采样点与全部试验固定的权重，直接构造**同一个**解。本篇为本线推演。

## 1. 精确陈述

设 $`0<l<r`$，$`I=[l,r]\subset\operatorname{int}J`$，$`J`$ 是正紧区间。写

```math
A=\log l,\quad B=\log r,\quad \Delta=B-A,\quad
\alpha=\frac{\Delta}{1-e^{-\Delta}},\quad D_0=\alpha e^{1-\alpha}.
```

令 $`Tf(x)=\sum_{n\ge1} f(nx)/n!`$，$`M_k=\sum_{n\ge1}n^k/n!`$。若实函数 $`h`$ 在 $`J`$ 的邻域光滑且

```math
D_J(h)=\limsup_{k\to\infty}
\left(\frac{\sup_J|h^{(k)}|}{k! M_k}\right)^{1/k}\le D_0,
\tag{1}
```

则有实轴实值的 $`\varphi`$，在 $`|\operatorname{Im}z|<1`$ 内全纯、在每条更窄闭子带上有界、上下两线都是自然边界，并且 $`T\varphi=h`$ 于整个 $`I`$。这里只保证开带内每条较窄闭子带分别有界，不要求整个开带上一致有界。

取

```math
a^2=\frac{e^{-A}-e^{-B}}{2(B-A)},\quad a>0,\qquad
c=aA+a+\frac{e^{-A}}{2a}=aB+a+\frac{e^{-B}}{2a},\qquad
p(a)=a\log(2a)-a .
```

两条代数关系在下文反复使用：

```math
ay+\sqrt{2/D_0}\,e^{-y/2}\ge c\quad(y\in\mathbb R),\qquad
ay+a+\frac{e^{-y}}{2a}\le c\quad(A\le y\le B).
\tag{2}
```

第一条左边是严格凸函数，在 $`y_*=A+\alpha-1`$ 取最小值 $`ay_*+2a=c`$；第二条用端点相等及凸性。特别地 $`c-aB>0`$。

以下简记 $`s(t)=\sqrt{|t|\log(e+|t|)}`$。它在正轴上递增，$`s(t)/t`$ 递减，故 $`|s(t)-s(v)|\le s(t-v)`$。取

```math
z(t)=t-i a s(t),\qquad
|z'(t)|\le C(1+\mathbf 1_{0<|t|<1}|t|^{-1/2}),\quad t\ne0 .
```

## 2. 临界目标的频谱与路径反演

用紧支 $`4/3`$ 阶 Gevrey 窗 $`\rho`$，使其在 $`[A,B]`$ 上为 1、支于 $`\operatorname{int}(\log J)`$，令 $`H(y)=\rho(y)h(e^y)`$，延零。约定 $`\widehat H(z)=\int H(y)e^{-izy}\,dy`$。

**锐界。** 当 $`|t|\to\infty`$，对 $`0\le\lambda\le a`$ 一致有

```math
|\widehat H(t-i\lambda s(t))|
\le\exp\left[-s(t)\min_{y\in\log J}
\{\lambda y+\sqrt{2/D_0}\,e^{-y/2}\}+o(s(t))\right].
\tag{3}
```

理由如下。取有限个第 $`4/3`$ 阶小窗分片，中心 $`y_j`$，支集半径 $`\delta`$。由[倾斜校正第 3 节](tilted.md)无常数损失的链式估计，各片 $`H_j`$ 在实频轴对任意 $`d_j<\sqrt{2/D_0}e^{-(y_j+\delta)/2}`$ 满足 $`|\widehat H_j(\xi)|\le C_j e^{-d_j s(\xi)}`$。取另一窗 $`\rho_j`$ 在该片上为 1、支在两倍半径内。由固定复邻域的柯西估计与分部积分，

```math
|\widehat{\rho_j e^{-\lambda s(t)\,\cdot}}(v)|
\le C_\delta e^{-\lambda s(t)(y_j-3\delta)-c_\delta |v|^{3/4}}.
```

两者卷积，利用 $`s(t-v)\ge s(t)-s(v)`$ 得该片所需的上界。把 $`d_j`$ 取到任意靠近所示上限，再把固定片宽取得任意小，误差对 $`\lambda`$ 一致。这证明了 (3)，并非在每个频率上无控制地更换窗。

对任意有限复点质量组合 $`\mu`$（支于 $`I`$）写 $`M(\zeta)=\int x^\zeta d\mu(x)`$，幂用实对数。由 Fourier 反演并将实轴变形为 $`z(t)`$，

```math
\int h\,d\mu=\frac1{2\pi}\int_{\mathbb R}
\widehat H(z(t))M(a s(t)+it)z'(t)\,dt.
\tag{4}
```

竖边不能仅靠实轴衰减来处理。在 $`z=\pm R-i\lambda s(R)`$ 有 $`|M(iz)|\le\|\mu\|_{\rm TV}\exp(\lambda B s(R))`$。与 (3) 合并时，指数衰减系数是
$`\min_{y\in\log J}\{\lambda(y-B)+\sqrt{2/D_0}\,e^{-y/2}\}`$。这是 $`\lambda`$ 的凹函数，在 0 处严格正，在 $`a`$ 处至少为 $`c-aB>0`$，所以竖边积分趋于零。这里总变差只用于固定 $`\mu`$ 的换路，不进入最终的对偶常数。路径在 0 处的导数奇性可积。

由 (2)、(3)，存在非负非降、1-Lipschitz 函数 $`q(u)=o(u)`$ 使

```math
|\widehat H(z(t))|\le \exp[-c s(t)+q(s(t))]\,(1+|t|)^{-3}.
```

这里约定 $`\log 0=-\infty`$。例如把 $`\log|\widehat H(z(t))|+cs(t)+3\log(1+|t|)`$ 的正部在两种符号上取最大，视为 $`u=s(t)`$ 的函数 $`E(u)`$；再取 $`q(u)=\sup_{v\ge0}[E(v)-(v-u)_+]`$。局部有界和 $`E(v)=o(v)`$ 保证 $`q`$ 有限且次线性。令

```math
L=\sup_{t\in\mathbb R} e^{-c s(t)+q(s(t))}|M(a s(t)+it)|.
```

非零 $`\mu`$ 的 $`L`$ 正且达到最大值，因为 $`c-aB>0`$，而整函数 $`M`$ 不会在整条曲线上消失。由 (4) 立即得到 $`|\int h\,d\mu|\le C L`$。以后用到的是 $`q\ge0`$ 和 $`q=o(u)`$；它只由目标与区间决定。

## 3. 对偶峰在曲线上，不再需要固定宽度的分窗

记 $`\gamma=3/4`$。对任意紧支 $`4/3`$ 阶 Gevrey 窗 $`U`$，(4) 同样适用于 $`U(\log x)`$。竖边由 $`e^{-c_U R^\gamma+O(s(R))}`$ 控制。因此

```math
\left|\int U(\log x)\,d\mu\right|
\le C L\int|\widehat U(z(t))|e^{cs(t)}|z'(t)|dt .
\tag{5}
```

给 $`\exp[(\sigma+i\tau)y]`$ 乘固定窗，等于它在 $`[A,B]`$ 上的值。计算右边的 Fourier 变换时，实指数只有 $`\sigma-a s(t)`$，故其模至多
$`C\exp(C|\sigma-a s(t)|-c_1|t-\tau|^\gamma)`$。这里 $`c`$ 的符号不固定。由次可加性有 $`cs(t)\le cs(\tau)+|c|s(t-\tau)`$，所以

```math
|M(\sigma+i\tau)|\le C L
   \exp[c s(\tau)+C|\sigma-a s(\tau)|].
\tag{6}
```

乘上在固定窗上具有统一 $`4/3`$ 阶导数界的额外窗时，同样成立。积分中 $`|z'|`$ 的局部奇性对任何平移都只增加固定因子。

另有

```math
\left|\int e^{i\omega x}\,d\mu(x)\right|
\le C L e^{C s(\omega)}.
\tag{7}
```

对局部化的 $`e^{i\omega e^y}`$ 在 (5) 中分频：$`|t|\le C(1+|\omega|)`$ 直接取模，其余使用[区间校正第 2 节](interval.md)的非驻相界。此时多了全纯因子 $`e^{-a s(t)y}`$，在固定复邻域上仅付 $`e^{C s(t)}`$，仍被 $`e^{-c_1 |t|^\gamma}`$ 压住。

## 4. 大频率试探：只需对每一档固定带宽留一点余量

设 $`t`$ 是 $`L`$ 的最大点，$`R=|t|`$，$`s=s(t)`$，$`b=R/s`$。记 $`\mathcal H_d`$ 为[倾斜校正第 7 节](tilted.md)的 Hilbert 空间，其密度为 $`d e^{-2d|\xi|}`$。写 $`\kappa=e^{-B}/(2a)>0`$。

**试探引理。** 对每个固定 $`0<\eta<1/4`$，存在 $`R_\eta`$，只要 $`R\ge R_\eta`$ 就有带限函数 $`f`$，满足

```math
\begin{aligned}
|\int Tf\,d\mu|&\ge L\exp[(p(a)+c-\kappa\eta/4)s],\\
\|f\|_{\mathcal H_{1-\eta}}&\le
 \exp[(p(a)+c-3\kappa\eta/4)s],\\
\operatorname{supp}\widehat f&\subset[-C_0s,C_0s].
\end{aligned}\tag{8}
```

最后的 $`C_0`$ 不依赖 $`\eta`$ 或 $`\mu`$。下面逐项说明对[严格版第 4、5 节](tilted.md)的改动。

1. 在 $`\zeta_0=as+it`$ **直接**有 $`\log|M(\zeta_0)/L|=cs-q(s)=cs-o(s)`$。在半径 $`\epsilon s`$ 的圆盘，由 (6) 上界为 $`[c+O(\epsilon)+o(1)]s`$。令 $`G(\zeta)=\sum(n/b)^\zeta/n!`$，严格版的最大项估计与三角窗不变：圆盘上 $`\log|G|\le[p(a)+O(\epsilon)+o(1)]s`$，离中心不超过 $`\epsilon s/16`$ 的某点有 $`\log|G|\ge[p(a)-o(1)]s`$。利用嵌套圆盘上对数的次调和面积均值，取同一 $`\zeta`$ 使

```math
 |M(\zeta)G(\zeta)|\ge L e^{[p(a)+c-O(\epsilon)-o(1)]s}.
```

这里的 $`\epsilon`$ 可任意小，但每一档内固定。$`q`$ 的次线性保证所付损失最终也能任意小。

2. 用宽度参数 $`\theta>0`$ 作空间截断，试探 $`H(v)=\chi(v)v^\zeta`$，取 $`\chi=1`$ 于 $`[\log(2a)+A-2\theta,\log(2a)+B+2\theta]`$ 对应的正 $`v`$ 区间，支集两端各再扩 $`\theta`$（均在对数坐标）。若 $`|\log((n/b)/(2a))|>\theta`$，相应权重的总和比最大指数严格低 $`\kappa_\theta s`$，其中 $`\kappa_\theta>0`$，前提是 $`\epsilon`$ 足够小。这是 $`a\log u-u/2`$ 的唯一峰值及阶乘尾估计。用 (6) 带附加窗 $`1-\chi((n/b)e^y)`$ 的版本，截断损失不超过

```math
 C_\theta L \exp[(p(a)+c-\kappa_\theta+O(\epsilon)+o(1))s].
```

3. 如严格版第 5 节，将 $`\chi`$ 细分成 $`v^+/v^-\le e^\theta`$ 的小片，分别在频率 $`(1+\theta)R/v^-`$ 后开始截断，至 $`(1+2\theta)R/v^-`$ 为零，再把自变量除以 $`b`$。这些 $`v^-`$ 都不小于 $`2a e^{A-3\theta}`$，取 $`\theta<1/8`$ 可统一选 $`C_0`$。相位 $`v-(\operatorname{Im}\zeta/\xi)\log v`$ 的换元导数在被截的频率区域离开零，故 Fourier 尾为 $`C_\theta e^{C_\theta s-c_\theta|\xi|^\gamma}`$。对有界 $`n/b`$ 用 (7)，对很大的 $`n/b`$ 用低通卷积核的空间衰减，再对对数频率高于 $`C_\theta Rn/b`$ 的部分用非驻相界。与严格版式 (12) 唯一差异是 (5) 的移路：对低频多出 $`e^{C s(t')}`$，高频也多出同样因子，其中 $`t'`$ 是积分频率；在 $`|t'|\le C_\theta Rn/b`$ 时它被空间衰减 $`e^{-c_\theta(Rn/b)^\gamma}`$ 吸收，在高频被 $`e^{-c_\theta|t'|^\gamma}`$ 吸收。低频使用实轴上 $`e^{-a s(t')y}`$ 的模界，高频把它作为解析振幅。故总配对误差仍至多 $`C_\theta L e^{-c'_\theta R^\gamma}`$。

4. 对生成的 $`f`$，严格版式 (10) 的带限 Hilbert 范数估计给

```math
\log\|f\|_{\mathcal H_d}
\le\left[p(a)+\max_{y=A,B}\left(ay+a+\frac{d e^{-y}}{2a}\right)
+O(\theta+\epsilon)+o(1)\right]s .
```

对 $`d=1-\eta`$，其中的最大值至多 $`c-\kappa\eta`$。先取 $`\theta`$ 足够小，再取 $`\epsilon`$ 足够小，使主指数误差小于 $`\kappa\eta/8`$，且空间截断的损失仍有严格间隔。最后令 $`R`$ 足够大，得到 (8)。不要求 $`R_\eta`$ 对 $`\eta\downarrow0`$ 有统一上界。

## 5. 把不同档的余量装进同一个空间

取一列 $`\eta_j\downarrow0`$，$`0<\eta_j<1/4`$。依 (8) 选严格递增至无穷的 $`R_j\ge R_{\eta_j}`$。定义非增阶梯函数 $`\delta(v)`$：当

```math
 C_0 s(R_j)<v\le C_0s(R_{j+1})
```

时取 $`\eta_j`$，第一段 $`0\le v\le C_0s(R_1)`$ 取 $`\eta_1`$。固定这个定义后，令

```math
w(\xi)=e^{-2(1-\delta(|\xi|))|\xi|},\quad
\mathcal H_w=
\left\{F(z)=\int e^{i\xi z} V(\xi)w(\xi)\,d\xi:
\|F\|_w^2=\int |V(\xi)|^2 w(\xi)d\xi<\infty\right\}.
```

因为 $`\delta(v)\to0`$，对每个 $`d<1`$ 都有 $`\int e^{2d|\xi|}w(\xi)d\xi<\infty`$。因此该空间的每个函数在整个开带全纯、在每条更窄的闭带上有界。权重可以依赖目标 $`h`$，但从这里开始**不再依赖采样点、频率峰或测度**。

当 $`R_j\le R<R_{j+1}`$ 时，(8) 的频谱支集上 $`\delta\ge\eta_j`$，从而 $`w(\xi)\ge(1-\eta_j)e^{-2(1-\eta_j)|\xi|}`$。按 Fourier 逆变换公式，

```math
\|f\|_w^2=(2\pi)^{-2}\int|\widehat f(\xi)|^2/w(\xi)\,d\xi
\le\|f\|_{\mathcal H_{1-\eta_j}}^2.
```

故 $`E_w(\mu)=\sup_{\|F\|_w\le1}|\int TF\,d\mu|\ge L`$ 对所有最大频率不小于 $`R_1`$ 的 $`\mu`$ 成立。这一步用的是同一个测试球，而不是对每个频率各选一个解。

## 6. 低频、精确解和自然边界

若 $`L\le C E_w`$ 不成立，取 $`L_j=1`$、$`E_w(\mu_j)\to0`$。由高频部分，其最大点 $`t_j`$ 有界。由 (6) 取子列，使 $`M_j`$ 局部一致收敛至整函数 $`M_*`$，且 $`t_j\to t_*`$。极限在 $`a s(t_*)+it_*`$ 处模为 $`e^{cs(t_*)-q(s(t_*))}>0`$。

每个固定的高斯 $`F_v(z)=e^{-v z^2}`$（$`v>0`$）属于 $`\mathcal H_w`$，故 $`\int T F_v\,d\mu_j\to0`$。在 $`\log I`$ 的固定小复邻域内，$`\operatorname{Re} e^{2y}\ge c_1>0`$，高斯和的模至多 $`(e-1)e^{-c_1 v}`$。乘固定窗后，(5) 中的 Fourier 变换模至多 $`C e^{-c_1 v+C s(t)-c_2|t|^\gamma}`$。据此得到对 $`j`$ 一致的配对界 $`C'e^{-c_1 v}`$。乘 $`v^{p-1}`$ 积分并支配收敛，和[区间校正第 5 节](interval.md)一样得到

```math
0=\Gamma(p)\left(\sum_{n\ge1} n^{-2p}/n!\right)M_*(-2p)\qquad(p>0).
```

这迫使 $`M_*`$ 恒零，矛盾。因此 $`|\int h\,d\mu|\le C L\le C' E_w(\mu)`$。

现在在 $`\mathcal H_w`$ 中按[网格构造](construction.md)的第 3 节求解，把其中 $`K(z,x)`$ 换成 $`\int e^{i\xi(z-x)}w(\xi)d\xi`$（$`x`$ 实）。有界取值、实对称性、由高斯测试给出的严格正定性均保留。由上面的配对估计，嵌套网格最小范数解的范数一致有界；由正交投影恒等式在 $`\mathcal H_w`$ 中收敛。极限 $`F`$ 在实轴实值，且 $`TF=h`$ 于 $`I`$。

**自然边界另补，不能假定 $`F`$ 穿得过边界。** 取[第二轮](interval.md)的实值核 $`\varphi_{\rm flat}`$，它在两边都是自然边界，且 $`T\varphi_{\rm flat}=0`$ 于 $`I`$。考虑 $`F+t\varphi_{\rm flat}`$，$`t\in\mathbb R`$。在两条边界上取实部为有理数的点。在每个这样的点，至多一个 $`t`$ 能使和穿过该点延拓，否则相减会使 $`\varphi_{\rm flat}`$ 可延拓。排除可数个 $`t`$ 后，稠密的边界点都不能穿过，任何其他点若可穿过也会覆盖其中一点。于是得到满足全部要求的 $`\varphi`$。证毕。

**范围。** 这个等号结论不要求求出数值最稳定的核；也不涉及只给出 $`I`$ 上的导数界、却没有稍大区间 $`J`$ 的端点延拓问题。变权空间的构造不能用于声称原来的固定半宽 1 的有界全纯球仍可解等号情形。
