# 窗口输运：怎样让区间内部的高频检验全部失效

[加托研究入口](README.md) · [数学考古首页](../README.md) · [区间门槛总述](threshold.md)

[较简单的零点障碍](obstruction.md)只用了一个复指数。本篇允许它乘上一个随频率改变的三角多项式，得到更强的必要条件。核心区别：不仅消掉一个乘数，而且消掉一整个区间中的信号。**选多项式只需数维数；证明它没把想测的信号一并消掉，才需要输运论证。**

## 1　结论及记号

令

```math
(T\varphi)(x)=\sum_{n\ge1}\frac{\varphi(nx)}{n!},\qquad
M_k=\sum_{n\ge1}\frac{n^k}{n!},\qquad
D_J(h)=\limsup_{k\to\infty}
 \left(\frac{\sup_{x\in J}|h^{(k)}(x)|}{k!M_k}\right)^{1/k}.
```

称核满足带条件，指它在 $`|\operatorname{Im}z|<1`$ 上全纯，在每条更窄的闭子带上有界。暂不要求自然边界，因此不可实现结论也适用于加托的原条件。

令

```math
 I=[e^\ell,e^r],\qquad \Delta=r-\ell>0,\qquad
 \alpha=\frac{\Delta}{1-e^{-\Delta}},\qquad
 d_{\rm obs}=\alpha e^{1-\alpha}.
```

**强障碍。** 对每个 $`d>d_{\rm obs}`$，存在实值光滑函数 $`h_0`$，支集在 $`I`$ 内部，$`D_{\mathbb R}(h_0)<d`$，但没有满足带条件的 $`\varphi`$ 使 $`T\varphi=h_0`$ 于 $`I`$。进一步，当 $`d_{\rm obs}<d\le1`$ 时，可造两条曲线，在每个非退化闭区间上的 $`D`$ 都恰为 $`d`$，但一条可按加托条件在 $`I`$ 上实现，另一条不能。本文只证明障碍；[严格不等式的充分性](tilted.md)和[等号情形](endpoint.md)另证。

为避免和算子 $`T`$ 混淆，用 $`t\to+\infty`$ 表示大频率。设

```math
 s=\sqrt{t\log t},\qquad b=t/s,\qquad N=t^{4/5},\qquad
 p=4/3,\qquad \gamma=1/p=3/4 .
```

特别地 $`N=o(t)`$，$`N^\gamma/s\to\infty`$，$`b\log b/s\to1/2`$。文中用的窗均为固定紧支光滑函数，导数界 $`C^{k+1}(k!)^p`$，其 Fourier 变换由分部积分满足 $`C e^{-c|\xi|^\gamma}`$。见[区间校正第 2 节](interval.md)的显式构造。除非另说，所有小参数均先固定再让 $`t\to\infty`$。

## 2　需要消掉的窗口和算子

选择倾角

```math
 a=\sqrt{\frac{e^{-\ell}-e^{-r}}{2\Delta}},\qquad
 w_A=\log(2A),\qquad Q(A)=A\log(2A)-A\quad(A>0).
```

对紧支函数 $`U`$ 定义

```math
 (\mathcal B_A U)(v)=\sum_{n\ge1}\frac{(n/b)^{A s+it}}{n!}U(v-\log(n/b)).
```

指数模的包络为

```math
 q_A(w)=Aw-e^w/2,\qquad
 \max_w q_A(w)=Q(A),\qquad \operatorname*{argmax}_w q_A(w)=w_A.
```

以后反复使用两条估计。若 $`\lambda=o(s)`$ 为实数，$`\nu_n=\log(n/b)`$，则

```math
 \sum_n\frac{e^{(A s+\lambda)\nu_n}}{n!}=\exp\{s Q(A)+o(s)\},
\qquad
 \sum_{|\nu_n-w_A|\ge\rho}\frac{e^{(A s+\lambda)\nu_n}}{n!}
 \le\exp\{s[Q(A)-c_\rho]+o(s)\}
 \tag{1}
```

对任何固定 $`\rho>0`$ 成立。$`A`$ 在正紧区间内时 $`c_\rho>0`$ 可统一。证明：在有界 $`\nu_n`$ 区间内，单项对数除以 $`s`$ 一致为 $`q_A(\nu_n)+o(1)`$，项数 $`O(b)`$，且可取 $`n`$ 为最接近 $`2Ab`$ 的整数。$`\nu_n<-V`$ 用 $`(e-1)e^{-(A s+\lambda)V}`$；$`\nu_n>V`$ 第一项的指数率为 $`q_A(V)`$，后继项比不超过 $`\exp((A s+\lambda)/(be^V))/(be^V)=o(1)`$，只须先取 $`V`$ 充分大。

记 $`y=\log x`$。对于支于 $`[\ell,r]`$ 的 $`U`$，

```math
 \mathcal J_t(g)=\int U(y)e^{-(as+it)y}g(e^y)\,dy .
```

若 $`g=T\varphi`$，逐项作 $`v=y+\nu_n`$，有

```math
 \mathcal J_t(T\varphi)=\int e^{-(as+it)v}\varphi(be^v)(\mathcal B_a U)(v)\,dv .
 \tag{2}
```

原积分绝对收敛。$`\mathcal B_a`$ 将质量大致向右移动 $`w_a`$（若 $`w_a<0`$ 则向左移）。要把右边压小，就要压低平移后的窗口内部。

## 3　维数法：在整个内窗上消频

给定充分小的 $`\varepsilon>0`$，取 $`0\le\chi\le1`$，支于 $`[\ell,r]`$，在 $`[\ell+\varepsilon/8,r-\varepsilon/8]`$ 上为 1。令

```math
 d_1=\Delta-\varepsilon/3,\qquad d_2=\Delta-\varepsilon,\qquad
 P(y)=\sum_{|2\pi j/d_1|\le N} c_j e^{2\pi i j y/d_1},\qquad U=\chi P .
```

再取窗 $`\eta`$，支于 $`[\ell+w_a+\varepsilon/2,r+w_a-\varepsilon/2]`$ 内部，在

```math
 J_\varepsilon=[\ell+w_a+\varepsilon,\ r+w_a-\varepsilon]
```

上恒为 1。令 $`\eta\mathcal B_a U`$ 在上述长 $`d_2`$ 的区间上作周期展开（端点附近为零）。选小常数 $`\theta>0`$，使 $`(1+\theta)d_2<d_1`$，要求所有 $`|2\pi m/d_2|\le(1+\theta)N`$ 的 Fourier 系数为零。

未知复系数数目为 $`d_1N/\pi+O(1)`$，齐次方程至多 $`(1+\theta)d_2N/\pi+O(1)`$ 个，因此有非零解。把 $`P`$ 的全实轴上确界归一到 1，则 $`|c_j|\le1`$。**因为 $`\chi=1`$ 的区间比周期 $`d_1`$ 更长，$`\|U\|_\infty=1`$ 也成立。**

余下频率 $`\xi=2\pi m/d_2`$ 与 $`P`$ 的每个频率距离至少 $`\theta|\xi|/(1+\theta)`$。$`\eta(v)\chi(v-\nu_n)`$ 的 Gevrey 界及支集长度一致。将它的 Fourier 尾界、$`O(N)`$ 个频率与 (1) 相乘，对剩余的 $`m`$ 求和，得到

```math
 \sup_{v\in J_\varepsilon}|(\mathcal B_a U)(v)|
 \le \exp[C s-c_\theta N^\gamma].
 \tag{3}
```

这里 $`c_\theta>0`$ 固定。右侧比任意 $`e^{-C' s}`$ 都小。这个估计对每一个归一化解都成立。

## 4　输运引理：解不能只挤在两端

**引理。** 固定 $`y_*\in(\ell,r)`$、足够小的 $`\rho>0`$ 使 $`[y_*-2\rho,y_*+2\rho]\subset(\ell,r)`$，以及任意 $`\kappa>0`$。若 $`\varepsilon`$ 充分小，则对充分大的 $`t`$，第 3 节的每个归一化解均满足

```math
 \max_{|y-y_*|\le\rho}|U(y)|> e^{-\kappa s}.
 \tag{4}
```

“充分小”允许依赖 $`\ell,r,a,y_*,\rho,\kappa`$。证明不是对固定 $`\varepsilon`$ 断言任意精度。

### 4.1　紧支输入的卷积输出不会全局消失

取 $`A>0`$ 固定。考虑

```math
 F(y)=e^{\lambda_0 s y}\theta_0(y)U(y),\qquad S=\|F\|_\infty\ge e^{-C s},
```

其中 $`\lambda_0`$ 是固定实数，$`\theta_0`$ 是固定 Gevrey 分片，在 $`[\ell,r]`$ 外的值无关。存在复数 $`\xi`$，$`|\operatorname{Im}\xi|=o(s)`$，使

```math
 \left|\int e^{-i\xi v}(\mathcal B_A F)(v)\,dv\right|
 \ge S\exp[s Q(A)-o(s)] .
 \tag{5}
```

先说明如何找到 $`F`$ 的大 Fourier 值。$`F`$ 是带宽 $`N`$ 的多项式乘以 $`e^{\lambda_0s y}\theta_0\chi`$，后者由固定复邻域的柯西估计与窗的导数界得 Fourier 衰减 $`\exp[O(s)-c|\xi|^\gamma]`$。因此实频率 $`|\xi|>2N`$ 的 $`\widehat F`$ 积分模之和至多 $`\exp[O(s)-c'N^\gamma]=o(S)`$。由反演，有实 $`\xi_0`$ 使 $`|\widehat F(\xi_0)|\ge S e^{-o(s)}`$。

再令

```math
 G(\xi)=\sum_n\frac{(n/b)^{A s+i(t-\xi)}}{n!},\qquad
 W=s/\sqrt{\log t}.
```

(5) 的左侧就是 $`|\widehat F(\xi)G(\xi)|`$，对复频率也成立，因为紧支及阶乘尾允许绝对换序。在 $`|\xi-\xi_0|\le 4W`$ 内，

```math
 |\widehat F(\xi)|\le S e^{o(s)},\qquad |G(\xi)|\le e^{s Q(A)+o(s)}.
```

第一式用紧支，第二式用 (1)。为避开 $`G`$ 的零点，取 $`n_0`$ 最大化 $`(n/b)^{A s}/n!`$，则 $`n_0\sim2Ab`$，该项模为 $`e^{sQ(A)+o(s)}`$。沿 $`\xi=\xi_0+u`$ 对 $`e^{iu\nu_{n_0}}G(\xi_0+u)`$ 作支于 $`[-W,W]`$、质量为 1 的三角平均。第 $`n_0`$ 项不变。对 $`n\ne n_0,\ n\le2n_0`$，相对余项总模至多

```math
 C(n_0/W)^2\sum_{j\ge1}j^{-2}=o(1),
```

因为 $`|\log(n/n_0)|\ge|n-n_0|/(2n_0)`$，三角平均的 Fourier 因子至多 $`C/(W|\log(n/n_0)|)^2`$。其余尾部由 (1) 有固定指数亏损。因此在某个实 $`\xi_1`$、$`|\xi_1-\xi_0|\le W`$，$`|G(\xi_1)|\ge e^{sQ(A)-o(s)}`$。

最后对 $`\log|\widehat F/S|`$ 在以 $`\xi_0`$ 为中心、半径 $`4W`$ 的圆盘上用次调和面积均值，其负部的平均值是 $`o(s)`$。对 $`\log|G e^{-sQ(A)}|`$ 在以 $`\xi_1`$ 为中心、半径 $`W`$ 的小圆盘也一样。小盘包含在大盘内，面积比固定，故小盘上两种负部之和的平均值仍为 $`o(s)`$。取同一点得 (5)。这一步只用 $`b=o(W)`$、$`W=o(s)`$，不要求乘子没有零点。

### 4.2　改变倾角，迫使信号从左端或右端进入内窗

反设 (4) 不成立。取 $`4/3`$ 阶 Gevrey 分片 $`\theta_L,\theta_R`$，各在 $`[0,1]`$ 中取值，在 $`[\ell,r]`$ 上满足 $`\theta_L+\theta_R=1`$。在该区间内，$`\theta_L`$ 在 $`y\le y_*-\rho/2`$ 为 1、$`y\ge y_*+\rho/2`$ 为 0。$`U`$ 的模在 $`[y_*-\rho,y_*+\rho]`$ 外达到 1。先设达到点在左侧。取很小的固定 $`\lambda_0>0`$，令

```math
 A=a+\lambda_0,\quad F_L=e^{\lambda_0s y}\theta_L U,\quad
 F_R=e^{\lambda_0s y}\theta_R U,\quad S=\|F_L\|_\infty .
```

此时 $`S\ge e^{\lambda_0 s\ell}`$，且

```math
 \|F_R\|_\infty\le S e^{\lambda_0\Delta s},\qquad
 |F_L(y)|\le S e^{-(\kappa-\lambda_0\Delta)s}
 \quad (y\ge y_*-\rho).
 \tag{6}
```

等式

```math
 \mathcal B_A(F_L+F_R)(v)=e^{\lambda_0 s v}\mathcal B_a U(v)
 \tag{7}
```

是改变倾角的原因。它移动主要位移 $`w_A`$，同时保留内窗上 (3) 的超指数小量。

具体选参如下。对 $`A\in[a/2,3a/2]`$ 先由 (1) 取 $`c_{\rho/4}`$。选 $`\lambda_0`$ 使

```math
 A\in[a/2,3a/2],\qquad
 \lambda_0\Delta<\tfrac12\min(\kappa,c_{\rho/4}),\qquad
 0<w_A-w_a<\rho/8.
```

再取 $`\varepsilon<(w_A-w_a)/4`$，并固定 $`0<\eta_1<\min((w_A-w_a)/4,\rho/8)`$。定义

```math
 V=[\ell+w_A-\eta_1,\ y_*-\rho+w_A+\eta_1]\subset J_\varepsilon .
```

对 (5) 取得的 $`\xi`$，记 $`\lambda=\operatorname{Im}\xi=o(s)`$。分两段估计其左侧：

- **在 $`V`$ 外。** 若输入 $`y\le y_*-\rho`$ 且 $`|\nu_n-w_A|<\eta_1`$，则 $`v=y+\nu_n`$ 必在 $`V`$。故 $`V`$ 外的贡献要么由 (6) 指数压小，要么由 (1) 的 $`c_{\eta_1}`$ 压小。严格地，逐项换回 $`y`$，绝对积分的额外权为 $`e^{\lambda y} e^{\lambda\nu_n}`$；前者在 $`[\ell,r]`$ 上为 $`e^{o(s)}`$，后者已经包含在 (1) 中。因此对某个 $`c'>0`$，总量至多 $`S\exp[s(Q(A)-c')+o(s)]`$。
- **在 $`V`$ 内。** 由 (3)、(7)，$`F_L`$ 与 $`F_R`$ 的输出之和超指数小。$`F_R`$ 只在 $`y\ge y_*-\rho/2`$ 可能非零；若 $`v\in V`$，则 $`\nu_n=v-y\le w_A-\rho/4`$。所以 $`F_R`$ 的绝对积分至多 $`S\exp[s(Q(A)-c_{\rho/4}+\lambda_0\Delta)+o(s)]`$，仍有严格亏损。同样的估计加上超指数小项即控制 $`F_L`$。

两段与 (5) 矛盾。若达到点在右侧，则取 $`\lambda_0<0`$，交换左右，所有小参数条件用 $`|\lambda_0|`$ 和 $`|w_A-w_a|`$，取

```math
 V=[y_*+\rho+w_A-\eta_1,\ r+w_A+\eta_1]\subset J_\varepsilon .
```

此时 $`S=\|F_R\|_\infty\ge e^{\lambda_0sr}`$，另一侧的贡献在 $`V`$ 内须满足 $`\nu_n\ge w_A+\rho/4`$。余下估计相同。预先对两种符号分别选倾角，再取两者允许的 $`\varepsilon`$ 的较小上界，便得 (4)。

## 5　可实现曲线在该窗口的上界

记

```math
 K=a\ell+a+\frac{e^{-\ell}}{2a}
  =ar+a+\frac{e^{-r}}{2a}.
```

定义 $`H(v)=Q(a)-av-e^{-v}`$。它在 $`v=-\log a`$ 取唯一最大值，而这一点严格落在 $`\ell+w_a`$ 与 $`r+w_a`$ 之间，因为 $`2a^2`$ 是 $`e^{-y}`$ 在 $`[\ell,r]`$ 上的平均值。两端 $`H`$ 都等于 $`-K`$。

对任一固定满足带条件的 $`\varphi`$，式 (2) 的检验满足

```math
 \limsup_{t\to\infty}\frac{\log|\mathcal J_t(T\varphi)|}{s}
 \ \le\
 \sup_{v\notin(\ell+w_a+2\varepsilon,\ r+w_a-2\varepsilon)}
 H(v)=-K+o_{\varepsilon\downarrow0}(1).
 \tag{8}
```

这里左侧可沿任何选取第 3 节归一化解的频率子列取极限。详细证明如下。

选一个支于 $`J_\varepsilon`$、在其内缩 $`\varepsilon`$ 后恒为 1 的固定窗。在此窗内直接用 (3)，其余因子至多 $`e^{O(s)}`$，可忽略。对余下部分先限制在任意固定紧 $`v`$ 区域，用上述窗的补乘以 Gevrey 分片。展开 $`P`$ 的每个频率 $`\omega=2\pi j/d_1`$，则 $`\mathcal B_a U`$ 是 $`O(N)`$ 项之和，每项为 $`c_j e^{i\omega v}`$ 乘

```math
 B_\omega(v)=\sum_{n\ge1}\frac{e^{(as+i(t-\omega))\nu_n}}{n!}\chi(v-\nu_n).
```

由 (1)，乘上任一固定分片后的 $`j'`$ 阶导数模至多

```math
 C^{j'+1}(j'!)^p e^{sQ(a)+o(s)}
```

且与 $`\omega`$ 无关。**不直接对高速振荡的 $`P`$ 求高阶导数。**

在一小片 $`[v_1,v_2]`$ 上选半径 $`\delta=(1-\eta_2)e^{-v_2}/b`$，$`0<\eta_2<1`$ 固定。因 $`be^{v_2+\delta}\delta\le1-\eta_2/2`$ 最终成立，$`e^{-asv}\varphi(be^v)`$ 的 $`k`$ 阶导数模至多
$`C_{\eta_2}e^{-asv_1+o(s)} k!\delta^{-k}`$。对 $`e^{-i(t-\omega)v}`$ 分部积分 $`k=\lfloor(t-\omega)\delta\rfloor`$ 次。乘积法则的额外因子

```math
 \sum_{j'=0}^k(C\delta)^{j'}(j'!)^{p-1}
```

有界，因为 $`\delta k^{p-1}=O(s^{p-2}\log t)=o(1)`$。$`|\omega|\le N=o(t)`$，故 $`k!/[(t-\omega)\delta]^k=\exp[-s(1-\eta_2)e^{-v_2}+o(s)]`$ 一致成立。有限分片及 $`O(N)`$ 个频率的个数都只贡献 $`e^{o(s)}`$。令片宽、$`\eta_2`$ 依次趋零，得 (8) 所示上界。

无界两尾可先用平移阶跃分出。右尾 $`v\ge V_0`$ 只能有 $`n\ge b e^{V_0-r}`$，由 $`|U|\le1`$ 及实轴核有界，上指数率至多 $`-a\ell-e^{V_0-r}/2`$。左尾 $`v\le -V_0`$ 只能有 $`n\le b e^{-V_0-\ell}`$，回到 $`y`$ 坐标，对每个频率取半径 $`D_0/b`$ 的柯西圆和 $`\lfloor(t-\omega)D_0/b\rfloor`$ 次分部积分，平移阶跃的导数界不依赖 $`n`$。只要 $`D_0 e^{r-V_0-\ell}<1/2`$，上指数率至多 $`-a\ell-D_0`$。先选 $`D_0`$ 足够大，再选 $`V_0`$ 足够大，两尾均低于所需界。

## 6　造出一条增长率很小却违反检验的实曲线

对给定内点 $`y_*`$，假设

```math
 d>\frac{2e^{-y_*}}{(K-a y_*)^2}.
 \tag{9}
```

其中 $`K-a y_*>0`$，从 $`K`$ 的右端点表达式直接可见。于是可取 $`c>0`$ 使

```math
 2e^{-y_*}/c^2<d,\qquad c+a y_*<K.
```

先取 $`\rho,\kappa>0`$ 足够小，使 $`[y_*-3\rho,y_*+3\rho]\subset(\ell,r)`$，同时

```math
 2e^{-(y_*-2\rho)}/c^2<d,\qquad c+a(y_*+2\rho)+3\kappa<K .
 \tag{10}
```

再固定 $`\varepsilon`$ 足够小，使 (4) 成立，(8) 的右边严格小于 $`-c-a(y_*+2\rho)-3\kappa`$，且 $`\chi=1`$ 在 $`[y_*-2\rho,y_*+2\rho]`$ 上。

取实非负窗 $`\psi`$ 支于这段，等于 1 于 $`[y_*-3\rho/2,y_*+3\rho/2]`$。取充分大的 $`t_j`$ 满足 $`t_{j+1}\ge2t_j`$，如 $`t_j=2^{j+j_0}`$，写 $`s_j,N_j`$ 为上述对应尺度，$`P_j`$ 为第 3 节的任一归一化解。令

```math
 h_0(e^y)=\psi(y)\sum_{j\ge1}e^{-c s_j}
 \operatorname{Re}\!\left[\overline{P_j(y)}e^{it_j y}\right].
 \tag{11}
```

在非正半轴补零。$`P_j`$ 有 $`O(N_j)`$ 项，系数模不超过 1。每阶导数都绝对一致收敛。

在第 $`j`$ 个检验中取 $`U=\chi P_j`$。恰好对准频率的整组贡献是

```math
 \frac12 e^{-c s_j}\int \psi(y)e^{-as_j y}|P_j(y)|^2dy .
```

由 (4) 在 $`|y-y_*|\le\rho`$ 的某点有 $`|P_j(y)|>e^{-\kappa s_j}`$。因 $`\|P'_j\|_\infty=O(N_j^2)`$，在长至少 $`C^{-1}N_j^{-2}e^{-\kappa s_j}`$ 的邻段，$`\psi=1`$ 且 $`|P_j|\ge e^{-\kappa s_j}/2`$。故该贡献的下指数率至少为

```math
 -c-a(y_*+2\rho)-3\kappa .
```

其他各组（包括本组反向频率）展开成三角项后，频差的模至少为 $`\max(t_i,t_j)/4`$，这是因为 $`N_i=o(t_i)`$ 且选了足够大的起始频率。固定窗 $`\psi(y)e^{-as_j y}`$ 的 Fourier 衰减至多 $`\exp[O(s_j)-c_1|\xi|^\gamma]`$ 乘一常数。各组至多 $`O(N_iN_j)`$ 项，且 $`\sum_i N_i e^{-c s_i}<\infty`$，故总误差至多 $`\exp[O(s_j)-c_2 t_j^\gamma]`$。因为 $`\gamma>1/2`$，它无法抵消对准项。由 (8)、(10) 得出矛盾，故 (11) 不可实现。

**导数增长率。** 在 $`y`$ 变量里，

```math
 D_{\mathbb R}\big(y\mapsto h_0(e^y)\big)\le 2/c^2 .
```

理由是每组频率模至多 $`t_j+N_j=(1+o(1))t_j`$；对任意 $`0<\lambda<c`$ 都有 $`\sum_j N_j e^{-(c-\lambda)s_j}<\infty`$。留下这一可和因子，使用

```math
 \big(\sup_{t\ge e}t^k e^{-\lambda\sqrt{t\log t}}\big)^{1/k}
 \sim\frac{2k^2}{e^2\lambda^2\log k},
 \qquad (k! M_k)^{1/k}\sim\frac{k^2}{e^2\log k}
```

及 $`\lambda\uparrow c`$ 即得。固定窗 $`\psi`$ 不增加 $`D`$，见[区间障碍第 4 节](obstruction.md)。同节无损链式估计表明，换回 $`x`$ 变量至多乘以支集左端点的倒数 $`e^{-(y_*-2\rho)}`$。由 (10) 得 $`D_{\mathbb R}(h_0)<d`$。

## 7　优化与同尺度对照

最小化 (9) 的右边。对数导数是 $`-1+2a/(K-ay)`$，严格递增，唯一零点为

```math
 y_*=\frac K a-2=\ell+\alpha-1,\qquad
 \alpha=\frac{e^{-\ell}}{2a^2}=\frac{\Delta}{1-e^{-\Delta}} .
```

由 $`1<\alpha<1+\Delta`$ 可知它确在内部。此时最小值等于

```math
 \frac{e^{-y_*}}{2a^2}=\alpha e^{1-\alpha}=d_{\rm obs}.
```

因此每个 $`d>d_{\rm obs}`$ 都能按上节构造。$`\Delta\downarrow0`$ 时 $`d_{\rm obs}=1-\Delta^2/8+O(\Delta^4)`$；$`\Delta\to\infty`$ 时 $`d_{\rm obs}\sim e\Delta e^{-\Delta}`$。

**例子。** 取 $`I=[1/4,4]`$，$`d=1/2`$。此时

```math
 a=\sqrt{\frac{15}{32\log 2}}\approx0.82235230,\qquad
 K= a(1-\log4)+2/a\approx2.11437763,\qquad
 d_{\rm obs}\approx0.41765147.
```

不必取精确极小点，直接取 $`y_*=\log2,\ c=3/2,\ \rho=\kappa=1/200`$。这时 (10) 左侧两个量依次为 $`4e^{1/100}/9<0.449`$ 与 $`1.515+a(\log2+0.01)<2.094<K`$，对应的坏目标只在 $`[2e^{-0.01},2e^{0.01}]`$ 内可能非零。以上严格间隔例如用 $`0.6931<\log2<0.6932`$ 及 $`e^{0.01}<1.0101`$ 即可核对。窗口参数 $`\varepsilon`$ 随后按第 4、5 节充分取小；这是严格的存在构造，不是固定有限网格的数值检验。

**同一尺度，完全相反的可达性。** 对 $`d_{\rm obs}<d\le1`$，记

```math
 \psi(z)=\sum_{j\ge1}e^{-j!}\cos(j!z),\qquad
 \psi_d(z)=\psi(dz),\qquad h_+=T\psi_d,\qquad h_-=h_++h_0 .
```

在每个非退化闭区间 $`J`$ 上有 $`D_J(h_+)=d`$。上界出自半宽 $`1/d`$ 的带；下界可在 $`J`$ 里选 $`x`$ 使 $`dx`$ 是 $`2\pi`$ 的有理倍数，对足够大的 $`j`$ 所有 $`n`$ 都有 $`\cos(j!dnx)=1`$，取偶数阶 $`k=j!`$，如[区间障碍第 5 节](obstruction.md)直接估计。因为 $`D_{\mathbb R}(h_0)<d`$，三角不等式及其反向推论给出 $`D_J(h_-)=d`$。若使用[第一轮短窗定理](short-window.md)，由 $`h_+(x)=(T\psi)(dx)`$，这一等式甚至对逐个单点的上极限也成立。

当 $`d=1`$，$`\psi`$ 本身符合两条自然边界的要求；当 $`d<1`$，给 $`\psi_d`$ 加上[第二轮构造](interval.md)中在 $`I`$ 上输出为零的自然边界核即可保留 $`I`$ 上的 $`h_+`$。但若 $`h_-`$ 在 $`I`$ 上也能由带内核实现，减去 $`\psi_d`$ 就能实现 $`h_0`$，矛盾。这说明即便知道每个子区间的归一化导数增长率，仍看不见本证明利用的区间关联。
