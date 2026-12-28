# 旋转一列端点导数：一道竖线，而不是一个奇点

[端点多项式判据](endpoint_jets.md) · [双侧延拓与 Fourier–Bessel 检验](jet_extension.md)

取 $`M_k=\sum_{n\ge1}n^k/n!`$。把 $`k!M_k`$ 的第 $`k`$ 项转过 $`k\theta`$。例如 $`\theta=\pi/4`$ 时，每过一阶转八分之一圈。若只看变换从原点出发遇到的第一个奇点，会得到两侧延拓代价至少 $`2/(1+1/\sqrt2)\simeq1.172`$。实际代价是 **$`\sqrt2\simeq1.414`$**。即便只要实部 $`k!M_k\cos(k\pi/4)`$，也是这个值。

问题在于：伸缩倍数是整数。变换后的第一个奇点不是孤零零的；**整条穿过它的竖线都是自然边界**。以下用导数的离散鞍点证明此事（另见[高斯移路证明](gaussian_contour.md)），并给出分段下界及有限个旋转相加时不发生抵消的理由。这是本线数学推演，不归于原稿。

## 1　结论

沿用[端点判据 §2](endpoint_jets.md)。$`J(a)`$ 是双侧光滑函数的零点局部率 $`d(f;0)`$ 在 $`f^{(k)}(0)=a_k`$ 下的下确界。复数列允许复函数，原证用 Hahn–Banach 后不取实部即可。

取 $`d>0`$，$`a_k=k!M_k d^k e^{ik\theta}`$。记 $`0\le\vartheta\le\pi/2`$ 满足 $`\sin\vartheta=|\sin\theta|`$，则

```math
 J(a)\ \ge\ \mathcal D(d e^{i\theta}):=
 \begin{cases}
  2d\cos\vartheta,&0\le\vartheta\le\pi/4,\\[2pt]
  d/\sin\vartheta,&\pi/4\le\vartheta\le\pi/2.
 \end{cases}\tag{1}
```

对有限和 $`a_k=k!M_k\sum_{j=1}^N c_j\lambda_j^k`$，先合并相同的 $`\lambda_j`$，去掉合并后系数为零的项。下界是剩下各项 $`\mathcal D(\lambda_j)`$ 的最大值；$`\lambda=0`$ 只给常数（取 $`0^0=1`$），约定 $`\mathcal D(0)=0`$，空和代价为零。由[多项式上界](phase_rotation.md)，这些下界都恰是 $`J`$。因此只要 $`\operatorname{Re}(e^{i\gamma}a_k)`$ 不是全零，对单个旋转取此实部也不改变答案。

## 2　变换会看到什么区域

记

```math
 b_k=\int_0^\infty e^{-e^u}u^k\,du,\qquad
 \mathcal B_a(w)=\sum_{k\ge0}\frac{a_k b_k}{(k!)^2}w^k .
```

若 $`J(a)<D`$，由[延拓文 §2](jet_extension.md)，$`\mathcal B_a`$ 在以下开集全纯：

```math
 \Omega_D=\{w:|w|+|\operatorname{Im}w|<2/D\}. \tag{2}
```

原证明中有一个 $`(-1)^k`$，换 $`w\mapsto-w`$ 即可，因为
$`\max_\pm|\operatorname{Re}\sqrt{\pm i w}|^2=(|w|+|\operatorname{Im}w|)/2`$。正系数只用于该文最后的矛盾，这个全纯延拓步骤并不要求系数为实或有固定符号。

单个旋转对应 $`\mathcal B_a(w)=B(d e^{i\theta}w)`$，其中

```math
 B(z)=\sum_{k\ge0}\frac{M_k b_k}{k!}z^k
     =\int_1^\infty e^{-x}(e^{x^z}-1)\frac{dx}{x}. \tag{3}
```

对于 $`|z|<1`$，代入两个矩，令 $`x=e^u`$，绝对换序即得。积分给出 $`\operatorname{Re}z<1`$ 上的延拓，因为正实 $`x`$ 上 $`|x^z|=x^{\operatorname{Re}z}`$。下文证明**右侧直线没有一个点能穿过**。

先说明这为什么给出 (1)。对 $`\lambda\ne0`$，要求 $`\Omega_D`$ 不穿过 $`\operatorname{Re}(\lambda w)=1`$，等价于

```math
 D\ \ge\ 2\max_{|w|+|\operatorname{Im}w|\le1}\operatorname{Re}(\lambda w).
```

写 $`\lambda=d e^{i\theta}`$，由坐标反射，右端为

```math
 2d\max_{0\le x\le1}\left(x\cos\vartheta+\frac{1-x^2}{2}\sin\vartheta\right).
```

因为给定 $`|\operatorname{Re}w|=x`$ 后 $`|\operatorname{Im}w|`$ 至多 $`(1-x^2)/2`$。最大点为 $`1`$ 或 $`\cot\vartheta`$，恰给 (1)。若只有 $`z=1`$ 一个障碍，(2) 仅给出 $`2d/(1+|\sin\theta|)`$；除两轴方向外严格偏低。

**有限和为什么不会抵消。** 记

```math
 \mathcal P=\bigcap_j\{w:\operatorname{Re}(\lambda_j w)<1\}.
```

它是包含 0 的开凸集。若 $`J(a)<\max_j\mathcal D(\lambda_j)`$，在两者之间取 $`D`$，则 $`\Omega_D`$ 有点严格越出某个半平面。将此点微扰仍保持越界，并可使从 0 出发的线段避开各边界直线的有限个交点（不同 $`\lambda_j`$ 给出不同直线）。第一次撞到 $`\partial\mathcal P`$ 时，仍在 $`\Omega_D`$ 内，且仅有一条直线取等。由恒等定理，在凸集 $`\mathcal P\cap\Omega_D`$ 上 $`\mathcal B_a=\sum_j c_j B(\lambda_j w)`$。在撞点附近，除取等项外其余皆全纯，减去它们再除以相应非零系数，就使单个 $`B`$ 穿过了边界，矛盾。

## 3　把竖线问题化成高阶导数

在 $`0<\operatorname{Re}z<1`$，展开 (3) 的指数，得到

```math
 B(z)=F(z)-\int_0^1 e^{-x}(e^{x^z}-1)\frac{dx}{x},
 \qquad F(z)=\sum_{n\ge1}\frac{\Gamma(nz)}{n!}.
```

换序由 $`\int_0^\infty e^{-x}(e^{x^{\operatorname{Re}z}}-1)\,dx/x<\infty`$ 保证；减去的积分在整个右半平面全纯。$`B`$ 在 $`z=1`$ 有奇点，因为从实轴左侧趋近时 (3) 发散。以下任取 $`\tau_0\ne0`$，证明在 $`z_0=1+i\tau_0`$ 也不能延拓。

取 $`z_0`$ 的小闭圆邻域，严格在右半平面。用主支对数，令

```math
 f(z)=z\log z-z+1,\qquad
 z_\tau=1+i\tau,\qquad a(\tau)=-\operatorname{Re} f(z_\tau).
```

$`a(0)=0,\ a'(\tau)=\arctan\tau`$，故 $`a_0=a(\tau_0)>0`$。邻域取到足够小，使 $`\operatorname{Re} f<-a_0/2`$。扇形上的复 Stirling 公式一致给

```math
 \frac{\Gamma(nz)}{n!}
 =\frac{z^{-1/2}}{n}\exp\{n\log n\,(z-1)+nf(z)\}
    (1+O(n^{-1})). \tag{4}
```

对 $`\operatorname{Re}z\le1`$ 的半边，每个固定阶的导数级数都一致收敛到边界。例如对第 $`n`$ 项取半径 $`c/\log(n+1)`$，$`c`$ 足够小，(4) 仍给指数衰减，柯西估计只添常数乘 $`\log^k(n+1)`$。这里以及下文，若需可先把 $`\tau`$ 限在更小的实邻域。因而若 $`F`$ 在 $`z_0`$ 可延拓，必有统一常数 $`C`$ 使

```math
 \left|\sum_{n\ge1}\frac1{k!}
    \left(\frac{d}{dz}\right)^k\frac{\Gamma(nz)}{n!}\bigg|_{z=z_\tau}\right|
 \le C^{k+1} \tag{5}
```

对所有阶和附近所有实 $`\tau`$ 成立。

将左边括号中的和（未取模）除以 $`(\log k)^k`$，记为 $`S_k(\tau)`$。置 $`L=\log k`$，只看 $`k\ge3`$。用 $`[w^k]`$ 表示幂级数系数，则

```math
 S_k(\tau)=\sum_{n\ge1} A_{k,n}(\tau),\qquad
 A_{k,n}(\tau)=[w^k]\frac{\Gamma(n(z_\tau+w/L))}{n!}.
```

**只给各单项取柯西圆**，不假定整个 Gamma 级数在圆上收敛。将证明可选 $`\tau_k\to\tau_0`$ 使

```math
 \lim_{k\to\infty}|S_k(\tau_k)|^{1/k}=1/a_0. \tag{6}
```

这与 (5) 矛盾。关键是只需在每阶找到附近的一个频率，不必在同一 $`\tau_0`$ 控制所有阶的抵消。

### 3.1　先截掉两尾

可选固定 $`0<\delta<1/a_0<M`$，使 $`n/k\notin[\delta,M]`$ 的绝对和至多 $`e^{k(-\log a_0-1)}`$，对附近 $`\tau`$ 一致。

小端先取很大的固定 $`R`$，在 $`|w|=R`$ 上由 (4) 和 $`\log n\le L`$ 得

```math
 |A_{k,n}|\le C R^{-k}e^{Rn}\qquad(n\le\delta k,\ \delta<1).
```

有限个小 $`n`$ 的误差由常数包住。故先取 $`-\log R<-\log a_0-3`$，再取 $`R\delta<1`$ 即可。

大端取固定小 $`0<r<a_0/4`$ 和 $`|w|=rL/\log n`$，$`n>Mk,\ M>1`$。由 (4)，

```math
 |A_{k,n}|\le C e^{-a_0 n/4}\left(\frac{\log n}{rL}\right)^k .
```

因 $`k\log(\log n/L)\le k\log(n/k)/L\le n/L`$，充分大 $`k`$ 时可吸收到指数衰减的一半中。再取 $`M`$ 充分大，得所需两尾估计。

### 3.2　给每个 $`x=n/k`$ 找各自的复鞍点

令 $`h=1/L`$，$`x\in[\delta,M]`$。在 $`w`$ 靠近 $`1/x`$ 时写

```math
 \Phi(x,w;\tau,h)=i\tau x\log x+
      x\{(1+h\log x)w+f(z_\tau+h w)\}-\log w .
```

这就是 (4) 中的指数连同 $`w^{-k}`$ 除以 $`k`$ 后，再减去纯虚线性项 $`i\tau L x`$。当 $`h=0`$，

```math
 \Phi_w=x-1/w,\qquad w_*=1/x,\qquad \Phi_{ww}(x,w_*)=x^2 .
```

由隐函数定理和紧性，对充分小的 $`h`$ 有唯一靠近 $`1/x`$ 的根 $`w_*=w_*(x,\tau,h)`$，$`w_*=1/x+O(h)`$，在这组参数上实解析，任意固定阶导数一致有界。记

```math
 \Psi(x;\tau,h)=\Phi(x,w_*;\tau,h),\qquad
 q=w_*^2\Phi_{ww}(x,w_*;\tau,h)=1+O(h).
```

用圆周 $`w=w_*e^{iu}`$，$`-\pi\le u\le\pi`$ 提取第 $`k`$ 项系数。在整个参数区间中一致有

```math
 A_{k,n}(\tau)=
 \frac{\exp\{k[\Psi(x;\tau,h)+i\tau L x]\}}{k^{3/2}}
 \left[\frac{(z_\tau+h w_*)^{-1/2}}{x\sqrt{2\pi q}}+o(1)\right].
 \tag{7}
```

为核实复相位，沿圆使用 $`\log w=\log w_*+iu`$，首尾相差 $`2\pi i`$ 不影响整数阶系数。相对 $`u=0`$ 的相位差为

```math
 -q u^2/2+O(|u|^3)
```

因为一阶项严格消失。小固定邻域中实部不超过 $`-u^2/4`$；其余部分在 $`h=0`$ 的实部差恰为 $`\cos u-1`$，故 $`h`$ 足够小时有统一的严格负上界。柯西积分中的前因子是 $`(z_\tau+h w)^{-1/2}(1+O(1/k))/(2\pi kx)`$。换 $`u=v/\sqrt k`$，由高斯支配和局部一致展开得到 (7)；$`q`$ 的平方根取近 1 的支。特别地，误差是**相对于显示的指数和幂次**的一致 $`o(1)`$，不把快速变化的虚部丢掉。

## 4　把各整数项的相位锁在一起

极限相位可直接写出：

```math
 \Psi(x;\tau,0)=i\tau x\log x+x f(z_\tau)+1+\log x .
```

其实部在 $`1/a(\tau)`$ 处严格取极大，二阶导数 $`-1/x^2`$。必要时缩小 $`\tau`$ 的邻域，极大点留在 $`(\delta,M)`$ 内且与两端保持正距离。对小 $`h`$，$`\operatorname{Re}\Psi`$ 的二阶导数仍在整个紧段上一致严格负，故唯一极大点 $`x_*=x_*(\tau,h)`$ 光滑且靠近 $`1/a(\tau)`$。令

```math
 \Lambda_k(\tau)=\tau L+\operatorname{Im}\Psi_x(x_*(\tau,h);\tau,h) .
```

它的导数是 $`L+O(1)`$，因为第二项在紧集上有一致有界的一阶导数。所以必可选实 $`\tau_k=\tau_0+O(1/L)`$，使 $`\Lambda_k(\tau_k)=2\pi j_k`$，$`j_k\in\mathbb Z`$。例如取最近整数倍，在 $`\tau_0\pm4\pi/L`$ 之间用介值定理。

以下在 $`\tau_k`$ 处计算，记

```math
 \Xi_k(x)=\Psi(x;\tau_k,h)+i(\tau_k L-2\pi j_k)x,\qquad
 x_k=x_*(\tau_k,h),\qquad x_0=1/a_0 .
```

由于 $`kx=n`$ 为整数，减去 $`2\pi i j_k x`$ **不改变任何一个被加项的指数因子**。却有 $`\Xi_k'(x_k)=0`$，包括实虚两部。这是离散求和专用的一步。还有

```math
 x_k\to x_0,\qquad \operatorname{Re}\Xi_k(x_k)\to-\log a_0,\qquad
 \Xi_k''(x_k)\to -x_0^{-2}+i\tau_0/x_0=:-Q_0,\quad \operatorname{Re}Q_0>0 .
```

在 (7) 的和中令 $`v_n=(n-kx_k)/\sqrt k`$。固定有界 $`v_n`$ 时

```math
 k[\Xi_k(n/k)-\Xi_k(x_k)]=-Q_0 v_n^2/2+o(1)
```

一致成立。整个 $`[\delta,M]`$ 上，左侧实部至多 $`-c_1 v_n^2`$，其中 $`c_1>0`$ 一致，这是严格凹性给出的。故以步长 $`1/\sqrt k`$ 作高斯 Riemann 和，格点平移不影响极限。(7) 的 $`o(1)`$ 项由同一高斯支配，两尾用 §3.1。结果为

```math
 \lim_{k\to\infty} k e^{-k\Xi_k(x_k)} S_k(\tau_k)
   =\frac{z_0^{-1/2}}{x_0\sqrt{2\pi}}
     \int_{\mathbb R}e^{-Q_0 v^2/2}dv
   =\frac{z_0^{-1/2}}{x_0\sqrt{Q_0}}\ne0 .
```

这里复高斯积分从正实参数全纯延拓，平方根取正实部。于是 (6) 成立，若 $`B`$ 可延拓则 (5) 要求同一根极限为零，矛盾。这证明 $`\operatorname{Re}z=1`$ 是 (3) 的自然边界，从而 §2 的分段下界和有限和结论成立。

**端点核对。** $`\vartheta=0`$ 时为 $`2d`$，即同号障碍；$`\vartheta=\pi/2`$ 时为 $`d`$，即纯虚轴的无损情形；在 $`\vartheta=\pi/4`$ 两式同为 $`\sqrt2 d`$。本篇的竖线证明只用单个 Gamma 项的柯西圆与竖线附近的导数，不需要把未收敛的级数整体移到右半边。
