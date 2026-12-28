# 端点为什么要付两倍：单侧阶乘矩的精确延拓代价

先看 $`I=[1,2]`$。从左端向右读，取

```math
 h(1+x)=\sum_{n\ge1}\frac{1}{n!\,(1+3nx/4)},\qquad 0\le x\le1 .
```

曲线平滑、正、递减，除左端外实解析。第 $`k`$ 阶导数的最大绝对值恰是 $`(3/4)^k k!M_k`$，其中 $`M_k=\sum_{n\ge1}n^k/n!`$。故其增长率只有 $`0.75`$，小于[第三轮](threshold.md)在此区间的 $`0.942\ldots`$。但**任何平滑地接到左边去的办法，都会把左端附近的双侧增长率推到至少 $`1.5`$**。而任何合法伸缩和在整个实轴上增长率至多 1。因此不能将第三轮假设中的 $`D_J`$ 直接改成 $`D_I`$。

下面证明这个因子 2 是最坏情形下的精确值，包含等号；还给出仅用闭区间内数据的充分条件。均为本线推演，不归于原稿。

## 1　结论

写

```math
 D_E(h)=\limsup_{k\to\infty}
 \left(\frac{\sup_{x\in E}|h^{(k)}(x)|}{k!M_k}\right)^{1/k},
 \qquad
 d(h;x)=\lim_{\epsilon\downarrow0}D_{[x-\epsilon,x+\epsilon]}(h).
```

单侧光滑指各阶导数连续到端点。双侧局部率 $`d(h;x)`$ 不一定等于仅在一点取导数的 $`D_{\{x\}}(h)`$。

* 对任意实数列 $`(a_k)`$，若 $`\limsup (|a_k|/(k!M_k))^{1/k}\le d<\infty`$，有一个实函数 $`f`$ 在正轴实解析、光滑到 $`0`$，$`f^{(k)}(0)=a_k`$，且每个 $`L>0`$ 都有 $`D_{[0,L]}(f)\le2d`$。
* 对任意 $`d>0`$，取

```math
 H_d(x)=\sum_{n\ge1}\frac1{n!(1+ndx)},\qquad x\ge0 .
```

则 $`H_d^{(k)}(0)=(-d)^k k!M_k`$，每个 $`L>0`$ 都有 $`D_{[0,L]}(H_d)=d`$。任何在 0 附近双侧光滑且具有同一组端点导数的 $`F`$，都满足 $`d(F;0)\ge2d`$。

后一条的单侧性质直接逐项求导；在右半平面内级数局部一致收敛。前一条反射后可接到 $`H_d`$ 的左侧，故两倍确能达到。一般地，已有单侧函数延到另一侧时，只用把奇数阶导数变号再套用第一条。

以下用

```math
 M_k^{1/k}\sim\frac{k}{e\log k},\qquad s(t)=\sqrt{|t|\log(e+|t|)}.
```

前式可由下取 $`n=\lfloor k/\log k\rfloor`$、上用 $`n^ke^{-un}\le(k/(eu))^k`$ 和 $`\sum e^{un}/n!\le\exp(e^u)`$，取 $`u=\log k-2\log\log k`$ 得到。

## 2　为什么接到另一侧至少要付两倍

假设 $`d(F;0)<2d`$，则在 0 的某个闭邻域内增长率小于某个 $`D<2d`$。乘以支在其内部、近 0 为 1 的 $`4/3`$ 阶 Gevrey 窗，延零，仍记 $`F`$。由[乘积与分部积分](obstruction.md)有

```math
 |\widehat F(\xi)|\le C\exp[-\sqrt{2/D}\,s(\xi)] .
```

这里 Fourier 核取 $`e^{-ix\xi}`$。窗本身增长率为零；上界中的常数可通过选取严格较小的增长率并分部积分约 $`s(\xi)/\sqrt{2D}`$ 次得到。

取

```math
 b_k=\int_0^\infty e^{-e^u}u^k\,du,\qquad
 J(w)=\sum_{k\ge0}\frac{(-1)^k F^{(k)}(0)b_k}{(k!)^2}w^k .
```

有 $`b_k^{1/k}\sim\log k`$。固定 $`\epsilon>0`$，下界用 $`[(1-\epsilon)\log k,(1-\epsilon)\log k+1]`$，上界在 $`(1+\epsilon)\log k`$ 分开，后段 $`u^k\le\exp(e^u/2)`$，再让 $`\epsilon\downarrow0`$。由端点导数，$`J`$ 的系数非负，收敛半径恰为 $`1/d`$，故在正实点 $`1/d`$ 必有奇点。简证：若可穿过该点，则各阶导数从左逼近的非负级数都在此点收敛；以 $`R=1/d`$ 为中心，在 $`R+\delta`$ 处求 Taylor 级数值（$`\delta>0`$ 足够小），交换非负和，就得到原级数在半径外收敛。

另一方面，整函数

```math
 E(z)=\sum_{k\ge0}\frac{z^k}{(k!)^2}
     =\frac1{2\pi}\int_0^{2\pi}e^{2\sqrt z\cos\theta}d\theta
```

由展开指数取常数项即可验证。因而 $`|E(z)|\le e^{2|\operatorname{Re}\sqrt z|}`$。置 $`b(z)=\int_0^\infty e^{-e^u}E(zu)\,du`$，这是系数为 $`b_k/(k!)^2`$ 的整函数。对 $`w`$ 在固定紧集内，$`\xi\to\pm\infty`$ 时一致有

```math
 \log|b(-i\xi w)|\le
 \big[\sqrt2\,|\operatorname{Re}\sqrt{-i\,\operatorname{sgn}(\xi)w}|+o(1)\big] s(\xi).
```

在 $`u=(1/2+\epsilon)\log|\xi|`$ 分开，前段直接代上限，后段 $`2\sqrt{|\xi w|u}\le e^u/2`$，令 $`\epsilon\downarrow0`$ 即得。根号取哪一支无关。

故

```math
 \frac1{2\pi}\int_{\mathbb R}\widehat F(\xi)b(-i\xi w)\,d\xi
```

在 $`\max_\pm |\operatorname{Re}\sqrt{\pm i w}|<1/\sqrt D`$ 内局部一致绝对收敛，给出全纯函数。在 0 附近由 Fourier 反演逐阶求导，它就是 $`J`$。该开集包含正实线段 $`[0,2/D)`$，因为 $`|\operatorname{Re}\sqrt{\pm i w}|=\sqrt{w/2}`$ 对正实 $`w`$ 成立。这会穿过 $`1/d`$，矛盾。**两倍来自方向性**：先给每一项取绝对值再求和就会丢掉它。

## 3　反过来构造延拓，临界处仍用一个函数

先设 $`d>0`$。要在临界圆上得到可积的幂级数，允许矩的核带一个随数据选择的缓慢修正。令

```math
 K(z)=\exp[-z\log(1+z)(1-\epsilon(z))],\qquad
 \epsilon(z)=\sum_{j\ge1}\frac{2^{-j-1}}{1+z/L_j},\qquad
 m_k=\int_0^\infty u^k K(u)\,du .
```

这里 $`L_j\uparrow\infty`$，对数取主支。$`\epsilon`$ 在闭右半平面一致趋零（先截到有限项），在正轴非负递减。$`K`$ 在右半平面及原点附近全纯。在任意固定闭扇形 $`|\arg z|\le\theta<\pi/2`$ 中有

```math
 \log|K(z)|=-(\cos(\arg z)+o(1))|z|\log |z| .\tag{1}
```

可以使 $`\sum_k |a_k|/(k!d^k m_k)<\infty`$。确实，取 $`u_k=k/\log k,\ H_k=(u_k+1)\log(2+u_k)`$，则

```math
 m_k\ge u_k^k\exp[-(1-\epsilon(u_k+1))H_k]
```

来自 $`[u_k,u_k+1]`$。因此对充分大的 $`k`$，只须 $`\epsilon(u_k+1)`$ 不小于

```math
 \left[1+\frac{\log(|a_k|(k+1)^2/(k!d^k))-k\log u_k}{H_k}\right]_+ ,
```

零系数时取零。此数趋零，因为 $`H_k\sim k`$ 且 $`M_k^{1/k}\sim u_k/e`$。任意趋零的非负数列都可这样从上面控制：取递增整数 $`N_j`$，使 $`k\ge N_j`$ 时要求值至多 $`2^{-j-2}`$，再取 $`L_j\ge\max_{N_j\le k<N_{j+1}}(u_k+1)`$，第 $`j`$ 项单独就够。

现在取 $`R=1/d`$，定义

```math
 A(s)=\sum_{j\ge0} c_j s^j,\quad c_j=\frac{a_j}{j!m_j},
 \qquad f(z)=\frac1z\int_0^R K(s/z)A(s)\,ds,\quad \operatorname{Re}z>0.
```

因 $`\sum |c_j|R^j=C<\infty`$，$`f`$ 全纯，正轴实值。将 $`A`$ 在 $`s>R`$ 处延零，记作 $`\widetilde A`$，则对 $`s\ge0`$ 都有

```math
 \left|\widetilde A(s)-\sum_{j<k} c_j s^j\right|\le C(s/R)^k .
```

在 $`[0,R]`$ 内估尾项，外面估前 $`k`$ 项。单项积分 $`z^{-1}\int_0^\infty K(s/z)s^jds=m_j z^j`$，由正实轴等式和 (1) 作全纯延拓即可。

在上述固定闭扇形，任取 $`0<\eta<1`$ 有

```math
 \int_0^\infty u^k|K(u e^{-i\vartheta})|\,du
 \le C_{\theta,\eta}\, M_k [(1-\eta)\cos\vartheta]^{-k},
 \qquad |\vartheta|\le\theta . \tag{2}
```

为核实常数，用 (1) 先把被积核控制为常数倍 $`e^{-c u\log u}`$，$`c=(1-\eta/2)\cos\vartheta`$。后者的 $`k`$ 阶矩的 $`k`$ 次根上界为 $`(1+o(1))k/(ec\log k)`$，在 $`c`$ 的正紧区间上一致：用 $`u^k e^{-v u}\le(k/(ev))^k`$，取 $`v=c(\log k-2\log\log k)`$。余下积分先提出 $`e^{-u}`$，其余指数最大值 $`c e^{(v+1)/c-1}=o(k)`$。由 $`M_k`$ 渐近式即得 (2)。

对 $`f`$ 减去前 $`k`$ 项，用 $`s=|z|u`$ 及 (2)，有

```math
 \left|f(z)-\sum_{j<k}a_j z^j/j!\right|
 \le C' M_k\left(\frac{|z|^2}{R(1-\eta)\operatorname{Re}z}\right)^k .
```

固定 $`0<\rho<1`$，在 $`x>0`$ 用半径 $`\rho x`$ 的柯西圆。取 $`\theta=\arcsin\rho`$，该圆在扇形内，且 $`|z|^2/\operatorname{Re}z\le(1+\rho)x`$（圆盘包含于直径为 $`[0,(1+\rho)x]`$ 的圆盘）。先对固定 $`j`$ 用 $`k=j+1`$ 的余项作 $`j`$ 阶柯西估计，得 $`f^{(j)}(x)=a_j+O_j(x)`$，故光滑接到端点。再用 $`k`$ 项余项求 $`k`$ 阶导数，得

```math
 |f^{(k)}(x)|\le C' k!M_k
 \left(\frac{1+\rho}{\rho R(1-\eta)}\right)^k .
```

令 $`\rho\uparrow1,\eta\downarrow0`$，**函数始终同一个**，即得 $`2d`$。

### 零率情形

当 $`d=0`$，取 $`R=1`$，把 $`K`$ 中的 $`1-\epsilon(z)`$ 换为

```math
 H(z)=1+\sum_{j\ge1}z/(L_j+z).
```

取整数 $`L_{j+1}\ge2L_j`$，$`L_1\ge2`$，并使 $`k\ge L_j`$ 时 $`(|a_k|/(k!M_k))^{1/k}\le 2^{-j^2}`$。在闭右半平面，$`H(z)=1+\#\{j:L_j\le|z|\}+O(1)`$，因为两段误差分别由 $`\sum_{L_j\le|z|}L_j/|z|`$ 和 $`\sum_{L_j>|z|}|z|/L_j`$ 控制。因此 (2) 可将 $`(1-\eta)\cos\vartheta`$ 换成任意大的固定数。另一方面 $`L_j\le k<L_{j+1}`$ 时，$`0\le u\le k`$ 上 $`H(u)\le j+3`$。取 $`u=k/((j+3)\log k)`$，积分 $`[u,u+1]`$ 得 $`m_k\ge u^k e^{-2k}`$ 对充分大 $`k`$ 成立（$`j=O(\log k)`$）。故 $`|c_k|^{1/k}\le O(j+3)2^{-j^2}`$，仍绝对可和。照上构造便有 $`D_{[0,L]}(f)=0`$。

## 4　把结论接到第三轮：闭区间上的充分条件

取 $`I=[l,r]\subset(0,\infty)`$，$`l<r`$。记

```math
 A=\log l,\quad B=\log r,\quad a^2=\frac{e^{-A}-e^{-B}}{2(B-A)},\quad a>0,\quad
 c=aA+a+\frac{e^{-A}}{2a}=aB+a+\frac{e^{-B}}{2a}.
```

置

```math
 d_*(y)=\frac{2e^{-y}}{(c-ay)^2}\quad(A\le y\le B),\qquad
 d_I(h;x)=\lim_{\epsilon\downarrow0}D_{I\cap[x-\epsilon,x+\epsilon]}(h).
```

这里 $`d_*(y)`$ 即[位置判据](position_threshold.md)的 $`Q_I(e^y)`$，专指本节的局部门槛，不是[单零点文](obstruction.md)中的整段常数。对闭区间上实光滑函数 $`h`$，以下条件足以在 $`I`$ 上实现 $`T\varphi=h`$，核仍满足[第三轮](threshold.md)的全部要求：

```math
 \begin{aligned}
 d_I(h;e^y)&\le d_*(y) &&(A\le y\le B),\\
 2D_{\{e^y\}}(h)&\le d_*(y) &&(y=A,B).
 \end{aligned}\tag{3}
```

注意第二行只查端点的**一列导数**。第一行在端点检查的是趋近端点的整段。先用 §3 给两端接上外侧实解析函数。这样得到的双侧局部率在每个 $`e^y`$ 都不超过 $`d_*(y)`$，外面的每个点局部率为零。

为说明等号不丢，写 $`H(y)=h(e^y)`$ 并乘固定紧支 $`4/3`$ 阶 Gevrey 窗，在 $`[A,B]`$ 周边恒为 1。由[无常数损失的换元](obstruction.md)可知 $`d(H;y)\le 2/(c-ay)^2`$ 在 $`[A,B]`$ 上成立，外面为零。取支集所在紧区间 $`J'`$ 足够小，使 $`c-ay>0`$。对任意 $`\epsilon>0`$，用局部率的定义和紧性，取有限个充分小的开区间覆盖支集，每片 $`H_j`$ 用 $`4/3`$ 阶窗分出，中心 $`y_j`$，使实频率估计

```math
 |\widehat H_j(t)|\le C_\epsilon e^{-(c-ay_j-\epsilon)s(t)}
```

成立。确实，先在每点取满足严格放宽后导数上界的小邻域，再取有限子覆盖；可以用依次乘前面各窗补函数的办法作分片，不需控制变动窗的常数。每片再乘大一圈的窗和 $`e^{-\lambda s(t)y}`$，沿用[等号校正 §2](endpoint.md)的 Fourier 卷积估计，片宽趋零、$`\epsilon\downarrow0`$，得到

```math
 |\widehat H(t-i\lambda s(t))|
 \le\exp\left[-s(t)\min_{y\in J'}\{c-ay+\lambda y\}+o(s(t))\right],
 \qquad 0\le\lambda\le a
```

一致成立。取 $`\lambda=a`$ 给指数 $`c`$；减去竖边所需的 $`\lambda B`$ 后，$`\lambda=0,a`$ 两端下界均正，中间由凹性也正。因此[等号校正](endpoint.md)第 2 节换路及第 3–6 节全部适用，不再需要区间外原有的数据。

**只给一个数时。** 写 $`R=r/l,\ \alpha=\log R/(1-1/R),\ \beta=\alpha/R`$。则

```math
 \min_{[A,B]}d_*(y)=\alpha e^{1-\alpha}=\beta e^{1-\beta},\quad
 d_*(A)=\frac{4\alpha}{(1+\alpha)^2},\qquad
 d_*(B)=\frac{4\beta}{(1+\beta)^2}.
```

第一式见[第三轮 §4](threshold.md)，第二个等号用 $`\alpha-\beta=\log R`$。因 $`\alpha<\sqrt R`$（即 $`u<\sinh u,\ u=(\log R)/2`$），左端值大于右端值。又 $`0<\beta<1`$，

```math
 \frac{d_*(B)/2}{\min d_*}=\frac{2e^{\beta-1}}{(1+\beta)^2}\le\frac2e<1
```

（右边比值随 $`\beta`$ 递减）。故 (3) 蕴含如下统一保证：

```math
 \boxed{\quad D_I(h)\le \frac{2\beta}{(1+\beta)^2}
 \quad\Longrightarrow\quad h\text{ 可在 }I\text{ 上实现} .\quad} \tag{4}
```

若端点导数列很小，仍可直接按 (3) 使用更高的内部门槛。正向保证本身不依赖下面的传播原理；其反向锐性另见[端点传播](endpoint_propagation.md)。
