# 用高斯窗和两条不同的积分路证明竖线不能穿过

[高阶导数的另一证](vertical_boundary.md) · [端点变换](jet_extension.md)

**若能跨过直线，整个级数可以向右推；若拆成单项，频率在中心两侧的项要相对 $`z_N`$ 向两侧移。** 两次算的是同一个积分，一次指数小，一次有非零主项。

## 1　单项的两个尺度

由[竖线文 §§2–3](vertical_boundary.md)，$`B(z)=\sum_{k\ge0}(M_k b_k/k!)z^k`$ 全纯延拓到 $`\operatorname{Re}z<1`$；在 $`0<\operatorname{Re}z<1`$ 补上一个右半平面全纯项就等于 $`S(z)=\sum_{n\ge1}\Gamma(nz)/n!`$。$`z=1`$ 看正实极限即可。设某个 $`z_*=1+i\tau,\ \tau\ne0`$ 可以穿过，则 $`S`$ 也能穿过。

在右半平面取主值对数。置

```math
 F(z)=z\log z-z+1,\qquad f_n(z)=(z-1)n\log n+nF(z).
```

在右半平面中每个固定紧集上，

```math
 \frac{\Gamma(nz)}{n!}=\frac{e^{f_n(z)}}{n\sqrt z}\,c_n(z),\qquad
 c_n(z)=1+o(1)                                                      \tag{1}
```

一致成立，$`c_n`$ 全纯且一致有界。直接把 Gamma 积分射线转到 $`\arg z`$，代入 $`v=nzu`$，得

```math
 \Gamma(nz)=(nz)^{nz}e^{-nz}\int_0^\infty e^{-nz(u-1-\log u)}\,du/u.
```

取 $`q=\log u`$，相位 $`e^q-1-q`$ 在 0 附近为 $`q^2/2+O(|q|^3)`$，远处至少线性增长。用 $`\sqrt n\,q`$ 换元和实高斯支配，积分为 $`(1+o(1))\sqrt{2\pi/(nz)}`$。复高斯积分由正实参数恒等延拓。对分母用 $`n!=n\Gamma(n)`$ 即得 (1)。

$`\operatorname{Re} F(1+it)=\log(1+t^2)/2-t\arctan t<0`$ 对 $`t\ne0`$ 成立（从 0 积分 $`-\arctan t`$）。所以 $`S`$ 在靠近 $`z_*`$ 的左闭半邻域绝对一致收敛。

## 2　对准整数格

令 $`N`$ 为大正整数，$`L=\log N`$，$`T=NL`$。选整数 $`k`$ 使 $`2\pi k`$ 离 $`\operatorname{Im}((z_*-1)(L+1)+F(z_*))`$ 最近，令

```math
 (z_N-1)(L+1)+F(z_N)=2\pi i k.                                     \tag{2}
```

右边重排为 $`z_N=1+(2\pi i k-F(z_N))/(L+1)`$，在 $`z_*`$ 周围半径 $`C/L`$ 的闭圆盘内自映且压缩，故有解。写 $`z_N=1+\delta_N+i\tau_N`$，由实部知 $`0<\delta_N=O(1/L)`$，且 $`\tau_N\to\tau`$。

取固定小 $`h>0`$，下文边长至多 $`4h`$ 的小矩形都放在 $`S`$ 的假定延拓邻域和 $`\operatorname{Re}F<0`$ 的范围内。沿 $`z=1+i(\tau_N+y),\ -h\le y\le h`$ 向上取

```math
 I_N=\int S(z)\exp\{T(z-z_N)^2-f_N(z)\}\,dz/i .
```

把整条路右移到 $`\operatorname{Re}z=1+\eta`$，$`0<\eta<\min(h/4,1/4)`$。令 $`X=\operatorname{Re}z-1`$。除去 $`O(N)`$，实指数为 $`T((X-\delta_N)^2-y^2-X)`$。在右边和上下连接段都 $`\le-cT`$，故

```math
 I_N=O(e^{-c' T}).                                                  \tag{3}
```

## 3　逐项反向移路

在原竖段上可逐项积分。取 $`0<\kappa<\min(h/4,1/8)`$，令 $`j=n-N`$，$`u=j/N`$。将第 $`n`$ 项移到

```math
 z=z_N+x_n+iy,\qquad x_n=-\kappa\min(u,1),\quad -h\le y\le h .
```

所以 $`n<N`$ 向右，$`n>2N`$ 一律向左。积分实指数来自

```math
 E_n(z)=T(z-z_N)^2+f_n(z)-f_N(z).
```

**连接段总和指数小。** 在上下两边，$`x=\operatorname{Re}(z-z_N)`$ 从 $`-\delta_N`$ 走到 $`x_n`$。当 $`n\le2N`$，

```math
 \operatorname{Re}E_n(z)=T\big(x^2-h^2+ux\big)+O(N),
```

因为 $`n\log n-N\log N=jL+n\log(n/N)`$。$`ux\le\delta_N`$，故总贡献 $`O(e^{-cT})`$，常数 $`c>0`$ 以后可变。$`n>2N`$ 时整条连接段上 $`\operatorname{Re}z\le1`$，$`\operatorname{Re}F\le-c_0<0`$；因此 $`f_n-f_N`$ 的实部至多 $`-c_0(n-N)`$，高斯本身又有 $`-cT`$，可求和。该尾在新竖段上也可忽略：$`\operatorname{Re}z-1\le-\kappa/2`$，故实指数至多 $`\kappa^2 T-(\kappa/2)jL`$。

**留下的整段有同一个高斯上界。** 对 $`1\le n\le2N`$，置 $`Z=z-z_N`$，$`g(u)=(1+u)\log(1+u)-u`$，在 $`[-1,1]`$ 有 $`0\le g(u)\le C u^2`$，左端按连续性定义。由 (2)，

```math
 E_n(z)-2\pi i k j
 =T Z^2+j L Z+j[Z+F(z)-F(z_N)]+(z-1)N g(u).                         \tag{4}
```

令 $`\xi=j\sqrt{L/N},\ v=y\sqrt T`$，故 $`\sqrt T Z=-\kappa\xi+iv`$。右边前两项的实部是 $`-\kappa(1-\kappa)\xi^2-v^2`$。余项绝对值至多

```math
 C(|j||Z|+j^2/N)\le (C'/L)(\xi^2+v^2).
```

于是模由 $`e^{-c(\xi^2+v^2)}`$ 控制；而 $`2\pi i k j`$ 在指数中完全消失，**整数格上的相位没有残留**。$`n<N/2`$ 的贡献因此也是指数小，尽管 (1) 的分母不再是 $`N`$ 的量级。

## 4　主项并没有抵消

剩下 $`N/2\le n\le2N`$。$`\xi`$ 的网格步长 $`\sqrt{L/N}\to0`$，$`dy=dv/\sqrt T`$，相乘归一后 $`T/(N\sqrt T)=\sqrt{L/N}`$。由 (1)(4) 的局部一致极限及高斯上界（先限在固定方框，再令方框增大）有

```math
 \lim_{N\to\infty} T I_N
 =\frac1{\sqrt{z_*}}\int_{\mathbb R}\int_{\mathbb R}
     e^{(-\kappa\xi+iv)^2+\xi(-\kappa\xi+iv)}\,dv\,d\xi
 =\frac{2\pi}{\sqrt{z_*}} .
```

最后一步先对 $`v`$ 做高斯 Fourier 积分，得到 $`\sqrt\pi e^{-\xi^2/4}`$，与 $`\kappa`$ 无关。极限非零，与 (3) 矛盾。故整条竖线都是自然边界。

这份证明只需要 (1) 的相对误差趋零。核心是先用 (2) 把**一阶相位**调到整圈，再按项号选反向积分路；不需要将边界处收敛的级数误判成发散。
