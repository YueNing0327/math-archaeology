# 误差小到什么程度，四正四负才不能再降价？

[离散精确代价](derivative-signs.md) · [趋零误差的下界](right_limits.md) · [加窗尾估计](finite_modes.md) · [连续矩的旋转](double_rotation.md)

四正四负循环。每阶的相对改动不超过 $`e^{-\sqrt k}`$，可以从 $`\sqrt2`$ 降到 $`4-2\sqrt2`$。换成 $`e^{-k/\log\log k}`$，仍能降到这个数（这里及下文渐近例子只看充分大的 $`k`$）。但是改为 $`e^{-0.000001 k}`$，就**不能**降到这个数。分界不是某个十进制精度，而是误差能否按固定的指数率缩小。

## 1　陈述

沿用[右极限文](right_limits.md)，$`J(c)`$ 表示零点导数为 $`k!M_k c_k`$ 时的最低双侧局部率。设

```math
 s_k=\sum_{j=1}^p a_j e^{ik\theta_j},\quad a_j\ne0,
 \qquad L_0=\max_j\frac{2}{1+|\sin\theta_j|},
```

不同相位在模 $`2\pi`$ 意义下互异。先按实串阅读；复串可按[有限模文 §5](finite_modes.md)的同一变换下界处理。允许目标有有限前缀变化，结论不变。

**任意次指数精度。** 设正数 $`\epsilon_k\to0`$，且 $`\log(1/\epsilon_k)=o(k)`$。则

```math
 \boxed{\quad \min_{|c_k-s_k|\le\epsilon_k\ \forall k}J(c)=L_0.\quad}            \tag{1}
```

不要求 $`\epsilon_k`$ 单调。可以对任意有限前缀要求零误差。达到最低代价的那一列由**同一条**双侧光滑函数给出，可取离零实解析。实串可取实函数。统一把导数另乘 $`d^k`$ 时，所有代价乘 $`d`$。

**固定指数率。** 反过来，若 $`\limsup |c_k-s_k|^{1/k}\le\rho<1`$，且距实轴最近的角 $`\vartheta`$ 严格介于 0 与 $`\pi/2`$，必有 $`J(c)>L_0`$，且正间隔只依赖 $`\rho,\vartheta`$。当要求更严时，甚至根本不能降低代价。具体界见 §5。没有断言低于这些刚性门槛时给出的每个下界都能取到。

## 2　用一个随尺度变化的积分密度替代整数质量

下界仅需 $`c_k-s_k\to0`$，见[右极限公式](right_limits.md)：任一右极限只是原来各系数乘模为 1 的常数，不会丢失任意一根频率。难点是要在这么小的容许误差下给上界。

写 $`M_k=\sum_{n\ge1} n^k/n!`$。按[有限模文 §1](finite_modes.md)，对 $`k\ge2`$，

```math
 M_k=\sum_{\ell\in\mathbb Z}N_{k,\ell}(1),\qquad
 N_{k,\ell}(V)=\int_0^\infty\frac{x^k e^{2\pi i\ell x}V(x)}{\Gamma(1+x)}dx.
```

只留固定多项已能处理 $`e^{-A k/\log^2 k}`$ 的误差，但这个思路不能直接把截断项数换成 $`k`$ 的函数：我们要构造同一个核的全体导数。以下把截断放到**积分变量**上。

取 $`k_0`$ 足够大，$`k\ge k_0`$ 记 $`L=\log k`$，$`X=k/L`$，

```math
 \omega_k=\max(0,\log(1/\epsilon_k)),\qquad
 \delta_k=\max\{L^{-1/2},\sqrt{40\omega_k/k}\}.
```

有 $`\delta_k\to0`$ 且 $`\delta_k L\to\infty`$，可设 $`1/L\le\delta_k\le1`$。对 $`\ell\ne0`$ 定义

```math
 k_\ell=\min\{k\ge k_0:|\ell|<\delta_k\log k\},\qquad
 R_\ell=k_\ell^{1/3}.
```

故 $`\log R_\ell/|\ell|\to\infty`$，而当 $`|\ell|<\delta_k\log k`$ 时有 $`R_\ell\le k^{1/3}`$。两个性质缺一不可。

用[有限模文 §2](finite_modes.md)的解析窗，置

```math
 n_\ell=\lceil |\ell|R_\ell\rceil,\quad
 F_\ell(z)=n_\ell(z/R_\ell)^{3/2},\quad
 V_\ell(z)=e^{-F_\ell(z)}\sum_{m=0}^{n_\ell-1}\frac{F_\ell(z)^m}{m!},
 \qquad W_\ell=1-V_\ell .
```

幂取主支。在正轴上，$`V_\ell`$ 在 $`x\ll R_\ell`$ 时接近 1，在 $`x\gg R_\ell`$ 时接近 0。于是

```math
 P(z)=1+\sum_{\ell\ne0} W_\ell(z)e^{2\pi i\ell z},\qquad
 \widetilde M_k=\int_0^\infty\frac{x^k P(x)}{\Gamma(1+x)}\,dx              \tag{2}
```

随 $`x`$ 增加逐步恢复更多整数频率。正负模成对，故 $`P(x)`$ 实值；不要求它非负。

## 3　为什么密度仍可以转过四十五度

在 $`|\arg z|\le\pi/4`$ 写 $`x=|z|`$。以下估计对绝对值和成立。因 $`\operatorname{Re} F_\ell(z)\ge \cos(3\pi/8)|F_\ell(z)|>|F_\ell(z)|/4`$（$`x>0`$），有

```math
 |V_\ell(z)|\le4^{n_\ell}\exp(|F_\ell|/4-\operatorname{Re} F_\ell)\le4^{n_\ell}.
```

若 $`x\le R_\ell/100`$，则 $`|F_\ell|\le n_\ell/1000`$，改估指数级数余项：

```math
 |W_\ell(z)e^{2\pi i\ell z}|
 \le e^{2\pi|\ell|x+|F_\ell|}(e|F_\ell|/n_\ell)^{n_\ell}
 \le e^{-4 n_\ell}.
```

故这个尾可局部一致求和，在原点附近有界。其余项 $`R_\ell<100x`$ 的最大 $`|\ell|`$ 是 $`o(\log x)`$，且 $`n_\ell\le 200|\ell|x`$。由第一式和 $`|e^{2\pi i\ell z}|\le e^{2\pi|\ell|x}`$，

```math
 1+\sum_{\ell\ne0}|W_\ell(z)e^{2\pi i\ell z}|
       \le \exp[o(x\log x)]\qquad(x\to\infty).                         \tag{3}
```

在开扇形中全纯，两条边上连续（每一项远离 0 都全纯，紧集尾界不依赖小的角度加宽）。于是 (2) 可逐项积分，也可在扇形内转路。$`P`$ 可能在 0 有分支，但小弧由有界性消失。

## 4　同一个密度同时满足所有阶的精度

在 $`k\ge2`$ 时

```math
 M_k-\widetilde M_k=\sum_{\ell\ne0}N_{k,\ell}(V_\ell).
```

把右边分成两段：

* $`|\ell|\ge\delta_k L`$。由[加窗尾界式 (2)](finite_modes.md)，总模至多 $`M_k\exp(-\delta_k^2 k/10)`$。因 $`\delta_k^2 k\ge 40\omega_k`$ 且 $`\omega_k\to\infty`$，这是 $`o(\epsilon_k M_k)`$。
* $`0<|\ell|<\delta_k L`$。至多 $`2L`$ 项，$`R_\ell\le k^{1/3}`$。在 $`x\le X/4`$ 用 $`0\le V_\ell\le1`$，倒 Gamma 在正轴有界，故积分模至多 $`C (X/4)^{k+1}`$，除以 $`M_k`$ 是指数小量，因为 $`M_k^{1/k}\sim X/e`$。在 $`x\ge X/4`$，有 $`x\ge4R_\ell`$，于是

```math
 |V_\ell(x)|\le e^{-F_\ell(x)/3},\qquad
 F_\ell(x)\ge x^{3/2}/\sqrt{R_\ell}
 \ge k^{4/3}/(8L^{3/2}).
```

上界由[有限模文 §2.1](finite_modes.md)或直接放大截断级数得到。积分其余因子只给 $`N_{k,0}\sim M_k`$。合计仍为 $`o(\epsilon_k M_k)`$。

所以 $`c_k=s_k\widetilde M_k/M_k`$ 最终满足要求，有界的 $`s_k`$ 不影响小量。有限个初项可加多项式改回去。

**实现。** 对每个 $`\theta_j`$ 选 $`|\beta|\le\pi/4`$，使 $`e^{i(\theta_j+2\beta)}=i\varepsilon`$，$`\varepsilon=\pm1`$。取

```math
 f_j(x)= e^{2i\beta}\int_0^\infty
 \frac{P(u e^{i\beta})\,du}
 {\Gamma(1+u e^{i\beta})(e^{i\beta}-i\varepsilon u x)}.
```

按[双旋转 §§2–3](double_rotation.md)，对各阶导数在零点将积分旋转回来，
$`f_j^{(k)}(0)=k!\,\widetilde M_k e^{ik\theta_j}`$。增长率估计中，倒 Gamma 的主衰减是 $`-(\cos\beta)u\log u`$，(3) 只增加 $`o(u\log u)`$。因此任取 $`p<\cos\beta`$ 仍有原文的矩上界，令 $`p\uparrow\cos\beta`$，全实轴增长率不超过 $`1/\cos^2\beta=2/(1+|\sin\theta_j|)`$，离零仍解析。最后按 $`a_j`$ 线性组合，实串可取实部，得 (1)。

## 5　任意固定指数率都会留下可见的边界

设 $`\limsup|c_k-s_k|^{1/k}\le\rho<1`$，约定 $`1/0=+\infty`$。取最靠近实轴的一根频率，记其夹角为 $`\vartheta\in[0,\pi/2]`$。置

```math
 T_\rho=\sqrt{\rho^{-2}-1},\quad
 T_*=\min(\tan\vartheta,\cot\vartheta),\quad
 t=\min(T_\rho,T_*),
```

两轴情形取 $`T_*=0`$。则

```math
 \boxed{\quad J(c)\ \ge
 \frac{2}{\sqrt{1+t^2}+\sin\vartheta-t\cos\vartheta} .\quad}         \tag{4}
```

**证明。** 按[竖线文 §§1–2](vertical_boundary.md)，原串的变换为 $`\sum_j a_j B(e^{i\theta_j}z)`$，每一项都以 $`\operatorname{Re}(e^{i\theta_j}z)=1`$ 为自然边界。改动带来的变换是

```math
 \sum_{k\ge0}m_k(c_k-s_k)z^k,\qquad
 m_k=M_k b_k/k!\sim1/k,
```

它在 $`|z|<1/\rho`$ 内全纯。故对任何 $`D>J(c)`$，区域

```math
 \big\{|z|+|\operatorname{Im}z|<2/D\big\}\cap\{|z|<1/\rho\}
```

都不能越过任意一条原有直线。否则用该交集的凸性，从 0 出发略微改变越界方向，使第一次撞边只遇到一条直线；减去改动项和其余全纯项就使该项穿过自然边界。

按对称性取所考的频率角为 $`\vartheta`$。沿其直线取 $`z=e^{-i\vartheta}(1+iv)`$，$`0\le v\le T_*`$。则

```math
 |z|+|\operatorname{Im}z|=\sqrt{1+v^2}+\sin\vartheta-v\cos\vartheta.
```

这个量到 $`T_*`$ 为止严格递减（非退化时）。对 $`v<T_\rho`$，用不能穿越的结论，再令 $`D\downarrow J(c)`$，$`v\uparrow t`$ 即得 (4)。若 $`t=0`$，直接取 $`v=0`$。

**后果。** 当 $`0<\vartheta<\pi/2`$，任一 $`\rho<1`$ 都使 (4) 严格大于 $`L_0`$。当 $`\rho\le1/\sqrt{1+T_*^2}=\max(\cos\vartheta,\sin\vartheta)`$，式 (4) 已经达到未改动时的代价下界；如果容许选择不改动，则最低值恰为原价。例如四正四负，$`\rho\le 1/\sqrt2`$ 就无法省下任何代价。两轴情形原价本就等于 $`L_0`$，不出现严格间隔。

这里只对**最佳允许改动**作判断。任意给定的改动也可能把事情变得更难。对于中间的 $`\max(\cos\vartheta,\sin\vartheta)<\rho<1`$，若误差表的根极限为 $`\rho`$，后续的[扇形方法](exponential_tolerance.md)证明了 (4) 的下界确能取到，并给出了全部可达代价。根极限不存在的误差表则需另辨。
