# 任意固定精度都能跨过第一模：保留有限条 Poisson 频率

[端点判据](endpoint_jets.md) · [无误差时的竖线](vertical_boundary.md) · [任意次指数版](subexponential_tolerance.md)

先看八个符号一循环：$`++++----`$。第 $`k`$ 项原来是 $`k!M_k d^k`$ 乘这个符号。即使要求相对改动不超过

```math
 \exp[-1000 k/\log^2 k]
```

（只看充分大的 $`k`$），仍然可以把双侧延拓代价从 $`1.4142\ldots\,d`$ 降到 $`1.1715\ldots\,d`$。办法是保留整数求和里第 0 模及正负各 7 模，只丢弃绝对值从 8 起的模。$`2\pi^2\cdot8^2>1000`$。所以 **$`2\pi^2`$ 是只留第 0 模时的误差尺度，不是端点代价的刚性门槛**。

## 1　结果和记号

取 $`M_k=\sum_{n\ge1}n^k/n!`$，令

```math
 \sigma_k=\sum_{j=1}^p c_j e^{ik\theta_j},\qquad
 a_k=k!M_k d^k(\sigma_k+\epsilon_k),\qquad d>0.
```

各相位模 $`2\pi`$ 互异，$`c_j\ne0`$。$`J(a)`$ 是给定全部端点导数 $`a_k`$ 的[最小双侧局部率之下确界](endpoint_jets.md)，复数列时允许复函数。对每个固定 $`A>0`$，

```math
 \boxed{\quad \min_{\epsilon}\ J(a)
   =\max_j\frac{2d}{1+|\sin\theta_j|},
 \qquad |\epsilon_k|\le e^{-A k/\log^2 k}\quad(k\ \text{充分大}).\quad}\tag{1}
```

下界只需 $`\epsilon_k=o(1)`$；上界由一条实际双侧函数实现，且当 $`\sigma_k`$ 实值时改动与实现都能取实。对有限个初项有额外要求时，可任意改回，给函数加一个多项式即可。

记

```math
 N_{k,\ell}(V)=\int_0^\infty \frac{x^k}{\Gamma(1+x)}
       e^{2\pi i\ell x}V(x)\,dx,\qquad N_{k,\ell}=N_{k,\ell}(1).
```

对 $`k\ge2`$ 有 $`M_k=\sum_{\ell\in\mathbb Z}N_{k,\ell}`$。把 $`x^k/\Gamma(1+x)`$ 在负轴延零，周期化后取零点的 Fourier 级数即可：函数及一阶导连续，二阶导分段可积，两次分部积分给绝对收敛；无穷端的衰减由 Stirling 公式可知。

## 2　加窗抬角尾界

这是也供[次指数构造](subexponential_tolerance.md)调用的部分。对 $`\ell\ne0`$，令 $`R_\ell\ge1`$ 任意，

```math
 N_\ell=\lceil|\ell|R_\ell\rceil,\qquad
 F_\ell(z)=N_\ell(z/R_\ell)^{3/2},\quad
 V_\ell(z)=e^{-F_\ell(z)}\sum_{j=0}^{N_\ell-1}\frac{F_\ell(z)^j}{j!} .
```

幂取主支。也允许个别或所有 $`V_\ell=1`$。则对充分大 $`k`$，一致于 $`1/\log k\le\delta\le1`$，

```math
 \boxed{\ \sum_{|\ell|\ge\delta\log k}|N_{k,\ell}(V_\ell)|
   \le M_k\exp[-\delta^2 k/10].\ }\tag{2}
```

这里不要求 $`R_\ell`$ 有增长下界；选取很大的 $`R_\ell`$ 只在别处有用。更一般地，对在扇形 $`|\arg z|\le1/8`$ 里全纯（顶点可除外）、满足下式 (3) 的统一窗族，也有 (2)。

### 2.1　小角度上只损失二次项

设 $`z=xe^{i\alpha}`$，$`x>0`$，$`|\alpha|\le1/8`$。有

```math
 |V_\ell(z)|\le \exp(5\alpha^2|\ell|x).\tag{3}
```

若 $`x\le4R_\ell`$，则 $`|F_\ell|\le 4|\ell|x`$，而

```math
 |V_\ell|\le e^{|F_\ell|-\operatorname{Re}F_\ell}
 \le\exp\left(\tfrac98\alpha^2 |F_\ell|\right).
```

若 $`x>4R_\ell`$，则 $`|F_\ell|>8N_\ell`$，$`\operatorname{Re}F_\ell\ge0.98|F_\ell|`$。把每项的 $`2^j`$ 放大到 $`2^{N_\ell}`$，

```math
 |V_\ell|\le
 \exp\left(N_\ell\log2+|F_\ell|/2-\operatorname{Re}F_\ell\right)
 \le e^{-|F_\ell|/3}.
```

两段即证 (3)。

对 Gamma 函数，同一扇形内有

```math
 \log\frac{\Gamma(1+x)}{|\Gamma(1+xe^{i\alpha})|}
 \le C+\tfrac12\alpha^2 x\log(e+x)+\alpha^2 x.\tag{4}
```

在 $`x\ge1`$ 由复 Stirling 公式，左边为
$`(1-\cos\alpha)x(\log x-1)+\alpha x\sin\alpha+O(1)`$，其余用紧性。

将第 $`\ell`$ 模的射线转到 $`\operatorname{sgn}(\ell)\alpha`$，现在取 $`0<\alpha\le1/8`$。在旋转经过的各角度，(3) 的增长由 $`e^{2\pi i\ell z}`$ 的模吸收，因为 $`2\pi\sin\alpha-5\alpha^2\ge5\alpha`$；由 (4) 可去掉远弧，小圆也趋零。故对任意整数 $`m\ge1`$，转角后再按等比级数相加得

```math
 \sum_{|\ell|\ge m}|N_{k,\ell}(V_\ell)|
 \le C_1\int_0^\infty (1+1/(\alpha x))
 \frac{x^k}{\Gamma(1+x)}
 \exp\left[\tfrac12\alpha^2 x\log(e+x)+\alpha^2 x-5m\alpha x\right]dx .
 \tag{5}
```

若各窗都恒为 1，可将 $`5\alpha`$ **换回** $`2\pi\sin\alpha`$。这个差别用于第 3 节。

### 2.2　主区间和远端分开计算

写 $`L=\log k,\ X=k/L`$。两个基本估计是

```math
 \log M_k=k\log X-k+o(k),\qquad
 \int_0^\infty (1+1/x)\frac{x^k}{\Gamma(1+x)}dx\le C_2(k+1) M_k .\tag{6}
```

第一个见[延拓文 §1](jet_extension.md)。第二个在 $`[n-1,n]`$ 用 $`1/\Gamma(1+x)\le C n/n!`$（由 Stirling 或对数导数的最终正性），再用 $`M_{k+1}\le(k+e)M_k`$。后者是把 $`n\le k`$ 的项直接估计，$`n>k`$ 时用 $`n^k\le e(n-1)^k`$。

取 $`\alpha=\delta/8,\ m=\lceil\delta L\rceil`$。在 $`X/2\le x\le2X`$，(5) 指数中两项正贡献之和至多 $`(1+o(1))\delta^2 k/64`$；负贡献不高于 $`-5\delta^2 k/16`$。由 (6)，且 $`1/\alpha\le8L`$，本段至多 $`M_k e^{-\delta^2 k/4}`$，一致于题设范围。

其余部分干脆舍去 $`-5m\alpha x`$。在 $`0<x<X/10`$，去掉 $`x^k(1+1/(\alpha x))`$ 后被积函数一致有界，故此段由 (6) 第一式可忽略。在 $`x\ge X/10`$，对充分大 $`k`$，由 Stirling 和 $`\alpha\le1/8`$，有

```math
 \frac{\exp[\alpha^2 x\log(e+x)/2+\alpha^2x]}{\Gamma(1+x)}
 \le e^{-0.94 L x}.
```

令 $`y=x/X`$，除去 $`X^k`$ 的主因子后只需积分 $`e^{k(\log y-0.94y)}`$，另有多项式量级的因子。在 $`[0.1,0.5]`$ 上用右端值，$`[2,\infty)`$ 上用 2 处的下降切线。两处指数系数都小于 $`-1.16`$。所以主区间之外合计至多 $`M_k e^{-0.12k}`$。两段合并得 (2)。

## 3　只留有限模时，余项前面的常数

令 $`m\ge1`$ 固定，所有 $`V_\ell=1`$，取 $`\alpha=2\pi m/L`$，最终 $`\alpha<1/8`$。使用 (5) 中换回的 $`2\pi\sin\alpha`$。对 $`x=X y,\ 1/2\le y\le2`$，指数一致为

```math
 \tfrac12\alpha^2 x\log(e+x)+\alpha^2x-2\pi m x\sin\alpha
 =[-2\pi^2m^2 y+o(1)]\,k/L^2 .
```

因此在 $`|y-1|\le\epsilon`$ 上，用 (6) 第二式得到系数 $`2\pi^2 m^2(1-\epsilon)`$。在 $`[1/2,2]`$ 中的其余部分，Stirling 给出

```math
 \log\left(\frac{x^k}{\Gamma(1+x)}\right)
 = k\log X+k(\log y-y)+o(k),
```

而 $`\log y-y`$ 有唯一极大点 1，故余段相对 $`M_k`$ 有固定的指数损失。更远处照 §2.2。令 $`\epsilon\downarrow0`$，得到

```math
 \boxed{\quad \sum_{|\ell|\ge m}|N_{k,\ell}|
 \le M_k\exp[-(2\pi^2m^2-o(1))k/\log^2 k].\quad}\tag{7}
```

这是尾部绝对和的上界，不断言有符号余项逐阶都有等量下界。

选 $`m`$ 使 $`2\pi^2m^2>A`$，记 $`M'_k=\sum_{|\ell|<m} N_{k,\ell}`$，令

```math
 \epsilon_k=\sigma_k(M'_k/M_k-1).
```

由 (7) 和 $`\sigma_k`$ 有界，改动满足 (1) 的要求。$`M'_k`$ 实值，因为正负模共轭。**还须证明留下任何一个非零模都不使延拓代价上升**，否则只给出小误差还没有解决问题。

## 4　一个固定模：同时转动两根射线

先只看一个 $`\ell`$ 和一个 $`\theta`$。选 $`\sigma\in\{1,-1\},\ |\beta|\le\pi/4`$ 使

```math
 e^{i(\theta+2\beta)}=i\sigma,\qquad
 q=\cos\beta,\qquad q^2=(1+|\sin\theta|)/2.
```

即朝最近的虚轴方向旋转，正实轴和负实轴上任选一侧。对 $`x\in\mathbb R`$ 定义

```math
 f_\ell(x)=e^{2i\beta}\int_0^\infty\!\!\int_0^\infty
 \frac{\exp(-e^{i\beta}t+2\pi i\ell e^{i\beta}u)}
      {\Gamma(1+e^{i\beta}u)} e^{i\sigma d u t x}\,dt\,du .
```

由扇形 Stirling，$`u`$ 方向的绝对值因子不超过

```math
 C_\ell\exp[-q u\log u+C_\ell u].
```

固定模的 $`e^{2\pi i\ell e^{i\beta}u}`$ 纵然增长也只花线性指数；$`t`$ 方向还有 $`e^{-qt}`$。故绝对收敛并可任意次求导。令 $`x=0`$，对已求导的两重积分分别转回实轴，各自的远弧绝对趋零，得到

```math
 f_\ell^{(k)}(0)=(i\sigma d)^k e^{-2ik\beta} k!N_{k,\ell}
 = k! d^k e^{ik\theta}N_{k,\ell}.
```

此处只在零点旋回，不要求 $`x\ne0`$ 时可转动两条路径。

实轴上一致有

```math
 |f_\ell^{(k)}(x)|\le C_\ell d^k\frac{k!}{q^{k+1}}
 \int_0^\infty u^k e^{-q u\log u+C_\ell u}\,du .
```

该积分的 $`k`$ 次根至多 $`(1+o(1))k/(e q\log k)`$。用 $`v=q(\log k-2\log\log k)`$，提出 $`u^k e^{-vu}\le(k/(ev))^k`$，剩下积分再提出 $`e^{-u}`$ 后，指数最大值为 $`q e^{(v+C_\ell+1)/q-1}=o(k)`$。故

```math
 \limsup_k\left(\frac{\sup_{\mathbb R}|f_\ell^{(k)}|}{k!M_k}\right)^{1/k}
 \le d/q^2 =\frac{2d}{1+|\sin\theta|}.
```

将有限个模、有限个相位的函数作相应线性组合即可给出 (1) 的上界。若导数列实值，最后取实部。尤其 $`\theta=0`$ 时 $`|\beta|=\pi/4`$，得到 $`2d`$；$`\theta=\pm\pi/2`$ 时 $`\beta=0`$，得到 $`d`$。这里的常数 $`C_\ell`$ 不保证关于模数一致，不能靠这一行直接推广到无穷模。

## 5　为何任何 $`o(1)`$ 误差都不能再降

由[乘积矩](moment_ratios.md)的 $`m_k=M_k b_k/k!\sim 1/k`$，以及[端点全纯域](vertical_boundary.md)的必要条件：若 $`J(a)<D`$，则

```math
 B(w)=\sum_{k\ge0}m_k(\sigma_k+\epsilon_k)(dw)^k
```

可全纯延到 $`\Omega_D=\{|w|+|\operatorname{Im}w|<2/D\}`$。固定非零相位项 $`j`$，令 $`w=r e^{-i\theta_j}/d,\ r\uparrow1`$。此时

```math
 \frac{B(w)}{\log(1/(1-r))}\longrightarrow c_j .
```

因为把 $`m_k`$ 换成 $`1/k`$（从 $`k=1`$ 起）并去掉 $`\epsilon_k`$，总误差为 $`o(\log(1/(1-r)))`$，由先截去有限项、再用任意小常数乘 $`\sum r^k/k`$ 即知。余下不同相位的 $`\sum r^k e^{ik(\theta_i-\theta_j)}/k`$ 都保持有界。因此这个射线端点必有奇点，不能在 $`\Omega_D`$ 内；得 $`J(a)\ge 2d/(1+|\sin\theta_j|)`$。各 $`j`$ 取最大即证。

开头的循环在模 8 的 Fourier 展开中只有奇数次项，四个奇数次项均非零，所有 $`|\sin\theta_j|=1/\sqrt2`$。于是此处下界和上轮无误差时的精确值确实不同。以上为本线推演。
