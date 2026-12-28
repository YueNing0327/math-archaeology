# 任意导数列的精确代价：一个幂级数能延拓到哪里？

[多项式检验](endpoint_jets.md) · [必要性所用的积分](jet_extension.md) · [双旋转](double_rotation.md)

给定端点导数，除以一串固定的数，做成一个幂级数。再从原点向外撑开一个由两段抛物线围成的区域。**只要幂级数能在整个区域里单值全纯，就能把导数按相应的代价接到两边去。** 本篇补上过去只有必要性的那一步，不限于周期符号。

## 1　条件和结论

使用实际导数 $`a_k`$。记

```math
 M_k=\sum_{n\ge1}n^k/n!,\quad
 b_k=\int_0^\infty u^k e^{-e^u}du,\qquad
 \mathcal B_a(z)=\sum_{k\ge0}\frac{a_k b_k}{(k!)^2}z^k,
 \qquad \Omega_D=\{z: |z|+|\operatorname{Im}z|<2/D\}.
```

$`D>0`$。$`\Omega_D`$ 是含零的有界凸开集。令

```math
 J(a)=\inf_{f^{(k)}(0)=a_k\ \forall k}\
 \inf_{\delta>0}\ \limsup_{k\to\infty}
 \left(\frac{\sup_{[-\delta,\delta]}|f^{(k)}|}{k! M_k}\right)^{1/k},
```

函数须在所取邻域光滑。允许复数列和复函数，实列可取实函数。

```math
 \boxed{\quad J(a)\le D
 \quad\Longleftrightarrow\quad
 \mathcal B_a\text{ 在零点有正收敛半径，且可单值全纯延拓到 }\Omega_D .\quad}       \tag{1}
```

解析延拓指一个全纯函数在零点有给出的级数；不要求该级数自身在区域每一点收敛。$`J=0`$ 等价于变换为整函数，$`J=\infty`$ 等价于半径为零。若 $`J<\infty`$，还可用**同一条函数**在整条实轴上达到这个统一增长率，且在零点之外实解析。

**必要性。** 任取 $`D'>D`$，有一条函数的双侧局部率小于 $`D'`$。由[Fourier–Bessel 积分 §2](jet_extension.md)可延拓到 $`\Omega_{D'}`$（把原式的 $`z`$ 换成 $`-z`$；同号只在当时另外推矛盾时使用）。当 $`D'\downarrow D`$，各解在嵌套域上由恒等定理相合，并集为 $`\Omega_D`$。

## 2　换一种矩：不能直接消掉渐近因子

设

```math
 N_k=\int_0^\infty\frac{v^k}{\Gamma(1+v)}\,dv,\qquad
 m'_k=\frac{N_k b_k}{k!},\qquad
 A_a(z)=\sum_{k\ge0}\frac{a_k}{k!N_k}z^k.
```

$`\mathcal B_a`$ 是将 $`A_a`$ 的每项乘 $`m'_k`$。需要证明逐项乘 $`1/m'_k`$ 不破坏区域延拓。仅凭 $`m'_k\sim1/k`$ 不够；高阶系数中很小的波动仍可留下自然边界。此处刻意使用**连续**矩 $`N_k`$ 而非 $`M_k`$。

以下证明 $`\sum (1/m'_k)z^k`$ 可延拓到 $`\mathbb C\setminus[1,\infty)`$。实质是把下标换成复数后，在右半平面每个闭内扇形上，$`m'`$ 最终无零且其倒数只按多项式增长。

### 2.1　两个积分共用同一个复鞍点参数

在 $`\operatorname{Re}s>0`$ 以同样的积分定义 $`N_s,b_s`$。固定 $`0<\alpha<\pi/2`$，下述渐近均对 $`|\arg s|\le\alpha`$ 一致。对充分大的 $`|s|`$，取

```math
 w+\log w=\log s,\qquad R=e^w,\quad Rw=s .
```

对数取主支。用 $`w\mapsto\log s-\log w`$ 在以 $`\log s`$ 为中心、半径 $`2\log\log|s|`$ 的闭圆盘压缩可找出解。令 $`w=u+i v`$，则 $`u\sim\log|s|`$，$`v+\arg w=\arg s`$，所以 $`v`$ 与 $`\arg s`$ 同号，$`|v|\le\alpha`$，$`R`$ 与 $`s`$ 都在上述扇形里。

**第一积分。** 按[整格误差文的换元](lattice_error.md)，转到射线 $`R t`$，$`0<t<\infty`$，得

```math
 \begin{aligned}
 N_s&=e^{s\log R-s+R}\sqrt{R/(2\pi)}
 \int_0^\infty t^{-1/2} H(Rt)
   e^{-s(t-1-\log t)-R(t\log t-t+1)}\,dt ,\\
 H(z)&=\sqrt{2\pi z}\exp(z\log z-z)/\Gamma(1+z).
 \end{aligned}
```

在该扇形 $`H`$ 有界且趋于 1，近零为 $`O(\sqrt{|z|})`$；转路在固定 $`s`$ 下由原点的 $`\operatorname{Re}s>0`$ 和无穷端的 $`-c|z|\log|z|`$ 衰减保证。两个实相位非负，第一相位只有 $`t=1`$ 一个零点，二阶导数为 1。故

```math
 N_s=(1+o(1))\,\frac{e^{s\log R-s+R}}{\sqrt{w+1}}.                       \tag{2}
```

确实，远离 1 用第一相位的严格亏损及尾部可积性；在其附近用 $`y=\sqrt{|s|}(t-1)`$ 放大，积核由常数倍 $`e^{-c y^2}`$ 控制。在每个固定 $`y`$ 窗上，换成 $`\exp(-(s+R)y^2/(2|s|))`$ 的误差一致趋零，复高斯积分的模有正下界。以下平方根均按从正实轴连续取得的支。

**第二积分。** 在 $`b_s=\int_0^\infty z^s e^{-e^z}dz`$ 中把路径改为 $`0\to iv`$ 再水平向右。端点可用小弧绕开；无穷远由 $`\cos v\ge\cos\alpha>0`$ 控制。第一小段模至多 $`e^{O(|s|)}`$，与 $`|e^{s\log w-R}|`$ 相比小于任何负幂的 $`|s|`$，因为 $`\operatorname{Re}s\ge c|s|`$ 且 $`\log|w|\to\infty`$。水平段置 $`z=w+h`$，除以 $`e^{s\log w-R}`$ 后为

```math
 \int_{-u}^\infty \exp\{-R(e^h-1-h)-s[h/w-\log(1+h/w)]\}\,dh .
```

**第二项满足 $`\operatorname{Re}\{s[h/w-\log(1+h/w)]\}\ge0`$。** 它在 0 为零，导数的实部为

```math
 h\,\operatorname{Re}\frac{R}{w+h}
 = h\frac{(\operatorname{Re}R)(u+h)+(\operatorname{Im}R)v}{|w+h|^2}.
```

因 $`h>-u`$ 且 $`(\operatorname{Im}R)v\ge0`$，符号与 $`h`$ 一致。故仅第一项就给出整段可用的集中界。像上面一样在零点用 $`\sqrt{|R|}\,h`$ 放大，二次系数为 $`R+s/w^2`$，三次余项在 $`|h|\le1/2`$ 内为 $`O(|R|\,|h|^3)`$，在 $`|h|\le1/2`$ 内有高斯支配；外段用 $`e^h-1-h`$ 的严格正下界及可积尾控制。得

```math
 b_s=(1+o(1)) e^{s\log w-R}
         \sqrt{\frac{2\pi}{R(1+1/w)}}.                                \tag{3}
```

由 (2)(3) 与复 Stirling 公式，因 $`\log R+\log w=\log s`$，

```math
 \frac{N_s b_s}{\Gamma(1+s)}
 =\frac{1+o(1)}{R(1+w)}\sim\frac1s .                                  \tag{4}
```

这是扇形内的**相对**渐近式，足以避免倒数的新极点。

### 2.2　把系数插值变成割平面延拓

记 $`h(s)=\Gamma(1+s)/(N_s b_s)`$。任取不在非负实轴上的 $`z`$，取 $`|\arg(-z)|<\pi`$。选 $`\alpha<\pi/2`$ 足够近于 $`\pi/2`$，使

```math
 \log|z|\cos\alpha-(\pi-|\arg(-z)|)\sin\alpha<0.
```

用 (4) 取充分大的正半整数 $`c`$，使 $`s=c+r e^{i\theta}`$、$`r\ge0`$、$`|\theta|\le\alpha`$ 内 $`h`$ 全纯且 $`O(1+|s|)`$。沿上射线从无穷到 $`c`$，下射线从 $`c`$ 到无穷，记路径为 $`\mathcal C`$。考虑

```math
 \sum_{0\le k<c}h(k)z^k+
 \frac1{2\pi i}\int_{\mathcal C}h(s)(-z)^s\frac{\pi}{\sin\pi s}\,ds .
```

上面的严格不等式保证局部一致绝对收敛。$`|z|<1`$ 时可向右用以 $`c`$ 为心、整数半径的大圆弧闭合：弧的虚部模不小于 1 时用正弦的指数界，其余处实部距半整数为 $`O(1/r)`$。弧上 $`|z|^{\operatorname{Re}s}`$ 指数衰减，积分趋零；正向留数恰为 $`h(k)z^k`$。不同选参表达式在共同域内沿径向缩至单位盘，恒等定理使它们相合。合并单位盘即得

```math
 H_*(z)=\sum_{k\ge0}z^k/m'_k
 \quad\text{全纯延拓到 }\mathbb C\setminus[1,\infty).
```

若 $`\mathcal B_a`$ 在 $`\Omega_D`$ 全纯，则 $`A_a`$ 也在其上全纯。取任一 $`D'>D`$，令 $`C`$ 为 $`\Omega_{D'}`$ 的正向边界。对 $`z\in\Omega_{D'}`$，

```math
 \frac1{2\pi i}\int_C \mathcal B_a(\zeta)H_*(z/\zeta)\,\frac{d\zeta}{\zeta}
```

有意义，因为 $`z/\zeta`$ 不会落在割线上。靠近零时展开即得 $`A_a`$，让 $`D'\downarrow D`$ 即可。反过来，用 $`1/h`$ 代替 $`h`$ 也能同样证明；故 (1) 中两种变换可互换。

## 3　从延拓造一条实现函数，临界处也不换函数

允许 $`D=0`$，此时把 $`\Omega_0`$ 理解为全平面。已知 $`A_a`$ 在 $`\Omega_D`$ 全纯。取 $`D_j=D+1/j`$，$`C_j=\partial\Omega_{D_j}`$ 正向。在 $`C_j`$ 上写

```math
 \zeta^{-1}=d e^{i\theta},\quad
 e^{i(\theta+2\beta)}=i\varepsilon,\qquad
 \varepsilon\in\{-1,1\},\quad |\beta|\le\pi/4,\quad q=\cos\beta.
```

在实轴两侧分段选角即可，单点取值无碍。因 $`q^2=(1+|\sin\theta|)/2`$，有

```math
 d=D_j q^2 .                                                         \tag{5}
```

若直接沿一条 $`C_j`$ 用[双旋转积分](double_rotation.md)，就足以给出 $`J\le D_j`$。为在 $`D`$ 本身取到，要让积分的不同尺度用不同路径，而不是在求导后按阶数换路。

令 $`p=3/2`$，取 $`R_j\ge1`$ 递增至无穷，置

```math
 G_j(z)=e^{-(z/R_j)^p},\qquad W_1=G_1,\quad W_j=G_j-G_{j-1}\quad(j\ge2).
```

在正轴上 $`W_j\ge0`$、$`\sum_j W_j=1`$；在 $`|\arg z|\le\pi/4`$ 上有 $`|W_1|\le1`$，$`|W_j(z)|\le C|z|^p/R_{j-1}^p`$（$`j\ge2`$）。每个固定 $`j`$ 还有 $`C_j' e^{-c_j |z|^p}`$ 的界。选半径使

```math
 L_j=\frac1{2\pi}\int_{C_j}|A_a(\zeta)|\,|d\zeta/\zeta|,\qquad
 L_j/R_{j-1}^p\le2^{-j}\quad(j\ge2).
```

这是先定积分路，再定窗口；不需要对临界边界上的函数值作估计。

定义

```math
 f(x)=\sum_{j\ge1}\frac1{2\pi i}\int_{C_j}
 A_a(\zeta)e^{2i\beta}
 \int_0^\infty
 \frac{W_j(u e^{i\beta})}{\Gamma(1+u e^{i\beta})
       (e^{i\beta}-i\varepsilon d u x)}\,du\,\frac{d\zeta}{\zeta}.       \tag{6}
```

在实轴上最后一项分母的模至少为 $`q\ge1/\sqrt2`$；在任一非零实点的小复邻域内也有正的统一下界，因为极点射线和实轴的夹角至少为 $`\pi/4`$。由窗口的求和界、$`d\le D+1`$ 与倒 Gamma 的扇形衰减，级数与实轴上每阶导数均绝对一致收敛，且离零实解析。

**全部导数。** 写 $`N_{j,k}=\int_0^\infty u^k W_j(u)/\Gamma(1+u)\,du`$。对 (6) 内层在零点求 $`k`$ 阶导数，将 $`u`$ 积分旋回正轴，小弧因 $`W_j`$ 有界而消失。计入 $`e^{2i\beta}`$ 后结果为 $`k!\,\zeta^{-k} N_{j,k}`$。外层每一条路取到的是 $`A_a`$ 的同一个第 $`k`$ 个系数。因此

```math
 f^{(k)}(0)=\sum_j k!N_{j,k}\,\frac{a_k}{k!N_k}=a_k .
```

**增长率。** 固定的有限个 $`j`$，由 $`e^{-c_j u^p}`$ 的界，归一化率为零（相应矩的 $`k`$ 次根为 $`O_j(k^{1/p})`$，而 $`M_k^{1/k}\sim k/(e\log k)`$）。对 $`j\ge j_0\ge2`$，求导后用 (5) 并令 $`v=qu`$，于是

```math
 d^k u^k q^{-k-1}du=D_j^k v^k q^{-2}dv,
 \qquad |1/\Gamma(1+u e^{i\beta})|\le C e^{-v\log v+C v}.
```

故尾部第 $`k`$ 阶导数模至多

```math
 C k!D_{j_0}^k\int_0^\infty v^{k+p}e^{-v\log v+C v}\,dv .
```

由[双旋转文 §3](double_rotation.md)的矩估计，最后积分除以 $`M_k`$ 的根上极限至多 1；固定幂 $`p`$ 可在无穷远吸收到 $`e^{C v}`$ 里。令 $`j_0\to\infty`$，得 $`f`$ 在全实轴上的统一率至多 $`D`$。实列最后取实部即可。

综上，若 $`J`$ 有限，用必要性取 $`D=J`$（$`J=0`$ 时并遍全部有限区域），再用 (6)，就真正达到下确界。证明没有假定临界闭域外还有解析余量。

## 4　回到加托伸缩和

在 $`I=[l,r]`$ 上给一条内部实解析且光滑到端点的实函数，仍须查端点单侧的统一增长率，不能只看端点导数列。按[端点判据 §3](endpoint_jets.md)，有了这个统一率后，端点的另一项检验现在可以改成 (1)。若允许自己选取内部曲线，只指定右端的全部导数 $`a_k`$，则把 (6) 的函数平移到 $`r`$。它在其余各点实解析，且右端的单侧率不超过 $`J`$；故这组导数在内部实解析的目标中能达到的最佳带半宽为

```math
 \frac{4\beta}{(1+\beta)^2 J},\qquad \beta=\frac{\log(r/l)}{r/l-1}
```

（$`0<J<\infty`$）。判据不是有限前缀算法：全纯延拓本身仍容纳无限多数据。
