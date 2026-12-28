# 把整数格换成连续积分，究竟漏掉多少？

[整数核验程序](lattice_error.py) · [原来的阶乘矩](jet_extension.md) · [相邻比](moment_ratios.md)

看相同的函数 $`u^k/\Gamma(1+u)`$。把它在正整数上的高度相加，或者算正半轴上的面积：

```math
 M_k=\sum_{n\ge1}\frac{n^k}{n!},\qquad
 N_k=\int_0^\infty\frac{u^k}{\Gamma(1+u)}\,du .
```

$`k=32`$ 时，面积比求和大约多 $`1.51\times10^{-17}`$ 的比例；$`k=64`$ 时，反而少约 $`8.91\times10^{-26}`$。到 $`k=4096`$，相对差已经要到小数点后第 569 位才看得见。**两者非常接近，但哪一个大并不固定。**

以下是本线推演。$`k`$ 取正整数，所有对数为自然对数。

## 1　结论

写 $`\varepsilon_k=N_k/M_k-1`$，约定 $`\log0=-\infty`$。有

```math
 \boxed{\quad
 \limsup_{k\to\infty}\frac{(\log k)^2}{k}\log|\varepsilon_k|=-2\pi^2 .
 \quad}                                                               \tag{1}
```

故 $`N_k/M_k\to1`$，且

```math
 |\varepsilon_k|\le
 \exp\!\left[-(2\pi^2-o(1))\,\frac{k}{(\log k)^2}\right].
```

这个指数常数不能提高。更具体地，$`\varepsilon_k>0`$ 和 $`\varepsilon_k<0`$ 各占自然密度 $`1/2`$。式 (1) 中的量还依自然密度收敛到 $`-2\pi^2`$，即偏离极限任意固定正距离的下标占比趋零。这里不把上极限擅自改成逐项极限：第一对谐波有相位，可能相消。

## 2　转到一条同时管住主项和尾项的射线

令

```math
 I_\omega=\int_0^\infty\frac{u^k e^{i\omega u}}{\Gamma(1+u)}\,du,\qquad I_0=N_k .
```

对 $`k\ge3`$，将被积函数中不含振荡的部分向负半轴补零，作周期为 1 的求和。它为 $`C^2`$ 函数，远端连同前两阶导数快于指数衰减（由下述 Stirling 估计和固定小圆的柯西估计）。故周期和的 Fourier 级数绝对收敛，在零点取值即得

```math
 M_k=N_k+2\operatorname{Re}\sum_{m\ge1}I_{2\pi m}.                   \tag{2}
```

**单项精度。** 右半平面取主支，置

```math
 H(v)=\frac{\sqrt{2\pi v}\,\exp(v\log v-v)}{\Gamma(1+v)} .
```

每个固定闭扇形 $`|\arg v|\le\theta_0<\pi/2`$ 上 $`H`$ 有界，且 $`H(v)=1+O(1/|v|)`$ 于无穷远。为说明一致性，可在正实轴换元，再全纯延拓得到

```math
 \Gamma(v)=v^v e^{-v}\int_{\mathbb R}\exp[-v(e^t-1-t)]\,dt .
```

令 $`s=\operatorname{sgn}(t)\sqrt{2(e^t-1-t)}`$，则 $`dt/ds=1+c s+O(s^2)`$ 于零点，远处由 $`s/(e^t-1)`$ 知至多线性增长。奇项积分为零，余项按 $`\operatorname{Re}v\ge |v|\cos\theta_0`$ 估计，积分为 $`\sqrt{2\pi/v}+O(|v|^{-3/2})`$。用 $`\Gamma(1+v)=v\Gamma(v)`$ 即得所需式；零点附近 $`H(v)=O(\sqrt{|v|})`$。这也说明对固定 $`k`$ 和 $`\omega\ge0`$，$`I_\omega`$ 可以转到第一象限内任一固定射线：远弧衰减如 $`\exp[-c|v|\log|v|]`$，小弧无贡献。

**选射线。** 令 $`R>1`$ 满足 $`R\log R=k`$，$`\Lambda=\log R`$，故 $`\Lambda\sim\log k`$。给定有界范围 $`0\le\omega\le\omega_0`$，对充分大的 $`k`$ 选

```math
 z=z_\omega=r e^{i\theta},\quad \ell=\log r,\qquad
 z(\log z-i\omega)=k .
```

取靠近正实轴的一支。具体方程为

```math
 \ell e^\ell=k\cos\theta,\qquad \omega=\theta+\ell\tan\theta .         \tag{3}
```

第一式给出 $`\ell>0`$，第二式右边对 $`\theta`$ 的导数是 $`1+\ell+\ell^2\tan^2\theta/(1+\ell)>0`$。在 $`\theta=C/\Lambda`$ 处右边趋于 $`C`$，故取 $`C>\omega_0`$ 即在 $`[0,C/\Lambda]`$ 唯一确定解。由 $`\ell+\log\ell=\Lambda+\log\Lambda+\log\cos\theta`$ 和 (3)，一致有

```math
 \ell=\Lambda+O(\Lambda^{-2}),\quad
 r=R(1+O(\Lambda^{-2})),\qquad
 \theta=\frac{\omega}{1+\Lambda}(1+O(\Lambda^{-2})).                \tag{4}
```

将积分路转到 $`v=zu,\ u>0`$。记

```math
 S_\omega=k\log z-k+z,\qquad
 \phi(u)=u-1-\log u,\qquad \psi(u)=u\log u-u+1 .
```

利用 (3)，整个积分精确变成

```math
 I_\omega=e^{S_\omega}\sqrt{\frac z{2\pi}}
 \int_0^\infty u^{-1/2} H(zu)
                 e^{-k\phi(u)-z\psi(u)}\,du.                       \tag{5}
```

这里两个实函数都非负，且都只在 $`u=1`$ 取零。没有把高频相消交给实轴上的正态近似去猜。

## 3　第一对谐波给出全部主项

由 (5) 可得

```math
 I_\omega=e^{S_\omega}\sqrt{\frac z{k+z}}\,
           [1+O(\Lambda/k)] .                                     \tag{6}
```

下面核实相对误差。$`u=1`$ 的任意固定小邻域外，$`\phi`$ 有正下界，且
$`\int_0^\infty (u^{-1/2}+u^{-3/2})e^{-2\phi(u)}du<\infty`$，所以尾积分指数小。小邻域内 $`H(zu)=1+O(1/r)`$，将其换成 1 只添 $`O(1/(r\sqrt k))`$ 的绝对积分误差。其余部分令 $`y=u-1`$，取对称邻域 $`|y|\le c`$，有

```math
 u^{-1/2}e^{-k\phi(u)-z\psi(u)}
 =e^{-(k+z)y^2/2}\left[
 1-\tfrac12 y+C_k y^3+
 O\big((y^2+k y^4+k^2y^6)e^{C k|y|^3}\big)\right],
```

其中 $`|C_k|\le Ck`$，由两函数展开到三次和 $`|e^v-1-v|\le |v|^2e^{|v|}`$ 即得。$`c`$ 取小，外层高斯吸收余项的指数；奇项积分为零，余项积分 $`O(k^{-3/2})`$。主积分为 $`\sqrt{2\pi/(k+z)}`$ 加指数小量，模与 $`k^{-1/2}`$ 同阶，故得 (6)。特别地，

```math
 N_k=\frac{\exp(k\Lambda-k+R)}{\sqrt{1+\Lambda}}\,[1+O(\Lambda/k)] .
```

**所有更高谐波一起估计。** 不能把仅对有界 $`\omega`$ 一致的 (6) 向无穷求和。改为所有 $`m\ge2`$ 共用 $`z=z_{4\pi}`$ 的射线。在 (5) 的被积式里只多出 $`e^{2\pi i(m-2)zu}`$，求模后求和给

```math
 \frac1{1-e^{-2\pi u\,\operatorname{Im}z}}
 \le 1+\frac1{2\pi u\,\operatorname{Im}z}
 \le 1+C/u ,
```

因为 (4) 给 $`\operatorname{Im}z\to\infty`$。上一段的尾积分依旧适用，中心的绝对积分为 $`O(k^{-1/2})`$。于是

```math
 \sum_{m\ge2}|I_{2\pi m}|
 \le C e^{\operatorname{Re}S_{4\pi}}\sqrt{R/k}.                     \tag{7}
```

**实指数。** 对固定 $`k`$，将 $`S_\omega`$ 视为
$`k\log z-z\log z+z+i\omega z`$ 在驻点的值，故 $`\partial_\omega S_\omega=iz_\omega`$。由 (4) 得

```math
 D_\omega:=\operatorname{Re}(S_\omega-S_0)
 =-\int_0^\omega\operatorname{Im}z_v\,dv
 =-\frac{\omega^2 k}{2\Lambda(1+\Lambda)}[1+O(\Lambda^{-2})].        \tag{8}
```

因此 $`D_{4\pi}-D_{2\pi}\le-c k/\Lambda^2`$。取

```math
 z=z_{2\pi},\qquad D=D_{2\pi},\quad \Phi=\operatorname{Im}S_{2\pi},
 \qquad P=\sqrt{\frac{(1+\Lambda)z}{k+z}} .
```

由 (2)、(6)、(7)，并将分母从 $`N_k`$ 换回 $`M_k`$，有

```math
 \boxed{\quad \frac{N_k}{M_k}-1
 =-2e^D\left[\operatorname{Re}(P e^{i\Phi})+O(\Lambda/k)\right].\quad} \tag{9}
```

换分母只在括号内多付 $`O(e^D)`$，已被余项吸收。$`P=1+O(1/\Lambda)`$，所以括号也可写成 $`\cos\Phi+o(1)`$。式 (8) 能确定对数尺度，但**在 (9) 中须用精确的 $`D`$**，不能把它换成 (8) 的首项再要求相对误差小。

## 4　相位有没有可能总是抵消？

把 $`k`$ 暂作连续自变量。同样由驻点条件，

```math
 \Phi'(k)=\arg z_{2\pi}\sim\frac{2\pi}{\log k}.
```

它最终为正、趋零，积分却发散。因此 $`\Phi(k)`$ 不断经过整圈，取最接近实解的整数 $`k`$，相位误差趋零。半整圈也一样。于是

```math
 \limsup e^{-D}\varepsilon_k=2,\qquad
 \liminf e^{-D}\varepsilon_k=-2 .
```

与 (8) 合用即证 (1)。

实际上相位模 $`2\pi`$ 均匀分布。固定 $`0<\eta<1`$，在 $`\eta L\le k\le L`$ 上，
$`\Phi'(k)=(2\pi/\log L)(1+o(1))`$ 一致成立。每个完整周期占去 $`(1+o(1))\log L`$ 长度，其中固定弧长 $`\alpha`$ 所占长度为 $`(\alpha/(2\pi)+o(1))\log L`$。逐周期取整数点仅带来每周期 $`O(1)`$ 个误差，两端不完整周期共 $`O(\log L)`$ 个点。最后令 $`\eta\downarrow0`$ 即得。删去 $`|\cos\Phi|\le\delta`$ 的下标后，(9) 的括号远离零且符号确定；再令 $`\delta\downarrow0`$，即得第 1 节的两条密度结论。

**换网距。** 对任意固定 $`q>0`$ 和平移 $`0\le\alpha<1`$，换成

```math
 M_k(q,\alpha)=\frac1q\sum_{n\ge0}
 \frac{((n+\alpha)/q)^k}{\Gamma(1+(n+\alpha)/q)} .
```

将周期和写作 $`q^{-1}\sum_n f((n+\alpha)/q)`$，第 $`m`$ 个正频率积分 $`I_{2\pi qm}`$ 搭配因子 $`e^{-2\pi i m\alpha}`$，其中 $`f`$ 是第 2 节补零后的函数。因此 (9) 中第一频率换成 $`2\pi q`$，相位再减 $`2\pi\alpha`$，(7) 改用 $`4\pi q`$。上极限常数相应为 $`-2\pi^2 q^2`$，两种符号仍各占一半。这里要求 $`q`$ 固定，不声称对随 $`k`$ 变化的网距一致。

## 5　怎样用整数核验小数点后几百位才出现的差

下面不依赖 (9) 中未量化的常数。记

```math
 H_k=\sum_{n\ge0}\frac{(n+1/2)^k}{\Gamma(n+3/2)},\qquad
 M_k(2,0)=(M_k+H_k)/2.
```

要用半格代替积分，需要知道漏了多少。将所有 $`m\ge2`$ 的 $`I_{2\pi m}`$ 旋到 $`v=(1+2i)x`$。对 $`x>0`$，

```math
 \frac{\Gamma(1+x)}{|\Gamma(1+x+2ix)|}
 =\prod_{j\ge1}\left(1+\frac{4x^2}{(x+j)^2}\right)^{1/2}
 \le \exp(2x).
```

等号由 Gamma 递推再用 Stirling 取极限；不等式用 $`\log(1+u)\le u`$ 和 $`\sum_{j\ge1}(x+j)^{-2}\le1/x`$。又 $`\Gamma(1+x)\ge\int_1^2 t^x e^{-t}dt\ge e^{-2}`$。由半格只取偶次谐波，得

```math
\begin{aligned}
 |N_k-(M_k+H_k)/2|
 &\le 2\sum_{m\ge2}|I_{2\pi m}|\\
 &\le 2e^2\,5^{(k+1)/2}
 \int_0^\infty x^k\,\frac{e^{-(8\pi-2)x}}{1-e^{-4\pi x}}\,dx\\
 &\le \frac{18\cdot5^{\lceil(k+1)/2\rceil}k!}{23^{k+1}}
       \left(1+\frac{23}{12k}\right) .                            \tag{10}
\end{aligned}
```

最后一步用 $`8\pi-2>23`$ 和 $`(1-e^{-4\pi x})^{-1}\le1+1/(12x)`$。这条特为有限检查准备的粗界，不用它推断 $`k\to\infty`$ 的速率。

[核验程序](lattice_error.py)仅用整数。在两张网格上都算到 $`n=\max(64,k)`$；此后相邻项比为 $`(1+1/x)^k/(x+1)\le e/(x+1)<1/2`$，因此每个余尾不超过末个已算项。半整数的 Gamma 值用 $`\Gamma(n+3/2)=(2n+1)!!\sqrt\pi/2^{n+1}`$，$`\pi`$ 由 Machin 公式 $`\pi=16\arctan(1/5)-4\arctan(1/239)`$ 的交错级数夹住，再作整数平方根。结合 (10) 给出如下**相对差的严格区间**，第二列是符号，末列只列绝对值：

| $`k`$ | $`N_k/M_k-1`$ 的符号 | 绝对值区间 |
|---:|:---:|---:|
| 32 | $`+`$ | $`[1.510,1.511)\times10^{-17}`$ |
| 64 | $`-`$ | $`[8.910,8.911)\times10^{-26}`$ |
| 128 | $`-`$ | $`[6.875,6.876)\times10^{-42}`$ |
| 256 | $`+`$ | $`[1.239,1.240)\times10^{-67}`$ |
| 512 | $`+`$ | $`[1.043,1.044)\times10^{-113}`$ |
| 1024 | $`+`$ | $`[2.214,2.215)\times10^{-192}`$ |
| 2048 | $`+`$ | $`[1.485,1.486)\times10^{-329}`$ |
| 4096 | $`+`$ | $`[2.313,2.314)\times10^{-569}`$ |

在本目录运行：`python -I -B -OO -X utf8 .\lattice_error.py`。有限核验说明具体差值，不代替第 2–4 节的渐近证明。
