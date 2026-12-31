# 指数层：真值严格低于四方程分支

[本辑总论](../README.md) · [四方程及记号](README.md) · [上辑临界点](../../10/kappa/README.md)

沿用主文的 $`a=a_*+t,\ \sigma=2a,\ r=r(t),\ \ell=\ell(t)`$。置

```math
 p=e^{-\sigma/r},\qquad d=r^3p^2,\qquad X=1+y.
```

这里 $`t\downarrow0`$，故 $`p`$ 比 $`r`$ 的任何正幂都小。下文证明

```math
 \boxed{\ell(t)-\lambda(a_*+t)\sim
 \frac{16\ell_* V_*}{Z_*}\,r(t)^3 e^{-4(a_*+t)/r(t)}.} \tag{11}
```

若只用 $`t`$ 表示，主文 §2 给出 $`r=t+(V_*/u_*)t^2+O(t^3)`$，故

```math
 \lim_{t\downarrow0}\frac{\ell(t)-\lambda(a_*+t)}{t^3 e^{-4a_*/t}}
 =\frac{16\ell_*V_*}{Z_*}\exp\!\left(4a_*\frac{V_*}{u_*}-4\right).
```

因此真值和那条解析分支同享全部代数阶渐近展开，但二者**不在任何右邻域重合**。也不存在在 $`t=0`$ 实解析的函数能在右邻域给出真值，否则其 Taylor 系数全与 $`\ell`$ 相同，产生矛盾。这不涉及真值在开区间内的解析性。

用到主文 §§1–3 的局部参数、实轴接触与严格余量，以及 §4 的零点计数、整势增长界。下面重新做修补与插值，不用主文 (2) 的误差估计作先验。

## 1. 两枚负根和一个精确修补

主文 §4 的上圆中恰有两根。它们其实都在虚轴上，且能精确控制对称量。写 $`z=iq,\ rq=1+\rho`$，则 $`\Psi(iq)=0`$ 的两个实分支为

```math
 \rho=\pm \frac{(1+\rho-rk)(2+\rho)}{1+\rho+rk}\,
 p\, e^{-\sigma\rho/r}.
```

在 $`|\rho|\le 3p`$ 内右边的模至多 $`(2+o(1))p`$，导数 $`O(p/r)`$。故各有一个简单根

```math
 \rho_\pm=\pm 2\frac{1-rk}{1+rk}p+O(p^2/r).
```

两根均在所述圆内，配上下圆的相反数，穷尽额外零点。在 $`u`$ 平面记

```math
 \nu_\pm=w-r^{-2}(1+\rho_\pm)^2,\quad \xi=w-r^{-2},\quad
 \Pi(u)=(u-\nu_+)(u-\nu_-),\quad R(u)=\frac{(u-\xi)^2}{\Pi(u)}.
```

于是 $`\nu_\pm`$ 为相异负根，分居 $`\xi`$ 两侧，而且

```math
 \nu_++\nu_--2\xi=O(r^{-3}p^2),\qquad
 \Pi(\xi)=-16 r^{-4}p^2(1+o(1)).
```

故 $`R=1+O(p^2/r)`$ 在整个非负轴及每个固定复紧集上一致成立：把 $`\Pi`$ 在 $`\xi`$ 展开，再除以 $`(u-\xi)^2`$ 即可。这里只估单根偏移会损失整整一个指数因子。

定义

```math
 \widetilde K(u)=K(u)R(u)=\frac{-u\Psi(\sqrt{u-w})}{r^4\Pi(u)},\qquad
 \gamma=-\frac{\ell r\Pi(\xi)}{\xi},\qquad
 C(u)=\gamma\,\frac{\widetilde K(u)}{u-\xi},\qquad \bar P=P+C. \tag{12}
```

$`\widetilde K`$ 是整函数：$`\nu_\pm`$ 是刚才的两个单根，原来的双极点也已消除。由主文 (4)

```math
 \Psi(i/r)=2r^{-1}(1-rk)^2p,\qquad
 \operatorname{Res}_{u=\xi}P=-2\ell r^{-4}(1-rk)^2p.
```

故 $`\gamma\widetilde K(\xi)=-\operatorname{Res}_{u=\xi}P`$，$`\bar P`$ 归一化且为整势，型及多项式增长符合主文 (1) 的规定。后一断言也可由 (12) 直接看出：固定 $`r>0`$，在 $`|z|\to\infty`$ 时 $`\Psi=O_r(|z|^3e^{\sigma|\Im z|})`$，而 $`\Pi(w+z^2)\sim z^4`$。

修补有三个关键性质：
* $`\gamma\sim-16\ell_* r^{-1}p^2`$，故 $`C=O(rp^2)`$ 在每个固定复紧集连同各阶固定导数成立。
* $`C(x_j)=0`$；主文的每个格点值保持不变。这里只保持值，不假定导数仍相切。
* 由 $`K(X)=K(y)=V`$，星行余量增加

```math
 \Delta=C(X)-C(y)
 =-\frac{\gamma V}{(X-\xi)(y-\xi)}+O(p^4)
 =(16\ell_*V_*+o(1))d. \tag{13}
```

其中用 $`R=1+O(p^2/r)`$ 替换带来的绝对误差为 $`O(|\gamma|r^2p^2/r)=O(p^4)`$。

## 2. 把星行盈余换成代价下降

令 $`h=-16\ell_* V_* d/Z_*`$，先把参数 $`\ell`$ 改为 $`\ell+h`$，固定 $`a,r,y`$，仅通过 $`P(0)=0`$ 重新求 $`k`$，相应改变 $`w`$。主文 §2 给出非退化性，$`k,w`$ 只变 $`O(d)`$。对这组新参数重做 (12)，本节带下标 $`h`$ 的量均取新值。§1 的根估计和修补公式对此微扰仍一致成立，它们不要求四式全部成立。

原星行处，未修补的余量从零变为 $`(Z_*+o(1))h`$，因为主文 §2 计算的正是消去 $`k`$ 后对 $`\ell`$ 的偏导。对修补项仍有

```math
 C_h(X)-C_h(y)=(16\ell_*V_*+o(1))d.
```

事实上 $`K_h(X)-K_h(y)=O(d)`$，这一失配只造成 $`O(|\gamma_h|r^2 d)=o(d)`$ 的额外误差。故合计余量是 $`o(d)`$。相邻行余量在 $`y`$ 的导数为 $`O(d+rp^2)`$，且在整个 $`[0,w_h-1]`$ 仍有正的统一二阶下界。故其最小值至多再下降 $`O((d+rp^2)^2)=o(d)`$。

还须保证其他行不会先失效。下列检查均针对 $`\bar P_h`$ 和代价 $`\ell+h`$。

1. 在 $`[0,w_h]`$ 上，主文 §3 的严格凹性、正导数及 $`[0,w_h-1]`$ 上扣除线性项后的严格递增性都保留。上带的唯一接触 $`x_{0,h}`$ 原有一致的二次余量（$`F_r`$ 简单零点的平方）；$`C_h`$ 在此取零，导数 $`O(rp^2)`$，故上带最多越界 $`O(r^2p^4)=o(d)`$。其余离开该点固定邻域的部分有一致严格余量。
2. 对 $`z=\sqrt{u-w_h}\ge\varepsilon`$，其中 $`\varepsilon>0`$ 是任意固定小常数，把余弦载波加上 (12) 的修补后，余弦因子成为

```math
 \cos\theta_h(z)-
 \frac{\gamma_h u R_h(u)}
 {(\ell+h)(u-\xi_h)z(1+r^2z^2)}\sin\theta_h(z).
```

正弦系数一致是 $`O(|\gamma_h|/z)`$，所以合成振幅最多为 $`1+O(\gamma_h^2/z^2)`$。两条带界的误差均为 $`O(\gamma_h^2)(z^2+k_h^2)/z^2=O_\varepsilon(\gamma_h^2)=o(d)`$，与 $`u`$ 无关。特别地，此处 $`\bar P_h(u)+(\ell+h)u\ge 2-o(d)>0`$。
3. $`z=0`$ 原来碰到下带，故不能把上一步的 $`1/z`$ 界硬推至零。此处上带有严格余量（$`k_*<0`$），且 $`\bar P_h(u)+(\ell+h)u`$ 仍大于 1。对正向行 $`(w_*,y')`$，$`0\le y'\le w_*`$，临界时全部严格：取等需同时 $`w_*-y'\ge1`$ 和 $`P_*(y')-\ell_*y'=1+\ell_*`$，但该区间的唯一上带接触 $`x_{0,*}>w_*-1`$。由紧性，选固定充分小的 $`\varepsilon`$，则 $`w_h\le x\le w_h+\varepsilon^2,\ 0\le y'\le x`$ 的正向行均仍严格。

因此正向行在 $`x\le w_h`$ 用相邻余量和凹性，其余用第 2、3 步及全局上带。反向行在小坐标不超过 $`w_h`$ 且间距不超过 1 时由主文 §3 的紧集严格余量；间距至少 1 用全局上带及 $`\bar P_h(u)+(\ell+h)u\ge0`$；小坐标至少 $`w_h`$ 且间距至多 1 时用第 2、3 步和上带。条条误差均为 $`o(d)`$ 乘行质量。保持势不变、代价增加 $`o(d)`$ 即能修复全部约束。这证明

```math
 \lambda(a)\le \ell-\frac{16\ell_*V_*}{Z_*}d+o(d). \tag{14}
```

## 3. 去掉额外零点，插值只剩一个自由量

以下回到未改变参数的 (12)。任取归一化同型整势差 $`H`$。令

```math
 \widetilde J(z)=\frac{\Psi(z)}{r^4\Pi(w+z^2)},\qquad
 \widetilde B_j=B_j/R(x_j).
```

则 $`\widetilde K(u)=-u\widetilde J(\sqrt{u-w})`$，$`\widetilde J`$ 只有物理格点的根，均简单。在主文 §4 的外方形上，$`\widetilde J`$ 与 $`J`$ 渐近等价，不再需要挖孔。对 (10) 用 $`\widetilde J`$ 取代 $`J`$、把 $`X`$ 换成任意 $`u`$、把 $`V`$ 换成 $`\widetilde K(u)`$，外圈积分仍趋零。合并留数给出

```math
 H(u)-\frac{\widetilde K(u)}{\widetilde K(y)}H(y)
 =\widetilde K(u)(u-y)\sum_{j\ge0}
 \frac{(-1)^j\widetilde B_j H(x_j)}
 {x_j(x_j-u)(x_j-y)}. \tag{15}
```

在格点按可去值取极限。式中 $`H(y)`$ 是没有被格点值决定的一个量。

设 $`Q`$ 为任一满足 (1) 的归一化整势，代价 $`L\le\ell`$（由 (14) 可只看这类势），$`H=Q-\bar P`$。取 $`u=X`$，令

```math
 \eta=\frac{\widetilde K(X)}{\widetilde K(y)}=\frac{R(X)}{R(y)}
 =1+O(p^2/r),\qquad
 \widetilde c_j=c_j\frac{R(X)}{R(x_j)}.
```

由 $`\widetilde c`$ 同主文定义 $`\widetilde b,\widetilde Z`$，全为正，且 $`\widetilde Z\to Z_*`$。格点处 $`\bar P=P`$，星行处 $`\bar P`$ 有余量 $`\Delta`$，故 (15) 精确给出

```math
 T_\star+\sum_j\widetilde b_jT_j+\widetilde Z(\ell-L)
    =\Delta+(\eta-1)H(y), \tag{16}
```

这里 $`T_i`$ 是 $`Q,L`$ 在主文接触行上的非负余量。先用 $`H(y)=O(1)`$，左边每项均为 $`O(p^2/r)`$。把格点值由行余量表示，得

```math
 |H(x_0)|+\sum_{j\ge1}\widetilde c_j|H(x_j)|=O(p^2/r).
```

确实，偶格有 $`H(x_j)=(L-\ell)N(R_j)-T_j`$，奇格有 $`H(x_j)=T_j-(L-\ell)N(R_j)+H(x_0)`$，且 $`\widetilde b_0`$ 一致远离零。

**首格锁住自由量。** $`1+L(1+u)-Q(u)`$ 在 $`x_0>1`$ 的固定邻域非负，在 $`x_0`$ 取值 $`T_0`$。由主文 §4 的统一增长界与 Cauchy 估计，其二阶导数一致有界，故一阶导数在 $`x_0`$ 处是 $`O(\sqrt{T_0})`$（沿下降方向作二次估计）。由 $`P'(x_0)=\ell`$ 及 $`C'(x_0)=O(rp^2)`$，

```math
 H'(x_0)=O(p/\sqrt r).
```

再对 (15) 在 $`u=x_0`$ 求导。右边首项用 $`\widetilde K(u)/(x_0-u)`$ 的可去性，导数为 $`O(|H(x_0)|)`$；其余项导数合计 $`O(\sum_{j\ge1}\widetilde c_j|H(x_j)|)`$，因为 $`(x_j-X)/(x_j-x_0)`$ 一致有界，且级数在首格小邻域正规收敛。左边 $`H(y)`$ 的系数 $`-\widetilde K'(x_0)/\widetilde K(y)`$ 一致远离零。因此 $`H(y)=O(p/\sqrt r)`$，从而

```math
 (\eta-1)H(y)=O(p^3/r^{3/2})=o(d).
```

由 (16)、(13) 得 $`\ell-L\le(16\ell_*V_*/Z_*+o(1))d`$，结合 (14) 即证 (11)。

物理格点没有损失一枚；真正新增的是一个插值自由量。先让首格约束锁住它，才足以分辨比所有代数阶都小的偏差。
