# 周期核：任意短的区间都能检出大导数

[加托研究入口](README.md) · [数学考古首页](../README.md)

**加托 §§45–46 的第二轮推演。** [刊本印刷 pp.94–96](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=26) 的问题是把一条曲线压缩 $`n`$ 倍、按 $`1/n!`$ 加权叠起来。[第一轮](dilations.md)已解决原点；这里问：如果只看离原点很远的一小段，各项能否抵消得恰好让这段曲线解析？

**对周期核，不能。** 不必规定 Fourier 频率稀疏，也不必同相位。我们能在每一小段上找到任意高阶的大导数，但每次找到的点未必相同。下面分清这两件事。以下证明不归给原作者或整理者。

## 1. 精确命题

设 $`\varphi`$ 是周期为 $`T>0`$ 的复值函数，在 $`|\operatorname{Im}z|<1`$ 上全纯，且至少有一个边界点不能作局部全纯延拓。周期性自动给出每个闭子带上的有界性。写

```math
\omega=2\pi/T,\qquad
\varphi(x)=\sum_{m\in\mathbb Z} a_m e^{i\omega m x},
\quad M_r=\sum_{n\ge1}n^r/n!.
```

对任意实序列 $`b_n`$，令

```math
g_b(x)=\sum_{n\ge1}\frac{\varphi(b_n+nx)}{n!}.
```

加托的限制对应 $`b_n=0`$。我们证明更强的结论：把上式展开后，允许每一对 $`(m,n)`$ 有独立的实相位 $`\theta_{m,n}`$，即改看

```math
U_\theta(x)=\sum_{m\in\mathbb Z}\sum_{n\ge1}
\frac{a_m}{n!}e^{i(\omega mn x+\theta_{m,n})}.
```

取 $`\theta_{m,n}=\omega m b_n`$ 即恢复 $`g_b`$。所有相位均与 $`x`$ 无关。

**定理。** $`U_\theta`$ 在实轴上光滑。对任意长度为正的实闭区间 $`I`$，

```math
\boxed{\displaystyle
\limsup_{r\to\infty}
\left(\frac{\|U_\theta^{(r)}\|_{L^\infty(I)}}{r! M_r}\right)^{1/r}=1 .}
\tag{1}
```

事实上存在一条只依赖于原核的阶数子列，沿这条子列对每个固定 $`I`$，括号开根后的量关于全部相位一致趋于 1。

两个推论：

- $`U_\theta`$ **在任何实点都没有解析邻域**。若某点附近实解析，取其中一个有正长度的小闭区间，柯西估计给 $`\|U_\theta^{(r)}\|\le C^{r+1}r!`$，与 (1) 矛盾。这里 $`M_r^{1/r}\to\infty`$，只取任意固定的第 $`n`$ 项再让 $`n`$ 增大即知。
- 对每组固定相位，**在一个稠密 $`G_\delta`$ 集上**，把 (1) 中的区间范数换成点值绝对值，结论仍成立，因而这些点的形式泰勒半径为零。事实上设 $`Q_r(x)=(|U_\theta^{(r)}(x)|/(r! M_r))^{1/r}`$。由 (1)，每个 $`\bigcup_{r\ge h}\{x:Q_r(x)>1-1/j\}`$（$`j\ge2,h\ge1`$）开且稠密，取可数交用 Baire 定理，再用下文全局上界。这不推出每一点都满足，也不推出满测度。

**证明的关节。** 同一整数频率可能由很多对 $`mn`$ 得到。先用一个大素因子保证：若目标频率被另一对抵消，就能从那一对构造第二个不易抵消的频率。再在指定小区间内，用有限次平移消掉近频，反复取平均压住远频。前一步防止同频抵消，后一步防止不同频率在小区间里合谋抵消。

## 2. 选出一阶及其主要倍数

对任意 $`0<\rho<1`$，沿平行于实轴的直线移积分路径，得到 $`|a_m|\le C_\rho e^{-\rho\omega|m|}`$。Fourier 展开也可直接由变量 $`w=e^{i\omega z}`$ 上圆环的 Laurent 展开得到。因此每个固定阶数都可在实轴上一致绝对逐项求导。且

```math
\limsup_{|m|\to\infty}|a_m|^{1/|m|}=e^{-\omega};
```

否则 Fourier 级数会在更宽的带内正常收敛，矛盾。取 $`|\ell|\to\infty`$ 使 $`\log |a_\ell|=-R+o(R)`$，其中 $`R=\omega|\ell|`$。

取素数 $`p\asymp R/\log^2 R`$（对 $`\lfloor R/\log^2 R\rfloor`$ 用 Bertrand 定理即可），再令

```math
s=\text{最接近 }R/(p\log R)\text{ 的整数},\qquad
N=ps,\qquad r=\lceil N\log N\rceil.
```

于是 $`s\asymp\log R`$，$`N\sim R/\log R`$，$`r\sim R`$，$`p\asymp N/\log N`$。只需大 $`R`$，可进一步选取严格递增的 $`r`$。

对这一阶记

```math
A_j=|a_j|(\omega |j|)^r,\qquad
A_*=\max_j A_j=A_m,\qquad B_n=n^r/n!,\qquad P=A_*B_N.
```

下标 $`m`$ 可正可负；对 $`r\ge1`$ 零频率没有贡献。单个 $`(j,n)`$ 对导数的贡献模为 $`A_j B_n`$。

### 核频率一侧

全局有

```math
\sum_j A_j\le \frac{2 C_\rho e^{\rho\omega}}{\omega}
\int_0^\infty t^r e^{-\rho t}dt
=\frac{2 C_\rho e^{\rho\omega}}{\omega}\frac{r!}{\rho^{r+1}}.
\tag{2}
```

逐个比较 $`[\omega j,\omega(j+1)]`$ 上的积分即可。乘以 $`M_r`$，取 $`r`$ 次根后令 $`\rho\uparrow1`$，得到 (1) 的上界，对所有阶数和相位适用。

沿所选子列，$`\log(A_\ell/r!)=-R+r+r\log(R/r)+o(r)=o(r)`$，故由 (2) 有

```math
A_*/r!=\exp(o(r)),\qquad |m|=O(r),\qquad \sum_j A_j=O(r)A_* .
\tag{3}
```

说明后两点：取 $`\rho=1/2`$，若 $`u=\omega|j|/r`$ 大到使 $`1+\log u-u/2\le-u/4`$，由 $`r!\ge(r/e)^r`$ 得 $`A_j/r!\le C_{1/2}e^{-\omega |j|/4}`$。这段尾和指数小于 $`A_*/r!`$，余下仅 $`O(r)`$ 项。

### 伸缩倍数一侧

对 $`0\le d\le1`$，有统一上界

```math
\sum_{|n-N|\ge dN} B_n\le C N B_N e^{-r d^2/8},
\qquad B_n\le eB_N .
\tag{4}
```

事实上 $`\log(n!/N!)\ge(n-N)\log N`$ 在 $`N`$ 两侧都成立。令 $`z=(n-N)/N`$，$`\eta=r-N\log N\in[0,1)`$，得

```math
\log(B_n/B_N)\le-r[z-\log(1+z)]+\eta z.
```

用 $`z-\log(1+z)\ge z^2/[2(1+|z|)]`$。在 $`|z|\le1`$ 时右边至多 $`1-rz^2/4`$；在 $`z>1`$ 时至多 $`-rz/8`$（大 $`r`$），后者是几何尾，公比 $`e^{-r/(8N)}\to0`$。这就得到 (4)。特别地 $`B_N\le M_r\le C N B_N`$。

因此

```math
\frac{P}{r!M_r}=\exp(o(r)),\qquad
\sum_{j,n}A_j B_n\le C rN P .
\tag{5}
```

## 3. 排除同频抵消：一个素数、两个候选频率

令 $`c_k`$ 为 $`U_\theta^{(r)}`$ 在整数标号 $`k`$ 处的 Fourier 系数，即对所有 $`jn=k`$ 的项含相位相加。取很窄的倍数带

```math
|n-N|\le \gamma N,\qquad \gamma=(\log N)^{-4}.
```

由 (3)–(4)，带外**所有**导数项的绝对值之和至多 $`C rN P\exp(-r\gamma^2/8)=o(P)`$。此处需要 (3) 中的多项式因子，仅有 $`\exp(o(r))`$ 不够。

先看 $`k=mN=mps`$。$`(m,N)`$ 的模恰为 $`P`$。带内若另有 $`n\ne N`$ 整除 $`k`$，则 $`p\nmid n`$，因为不同 $`p`$ 的倍数间距为 $`p>\gamma N`$。于是 $`n\mid ms`$。整数

```math
h=ms/n
```

落在一个长度至多 $`2\gamma |m|s/[N(1-\gamma^2)]=O(\gamma\log^2 N)=o(1)`$ 的区间里。故这种 $`n`$ **至多一个**，且 $`|h|=O(\log^2 N)`$。相应的核频率为 $`ph`$。

若 $`|c_k|\ge P/4`$，成功。否则由三角不等式，刚才那一对必须存在且 $`A_{ph} B_n\ge P/2`$，从而 $`A_{ph}\ge A_*/(2e)`$。改看

```math
k'=phN=p^2hs.
```

这次 $`(ph,N)`$ 的模至少为 $`P/(2e)`$。若带内仍有其他 $`n'\ne N`$ 整除 $`k'`$，同理 $`p\nmid n'`$，所以 $`n'\mid hs`$。但 $`0<|hs|=O(\log^3 N)`$，而 $`n'\sim N`$，不可能。带外仍只有 $`o(P)`$。

综上，可选出一个整数 $`k_0`$（随相位可变）使

```math
|c_{k_0}|\ge P/(4e)
\tag{6}
```

对所有充分大的所选阶数都成立。

## 4. 从全局系数回到任意短区间

仅有 (6) 还不能判断局部解析性。取 $`I`$ 的中心 $`x_0`$，写 $`a=\omega |I|/2>0`$。在 $`|y|\le a`$ 内检验

```math
V(y)=e^{-ik_0y}U_\theta^{(r)}(x_0+y/\omega).
```

常数项为 $`c_{k_0} e^{i\omega k_0 x_0}`$。我们要造支撑在 $`[-a,a]`$ 的复测度 $`\mu`$，记 $`\widehat\mu(t)=\int e^{ity}d\mu(y)`$；它保留常数项，同时其余项的总影响为 $`o(P)`$。

**近频稀疏。** 取固定小数 $`0<\delta<1/2`$，稍后只按区间选定。这里使用比第三节更宽的带 $`|n-N|\le\delta N`$。令

```math
S=\{jn-k_0:j\in\mathbb Z,\ |n-N|\le\delta N,\ n\in\mathbb N,\quad
0<|jn-k_0|\le N\}.
```

固定 $`n`$，间距至少 $`N/2`$，长度 $`2N`$ 内至多 5 个数。故不同非零整数的个数 $`J=|S|\le5(2\delta N+1)\le15\delta N`$（充分大 $`N`$）。

**平移消近频。** 对每个 $`t\in S`$，令

```math
\nu_t=\frac{\delta_{1/N}-e^{it/N}\delta_0}{1-e^{it/N}},
```

这里 $`\delta_y`$ 表示点质量。则 $`\widehat\nu_t(0)=1,\ \widehat\nu_t(t)=0`$，总变差 $`\|\nu_t\|\le\pi N/|t|`$。把这些测度卷积成 $`\nu`$；空集时取 $`\delta_0`$。它的支撑在 $`[0,J/N]`$，且

```math
\|\nu\|\le\frac{(2\pi N)^J}{J!}
\le (2\pi e N/J)^J\le e^{\beta N},
\qquad
\beta=15\delta\log\frac{2\pi e}{15\delta}.
\tag{7}
```

第一步因为非零整数绝对值至多重复两次，第 $`l`$ 小的至少为 $`l/2`$。末步取 $`15\delta<1`$，用 $`u\log(2\pi e/u)`$ 在 $`0<u<1`$ 递增。$`J=0`$ 时直接用 $`\|\nu\|=1`$。

**盒平均压远频。** 设 $`\sigma`$ 为 $`[-2/N,2/N]`$ 上的均匀概率测度；当 $`|t|>N`$，有 $`|\widehat\sigma(t)|=|\sin(2t/N)/(2t/N)|\le1/2`$。取

```math
L=\lfloor aN/4\rfloor,\qquad \mu=\nu*\sigma^{*L}.
```

固定 $`\delta`$ 足够小，使 $`15\delta<\min(1,a/2)`$ 且 $`\beta<a\log2/8`$，这是可行的，因为 $`\beta\to0`$。于是 $`\mu`$ 支撑在 $`[-a,a]`$，总变差不超过 $`e^{\beta N}`$，在 0 的变换为 1、在 $`S`$ 上为 0；对 $`|t|>N`$ 有

```math
|\widehat\mu(t)|\le2e^{-a(\log2)N/8}.
```

**总误差。** 远频由 (5) 合计至多 $`2C rN P e^{-a(\log2)N/8}=o(P)`$。非零近频中，宽带内全部消掉；宽带外由 (3)–(4) 及 (7) 合计至多 $`C rN P e^{-r\delta^2/8+\beta N}=o(P)`$，因为 $`r/N\sim\log N\to\infty`$。这些估计对 $`k_0`$、$`x_0`$、相位均无依赖。

故由 (6)

```math
e^{\beta N}\|U_\theta^{(r)}\|_{L^\infty(I)}
\ge \left|\int V\,d\mu\right|
\ge P/(4e)-o(P)\ge P/(8e).
```

将两边除以 $`r! M_r`$ 后取 $`r`$ 次根，由 (5) 和 $`N=o(r)`$ 得到所需下界 1。与 (2) 配合即证 (1)。

## 5. 可以带走的部分与断点

1. 只用了**至少一个**边界奇点，不要求两条自然边界。若最大对称带的半宽为有限正数 $`d`$，缩放自变量即可把 (1) 的常数从 1 改成 $`1/d`$。
2. 这里的关键不是每个高阶导数都大，而是**任给一小段，存在同一条阶数子列，在每一阶都能在该段找出一个足够大的点值**。点可随阶数移动。稠密 $`G_\delta`$ 结论也未固定某一预先指定的非零点。
3. 不可直接把证明套到非周期核。第三节依赖整数频率的整除关系，第四节依赖近频的间距与个数。没有这两项，本证明既不能排除同频抵消，也无法给平移滤器的总变差同样的上界。
