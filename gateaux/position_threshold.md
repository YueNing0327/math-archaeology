# 每个位置各有一条临界线：把局部导数估计拼成同一个核

[第三轮的常数门槛](threshold.md) · [原等号证明](endpoint.md) · [反方向的窗口输运](transport.md) · [同时控制所有区间](simultaneous_intervals.md)

让一条曲线在左边有更多细节，在右边平一些。若把左边的最高增长率也算到右边头上，可能错过本来做得到的情形。下面只把每处的增长率与**它自己所在位置**的门槛比较。难处在于：每个小区间可以另选一个核，不等于找到一个核来管全段。

## 1　位置判据

固定 $`I=[l,r]\subset(0,\infty)`$，$`l<r`$。沿用加托的伸缩和及本线的增长率

```math
 T\varphi(x)=\sum_{n\ge1}\frac{\varphi(nx)}{n!},\quad
 M_k=\sum_{n\ge1}\frac{n^k}{n!},\quad
 D_J(h)=\limsup_{k\to\infty}
 \left(\frac{\sup_J|h^{(k)}|}{k!M_k}\right)^{1/k},\qquad
 d_h(x)=\inf_{x\in\operatorname{int}J}D_J(h).
```

$`h`$ 是 $`I`$ 某开邻域上的实光滑函数，$`J`$ 为此邻域内的正紧区间。$`d_h`$ 是**附近的统一增长率**，不是仅在一点取导数。两端也看双侧，但只要求在 $`I`$ 上匹配。记

```math
 R=r/l,\qquad \alpha=\frac{\log R}{1-1/R},\qquad
 Q_I(x)=\frac{4\alpha\,l/x}{(1+\alpha-\log(x/l))^2}.
```

**位置判据。** 给定半宽 $`w>0`$。若

```math
 \boxed{\quad w\,d_h(x)\le Q_I(x)\qquad (x\in I),\quad}                 \tag{1}
```

则有同一个核 $`\varphi`$，在 $`|\operatorname{Im}z|<w`$ 全纯、每条更窄的闭子带上有界、实轴上实值，上下两条直线都为自然边界，且 $`T\varphi=h`$ 于 $`I`$。可在任意多处取等。没有要求在某一固定稍大区间上也满足 (1)。

这个条件对单条曲线只是充分的。它作为对整类目标的保证不能放宽：见[全区间定理](simultaneous_intervals.md)。

**换单位。** 若 $`\widetilde h(u)=h(wu)`$，则 $`d_{\widetilde h}(u)=w d_h(wu)`$ 且 $`Q_{I/w}(u)=Q_I(wu)`$。若 $`T\psi=\widetilde h`$ 于 $`I/w`$，则 $`\varphi(z)=\psi(z/w)`$ 满足原要求。故以下只证 $`w=1`$。

**旧常数在哪里？** 令 $`A=\log l,\ B=\log r,\ y=\log x`$，

```math
 a^2=\frac{e^{-A}-e^{-B}}{2(B-A)},\quad a>0,\qquad
 K=aA+a+\frac{e^{-A}}{2a}=aB+a+\frac{e^{-B}}{2a}.
```

$`K-aB>0`$，而 $`Q_I(e^y)=2e^{-y}/(K-ay)^2`$。对数导数 $`-1+2a/(K-ay)`$ 由负变正，故最小值在 $`y_*=A+\alpha-1`$，等于 $`\alpha e^{1-\alpha}`$。第三轮用的是这条曲线的最低点。这里保留整条曲线。

## 2　先约定调用已有证明的接口

令 $`s(t)=\sqrt{|t|\log(e+|t|)}`$，$`z(t)=t-ia s(t)`$。对 $`I`$ 上任意有限个点质量的复线性组合 $`\mu`$，记 $`M(\zeta)=\int x^\zeta d\mu(x)`$。只须找到一个局部有界的非负 $`E(t)`$，不依赖 $`\mu`$，使

```math
 \left|\int h\,d\mu\right|
 \le\frac1{2\pi}\int_{\mathbb R} E(t)\,|M(a s(t)+it)|\,|z'(t)|dt,\qquad
 E(t)\le\exp[-K s(t)+o(s(t))].                                      \tag{2}
```

理由见[等号校正 §§2–6](endpoint.md)。具体说，把 $`\log E+K s+3\log(1+|t|)`$ 的正部用非负、非降、1-Lipschitz 的次线性函数 $`q(s)`$ 盖住（零值取对数为负无穷）。由 (2)，

```math
 |\textstyle\int h\,d\mu|\le C\sup_t e^{-Ks(t)+q(s(t))}|M(as(t)+it)|.
```

$`z'`$ 在零点的奇性可积。此后的大频率试探、单个变权 Hilbert 空间、低频紧性和自然边界补项只用这个上界，不再要求 $`E`$ 是某个固定窗的变换。这里 $`K`$ 就是该文的 $`c`$，没有更换试探的倾角或端点代价。

若 (1) 严格，有限分片已够。等号时不能先解每个窄带问题再假定它们相容，也不能把目标在区间外的增长率当成区间内的。以下安排一组随频率收窄的空间窗，得到一个共同的 (2)。

## 3　每一档允许单独选窗

写 $`H(y)=h(e^y)`$。对整数 $`j\ge1`$，要找同在一个固定紧集内、绝对值统一有界的光滑截窗 $`H_j`$，某个 $`r_j>0`$ 和 $`T_j<\infty`$，满足

```math
 \begin{aligned}
 H_j&=H \quad\text{在 }[A-2r_j,B+2r_j],\\
 |\widehat H_j(z(t))|&\le e^{-(K-1/j)s(t)}\quad (|t|\ge T_j).
 \end{aligned}                                                     \tag{3}
```

约定 $`\widehat f(z)=\int f(y)e^{-izy}\,dy`$。对每个 $`y\in[A,B]`$，由 (1) 先取足够靠近 $`d_h(e^y)`$ 的正数 $`D>d_h(e^y)`$，再取充分小的正紧区间 $`J`$，使 $`e^y\in\operatorname{int}J`$、$`D_J(h)<D`$，并且存在 $`L>e^{\sup\log J}D`$ 满足

```math
 a\inf\log J+\sqrt{2/L}>K-1/(2j).
```

可令所有 $`J`$ 在预先固定的紧邻域内。有限选取 $`4/3`$ 阶 Gevrey 窗 $`0\le\psi_i\le1`$，各支于对应 $`\log J`$ 内部，等于 1 的内芯覆盖 $`[A,B]`$ 的一个开邻域。乘上 $`1-\prod_i(1-\psi_i)=\sum_i\psi_i\prod_{m<i}(1-\psi_m)`$ 后即取为 $`H_j`$，并在外补零。

对每一片 $`F_i=H\psi_i\prod_{m<i}(1-\psi_m)`$，由[无损链式估计 §3](tilted.md)得 $`\|F_i^{(k)}\|_\infty\le C_i L^k k! M_k`$。直接按复频分部积分，利用 $`|z(t)|\ge|t|`$，

```math
 |\widehat F_i(z(t))|\le C'_i e^{-a s(t)\inf\log J}\,
                  L^k k!M_k/|t|^k .
```

代入 $`k=\lfloor s(t)/\sqrt{2L}\rfloor`$ 和 $`(k!M_k)^{1/k}\sim k^2/(e^2\log k)`$，最后因子的对数是 $`(-\sqrt{2/L}+o(1))s(t)`$。取足够大的 $`T_j`$ 吸收有限项及余量，就有 (3)。**没有**要求 $`r_j`$ 有正下界或 $`T_j`$ 增长可控。

## 4　小支撑的分频让每一档都能换窗

取实偶 $`\theta\in C_c^\infty([-2,2])`$，在 $`[-1,1]`$ 上等于 1。再取实偶 $`4/3`$ 阶 Gevrey 窗 $`\chi`$，支于 $`[-1,1]`$ 且 $`\chi(0)=1`$。令 $`\check\theta`$ 为逆 Fourier 变换，$`N_n=2^n,\ \delta_n=1/n`$，取

```math
 k_n(y)=N_n\check\theta(N_n y)\chi(y/\delta_n),\qquad
 \Phi_n(z)=\widehat k_n(z),\qquad \Psi_n=\Phi_n-\Phi_{n-1}\quad(n\ge2).
```

$`k_n`$ 支于 $`[-\delta_n,\delta_n]`$。因 $`N_n\delta_n\to\infty`$ 且 $`\int\check\theta=1`$，代换 $`v=N_ny`$ 后支配收敛给 $`k_n*H_1\to H_1`$ 一致。空间上不是近似支撑，而是精确截断。

**复频尾。** 取 $`\gamma=3/4`$。对 $`\chi`$ 分部积分并优化阶数得

```math
 |\widehat\chi(w)|\le C\exp(|\operatorname{Im} w|-c|w|^\gamma).
```

乘积化卷积给

```math
 \Phi_n(z)=\frac1{2\pi}\int\theta(\xi/N_n)\delta_n\widehat\chi(\delta_n(z-\xi))\,d\xi .
```

将 $`\theta`$ 换成常数 1，积分就等于 1：这是对 $`\chi(y/\delta_n)e^{(\operatorname{Im}z)y}`$ 在零点作实频反演。令 $`u=|t|`$、$`s=s(t)`$，故

```math
 |\Psi_n(z(t))|\le C e^{a s/(n-1)}
 \begin{cases}
 1,&N_n/4\le u\le4N_n,\\
 \exp[-c((u+N_n)/n)^\gamma],&\text{其余}.
 \end{cases}                                                        \tag{4}
```

高端同时估两个 $`\Phi`$，低端同时估两个 $`1-\Phi`$；与相应实频积分支集的距离至少为 $`u+N_n`$ 的固定正倍数。积分尾的幂次损失并入较小的 $`c`$。

**精确替换。** 取充分大的 $`n_0`$。对 $`n>n_0`$ 选趋于无穷的 $`j(n)`$，慢到

```math
 \delta_{n-1}\le\min(r_1,r_{j(n)}),\qquad T_{j(n)}\le N_n/4 .
```

每个固定 $`j`$ 最终一定可选，可按档排递增的起始编号。对 $`y\in[A,B]`$，

```math
 H(y)=(k_{n_0}*H_1)(y)+
    \sum_{n>n_0}\bigl((k_n-k_{n-1})*H_{j(n)}\bigr)(y).                \tag{5}
```

先全部用 $`H_1`$，有限部分和就是 $`k_n*H_1`$。再看每项的支撑，实际只用到两窗都与 $`H`$ 一致的地方，故更换不会改动该项。这就是可以更换外侧延拓、而不改变两端原值的原因。

## 5　合成一个上界

把 (5) 的每一项分别 Fourier 反演，与 $`\mu`$ 配对，再把积分移到 $`z(t)`$。这是逐项变形：对固定的 $`n`$，竖边上两个紧支因子及 $`M`$ 至多付 $`e^{O(s)}`$，而 $`\Phi_n`$ 还给 $`e^{-c_n |t|^\gamma}`$；故竖边趋零。零点处的路径分两半即可。取

```math
 E(t)=|\Phi_{n_0}(z(t))\widehat H_1(z(t))|
       +\sum_{n>n_0}|\Psi_n(z(t))\widehat H_{j(n)}(z(t))|.
```

- 近带 $`N_n/4\le u\le4N_n`$ 至多五项。因 $`T_{j(n)}\le u`$，(3)(4) 使各项至多为 $`C\exp[(-K+1/j(n)+a/(n-1))s]`$。
- 其余各带用 $`\sup_j|\widehat H_j(z(t))|\le C e^{Cs}`$，这是同一紧支集和统一有界性给的。对 $`u\ge2`$，$`(u+2^n)/n`$ 同时不小于 $`2^n/n`$ 和 $`c u/\log(e+u)`$；后一式分 $`n\le 2\log_2 u`$ 与其余情况即可。把指数衰减分两半，远带总和至多

```math
 C\exp[Cs-c'(u/\log(e+u))^\gamma]\sum_{n\ge2}e^{-c'(2^n/n)^\gamma}.
```

该和有限，外面的负项比 $`s`$ 增长更快。固定基带也有同样所需的衰减。紧频段上一致收敛。

这就给出 (2) 的包络。因 $`|M(as+it)|\le\|\mu\|_{\rm TV}e^{aBs}`$ 且 $`K-aB>0`$，绝对积分有限，因此可以对逐项变形求和。依第 2 节得到一个核，证明完成。

**可移用的一步。** 这套分频并不要求 $`H_j`$ 在区间外彼此一致。需要的是相同的紧支集上界、每一档有一圈正宽的公共取值、每档在曲线上有 (3)，以及乘子尾的指数大于 $`s(t)`$ 的增长级别。空间窗收窄解决了“换一份延拓是否改动目标”，分频解决了“每份延拓的好估计从不同频率才开始”。这里既未使用单纯的单点导数增长率，也未假设可以把任意单侧导数列无损地延到另一侧。
