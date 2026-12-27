# 十二维：有误差的压底也足够

**研究手稿，未经过同行评审或形式化验证。** 对[原问题](README.md)，本档与[13 维档](thirteen.md)合并得到
```math
 \boxed{p_n=R_n\quad(n\ge12),\qquad
 \min\{6,R_n\}\le p_n\le R_n\quad(n\ge3).}
```
特别地 $`5.946152905984\lt p_{12}\lt5.946152905986`$。固定 $`p=6`$ 时，直到 11 维，每张严格正系数表仍有最优盒；从 12 维开始，有某张表使所有盒都输。

## 1. 绕开障碍而非否定障碍

[十二维障碍](twelve-barrier.md)说，在 $`p=5.94615`$，即使用任意连续报价，也不能同时满足环上界、末端线下界和原始的任意标签超模。本档替换第三项：给每条横线加一个只依赖错位比例的辅助函数，压底后扣回，两份辅助费之差按实际移动体积估计。并交不等式对加过辅助函数的量成立，原量只要求一个有误差的积分不等式。

取 $`n=12,p=R_{12}`$ 及 $`n=11,p=6`$，区间为 $`5.94\le p\le6`$。两档统一用
```math
 c=\log2,\quad d=1/6,\quad A_0=12c,\quad
 M=.334,\quad F=1+M,\quad \alpha=.57,\quad\eta=.87,\quad
 \Lambda=\eta A_0 .
```

* [法向及环](twelve-normal.md)用 $`\lambda=5.8,\ k=1.25`$ 的对偶费用，给出法向 (N)、合并行的 (N)、环账、切向导数和 $`B(t)\le M(t-1+e^{-t})`$。所以第一层投影及大高度的负价估计照旧。
* [补偿压底引理](compensated.md)用同一份价格，证明压底亏损至多 $`.464 V_2`$。[小高度段](twelve-small.md)允许亏损至 $`.50 V_2`$，在 $`0\lt z\le2`$ 证明了 [fifteen.md 式 (1)](fifteen.md)，目标本身不带误差。
* 所有几何量仍是原来的 $`v=\delta/(2c),\ f=l-v`$。第二层用 [fifteen.md §2](fifteen.md) 的辅助行 $`\Lambda`$ 和高度 $`v/\eta`$。下文也给出可复用于[十一维档](eleven.md)的大段判据。

## 2. 联合熵可以从四分之一开始

令 $`b`$ 为坏行在非空行中的比例。设 $`T_2\le C\mathcal H`$，且该式也能用于只取坏行并将其测度归一后的图。本页用 [lower-second.md](lower-second.md) 的 $`C=.78`$。取
```math
 C_b=\min\{A_0(1-b),-2\log b\}.
```
当 $`1/4\le b\le1`$ 时，$`-2\log b\le2(1-b)/b\le8(1-b)`$，故 $`C_b=-2\log b`$。用 $`-\log b`$ 在 $`[1/4,1]`$ 上的弦得到
```math
 \rho C_b=d\frac{-\log b}{\log2}\le\tfrac83d(1-b)
 \le\tfrac12(1-b),\qquad \rho C_b\le2d=1/3 ,
 \quad \rho=d/(2c).
```
这正是 [joint.md 式 (2)](joint.md) 的逐列证明所需的估计。按该页 §3 在坏行内归一化，保留同一 $`C`$，得
```math
 \mathcal H^*\ge C_b V_2+\frac{2}{3C}T_2\qquad(b\ge1/4).\qquad (1)
```

## 3. 大高度段的一般判据及本档证书

用 [fifteen.md 式 (1)、(3)](fifteen.md) 的 $`h,h_2,D,s`$。为便于复用，记 $`A_{\mathrm{pay}}`$ 为实际允许的第二层端点倍数，本页为 $`A_0`$。换尺度时总是 $`\Lambda=\eta A_{\mathrm{pay}}`$；只有 $`h_2`$ 的前因子用 $`\alpha A_{\mathrm{pay}}`$，$`D`$ 与 $`s`$ 仍按该页式 (3) 计算。原交叠处始终用 $`A_0`$。取
```math
 a=1-Fh,\quad u=1+a,\quad L=1-\tfrac98 Fh,\quad N=L-C h_2 .
```
在 $`2\le z\le32`$ 证明
```math
 a,D,N>0,\qquad \tfrac23L>C h_2,
```
并同时验
```math
 s\ge\max\{0,Fu\log[u/(a+Db)]-J C_b\}
 \quad\begin{cases}
 J=N & 0<b\le1/4,\\
 J=L & 0<b\le1 .
 \end{cases}\qquad (2)
```
这里 $`J`$ 只是交叠系数。第二行只用于 $`b\ge1/4`$，检验时放宽到整段。因为第一行直接用 $`L\mathcal H^*-h_2T_2\ge N C_b V_2`$，第二行则由 (1) 得 $`L\mathcal H^*-h_2T_2\ge L C_b V_2`$，所以沿用 [thirteen.md §2](thirteen.md) 即可。$`b=0`$ 仍由好行估计处理。

**区间计算。** $`7.2\lt\Lambda\lt7.4`$，故 $`2^{-14}\lt x=(\Lambda/z)^p\lt2^{12}`$。以相邻二次幂为初始闭片。每片涵盖整个 $`[5.94,6]`$，$`1/z=x^{1/p}/\Lambda`$ 的上界截到 $`1/2`$；用 [thirteen.md §3](thirteen.md) 的同一组单调性，分别在上述两段验仿射支端点和对数支极值。[verify_twelve.py](verify_twelve.py) 默认 469 盒、(2) 余量 $`\ge4.5712\cdot10^{-8}`$，加密两次 1876 盒、余量 $`\ge1.011337\cdot10^{-6}`$。

**无穷端。** 取 $`\tau=z^{-p},\ X=(1+\tau)^\gamma,\ Y=X/(1+x)^\gamma`$。当 $`z\ge32`$ 时 $`x\lt1/32,\ \tau\lt10^{-6},\ .82\lt\gamma\lt.834`$，有
```math
 1\le X<1.001,\qquad .969<Y\le1,\qquad .98<D<1.001,\qquad
 h\le \frac{1.001}{.82\cdot32},\qquad
 h_2\le\frac{\alpha A_{\mathrm{pay}}\cdot1.001}{.82\cdot32}.
```
故 $`a\gt.94,\ N\gt.79`$。对所有 $`b`$ 只用 $`J=N`$。由 $`2N(a+D)\gt FuD,\ A_0N\gt Fu\log(u/a)`$，只需验 $`b=1`$。令 $`k=1-D`$，仍有
```math
 s>.999\alpha xY/\eta,\quad k\le\alpha\gamma xY,\quad k/u<.01,
 \quad F\eta\gamma<.999\cdot.99 .
```
按 [fifteen.md §4](fifteen.md) 的对数比较即得 (2)。有理常数都在大段证书内检查。

## 4. 合回原问题

两段使用同一价格和同一固定的 $`\alpha,\eta`$。平片目标对每个正 $`z`$ 成立，取 $`z\to\infty`$ 得单独投影上界；回到带权积分得真实行预算。由 [README.md §§2.2–2.3](README.md) 的固定面合并、平衡流拆环、面片判据，得到原问题所需下界。再用[矩形反例](../../high-limit/rect-limit.md)、[指数与维数单调性](../../high-limit/threshold.md)及 13 维以上结果，即得页首结论。端点 $`R_{12}`$ 的包围由[矩形证书](../../high-limit/rect_limit.py)给出。

本档脚本：[法向](verify_twelve_normal.py)、[小段](verify_twelve_small.py)、[补偿与大段](verify_twelve.py)。[障碍证书](verify_twelve_barrier.py)仍有效，但不参与本档正向证明。
