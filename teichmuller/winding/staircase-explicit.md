# 从第 1 级到无穷：一个可用的稀疏阈值

[稀疏阶梯证明](staircase-sparse.md)中的充分稀疏阈值可以明确取为
```math
 \boxed{B_0=2^{26}.}
```
因此[主文](staircase.md)取的同一个 $`B`$，已能保证**每一对相邻整数恰好换挡一次**。仍以 $`\lambda`$ 表示数据缝的逆双极长度，$`\lambda'\gt\lambda\ge1`$，$`\ell=\log(\lambda'/\lambda),\ w=(\lambda'-\lambda)/\lambda`$。

沿用稀疏证明的测度 $`\mu_i,\nu_i,\omega_i,\mu_i^0`$ 和质量 $`a_0,c,\kappa,o_i`$（本篇 $`a_0=Q_A(H_A)`$，不是[窄缝极限](staircase-strip.md)中的极限 $`a`$）。记
```math
 R=1/(4B)\le2^{-28},\qquad r=R/4,\qquad \eta=10^{-6}.
```

## 1. 足够用的变化量

下列界按全变差计，移动圈按圆心角识别。
```math
 \begin{array}{c|cc}
 \text{测度}&\text{范数上界}&\text{变化范数上界}\\ \hline
 \mu_i-\mu_i^0,\ \nu_i &\eta&\eta\ell\\
 \omega_A&10^{-4}&\eta\ell\\
 \omega_D&10^{-4}&10^{-4}\ell
 \end{array}
 \qquad
 \|\Delta\mu_D^0\|\le5(\lambda'-\lambda).
 \qquad (20)
```
最后一项直接用稀疏证明 §3.3 的泊松密度：$`v=e^{-1/\lambda}`$ 满足 $`v'/(1-v)=1/[\lambda^2(e^{1/\lambda}-1)]\le1/\lambda`$，密度对数导数至多 $`5/\lambda`$，质量为 $`\lambda`$。

**远场常数。** 在离相应中点至少 $`3/16`$ 时，记 $`\alpha=\cosh(1/\lambda)`$，有
```math
 |V_i|\le256 R y,\qquad |\partial_\alpha V_D|\le256 R y,\qquad y=\Im z\ge0. \qquad (21)
```
由稀疏证明 (5) 的反双曲正切式，分母 $`P`$ 至少为 $`9/256`$，两种 $`\sinh\sigma_i/\sigma_i`$ 都小于 2，自变量绝对值小于 $`10^{-5}`$，用 $`\mathrm{artanh}(t)/t\le2`$ 即得第一式。数据洞求导时 $`\partial_\alpha(\sinh\sigma/\sigma)\le1/2`$，$`|\partial_\alpha P|\le4r^2`$。令 $`v=4r^2y^2(\alpha^2-1)/P^2`$，则 $`|\partial_\alpha v|\le 16r^2/P^2+8r^2v/P\lt10^{-10}`$，$`\mathrm{artanh}(\sqrt v)/\sqrt v`$ 及对 $`v`$ 的导数都小于 2，代入即得第二式。

由最大值原理 $`0\le H_i\le V_i`$，$`|F_i|=|H_i-V_i|\le256 R y`$（本圈取零，其他边界用 (21)）。故在第 $`i`$ 洞附近，$`F_i`$ 和 $`H_k,\ k\ne i`$ 都在本洞取零，模分别不超过 $`256 R y`$。

**移动洞附近。** 在以洞半径为单位的坐标上，取上洞圆周一点，高度为 $`\rho\le5`$。参见稀疏证明 §3.1，奇反射到该点半径 $`\rho/32`$ 的圆盘，两场的模各至多 $`512R^2\rho`$。由圆盘梯度估计 $`|\nabla h|\le2\sup|h|/\text{半径}`$，在半径 $`\rho/64`$ 内各自梯度至多 $`65536R^2`$。法导乘弧长在缩放后不变，故内圈第一列成立。

令 $`\delta=|\alpha'-\alpha|,\ g=\alpha'-1`$，先取 $`\delta\le g/1000`$ 的小步，且 $`\delta/g\le4\ell`$（由稀疏证明 §3.2 的对数导数界），$`\delta\le2\ell`$。在公共域，移动数据弧上的变化量用刚才的梯度界，在其他边界用 (21)。最大值原理给出
```math
 |\Delta H_A|\le65536R^2\delta,\qquad
 |\Delta F_D|\le(65536R^2+256Ry)\delta. \qquad (22)
```
在数据圈附近把两几何按圆心平移对齐。在旧圈点半径 $`\rho/512`$ 的外侧邻域，比较同一点再移动 $`\delta`$，在两外部的公共部分由 (22) 和梯度界，差各至多 $`200000 R^2\delta`$。若其中一步落入新洞的薄片，则两边都在各自零边值的 $`\delta`$ 邻域，仍有同一界。这里高度至多 $`6R`$，且 $`\rho/512+\delta\lt(\rho-\delta)/64`$。正如稀疏证明 (8)，再过对齐的零值圈反射，半径 $`\rho/2048`$ 内仍满足该界。法导差各至多
```math
 4096\cdot200000 R^2\delta/\rho
 \le 4\cdot4096\cdot200000 R^2\ell <\eta\ell .
```
在固定 $`A`$ 圈直接用 (22) 加上 (21)，$`H_A,H_D`$ 的差各不超过 $`(65536+512\cdot6)R^2\delta`$，反射求导同上（$`\rho\ge\cosh 2-1\gt1`$），得到同样结论。任意有限参数段细分相加即得 (20) 的内圈部分。

**外圈。** 在 $`|z|=15/16`$ 上，(21) 给 $`H_i\le256R`$，(22) 给 $`|\Delta H_A|\le65536R^2\delta,\ |\Delta H_D|\le513R\delta`$。在外半环用 $`\log |z|/\log(15/16)`$ 作比较，外圆法导绝对值至多为上述各界乘 16。由 $`\delta\le2\ell`$，(20) 的外圈界也成立。

## 2. 外圈法导比可以取 64

考虑正调和函数
```math
 W(z)=\frac{y(1-|z|^2)(1-d^2)}{|z-d|^2|1-dz|^2}.
```
令 $`\zeta=(z-d)/(1-dz)`$，得到 $`W=\Im(-1/\zeta-\zeta)/(1-d^2)`$。在 $`D`$ 上 $`|z-d|^2\le 2r\alpha y\le4ry`$，且 $`1-|\zeta|^2\ge0.99`$。故 $`H_D\le5r W`$。比较外圆法导得
```math
 -\partial_n H_D\le10r(1-d^2)y/(1-d)^4=280R y .
```
另一方面，稀疏证明 §3.3 的 $`J`$ 在 $`D`$ 上至多为 $`V_A\le256 R y\le768 R^2`$，在 $`A`$ 上至多为 1，故 $`H_A+768R^2H_D\ge J`$。由该节外圆公式，$`-\partial_n J\ge6R y`$，于是 $`-\partial_n H_A\ge5R y`$。所以
```math
 d\omega_D\le 64\,d\omega_A . \qquad (23)
```

## 3. 把误差项代回两支比较

由[主文 (2)](staircase.md)及 (20)，
```math
 |a-1/2|,\ |b-\lambda|,\ |c-\lambda|,\ \kappa\le\eta,\qquad
 |\Delta a|\le3\eta\ell,\quad |\Delta(b-\lambda)|\le102\eta\ell.
```
所以 $`b'/b\ge1+0.99w,\ a'/a\le1+10^{-5}w`$，$`s`$ 从 $`(1,2)`$ 内严格递增到无穷。

在同一个 $`n\lt s\lt n+1`$ 区间，沿用稀疏证明的两支支撑方向。低支满足
```math
 0<t\le\frac{2\kappa}{c-\kappa+o_D}\le3\eta/\lambda.
```
固定旧参数的低支方向，由 (20) 及稀疏证明 §6 的低支支撑函数公式，
```math
 |\Delta h(1,-t)|\le
 (3\eta+102\eta t)\ell+5t(\lambda'-\lambda)<20\eta w.
```
而 $`h(1,-t)\ge a_0-\kappa\gt0.49`$，故 $`E_-'/E_-\ge1/(1+50\eta w)`$。

固定新参数的高支方向 $`-1\lt u\le64`$，同理
```math
 \Delta h(u,1)\ge\lambda'-\lambda-(1+64+64+1+100+64)\eta\ell
 \ge0.99(\lambda'-\lambda).
```
由 $`h(u,1)\le64a+\lambda+\eta\lt34\lambda`$ 得 $`E_+'/E_+\le1/(1+0.02w)`$。这里撇号表示新几何，不是导数。两式严格分开，故 $`E_+/E_-`$ 严格递减。第一段在 $`\lambda=1`$ 的起点，$`E_-\le1`$，$`E_+\ge1.5/(1+\eta)\gt1`$。稀疏证明的端点论证遂适用于**全部** $`\lambda\ge1`$。

## 4. 一个不依赖绕数大小的提前量上界

取高支试探方向 $`(64,1)`$；(23) 说明 $`U`$ 跟该方向相容，所以支撑值恰为 $`64a+b`$。设 $`m=\lfloor s\rfloor`$，到下一个整数的距离为 $`u=m+1-s\gt0`$。若高支能胜或并列，主文 (4) 给出
```math
 T+\frac u{64a+b}\le E(m+1)\le E(m)
 \le T+\frac{\kappa}{ac-\kappa b}.
```
还有一个直接的互通量界。在基准洞心 $`z_A=iR\cosh2`$ 周围，半径 $`R`$ 至 $`2R`$ 为完整领圈。因 $`H_D`$ 在内圈取零，$`V_D`$ 在整个小盘内调和，对圆均值有
```math
 \kappa\log2=\mathrm{avg}_{|z-z_A|=2R} H_D
 \le\mathrm{avg}_{|z-z_A|=2R} V_D=V_D(z_A).
```
将 $`z_A`$ 代入 (21) 用到的反双曲正切式，分母至少为 $`(3/4)^2`$，此处 $`\mathrm{artanh}(t)/t\lt1.01`$。用 $`\cosh2\lt4,\ \sinh\sigma/\sigma\le\sinh1`$ 得
```math
 \kappa\le\frac{2.02\sinh1}{(3/4)^2\log2}R^2<7R^2.
```
因此
```math
 0<u\le\frac{64a+b}{ac-\kappa b}\kappa
 <68\cdot7R^2<6.61\cdot10^{-15}.
```
这是逐级有效的保守界。对固定 $`B`$，在 $`\lambda\to\infty`$ 时另有[指数级精确渐近](staircase-strip.md)。
