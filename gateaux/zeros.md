# 阶乘伸缩乘子的零点：一条局部计数公式

[加托研究入口](README.md) · [数学考古首页](../README.md)

[第三轮主文](threshold.md) · [零点怎样限制区间输出](obstruction.md)

加托伸缩和 $`Tf(x)=\sum_{n\ge1} f(nx)/n!`$ 作用于 $`x^z`$（$`x>0`$）时，结果是 $`x^z P(z)`$，其中

```math
P(z)=\sum_{n\ge1}\frac{n^z}{n!}.
```

这里的幂函数只作计算工具，不把它当作加托条件下的核。$`P`$ 在整个复平面正常收敛，$`P(0)=e-1`$。本篇要找的不是实数上的极大值，而是**大实部附近，不论虚部选在哪里，复零点有多密**。以下是本线推演。

## 1. 结论

对 $`\sigma>0`$ 令 $`a=a(\sigma)>1`$ 满足 $`a\log a=\sigma`$，则 $`a\sim\sigma/\log\sigma`$。当 $`\sigma\to\infty`$，有：

1. 对任意 $`T\in\mathbb R`$，以 $`\sigma+iT`$ 为中心、半径 $`O(a)`$ 的圆盘内有零点。这里的常数与 $`T`$ 无关。
2. 若 $`a=o(R)`$ 且 $`R=o(\sigma)`$，则更精确地，

```math
\boxed{\#\{z:P(z)=0,\ |z-(\sigma+iT)|<R\}\ \sim\ \frac{R^2}{2\sigma}.}
```

按重数计，关于 $`T`$ 一致；闭圆盘也一样。

特别地，给定任意常数 $`c>0`$ 和任意趋于正无穷的探测高度 $`T`$，取 $`\sigma=c\sqrt{T\log T}`$，第一条给出零点 $`\alpha+i\tau`$，满足

```math
|\alpha-\sigma|+|\tau-T|=O(\sigma/\log\sigma),\qquad
\alpha/\sqrt{\tau\log\tau}\longrightarrow c .
```

这正是区间反例需要的斜率自由度。不能将它改读成每条水平线上都有零点，也没有证明所有零点都是单零。

## 2. 先做一个上界，再在附近达到它

记

```math
A(\sigma)=\sigma\log a-\sigma+a.
```

由 $`n^\sigma e^{-n\log a}\le(a/e)^\sigma`$ 和 $`\sum_{n\ge1}a^n/n!\le e^a`$ 得

```math
\log|P(\sigma+iT)|\le A(\sigma),\qquad
A'(\sigma)=\log a,\qquad A''(\sigma)=\frac1{a(1+\log a)}=\frac1{\sigma+a}.
\tag{1}
```

**关键估计。** 对每个实数 $`T`$，都有 $`|v|\le32a`$ 使

```math
\log|P(\sigma+i(T+v))|\ge A(\sigma)-O(\log a).
\tag{2}
```

设 $`B_n=n^\sigma/n!`$，选使之最大的 $`m`$。相邻比 $`(1+1/n)^\sigma/(n+1)`$ 随 $`n`$ 递减，$`n\sim c a`$ 时其对数为 $`(1/c-1+o(1))\log a`$。故 $`m\sim a`$，特别地充分大时 $`m\le2a`$。又取 $`n=\lfloor a\rfloor`$，利用 $`\log(n!)=n\log n-n+O(\log n)`$，以及 $`u\mapsto\sigma\log u-u\log u+u`$ 在 $`a`$ 处导数为零，得到 $`\log B_m\ge A(\sigma)-O(\log a)`$。

取 $`W=32a`$，以两个 $`[-W/2,W/2]`$ 上均匀概率密度的卷积作三角窗，在 $`v`$ 上平均

```math
e^{-i(T+v)\log m}P(\sigma+i(T+v)).
```

第 $`m`$ 项恰是正数 $`B_m`$。窗的 Fourier 变换在 $`\xi\ne0`$ 处模至多 $`4/(W^2\xi^2)`$。对 $`n\le4a,\ n\ne m`$，有 $`|\log(n/m)|\ge|n-m|/(4a)`$，故其余这些项平均后相对 $`B_m`$ 的模之和不超过

```math
\frac{64a^2}{W^2}\,2\sum_{j\ge1}\frac1{j^2}<\frac14 .
```

而 $`n>4a`$ 时频差不小于 $`\log2`$，首项至多 $`B_m`$，其后相邻比至多 $`a^{1/4}/(4a)=o(1)`$，故该尾部平均后相对模为 $`O(W^{-2})`$。于是平均值的模至少 $`B_m/2`$；窗内有一点达到这个下界，(2) 得证。

## 3. 单点下界怎样变成圆盘平均

在右半平面置

```math
u(z)=A(\operatorname{Re}z)-\log|P(z)|\ge0 .
```

零点处允许 $`+\infty`$，但对数奇点局部可积。记 $`D(z,r)`$ 为圆盘，$`\fint`$ 表示面积平均。取 $`r=64a(\sigma)`$。凡 $`\operatorname{Re}z\in[3\sigma/4,5\sigma/4]`$，由 (2) 可找到实部相同的 $`w`$，满足 $`|z-w|\le r`$，$`u(w)=O(\log\sigma)`$。这里用了 $`a(5\sigma/4)<2a(\sigma)`$。

由于 $`\log|P|`$ 次调和，在 $`D(w,2r)`$ 上取平均，并用 (1) 对 $`A`$ 作二阶估计，一次项的平均为零，故

```math
\fint_{D(w,2r)}u\le u(w)+C r^2/\sigma .
```

小圆盘 $`D(z,r)`$ 含在这个大圆盘内，$`u\ge0`$，所以小圆盘平均至多为右边的四倍。又 $`\log\sigma=o(a^2/\sigma)`$，得到

```math
\fint_{D(z,r)}u\le C_1 a^2/\sigma .
```

令 $`z_0=\sigma+iT`$。对 $`r\le R\le\sigma/8`$，把上一式的中心 $`z`$ 在 $`D(z_0,R+r)`$ 中积分。每个 $`D(z_0,R)`$ 内的点都被半径 $`r`$ 的整盘中心覆盖。交换积分并比较面积得到

```math
\boxed{\displaystyle \fint_{D(z_0,R)}u\le C_2 a^2/\sigma.}
\tag{3}
```

**先证零点不可能离得太远。** 若 $`D(z_0,R)`$ 内无零，则 $`\log|P|`$ 调和，面积均值等于中心值。在这只圆盘上 $`A''\ge1/(3\sigma)`$，而实方向位移平方的盘平均为 $`R^2/4`$，因此

```math
\fint_{D(z_0,R)}u\ \ge\ u(z_0)+R^2/(24\sigma).
```

与 (3) 合用，得 $`R\le\sqrt{24 C_2}\,a`$。取更大的固定倍数即可证明第 1 条，对充分大的 $`\sigma`$，该半径仍小于 $`\sigma/8`$。

## 4. 从面积误差读出零点数

设 $`\nu`$ 为 $`P`$ 的按重数计零点测度。分布意义下

```math
2\pi\nu=A''(\operatorname{Re}z)\,dA_z-\Delta u .
\tag{4}
```

这里 $`dA_z`$ 是平面面积元。理由是在一个 $`k`$ 重零点附近，$`\log |P|`$ 等于 $`k\log|z-z_*|`$ 加调和函数；$` \log|z-z_*|`$ 的拉普拉斯在小圆上的法向通量为 $`2\pi`$。这也解释了公式中的常数。

令 $`\psi`$ 是平面上任意固定光滑紧支函数，$`\psi_R(z)=\psi((z-z_0)/R)`$。对 $`a=o(R)`$、$`R=o(\sigma)`$，在 (4) 中测试 $`\psi_R`$。其支集落在半径 $`C_\psi R`$ 的圆盘里，且 $`\|\Delta\psi_R\|_\infty\le C_\psi/R^2`$。由 (3)，

```math
\left|\int u\,\Delta\psi_R\,dA_z\right|
=O_\psi(a^2/\sigma)=o(R^2/\sigma).
```

另一方面，支集内 $`A''=(1+o(1))/\sigma`$ 一致成立。于是

```math
\frac{\sigma}{R^2}\int\psi_R\,d\nu
\ \longrightarrow\ \frac1{2\pi}\int_{\mathbb C}\psi\,dA_z.
```

用固定光滑函数从内外夹住单位圆盘指标，令两者面积差趋零。因为单位圆盘面积是 $`\pi`$，得到局部计数公式。整个估计不涉及 $`T`$ 的大小或算术性质。

## 5. 一次更细的检验与限度

等式 (3) 实际还给出误差阶。若 $`R/a\to\infty`$ 且 $`R=o(\sigma)`$，用过渡宽度为 $`\delta`$ 的内外光滑圆盘，二阶导界为 $`O(\delta^{-2})`$。把 (1) 的曲率变化、环带面积、(3) 三项分开，再取 $`\delta=(a/R)^{2/3}`$，得到

```math
\#\{\text{盘内零点，计重数}\}
=\frac{R^2}{2\sigma}
\left[1+O\left(\frac{R}{\sigma}+\frac1{\log\sigma}+
        \left(\frac aR\right)^{2/3}\right)\right].
```

这不是半径 $`a`$ 以下的细间距定律。数值方面另见 [有限零点圆盘脚本](verify_zeros.py) 和 [实测输出](verify_zeros.txt)；有限个单零的认证与本篇渐近证明是两种不同证据。
