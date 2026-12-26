# 按错位程度分层：两层损失合计不超过原余量的十倍

**结论。** 同一根截线如果离初始区间很远，可以用两张高度较低的图代替。但不能一见空隙就平分。以下用连续分层规则，给出与维数及系数无关的平面界

```math
\boxed{T(f_1)+T(f_2)\le 10\,U.}
```

这里 $`U`$ 包括原截线的交叠和额外墙的投影费，具体定义见下。这个界本身**不**给出任意系数矩阵的全局结论；若损失在不同方向上带不同系数，还需另行比较。常数 10 未作最优化。

## 1. 截片和分层

取正象限内一个有界可测平面截片。固定底坐标 $`y`$，截线为 $`I_y\subset[0,\infty)`$，长度 $`l(y)\gt0`$。非空底集记为 $`D`$，经两个坐标共同缩放，设 $`|D|=1`$。所有集合按零测差异理解。记

```math
q(x)=|\{y:x\in I_y\}|,\quad
H=-\int q\log q,\qquad H_0=\int q(1-q)\le H.
```

零点按 $`0\log0=0`$ 解释。用 [统一报价](../wall-prices/gap-structure.md) 的 $`c=\log 2,d=1/6`$，设

```math
\delta(I)=\inf_{s\ge0}\{c|I\setminus[0,s]|+d|[0,s]\setminus I|\}.
```

记坏底集 $`E=\{y:\delta(I_y)\gt0\}`$，即截线不是初始区间，$`b=|E|,\ a=1-b`$，其余好底集为 $`G`$。定义

```math
\begin{aligned}
\Delta&=\int_D\delta(I_y)\,dy,\qquad
\Delta^*=c\int_E l-\Delta\ge0,\\
\psi(t)&=1-t+t\log t,\qquad W=\int_D\psi(l)+b^2,\\
U&=W+H-\Delta.
\end{aligned}
```

在 [实墙证明](../wall-prices/wall-payment.md) 的记号下，$`U`$ 即本截片的 $`R_j+B_j-\Delta`$。若还计入另一方向的非负错位费，结论仍成立。

分层规则如下：

```math
v(y)=\frac{\delta(I_y)}{2c},\qquad f_1=l-v\quad(y\in D),\qquad
f_2=v\quad(y\in E).
```

在 $`G`$ 上把 $`v`$ 看成零。因 $`0\le v\le l/2`$，两层保持总体积。若原来按单调凸价 $`w(x,y)`$ 收端点费，最远正端点至少付 $`w(l,y)`$，每条坏线另有至少一个正端点，可付 $`w(0,y)`$。由凸性
```math
w(l,y)+w(0,y)\ge w(l-v,y)+w(v,y).
```
因此分层不超支，且两层底集仍是原来的 $`D,E`$。

**为何不用固定的平分？** 例如好线取 $`[0,1]`$，坏线取 $`[\epsilon,1+\epsilon]`$。固定 $`b`$ 令 $`\epsilon\downarrow0`$，$`U\to b^2`$。若所有坏线都平分，第二层高 $`1/2`$，底长 $`b`$。对下文所用的 $`h_p`$，$`p\gt1`$ 时 $`T(f_2)/b`$ 随 $`b\downarrow0`$ 趋于 $`(p-1)/2`$；第一层损失也非负（$`x\le\ell`$ 时可用 $`\ell\log(x/\ell)\ge L\log(x/L)`$，其余区间非负）。因此不存在固定平分的统一比值上界。

## 2. 每层的三个量

给定底长 $`L\gt0`$、高度 $`f`$ 的一层，记 $`\ell(x)=|\{y:f(y)\gt x\}|`$。取 $`1\le p\le51/10`$，定义

```math
h_p(v)=\left(1-\frac1p\right)\frac{1-v}{v}[1-(1-v)^p],\quad
\phi(z)=
\begin{cases}
z,&z\le0,\\
h_p(e^{-z}),&z>0.
\end{cases}
```

令
```math
\begin{aligned}
T(f)&=L^2+\int_0^\infty \ell(x)\phi(\log(x/\ell(x)))\,dx,\\
B(f)&=L\int_{\rm 底}\psi(f(y)/L)\,dy,\\
A(f)&=\int_0^\infty\ell(x)(1-\ell(x)/L)\,dx
=\frac1{2L}\iint_{\rm 底\times底}|f(y)-f(z)|\,dy\,dz.
\end{aligned}
```

当 $`\ell=0`$ 令被积项为零；空层三量均为零。给底和高共同伸缩时三量同为二次齐次，故可先归一为 $`L=1`$。下标 $`1,2`$ 表示在两层上取这些量，分别用 $`L=1,b`$。

我们先证
```math
T\le\tfrac32 B+\tfrac{41}{10} A . \qquad (1)
```

写 $`k=41/10`$。先列所需的两个标量估计：
```math
h_p(v)\le k(1-v),\qquad h_p(1/x)\le \tfrac32\log x\quad(x\ge1).
```
前者用 $`1-(1-v)^p\le pv`$。后者在 $`p\le p_{\mathrm{rect}}`$ 时可直接用统一报价的 $`h_p(1/x)\le\log x+\min\{\log2,(x-1)/6\}`$，在 $`1\le x\le4`$ 上用对数的弦下界 $`\log x\ge(x-1)/3`$，在 $`x\ge4`$ 上用 $`\log2\le(\log x)/2`$。

若不依赖该报价，对整个 $`p\le51/10`$ 也有简单的有理复核。令 $`z=1-v`$，由指数单调性和 $`1-z^{1/10}\le(1-z)/(10z)`$，
```math
h_p(v)\le\frac{41}{51}\left(\sum_{j=1}^5 z^j+\frac{z^5}{10}\right)
\le\frac32\sum_{j=1}^{10}\frac{z^j}j\le-\frac32\log v .
```
中间式右减左除以 $`z`$ 后是九次多项式，最小 Bernstein 系数为 $`1129/25704\gt0`$。复算方式：设幂基系数为 $`a_i`$，第 $`j`$ 个 Bernstein 系数为 $`\sum_{i=0}^j a_i\binom ji/\binom9i`$。

设 $`L=1`$，$`h=\ell(x)\in[0,1]`$，则
```math
B=1+\int h\log x\,dx
=\int_0^1 (1-h)(-\log x)\,dx+\int_1^\infty h\log x\,dx .
```
逐点估计 $`T-B`$ 中的 $`h[\phi(\log(x/h))-\log x]`$：

- $`0\lt x\le h`$ 时，差为 $`-h\log h`$。若 $`h\ge1/k`$，它不超过 $`kh(1-h)`$；否则不超过 $`\tfrac12(1-h)(-\log x)`$。
- $`h\lt x\le1`$ 时，用 $`\phi\le k(1-h/x)`$ 与 $`1/x-1\ge-\log x`$，差至多为 $`kh(1-h)+(h-kh^2)(-\log x)`$，而 $`h-kh^2\le(1-h)/2`$。
- $`x\ge1`$ 时，将 $`p`$ 放大到 $`51/10`$。对这个指数，$`h_p(v)`$ 关于 $`v`$ 凸：它是 $`(p-1)(1-v)\int_0^1(1-tv)^{p-1}dt`$，被积的两因子非负、递减、凸。于是由区间 $`[0,1/x]`$ 上的弦得 $`\phi(\log(x/h))\le k(1-h)+\tfrac32 h\log x`$。所求差不超过 $`kh(1-h)+\tfrac12 h\log x`$。

积分即得 (1)。

## 3. 两层之间能损失多少？

首先，由二元熵 $`-s\log s-(1-s)\log(1-s)`$ 在 $`[0,1/2]`$ 上凹且端值为 $`0,c`$，可知
```math
l\log l-(l-v)\log(l-v)-v\log v\ge 2cv=\delta(I_y).
```
将 $`B`$ 按定义相加，得
```math
B_1+B_2\le U-H+\frac{-\log b}{2c}\Delta \qquad (b>0).
\qquad (2)
```

其次，
```math
H_0=\tfrac12\int_{D\times D}|I_y\triangle I_z|\,dy\,dz .
```
把右边中同为坏线的部分记为 $`H_{EE}`$，一好一坏的部分（两种次序合计）记为 $`H_{GE}`$。三角不等式对中介好线平均给 $`aH_{EE}\le bH_{GE}`$，所以 $`H_{EE}\le bH_0`$，$`a=0`$ 时也成立。

对于任意两截线 $`I,J`$，沿用同一比较区间，得
```math
-d|I\setminus J|-c|J\setminus I|
\le \delta(I)-\delta(J)
\le c|I\setminus J|+d|J\setminus I|.
```
故 $`v(I)-v(J)=\lambda |I\setminus J|-\mu|J\setminus I|`$，其中 $`\lambda,\mu\in[-d/(2c),1/2]\subset[-1/8,1/2]`$。这表明 $`A_1\le (9/8)H_0`$。同为坏线的配对若同时计入 $`A_2`$，其系数至多为
```math
\max_{-1/8\le\lambda\le1/2}\left(1-\lambda+\frac{|\lambda|}{b}\right)
=\max\left(\frac98+\frac1{8b},\frac12+\frac1{2b}\right).
```
由 $`H_{EE}\le bH_0`$ 得
```math
A_1+A_2\le \kappa H,\qquad
\kappa=\max\left(\frac54,\frac{13}8-\frac{5b}8\right).
\qquad (3)
```

当 $`b\ge4/5`$ 时，改在坏线配对中写 $`v=l/2-(cl-\delta)/(2c)`$。两部分的长度差贡献至多 $`\tfrac12(1+1/b)|l(y)-l(z)|\le\tfrac98|I_y\triangle I_z|`$，余项取绝对值后按两底点积分得到
```math
A_1+A_2\le \frac98 H +\frac{1+b}{2c}\Delta^* .
\qquad (4)
```

## 4. 原截线提供的熵

若 $`0\lt b\lt1`$，从好线和坏线中各自按条件均匀概率抽取 $`I_G,I_E`$。对其按 $`a,b`$ 加权的指示函数，使用 $`-q\log q`$ 的凹性，
```math
H\ge \mathbb E\big[a(-\log a)|I_G\setminus I_E|+
                  b(-\log b)|I_E\setminus I_G|\big]
\ge \min\left(\frac{-a\log a}{bd},\frac{-\log b}{c}\right)\Delta.
\qquad (5)
```
第二步用好线作坏线的比较区间，并注意坏线条件平均的错位费为 $`\Delta/b`$。

若 $`b\le1/16`$，两个系数均至少为 4。若 $`b\ge1/16`$，第二项为较小者：$`-a\log a/b\ge a`$，而 $`(-\log b)/(1-b)`$ 递减，故不超过 $`(64/15)c\lt6c`$。于是 (2) 给
```math
B_1+B_2\le U-H/2\qquad(b\ge1/16).
\qquad (6)
```
又由 $`\psi(z)\ge z\log(1+b)-b`$，只在坏线上用这个不等式，得
```math
W\ge\theta(\Delta+\Delta^*),\qquad \theta=\frac{\log(1+b)}c\ge b .
```
结合 (5)，当 $`b\ge1/16`$ 时
```math
U\ge\rho H+\theta\Delta^*,\qquad
\rho=1-\frac{\log(2/(1+b))}{-\log b}
\ge \frac12+\frac{1-b}{4(1+b)} .
\qquad (7)
```
最后令 $`t=-(\log b)/2`$，则 $`\rho=1/2+\log(\cosh t)/(2t)`$。由 $`\tanh`$ 在正半轴凹，$`\log(\cosh t)=\int_0^t\tanh u\,du\ge t\tanh(t)/2`$。若 $`b=1`$，直接有 $`U\ge H+\Delta^*`$，且 (6) 仍成立。

## 5. 合并常数

**少量坏线，$`b\le1/16`$。** 由 (5)，$`U\ge W+3H/4`$（$`b=0`$ 时 $`\Delta=0`$）。$`0\le v\le l/2`$ 时有 $`\psi(l-v)\le2\psi(l)+v`$：由凸性只验 $`v=0,l/2`$；后一情形右减左为 $`1-l+\tfrac32l\log l+cl/2`$，其最小值 $`1-\tfrac32 e^{-(1+c)/3}`$ 为正。故
```math
B_1\le2(W-b^2)+\Delta/(2c),\quad A_1\le9H/8,\quad
T_2\le b^2+\frac{41}{10}\frac{\Delta}{2c}.
```
末式直接用 $`\phi\le41/10`$ 和 $`\int_E v=\Delta/(2c)`$，绕开小 $`b`$ 的对数。于是由 (1)、$`\Delta/(2c)\le3H/16`$ 得
```math
T_1+T_2\le3W+\left(\tfrac{41}{10}\tfrac98+\tfrac{28}{5}\tfrac3{16}\right)H<3W+6H\le10U
```
（中间的严格号在 $`H=0`$ 时取等号）。

**中间段，$`1/16\le b\le4/5`$。** 由 (1)、(3)、(6)，只需比较
```math
\tfrac{41}{10}\kappa-\tfrac34\le\tfrac{17}{2}\rho.
```
若 $`\kappa=5/4`$，左边 $`35/8`$，右边至少 $`323/72`$。若 $`\kappa=(13-5b)/8`$，用 (7) 的下界，右减左乘 $`80(1+b)`$ 得 $`37-98b+205b^2\gt0`$，两种情况均得 $`T_1+T_2\le10U`$。

**大量坏线，$`b\ge4/5`$。** 由 (1)、(4)、(6)，
```math
T_1+T_2\le \tfrac32 U+\tfrac{309}{80}H+\tfrac{123}{20}\Delta^* .
```
用 (7) 的 $`U\ge H/2+(4/5)\Delta^*`$ 即足够。

三段证明完整覆盖 $`0\le b\le1`$，所用数值比较只需 $`2/3\lt\log2\lt7/10`$。还原到任意正底长时，所有代价按同一平方因子还原。
