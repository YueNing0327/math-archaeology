# 在临界值右侧，两层转移还能留下多少余量？

取 $`p_*=p_{\mathrm{rect}}`$。本文只估计[两层证明](../limit-closure/alternate.md) §2 式 (4) 的**平面代数余量**，不把旧证明中只对 $`p\le p_*`$ 成立的法向报价自动延伸到更高指数。后者若有超支，须另外估计。

**结论。** 对整个闭区间
```math
5.0749\le p\le5.076,\qquad \varepsilon=\frac1{100},
```
两层转移满足
```math
\boxed{\begin{aligned}
0<z\le3:\quad &\Xi\ \ge\ \varepsilon\big[(1-h)W+V_2\big],\\
z\ge3:\quad &\Xi\ \ge\ \varepsilon U^* .
\end{aligned}}
\qquad (1)
```
在 $`z=3`$ 两式均成立。由[矩形极限的定位](../high-limit/rect-limit.md)，特别可取 $`p_*\le p\le p_*+1/1000`$。这里 $`\varepsilon`$ 是**余量系数**，不是最终临界指数的提高量。

## 1. 记号和仍可用的估计

置
```math
\gamma=1-1/p,\quad c=\log 2,\quad d=1/6,\quad
A=12c,\quad \alpha=7/20,\quad C=3/2,\quad K=41/10 .
```
对 $`z\gt0`$ 写 $`Z=z^p`$，$`r_B=(1+Z/B^p)^{-\gamma}`$，$`q=Zr_1`$，再定义
```math
\begin{aligned}
h&=\frac{1-r_1}{\gamma q},&
h_2&=\frac{\alpha A(1-r_A)}{\gamma q},\\
k&=1-\frac{(1-\alpha)z+\alpha A(Z/A^p)r_A}{q},&
s&=\frac{\alpha A r_A-r_1}{q}.
\end{aligned}
```
$`0\lt h\lt1`$，而 $`k`$ 可以为负。每个平面截片按底长归一为 $`|D|=1`$。仍记 $`I_y`$ 为各根截线、$`l=|I_y|`$，$`\delta(I)=\min_t\{c|I\setminus(0,t)|+d|(0,t)\setminus I|\}`$。令
```math
E=\{\delta>0\},\qquad b=|E|,\qquad v=\delta/(2c),\qquad
V_2=\int_E v,\qquad \psi(l)=1-l+l\log l .
```
横向各截线的 $`-\ell\log\ell`$ 积分为 $`\mathcal H`$，再加横向各线的 $`\delta`$ 积分为 $`\mathcal H^*`$。因横向截长不超过 1，有 $`\mathcal H^*\ge\mathcal H\ge0`$。记
```math
\begin{aligned}
W&=\int_D\psi(l)+\mathcal H^*,&
U^*&=W+b^2-2cV_2,\\
R_1^*&=\int_D\psi(l-v)+\mathcal H_1^*,&
\Xi&=U^*-hR_1^*-h_2T_2-kb^2+sV_2.
\end{aligned}
```
其中 $`\mathcal H_1^*`$ 是高度 $`l-v`$ 的初始段图的横向报价，$`T_2`$ 是底集 $`E`$、高度 $`v`$ 的[封顶投影量](../limit-closure/capped-projection.md) $`T_\gamma`$。若未归一，两侧所有面积量还原时都乘同一个底长平方。

使用[两层证明 §2](../limit-closure/alternate.md) 的以下估计：
```math
\begin{aligned}
\mathcal H&\ge C_b V_2,\qquad
C_b=\min\left\{A\frac{(1-b)(-\log(1-b))}{b},-2\log b\right\},\qquad C_1=0,\\
\mathcal H_1^*&\le\min\{\mathcal H^*+(1+d)V_2,\ (9/8)\mathcal H^*\},\\
T_2&\le \gamma b^2+K V_2,\qquad
T_2\le C b\int_E\psi(v/b)+(21/16)\mathcal H.
\end{aligned}
\qquad (2)
```
上式先取 $`b\gt0`$，空第二层稍后处理。$`\rho=1/A\lt1/8`$ 给出其中的两个有理系数。$`b\le1/16`$ 时 $`C_b\ge8c`$，$`b\ge1/16`$ 时 $`C_b=-2\log b`$。

这里要核对 (2) 在 $`p\gt p_*`$ 仍有效。前两行与 $`p`$ 无关；最后一行在旧证明中只用 $`h_p(x)\le K(1-x)`$ 和 $`h_p(x)\le C(-\log x)`$。第一式由 Bernoulli 不等式成立。第二式不借用临界条件：令 $`u=1-x`$，用[分层证明 §2](../limit-closure/layers.md) 中对 $`p\le51/10`$ 的多项式界
```math
h_p(x)\le\frac{41}{51}\left(\sum_{j=1}^5u^j+\frac{u^5}{10}\right)
\le \frac32\sum_{j=1}^{10}\frac{u^j}{j}
\le -\frac32\log x .
```
中间的不等式右减左除以 $`u`$ 后，九次 Bernstein 系数的最小值为 $`1129/25704\gt0`$。因此可以原样使用 (2)，并未假定旧的第一层投影定理在此指数段无条件成立。

## 2. 在估计之前先扣除所要保留的量

### 2.1 小高度 $`z\le3`$

记 $`\eta=\varepsilon(1-h)`$。从 $`\Xi`$ 减去 $`\eta W+\varepsilon V_2`$，用 (2) 的第一套上界，余下至少为
```math
\int_D\big[(1-\eta)\psi(l)-h\psi(l-v)\big]
+D_0 b^2
+\big[s-2c-h(1+d)-K h_2-\varepsilon+a C_b\big]V_2,
\qquad (3)
```
其中
```math
a=(1-\varepsilon)(1-h),\quad D_0=1-k-\gamma h_2,\quad
u=2-h-2\eta,\qquad J=h(1+d)+K h_2+0.024.
```
好线一项为 $`a\psi(l)\ge0`$。把 $`D_0 b^2`$ 均摊到 $`E`$，对固定 $`l`$ 考察 (3) 的每根坏线。关于 $`v\in[0,l/2]`$ 为凹函数，只需查两端。$`v=0`$ 时余下 $`a\psi(l)+D_0 b`$；$`v=l/2=t`$ 时，利用 $`\psi(2t)=1+2t(\log t-1)+2ct`$，所得下界为
```math
a+D_0 b+ut(\log t-1)+(s-J+a C_b)t .
```
**预扣改变了 $`2ct`$ 的系数。** 除单独扣去的 $`\varepsilon t`$ 外，还要扣 $`2c\eta t`$。上式用 $`\varepsilon+2c\eta\le0.024`$ 一并支付。对 $`t\gt0`$ 求最小后，充分条件为
```math
D_0\ge0,\qquad
s\ge J+u\log\frac{u}{a+D_0 b}-a C_b .
\qquad (4)
```
$`a,u`$ 自动严格正。若 $`b=0`$，则 $`V_2=T_2=0`$、$`R_1^*\le W`$，故 $`\Xi\ge(1-h)W`$，无需 (4)。

### 2.2 大高度 $`z\ge3`$

令
```math
H=\frac h{1-\varepsilon},\quad H_2=\frac{h_2}{1-\varepsilon},\quad
\kappa=\frac{k}{1-\varepsilon},\quad \sigma=\frac{s}{1-\varepsilon}.
```
直接写出
```math
\frac{\Xi-\varepsilon U^*}{1-\varepsilon}
= U^*-H R_1^*-H_2T_2-\kappa b^2+\sigma V_2 .
\qquad (5)
```
四个系数要一起放大，特别是 $`\sigma,\kappa`$ 的相对尺度不变。置 $`a=1-H`$。按[原标量消元](../limit-closure/alternate.md) §3 对 (5) 用 (2)，再次在 $`v=0,l/2`$ 检查，得到以下两套充分条件。

* 若 $`0\lt b\le1/16`$，用 $`D_0=1-\kappa-\gamma H_2,\ u=2-H,\ J=(1+d)H+K H_2`$。因 $`C_b\ge8c`$，可舍去对数分母中的 $`D_0 b`$，只验
```math
  \sigma-J-u\log(u/a)+8ca>0.
  \qquad (6)
```
* 若 $`1/16\le b\le1`$，用
```math
  D_0=1-\kappa-C H_2,\quad
  m_0=1-9H/8-21H_2/16,\quad
  u=2-H-C H_2,\quad \nu=2m_0-C H_2 .
```
  已用 $`C_b=-2\log b`$，故需验 $`\sigma\ge u\log(u/(a+D_0 b))+\nu\log b`$。右边对 $`\log b`$ 的导数为 $`\nu-uD_0 b/(a+D_0 b)`$，在 $`b=1`$ 处最小。因 $`a+D_0=u-\kappa`$，只要
```math
  \nu(a+D_0)-uD_0>0,\qquad
  \sigma(u-\kappa)-u\kappa>0
  \qquad (7)
```
  就可取 $`b=1`$ 再用 $`\log(1+\kappa/(u-\kappa))\le\kappa/(u-\kappa)`$ 完成。

两套条件都同时检查 $`a,D_0,u\gt0`$，第二套另检查 $`m_0,\nu\gt0`$。$`b=0`$ 时只需由 $`a\gt0`$ 得 (5) 非负。

## 3. 两个无界尾部

**$`0\lt z\le1/2`$。** 此时 $`Z\le1/32`$，$`0.8\lt\gamma\lt0.81`$，$`8\lt A\lt9`$。利用
```math
h=\int_0^1 (1+tZ)^{\gamma-1}\,dt,\qquad
1-h\ge\frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}>Z/12,
```
有 $`a\gt Z/13`$。又
```math
D_0 q=(1-\alpha)z+\alpha A[(1+Z/A^p)^{1-\gamma}-1]>0 .
```
因 $`1-r_A\le \gamma Z/A^p`$，$`r_A\gt0.999`$，故 $`h_2\le\alpha A^{1-p}(1+Z)^\gamma\lt0.001`$，$`J\lt1.2`$，$`s\gt1.7/Z`$。(4) 右侧不超过 $`1.2+2\log(26/Z)`$。乘 $`Z`$ 后在该段递增，右端至多 $`(1.2+2\log832)/32\lt1.7`$。

**$`z\ge64`$。** 置 $`t=z^{-p}`$，$`B=A^p`$，并记
```math
U=(1+t)^\gamma,\qquad Y=\left(\frac{1+t}{1+Bt}\right)^\gamma.
```
恒等式为
```math
1-k=(1-\alpha)U+\alpha Y,\qquad s=t(\alpha BY-1),\qquad
h=\frac{U/z-t}{\gamma},\qquad
h_2=\frac{\alpha A(1-r_A)U}{\gamma z}.
\qquad (8)
```
此时 $`8^5\lt B\lt9^6`$，$`Bt\lt0.001`$，故 $`1\le U\lt1.001,\ 0.999\lt Y\le1`$。放大系数后有
```math
0<H<0.021,\quad 0<H_2<0.064,\quad
-0.002<\kappa<0.001,\quad a>0.979,\quad \sigma>0.
```
小 $`b`$ 取值时 $`D_0\gt0,\ J\lt0.30`$，而 $`0.30+2\log(2/0.979)-8c\cdot0.979\lt0`$，得 (6)。大 $`b`$ 时 $`0.903\lt D_0\lt1.002,\ m_0\gt0.892,\ 1.883\lt u\lt2,\ \nu\gt1.688`$，足够得到 (7) 第一式。第二式不能直接用各项的独立下确界，因为在 $`b=1,z\to\infty`$ 时它们同时趋零。先比较同阶系数：
```math
\kappa\le\frac{\alpha(1-Y)}{1-\varepsilon}
\le\frac{\alpha\gamma Bt}{1-\varepsilon},\qquad
\sigma>\frac{0.998\,\alpha Bt}{1-\varepsilon}.
```
后式用了 $`Y\gt0.999,\ \alpha B\gt1000`$。若 $`\kappa\le0`$ 即得；若 $`\kappa\gt0`$，则 $`u\kappa/(u-\kappa)\lt1.001\kappa\lt\sigma`$。这就覆盖了全部大高度。

## 4. 有界中段的有理区间证明

[整数区间脚本](ramp_constants.py)在 $`[1/2,3]`$ 和 $`[3,64]`$ 上分别二分，每个高度区间都同时覆盖完整的指数区间 $`[5.0749,5.076]`$。在本目录运行：

~~~sh
python -B ramp_constants.py
python -B ramp_constants.py --refine 1
~~~

小高度仍需消掉 $`b`$。设 $`u_+`$ 为当前小区间的 $`u`$ 上界，$`a_-,D_-`$ 为 $`a,D_0`$ 的正下界，令
```math
L(b)=u_+\log\frac{u_+}{a_-+D_- b}.
```
若原对数项为负，可连同 $`-a C_b`$ 一起用零控；否则原对数项不超过 $`L(b)`$。对 $`C_b`$ 的第一支，因 $`(1-b)(-\log(1-b))/b=1-\sum_{j\ge1}b^j/[j(j+1)]`$ 凹，$`L(b)-a_-A(1-b)(-\log(1-b))/b`$ 凸，只查 $`b=0,1`$。对第二支 $`L(b)+2a_-\log b`$ 只查
```math
b_*=\min\left\{1,\frac{2a_-^2}{(u_+-2a_-)D_-}\right\},
```
因为导数符号由 $`2a_-^2-(u_+-2a_-)D_- b`$ 决定，且 $`u-2a=h\gt0`$。用 $`s`$ 下界减去 $`J`$ 上界及两支上界和零中的最大者；大高度直接检查 (6)、(7)。

脚本与[旧常数证明](../limit-closure/transfer-constants.md)一样用 $`10^{-32}`$ 网格的整数闭区间，四则、对数及指数均向外包围。使用 (8)，其中 $`r_A=(1+1/(Bt))^{-\gamma}`$；为避免 $`h`$ 的相消误差，改用 $`h=t((1+1/t)^\gamma-1)/\gamma`$。它对 $`t`$ 及 $`\gamma`$ 均递增，可由 §3 的积分式直接看出。对固定 $`p`$，$`t,U,h,r_A`$ 随 $`z`$ 递减，$`Y`$ 随 $`z`$ 递增，故可在各段两端对整个 $`p`$ 区间取包围。脚本检查的是每个闭区间，不是采点估算。

默认运行中，$`[1/2,3]`$ 的 58 段给出 (4) 的下界余量 $`\gt0.00076`$；$`[3,64]`$ 的 97 段给出 (6) 和 (7) 两式左边的下界分别 $`\gt1.738,\ \gt0.123,\ \gt4.57\cdot10^{-7}`$。结合两个解析尾部，(1) 得证。
