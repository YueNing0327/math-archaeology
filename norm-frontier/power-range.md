# 一个面上的精确损失：对角幂范数的切片引理

本文只处理**三维**。第 1、2 节的精确损失适用于两种分配方法。第 3、4 节另记一种限制较强的非负分配判据；它的标量门槛约 10.937，**不是**几何问题的分界。允许分量改变符号后另见[临界指数](critical-exponent.md)。

## 1. 单条切片的损失

按最优盒缩放后，记第 $`k`$ 行权
```math
w_k(x)=\left(\sum_\ell a_{k\ell}|x_\ell|^p\right)^{1/p},
\qquad a_{k\ell}>0,\quad 1\lt p<\infty .
```
在 $`x_k=1`$ 固定除 $`x_i=t`$ 外的所有坐标，写
```math
W(t)=(A+B t^p)^{1/p},\qquad
h(t)=\partial_k w_k=a_{kk}(A+Bt^p)^{1/p-1},
```
其中 $`A\ge a_{kk}\gt0,\ B=a_{ki}\gt0`$。长度为 $`\alpha`$ 的任意可测子集上，$`h`$ 的平均值最小当且仅当取顶端区间 $`[1-\alpha,1]`$（忽略零测）。设 $`0\lt\alpha\le1`$，
```math
R_p(\alpha)=\left(1-\frac1p\right)\frac{(1-\alpha)-(1-\alpha)^{p+1}}{\alpha}.
```
则有
```math
\boxed{
\int_0^1 h(t)\,dt-\frac1\alpha\int_{1-\alpha}^1 h(t)\,dt
\ \le\ R_p(\alpha)\int_0^1 tW'(t)\,dt .}
\qquad (1)
```
在 $`0\lt\alpha\lt1`$ 时，固定正系数不取等，但右边系数不能统一减小。

**证明。** 设 $`b=1-\alpha`$，$`K(t)=\min(t,b(1-t)/\alpha)`$。分段积分可知式 (1) 左端为 $`\int_0^1 K(-h')`$。直接求导可得
```math
-h'(t)=\frac{a_{kk}}{A}\,tW''(t)\le t W''(t).
```
这里 $`t=0`$ 处若二阶导数无界，只需先在远离零点的区间积分再取极限；$`W''=O(t^{p-2})`$ 局部可积。再分部积分得
```math
\int_0^1K(t)tW''(t)\,dt
=\int_0^1\psi(t)tW'(t)\,dt,\qquad
\psi(t)=
\begin{cases}
-2,&0\lt t\lt b,\\
(b/\alpha)(2-1/t),&b\lt t<1 .
\end{cases}
```
当 $`0\lt b\lt1`$，$`\psi`$ 在 $`b`$ 跳升 $`1/\alpha`$，之后严格递增。对于 $`\alpha=1`$ 取 $`\psi=0`$。而
```math
tW'(t)=B A^{1/p-1} t^p\, (1+(B/A)t^p)^{1/p-1}
```
相对于 $`t^p`$ 多乘了递减函数。由反向 Chebyshev 积分不等式（对两份独立样本展开一增一减函数的差之积即可），
```math
\frac{\int\psi(t)tW'(t)\,dt}{\int tW'(t)\,dt}
\le \frac{\int\psi(t)t^p\,dt}{\int t^p\,dt}
=(p-1)(p+1)\int_0^1 K(t)t^{p-1}\,dt
=R_p(\alpha).
```
两函数都不恒定时比较严格。令 $`a_{kk}/A\to1`$、$`B/A\to0`$，归一化的 $`tW'`$ 密度趋于 $`(p+1)t^p`$，故比值可逼近这个系数。$`p=1`$ 时 $`h`$ 为常数，约定 $`R_1=0`$。

## 2. 整个面与边流

在 $`x_k=1`$ 的单位面上，另外两坐标分别是 $`x_i,x_j`$。记
```math
F_a=\int_{x_a=1}w_a,\qquad
q_{ab}=\int_{x_a=1}x_b\partial_b w_a,\quad a\ne b,
```
积分都在相应的正象限单位面上（其余坐标在 $`[0,1]`$）。最优盒的对数半边长驻点给出每个编号流入等于流出，即 $`\sum_{b\ne a}q_{ab}=\sum_{b\ne a}q_{ba}`$。这是因为第 $`a`$ 行成本是 $`w_a`$ 在 $`x_a=1`$、其余坐标按半边长比缩放后取面平均。Euler 齐次恒等式给出 $`\int_{x_k=1}\partial_k w_k=F_k-q_{ki}-q_{kj}`$。

对 $`A\times B`$，$`|A|=\alpha,\ |B|=\beta`$，因 $`\partial_k w_k`$ 对两坐标都非增，最坏是在两端均取顶端区间。先移 $`i`$ 再移 $`j`$，应用 (1)；第二步中固定 $`i`$ 后的 $`\int x_j\partial_j w_k\,dx_j`$ 对 $`i`$ 非增，因为正象限有 $`\partial_{ij}w_k\le0`$。所以 $`i`$ 的顶端平均不超过全面平均。合得
```math
\frac1{\alpha\beta}\int_{A\times B}\partial_k w_k
\ge F_k-(1+R_p(\alpha))q_{ki}-(1+R_p(\beta))q_{kj}.
\qquad (2)
```
如果 $`A=[0,\alpha]`$，可以在右端把 $`R_p(\alpha)`$ 换成 0：先将 $`A`$ 放宽成整个 $`[0,1]`$ 只会降低这一项，再处理 $`B`$。另一坐标同理。

## 3. 仅允许非负分配时的充分条件

与 [Hall 桥梁](hall-bridge.md) 中的 $`H,b_i`$ 一致。取任意正面积可测集，用有效投影扩为 $`A\times B`$ 不缩小 $`\int H`$，也不增加投影收费。因为 $`\partial_i w_i`$ 对 $`x_i`$ 非减，$`\int_A \partial_i w_i+b_i\ge w_i|_{x_i=\alpha}`$。随后把 $`B`$ 向零压缩，得到
```math
\frac{\int_B b_i+\int_{A\times B}\partial_iw_i}{\alpha\beta}
\ge \frac1\alpha\int_0^1 w_i(x_i=\alpha,x_k=1,x_j=\beta u)\,du.
```
在 $`(x_i,x_k,x_j)=(1,1,u)`$ 作凸切线。置
```math
D_{i\ell}=-\int_{x_i=1} x_k x_\ell\,\partial_{k\ell}w_i\ \ge0\quad(\ell=i,j).
```
切线常数项是 $`F_i+q_{ik}`$（积分 $`\partial_k(x_k w_i)`$），两项系数分别为
```math
A_{ik}=\int_0^1\partial_k w_i(1,1,u)\,du=2q_{ik}+D_{ii}+D_{ij},\qquad
A_{ij}=\int_0^1u\,\partial_j w_i(1,1,u)\,du=q_{ij}-D_{ij}.
```
第一式来自积分 $`\partial_k(x_k^2\partial_k w_i)`$，再用 $`\sum_\ell x_\ell\partial_{k\ell}w_i=0`$；第二式来自积分 $`\partial_k(x_k x_j\partial_j w_i)`$。因此凸切线给出下界
```math
F_i+(2/\alpha-1)q_{ik}+(\beta/\alpha-1)q_{ij}
 +(1/\alpha-1)D_{ii}+\frac{1-\beta}{\alpha}D_{ij}.
\qquad (3)
```
互换 $`i,j`$ 得另一行。将式 (2)、(3) 相加，减去总成本 $`C=F_i+F_j+F_k`$，只看 $`q`$ 的系数。非负平衡流总可分成简单环（沿正边走到重复顶点，扣去环最小流量，有限步结束）。环 $`i\to j\to i`$ 贡献 $`\beta/\alpha+\alpha/\beta-2\ge0`$。环 $`k\to i\to k`$ 需要 $`R_p(\alpha)\le 2/\alpha-2`$，它由 $`R_p(\alpha)\le 1/\alpha-1`$ 自动满足。环 $`k\to i\to j\to k`$ 要求
```math
R_p(\alpha)\le\beta/\alpha+2/\beta-3.
```
反向环同理。将右端在 $`0\lt\beta\le1`$ 上取最小值得
```math
R_p(\alpha)\le
\begin{cases}
2\sqrt{2/\alpha}-3,&0<\alpha<1/2,\\
1/\alpha-1,&1/2\le\alpha\le1 .
\end{cases}
\qquad (4)
```
若 (4) 在全区间成立，(1)–(3) 证明了所需的面内 Hall 不等式。$`p\gt1`$ 时，未归一化的不等式余量还保留 $`\beta(1-\alpha)D_{ii}+\alpha(1-\beta)D_{jj}`$，其中两个 $`D`$ 都严格正。可先均匀保留一小份 $`\varepsilon b_i,\varepsilon b_j`$：选 $`\varepsilon\sup b_i\le D_{ii}`$、$`\varepsilon\sup b_j\le D_{jj}`$，并用 $`H\ge C-\sum_a w_a(e_a)\gt0`$ 保证扣减后的源密度非负。这给出 [Hall 桥梁第 5 节](hall-bridge.md) 的严格条件。

## 4. 一个可复查的保守门槛

$`R_p(\alpha)`$ 对 $`p\ge1`$ 单调非减。在 $`0\lt\alpha\le1/2`$，将 (4) 乘 $`\alpha`$，移项平方后等价于
```math
8-\frac{\big[3\alpha+(1-1/p)(1-\alpha)(1-(1-\alpha)^p)\big]^2}{\alpha}\ge0 .
```
[有理复验](power_range.py) 证明：

- $`p=10.9369967696`$ 时对全部 $`\alpha`$ 成立，故所有更小的 $`p\ge1`$ 也通过。
- $`p=10.9369967697`$ 时，取 $`\alpha=0.17943086`$ 便违反此标量条件。

脚本令 $`p=10+f`$，$`0\lt f\lt1`$。$`(1-\alpha)^f`$ 的二项级数自一次项起全负，相邻项绝对值之比不超过 $`1/2`$，用 24 次部分和作上界，再加两倍第 25 项作下界。乘 $`(1-\alpha)^{10}`$ 后代入上式：用幂的下界得到比较式下界，反向同理。分子的平方含 $`\alpha^2`$，除以 $`\alpha`$ 后是多项式。对下界多项式作 $`[0,1/2]`$ 上 Bernstein 转换及中点二分；每段的全部 Bernstein 系数为正，即证明整段为正。脚本只做整数和有理数运算，所得覆盖有 17 个子区间，最大深度 16。绝不是只查 17 个点。

这个门槛说明**非负分配路线**在什么地方开始损失。没有计入上端区间的第二面侧壁，因而不要把 10.937 当作反例开始的指数。
