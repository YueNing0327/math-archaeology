# 两种截线预算的常数核验：$`p=5`$ 与 $`p=5.011`$

前两节取 $`p=5`$，$`\gamma=4/5`$、$`c=0.652`$、$`d=0.151`$、$`a=0.14`$、$`S=0.03`$。第 3 节使用另一组参数，不能混用。有限小数均作精确有理数。本页只核验标量条件，不单独推出几何定理。[复验脚本](price_constants.py)只用标准库，在本目录运行：

~~~sh
python -B price_constants.py
~~~

## 1. 两个上界同时成立

对全部 $`0\lt v\le1`$，
```math
h_5(v)=\gamma\frac{1-v}{v}[1-(1-v)^5]
\le -\log v+\min\{c,d(1-v)/v\}.
```
置 $`x=1-v`$，则 $`h_5=\gamma\sum_{j=1}^5 x^j`$。令
```math
R(x)=\sum_{j=1}^{64}\frac{x^{j-1}}j-\gamma\sum_{j=1}^5x^{j-1}.
```
由 $`-\log(1-x)`$ 的正项级数，$`h_5(v)+\log v\le-xR(x)`$。故只要验证 $`c+xR(x)`$ 和 $`d+(1-x)R(x)`$ 在 $`[0,1]`$ 上为正。$`x=0`$ 时原式直接取等。

对幂基系数 $`u_j`$、次数 $`N=64`$，Bernstein 系数为 $`\sum_{j=0}^i u_j\binom ij/\binom Nj`$。脚本用整数公分母和中点 de Casteljau 二分；两个多项式分别用 4 段、3 段覆盖，每段的 Bernstein 系数全严格为正，故验证的是整个区间。

## 2. 指数代价只需验端点

当 $`0\le s\le S`$，设
```math
u=\frac{s}{\gamma(1/2-s)},\qquad
M=1+\left(1-\frac{a\gamma}{d}\right)\frac{u}{1-u}
=1+\frac{As}{B-Ks},
\quad A=1-a\gamma/d,\quad B=\gamma/2,\quad K=1+\gamma .
```
有 $`A\gt0,K\gt B\gt KS`$，所以 $`M`$ 递增，且 $`M\max(c,d)\le cM(S)\lt0.667`$。令 $`F=(1-s)(e^{cM}-1)`$，则
```math
F''=ce^{cM}\left[(1-s)c(M')^2+\frac{2(K-B)}{B-Ks}M'\right]>0 .
```
因此最大值在两端。另一式的左端关于 $`s`$ 递减。实际包围为
```math
\begin{aligned}
0\le s\le S: \quad &(1-s)(e^{cM}-1)<0.920<0.930<(1-a^{1/\gamma})^\gamma,\\
s\ge S: \quad &(1-s)(e^c-1)<0.892<0.899<\big[1-(d/\gamma)^{1/\gamma}\big]^\gamma .
\end{aligned}
```
具体地，对 $`0\le z\le1`$ 用 $`\sum_{j=1}^8z^j/j!+3/9!`$ 上包 $`e^z-1`$。对右端 $`(1-b^{5/4})^{4/5}`$，取 $`(b,t,L)=(a,0.086,0.930)`$ 和 $`(d/\gamma,0.1245,0.899)`$，直接验 $`b^5\lt t^4`$ 及 $`L^5\lt(1-t)^4`$ 即可。所有不等式均为有理比较。

## 3. 另一组参数：$`p=5.011`$

单独取
```math
p=5011/1000,\quad\gamma=4011/5011,\quad
c=0.65753,\quad d=0.15112,\quad a=0.1405,\quad S=0.0336 .
```
仍令 $`x=1-v`$，$`\delta=p-5`$。在 $`0\lt x\lt1`$，用 $`1-x^\delta\le-\delta\log x`$，再对 $`\int_x^1 dt/t`$ 用凸函数的梯形上界，得
```math
h_p(v)=\gamma\frac{x(1-x^p)}{1-x}
\le\gamma\left[\sum_{j=1}^5x^j+\frac{\delta}2 x^5(1+x)\right].
```
于是第 1 节的证明可以照用，只把多项式换成
```math
R(x)=\sum_{j=1}^{96}\frac{x^{j-1}}j-
\gamma\left[\sum_{j=1}^5x^{j-1}+\frac{\delta}2(x^4+x^5)\right].
```
$`c+xR`$ 与 $`d+(1-x)R`$ 在闭区间的正性分别经 7 段与 5 段 Bernstein 覆盖验证。因此 $`h_p(v)\le-\log v+\min\{c,d(1-v)/v\}`$，含直接取等的 $`v=1`$。

用这组常数重算第 2 节的 $`u,M,A,B,K`$。仍有 $`A\gt0,K\gt B\gt KS`$，故相同的单调性和凸性成立；在 $`0\le s\le S`$ 上 $`M\max(c,d)\lt0.675`$。两个端点比较为
```math
\begin{aligned}
0\le s\le S: \quad &(1-s)(e^{cM}-1)<0.9301<0.9304<(1-a^{1/\gamma})^\gamma,\\
s\ge S: \quad &(1-s)(e^c-1)<0.8988<0.8989<\big[1-(d/\gamma)^{1/\gamma}\big]^\gamma .
\end{aligned}
```
指数余项仍按第 2 节处理。取 $`(b,t,L)=(a,0.08614,0.9304)`$ 和 $`(d/\gamma,0.12460,0.8989)`$，脚本用整数幂比较 $`b^{5011}\lt t^{4011}`$ 及 $`L^{5011}\lt(1-t)^{4011}`$。这里没有靠对数或指数的浮点舍入判定临界大小。
