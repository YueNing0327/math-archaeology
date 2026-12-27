# 大高度的对数端点：解析复核

沿用[两层预算 §§1、3–4](budget.md) 的记号，但取
```math
5.0749\le p\le5.63,\quad z\ge4,\quad
\alpha=.42,\quad \ell=1+\lambda=1.213,\quad H'=\ell h,\quad u=2-H'.
```
这里只核对 $`b=1`$ 时的**原对数比较**，不要求预算 (7) 第二式的较强有理上界。结论是
```math
0<k<u,\qquad s>\ell u\log\frac{u}{u-k} .\qquad (1)
```
第 1 节即证完 (1)，无需分段或区间程序。原差的下确界是零，因为固定 $`p`$ 时 $`z\to\infty`$ 给出 $`s,k\to0,\ u\to2`$。若要衡量可用余量，第 2、3 节另证
```math
.002960<\inf_{p,z}\left(\frac{s}{u\log(u/(u-k))}-\ell\right)<.002963 .\qquad (2)
```
这里固定 $`u`$ 的定义，不能把 (2) 直接当成同时增大 $`H'`$ 的许可。

## 1. 把两个小量化为同一个变量

置 $`\gamma=1-1/p,\ \beta=1/\gamma,\ \beta_0=563/463\le\beta\lt1.25`$，以及
```math
a_0=12\log2,\quad \tau=z^{-p},\quad w=a_0^p\tau,\quad
X=(1+\tau)^\gamma,\quad Y=\left(\frac{1+\tau}{1+w}\right)^\gamma .
```
预算中的量满足
```math
h=\beta(X/z-\tau),\qquad k=1-(1-\alpha)X-\alpha Y,\qquad s=\alpha wY-\tau .
```
记 $`x=X-1,\ y=1-Y,\ \xi=k/\alpha=y-(1-\alpha)x/\alpha`$。凹性给出 $`0\lt x\le\tau,\ y\ge\gamma(w-\tau)/(1+w)`$，所以
```math
\xi\ge\left[\gamma(1-a_0^{-p})-\frac{1-\alpha}{\alpha}(\tau+a_0^{-p})\right]\frac{w}{1+w}
>.797\frac{w}{1+w}>\tau .
\qquad (3)
```
用的是 $`\gamma\gt.8,\ \tau\lt4^{-5},\ a_0^{-p}\lt8^{-5}`$。又 $`h\le\beta/z`$，故
```math
0<\xi\le y<1,\qquad
0<\rho:=\alpha/u\le\frac{.42}{2-\ell\beta/z}<.26 .
```

关键是 $`s`$ 对 $`\xi`$ 有一个不损失一次项的下界。设
$`F(t)=(1-t)^{1-\beta}-(1-t)`$，则 $`F'(t)\ge\beta`$ 对 $`0\le t\lt1`$ 成立。
由 $`1+w=(1+\tau)Y^{-\beta}`$，
```math
\begin{aligned}
s-\alpha F(\xi)
&=\alpha[F(y)-F(\xi)]+\alpha\tau[(1-y)^{1-\beta}-1]-(1-\alpha)\tau\\
&\ge \alpha\tau(\beta-1)y-(1-\alpha)(\tau-\beta x)>0 .
\end{aligned}
```
最后一步用 $`\tau=(1+x)^\beta-1`$，故 $`\tau-\beta x\le\beta(\beta-1)x^2/2`$；又 $`x\le\tau\lt y`$ 且 $`(1-\alpha)\beta/2\lt\alpha`$。

对 $`0\lt L\le1.21596`$，比较二项式和对数的收敛级数：
```math
\begin{aligned}
E_L&:=\frac{s-Lu\log(u/(u-k))}{k}\\
&>\beta-L+\sum_{j\ge2}\left(c_j-\frac{L\rho^{j-1}}j\right)\xi^{j-1},
\qquad c_j=\frac{(\beta-1)\beta\cdots(\beta+j-2)}{j!}.
\end{aligned}\qquad (4)
```
从 $`j=3`$ 起各括号均正：$`c_3\ge\beta_0(\beta_0^2-1)/6\gt1.21596\cdot.26^2/3`$，而 $`c_{j+1}/c_j=(\beta+j-1)/(j+1)\gt\rho j/(j+1)`$。
取 $`L=\ell`$，用 $`\beta_0`$ 和 $`.26`$ 代入前三项即得
```math
E_\ell>.00298-.0264\xi+.0696\xi^2
\ge .00298-\frac{.0264^2}{4\cdot.0696}>.00047 .
```
这就证明了 (1)。

## 2. 相对余量的统一下界

改取 $`L=1.21596`$。若 $`4\le z\le8`$，则 $`w\gt1,\ \xi\gt.398`$，故 (4) 给出
$`E_L\gt.0000227-.0268\xi+.069\xi^2\gt.0000227`$。
若 $`z\ge8`$，则 $`\rho\lt.232`$；当 $`\beta\ge1.217`$ 时，
$`E_L\gt.00104-.0098\xi+.075\xi^2\gt.0007`$。

只剩 $`z\ge8,\ \beta\lt1.217`$。此时 (3) 的方括号大于 $`.82`$，因为 $`\gamma\gt1/1.217,\ \tau\lt8^{-5}`$。证明
```math
\rho<A+B\xi,\qquad A=.2186,\quad B=.08 .\qquad (5)
```
置 $`a=8.317\lt a_0,\ d_0=\ell\cdot1.217/2,\ C=A+.82B`$。若 $`z\le a`$，用 $`\xi\gt.41,\ \rho\lt.232`$ 即得。若 $`z\ge a`$，则
```math
\rho\le\frac{.21z}{z-d_0},\qquad
\xi>\frac{.82}{1+(z/a)^{563/100}}.
```
代入 (5) 并清分母，只需
```math
(z/a)^{563/100}N(z)<D(z),\qquad
N(z)=A d_0-(A-.21)z,\quad D(z)=(C-.21)z-C d_0 .
```
这里 $`D\gt0`$，只查 $`N\gt0`$。比值 $`(z/a)^{563/100}N(z)/D(z)`$ 的导数与二次式
```math
Q(z)=563N(z)D(z)-100\cdot.21(C-A)d_0 z
```
同号。该二次式首项为负，$`Q(a)\gt12,\ Q(15.28)\gt.039,\ Q(15.29)\lt-.002`$，故最大比值出现在这两个小数之间。$`N`$ 递减、$`D`$ 递增，而直接整数比较给出
```math
(15.29/a)^{563}\left[N(15.28)/D(15.28)\right]^{100}<.876 .
```
于是 (5) 成立。

在 (4) 的 $`j=2`$ 项使用 (5)，$`j=3,4`$ 项仍用 $`\rho\lt.232`$，得到
```math
E_L>.0000227-.00159\xi+.0265\xi^2+.074\xi^3>5\cdot10^{-7}.
```
末步用 $`\xi^3\ge2t\xi^2-t^2\xi`$，取 $`t=.027`$ 后配方：
$`.0000227-(.00159+.074t^2)^2/[4(.0265+.148t)]\gt5\cdot10^{-7}`$。
因 $`u\log(u/(u-k))/k\le1/(1-\rho\xi)\lt1/.74`$，这给出 (2) 的严格下界。

## 3. 一个有理见证限制可提高的幅度

取 $`p=5.63,\ z=15.4`$。下列包围可只用整数运算复核：
```math
\begin{aligned}
8.3177661667&<a_0<8.3177661668,\\
.00000020618&<\tau<.00000020620,\qquad
.03118143532<w<.03118143535,\\
1&<X<1.0000001697,\qquad Y<.9750649928 .
\end{aligned}
```
第一行用 $`a_0=24\sum_{j\ge0}3^{-2j-1}/(2j+1)`$ 的前 12 项，尾项不超过首个略去项的 $`9/8`$。第二行取 100 次幂，与 $`(1/z)^{563}`$ 和两侧的 $`(a_0/z)^{563}`$ 比较。第三行用 $`X\le1+\gamma\tau`$ 及
$`[(1+.00000020620)/(1+.03118143532)]^{463}\lt.9750649928^{563}`$。
所以 $`k\gt k_0=.0104726045,\ s\lt s_1=.0127694428,\ u\lt u_1=1.904222`$。只取对数的前三项，
```math
\frac{s}{u\log(u/(u-k))}
<\frac{s_1}{k_0+k_0^2/(2u_1)+k_0^3/(3u_1^2)}<1.215963 .
```
这给出 (2) 的另一侧；不声称极小点恰在该见证处。
