# 六维第二层：保留高度核，再取全尺度的精确熵常数

沿用[逐片换尺度](seven-next-scale.md)。这里仍然只算第二层：实际支付为 $`\alpha w(Av,y)+(1-\alpha)w(0,y)`$，不改变第一层高度、法向价或环账。区别在于，不把每个高度上的幂根核先换为齐次幂的弦下界。

**预算中的替换。** 取 $`c=\log 2,\ 0\lt d\le .23,\ \rho=d/(2c)\le1/6`$。记 $`X=(1+z^{-p})^\gamma,\ \gamma=1-1/p`$。按原行测度归一为 1，在 [seven-next-scale.md 式 (3)](seven-next-scale.md) 中把
```math
 h_2T_2\quad\text{换为}\quad
 \frac{\alpha A X}{z}\,T_{K_\xi},
 \qquad \xi=\left(\frac z{\eta A}\right)^p.
```
其余 $`h,D,s`$ 不变。对任意有限正尺度 $`\eta`$，统一有
```math
\boxed{\quad T_{K_\xi}\le\min\{3V_2,\ C\mathcal H\},\qquad
 C=\begin{cases}
 .62253350 & 1<p\le 7.916330326734,\\
 .623 & 7.916330326734<p\le7.92,\\
 .62523 & 7.92<p\le8.
 \end{cases}\quad} \qquad (1)
```
这里 $`\mathcal H`$ 是原图横线熵。这一界对只取坏行再归一也成立，因此可以接入[联合熵](eight.md)或[七维的好行独占比较](seven-next.md)。例如原来 $`N=L-C_{\mathrm{old}}h_2`$ 的位置可改用
```math
 N=L-\frac{\alpha A X}{z}C .
```
新系数**不再乘** $`(1-R)/\gamma`$。同一片、同一尺度也可选回旧界，因此允许把此处的 $`C`$ 换成 $`\min\{C,(1-R)C_{\mathrm{old}}/\gamma\}`$，其中 $`R=(1+\xi)^{-\gamma}`$，$`C_{\mathrm{old}}`$ 须已在相应 $`p,d`$ 上证明。$`\eta=\infty`$ 时直接保留旧式的零损失。以下说明核与证明；(1) 不是六维全形状门槛的证明。

## 1. 高度积分中的精细损失

固定底轴、其余底变量及面参数 $`z\gt0`$。记坏行底长为 $`B\gt0`$，高度 $`t\gt0`$ 处的层长为 $`\ell(t)=|\{v\gt t\}|`$，其中 $`v=\delta/(2c)`$ 是原来的第二层高度。记
```math
 u=\ell(t)/B,\qquad r=1-u,\qquad
 x=\left(\frac{zB}{At}\right)^p,\qquad
 S(x)=1-(1+x)^{-\gamma}.
```
在[盒核分层后的共同被积量](seven-next-scale.md)中，
```math
 \mathcal B_A=A V_2+A B\int_0^\infty r S(xr^p)\,dt,\qquad V_2=\int_0^\infty \ell(t)\,dt.
```
令 $`\Lambda=\eta A`$。在 $`t=\eta B`$ 处，$`x=\xi`$；写 $`R=(1+\xi)^{-\gamma}`$。我们要用
```math
 rS(xr^p)\ \ge\
 S(\min\{x,\xi\})-(1-R)u-K_\xi(u).\qquad (2)
```
在 $`x\ge\xi`$ 上，所需损失为 $`r[(1+xr^p)^{-\gamma}-R]`$，最大值取在 $`x=\xi`$。在 $`x\le\xi`$ 上直接相减，两支在接点相等。因此对固定 $`u`$，(2) 对所有 $`x`$ 成立所需的最小损失是
```math
 \boxed{\quad K_\xi(u)=\max_{0\le y\le\xi}
 \left[uR-(1+y)^{-\gamma}+r(1+yr^p)^{-\gamma}\right].\quad}\qquad (3)
```
取 $`y=\xi`$ 可见 $`K_\xi\ge0`$，在 $`u=0,1`$ 均为零。若 $`0\lt u\lt1`$，令 $`a=r^{(p+1)/(1+\gamma)}`$，则极大点为
```math
 y_*=\begin{cases}
 \xi,&1<p\le2,\\
 \min\{\xi,(1-a)/(a-r^p)\},&p>2 .
 \end{cases}
```
这是因为被极大化函数的导数符号为 $`(1+yr^p)/(1+y)-a`$ 的符号。前一段有 $`a\le r^p`$，后一段才有 $`r^p\lt a\lt1`$。

对任意非负核 $`m`$ 记 $`T_m=\int_0^\infty Bm(\ell(t)/B)\,dt`$，空线取零。对 (2) 积分，首项与[原分界公式 §2](seven-next-scale.md) 完全相同，得到
```math
 \mathcal B_A\ge ARV_2+\Lambda (z/\Lambda)^p R\,B^2-A T_{K_\xi}.
```
乘物理份额 $`\alpha`$，再除以 $`q=z/X`$ 即得页首替换。此式是在固定共同被积量内部成立，故仍可随平片、$`z`$ 选择 $`\eta`$。此外，用 $`S(yr^p)\ge r^p S(y)`$ 退回旧估计，(2) 对所有 $`x`$ 也可用损失 $`(1-R)m_p(u)/\gamma`$，其中 $`m_p(u)=\gamma r(1-r^p)`$。由 (3) 的最小性，$`K_\xi`$ 不超过该旧核。

## 2. 消去所有计量尺度

令 $`e=(p-1)/(1+\gamma)`$。对 $`0\lt u\lt1`$ 有
```math
 \begin{aligned}
 K_*(u;p)&:=\sup_{\xi>0}K_\xi(u)
 =\sup_{y\ge0}r[(1+yr^p)^{-\gamma}-(1+y)^{-\gamma}]\\
 &= r\,\frac{(1-r^e)^{1+\gamma}}{(1-r^p)^\gamma}.
 \end{aligned}\qquad (4)
```
第一步用 (3) 中 $`R\le(1+y)^{-\gamma}`$，反方向取 $`\xi=y`$。第二步求导，此次极大点为 $`y=(1-a)/(a-r^p)`$，其中 $`a=r^{p/(1+\gamma)}`$；代回并用 $`a^\gamma=r^e`$ 即得。两端按零值延拓。

**关于 $`p`$ 的单调性。** 将 (4) 中的优化变量换为 $`s=(1+y)^\gamma\ge1`$，两个幂的差为
```math
 [(1-r^p)+r^p s^{1/\gamma}]^{-\gamma}-s^{-1}.
```
固定 $`s,r`$，增大 $`p`$ 时 $`r^p`$ 减小使第一项增大；$`\gamma`$ 增大也使第一项增大，因为它是 $`1,s`$ 按权重 $`1-r^p,r^p`$ 取 $`1/\gamma`$ 次幂平均的倒数。取上确界后仍非减。

**两个线性界。** 显然 $`K_*\le r`$。另一个界只需在 $`p=8`$ 证明。此时 $`1\lt e=56/15\lt4,\ 2e\lt8,\ \gamma\gt1/2`$，故
```math
 K_*(u;8)
 \le \frac{r(1-r^e)}{(1+r^e)^\gamma}
 \le \frac{4ru}{\sqrt{1+r^4}}
 \le\frac4{\sqrt2}u<3u\qquad(u>0).
```
积分即得 (1) 的体积界。

## 3. 从单变量比值到整图熵

设 $`H(u)=-u\log u`$，两端取零。对任何 $`C\ge.62`$，只要
```math
 K_*(u;p)\le 2C H(u)\qquad(0\le u\le1),\qquad (5)
```
就有 $`T_{K_\xi}\le C\mathcal H`$。关键是**无需断言 $`K_\xi`$ 或 $`K_*`$ 凹**。取一个显然凹的上界
```math
 m(u)=\min\{3u,2C H(u),1-u\}.
```
它两端为零，几乎处处导数 $`w=m'`$ 非增，$`-1\le w\le3`$。记 $`w_+,w_-`$ 为正部和负部的绝对值，$`M=\int_0^1 w_+=\int_0^1 w_-=\max m\le 2C/\exp(1)`$。

在非空行底集 $`D`$ 上按长度归一为 $`|D|=1`$。坏行比例 $`B\le1`$；$`m`$ 的凹性给出 $`B m(\ell/B)\le m(\ell)`$。按 $`v`$ 递减给各行赋秩 $`r(y)`$，等高按底坐标递增分配，如[原高度配对 §1](lower-second.md)。秩在 $`[0,1]`$ 上均匀，每层占据一个前缀。于是
```math
 \begin{aligned}
 T_{K_\xi}
 &\le\int_0^\infty m(\ell(t))\,dt
 =\int_D w(r(y))v(y)\,dy\\
 &=\frac1M\int_{D^2}w_+(r(y))w_-(r(z))[v(y)-v(z)]\,dy\,dz .
 \end{aligned}
```
在 $`\delta(I_y)`$ 中试用 $`I_z`$ 的最优前缀，得
```math
 v(y)-v(z)\le \tfrac12|I_y\setminus I_z|+\rho|I_z\setminus I_y| .
```
设在一列 $`x`$ 中，占据行的集合为 $`S`$，其长度为 $`\beta`$；$`U=\int_S w_+(r(y))\,dy,\ V=\int_S w_-(r(y))\,dy`$。将上式按列积分，所需的逐列界就是
```math
 J=\tfrac12 U(1-V/M)+\rho V(1-U/M)\le C H(\beta).\qquad (6)
```

* $`\beta\le.08`$ 时，$`J\le U/2+\rho V\le1.5\beta`$，因为两种导数不在同一点非零，且 $`\rho\le1/6`$。用 $`-.62\log(.08)\gt1.5`$。
* $`\beta\ge.85`$ 时，对补集用 $`J\le(M-V)/2+\rho(M-U)\le(1-\beta)/2`$。用 $`H(\beta)\ge\beta(1-\beta)`$ 和 $`.62\cdot.85\gt1/2`$。
* $`.08\le\beta\le.85`$ 时，令 $`\theta=\rho/(1/2+\rho)\le1/4`$。恒等式
  ```math
  J=\tfrac12\theta M+
  \frac{1/2+\rho}{M}(U-\theta M)((1-\theta)M-V)
  ```
  给出三种情形。若后两因子非负，把 $`S`$ 换成秩的前 $`\beta`$ 段会增大 $`U`$、减小 $`V`$，不减小 $`J`$；在此前缀上 $`V=0`$ 或 $`U=M`$，所以 $`J=m(\beta)/2\le C H(\beta)`$。若两因子非正，改取秩的后 $`\beta`$ 段得 $`J=\rho m(1-\beta)\le2\rho C H(1-\beta)`$。这里 $`-\log(1-\beta)/\beta`$ 递增，在 $`.85`$ 处小于 3，因此 $`H(1-\beta)\le3\beta(1-\beta)\le3H(\beta)`$。其余情形 $`J\le\theta M/2\le C/(4\exp(1))\lt C/8`$，而 $`H`$ 在该段两个端点都大于 $`1/8`$。

由 (6) 逐列积分得到所需的熵界。若只在坏行上按 $`dy/B`$ 归一，同样成立，此时左边为 $`T_{K_\xi}/B`$。行归一化并未改动高度变量。

## 4. 连续证书及常数的意义

由两个线性界，(5) 在 $`u\le.08`$ 和 $`u\ge.85`$ 上已成立。对剩余闭区间，固定各组指数上端 $`p`$，置
```math
 J_C(u)=2CH(u)-K_*(u;p),\qquad
 a=r^e,\quad b=r^p,\quad r=1-u .
```
在内点，
```math
 \frac{d}{du}K_*(u;p)=
 \frac{(1-a)^{1+\gamma}}{(1-b)^\gamma}
 \left[-1+(p-1)\left(\frac{a}{1-a}-\frac{b}{1-b}\right)\right].
```
[独立脚本](verify_six_height.py) 仅复用[整数区间算术](../../finite-threshold/ramp_constants.py)。每个闭片用中点的 $`J_C`$ 下界减去半宽乘全片 $`|J_C'|`$ 上界；若未证正则二分。由 §2 的单调性，每一行覆盖从 $`1`$ 以上至表中上端的全部实指数。

| $`p`$ 上端 | $`C`$ | 默认闭片数 | 中段 $`J_C`$ 认证下界 |
|---:|---:|---:|---:|
| 7.916330326734 | .62253350 | 65 | $`8.5787\cdot10^{-11}`$ |
| 7.92 | .623 | 26 | $`1.68081092582\cdot10^{-4}`$ |
| 8 | .62523 | 50 | $`2.836641\cdot10^{-8}`$ |

**独立熵估计的最优性。** 取 $`B=1`$，将行分为比例 $`u,1-u`$ 两组，分别用 $`(L,L+2)`$、$`(L,L+1)`$，其中 $`Ld\gt2c`$。两组行的最优前缀都是空集，故 $`v`$ 分别为 $`1,1/2`$。只在一段单位长的列上产生熵 $`\mathcal H=H(u)`$，而 $`T_{K_\xi}=K_\xi(u)/2`$。由 (4) 可取某个 $`\xi`$ 实现 $`K_*(u;p)`$。所以对 $`7.90\le p\le8`$，统一于全部正尺度的最小熵常数为
```math
 C_{\mathrm{opt}}(p)=\sup_{0<u<1}\frac{K_*(u;p)}{2H(u)} .
```
确实，右侧在 $`p=7.90,\ u=.49685`$ 时已大于 $`.62`$，可以直接用 §3。脚本还在同一宽度、$`p=7.916330326732`$ 证明比值大于 $`.62253349`$。结合[矩形门槛证书](../../high-limit/rect_limit.py) 的 $`7.916330326732\lt R_6\lt7.916330326734`$，有
```math
 .62253349<C_{\mathrm{opt}}(R_6)<.62253350 .
```
上端的严格性还用到比值在 $`u\downarrow0`$ 趋于零、在 $`u\uparrow1`$ 趋于 $`1/2`$，且内点严格小于该上界。这里的最优性只指 (3) 所定义核的**单独、全尺度**熵界，不是说实际第二层支出达到这一损失。

~~~sh
python -B verify_six_height.py
python -B verify_six_height.py --refine 2
~~~
