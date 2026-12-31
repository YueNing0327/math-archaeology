# 第三层：每一阶都看不见，却严格不能删

[首猜率的极限](Limit.md) · [有限标号的阈值](Threshold.md) · [恰在整数倒数上](Knot.md) · [另一条曲线的指数层](kappa/README.md)

给定最佳首猜率 $`s`$。标号任意多时，最坏的名单大小只需取两个相邻整数。标号数 $`n`$ 有限时，[单阈值篇](Threshold.md)指出这两个整数经常不够。本篇不再只问「够不够」，而是找出缺掉的那一层，并精确量出它有多大。

固定

```math
 m\ge2,\qquad \frac1{m+1}<s<\frac1m,\qquad
 a=m((m+1)s-1),\qquad d=m-1 .
```

用 $`e_k`$ 表示全部质量放在大小 $`k`$ 的层权。写 $`\alpha^*=ae_m+(1-a)e_{m+1}`$，记

```math
 D_n^{\min}(s)=\min_{\sum\alpha_k/k=s}D_n(\alpha)
```

为[名次篇](Rank.md)中两种熵差在固定首猜率下的最小值。

**第三层定理。** 对所有充分大的 $`n`$，唯一最优层权恰为

```math
 \boxed{\quad
 \alpha^{(n)}=\alpha^*+
 \theta_n\big[e_1-m^2e_m+(m^2-1)e_{m+1}\big],\qquad \theta_n>0 .
 \quad} \tag{1}
```

多出的不是第三个邻居，而是**已经完全确定的单标号记录**。有仅依赖 $`s`$ 的 $`c>0,C>0`$ 使

```math
 \boxed{\quad
 \theta_n\sim C n^{-d/2} e^{-cn/d},\qquad
 D_n(\alpha^*)-D_n^{\min}(s)
   \sim \frac{d}{n}\theta_n .\quad} \tag{2}
```

两式的常数下文都给出。即使知道两层近似的每一个代数阶，也看不到这项严格改进。本篇不把固定 $`s`$ 的渐近式当作靠近 $`1/m`$ 时的一致式。

## 1. 为什么一层确定答案能改变问题？

把最先出现的名次 $`j`$ 反向编号为 $`l=n-j`$。记

```math
 f_k(l)=k\frac{(l)_{\underline{k-1}}}{(n-1)_{\underline{k-1}}},\quad
 F_l=a f_m(l)+(1-a)f_{m+1}(l),\quad
 G_l=1-m^2f_m(l)+(m^2-1)f_{m+1}(l).
```

这里 $`f_k`$ 是第 $`k`$ 层的名次律乘 $`n`$，下降幂的空积为 1。沿 (1) 的方向，总质量和首猜率都不变，名次密度变成 $`F_l+\theta G_l`$。恰有 $`d`$ 个末位 $`0\le l<d`$ 满足 $`F_l=0,G_l=1`$。这些位置在 $`\theta=0`$ 的单侧熵导数是无穷大，不能只在正密度上作微分。

令 $`D(\theta)=n^{-1}\sum_l(F_l+\theta G_l)\log(F_l+\theta G_l)`$。对充分小的正 $`\theta`$，

```math
 \begin{aligned}
 D'(\theta)&=c_n+\frac dn\log\theta+R_n(\theta),\\
 c_n&=\frac1n\sum_{l=d}^{n-1}G_l\log F_l,\qquad
 R_n(\theta)=\frac1n\sum_{l=d}^{n-1}G_l\log(1+\theta G_l/F_l).
 \end{aligned} \tag{3}
```

常数导数消去是因为 $`\sum_lG_l=0`$。有 $`R_n\ge0`$ 且当 $`\theta n^d`$ 充分小时，$`R_n\ll_s \theta n^d`$：$`G_l`$ 一致有界，而正的 $`F_l\gg_s(l/n)^d`$。

写 $`F(x)=am x^d+(1-a)(m+1)x^{d+1}`$，
$`G(x)=1-m^3x^d+(m^2-1)(m+1)x^{d+1}`$。因 $`|\log F_l|\ll_s1+|\log(l/n)|`$（$`l\ge d`$），黎曼和给出

```math
 c_n\longrightarrow c:=\int_0^1 G(x)\log F(x)\,dx
       =\Phi(1)-L(1)>0 . \tag{4}
```

这里 $`F=g_s`$；$`\Phi`$ 和割线 $`L`$ 见[极限篇式 (3)](Limit.md)。最后一步用 $`0<a<1`$ 的严格凸性，以及 1 在割线两点之外。

置 $`u_n=\exp(-nc_n/d)`$。因为 $`c>0`$，$`u_n`$ 指数小，(1) 在 $`[0,u_n]`$ 内给出合法层权。$`D'`$ 严格增，始于负无穷，在 $`u_n`$ 已非负，故唯一零点满足

```math
 0<\theta_n\le u_n,\qquad
 \log(u_n/\theta_n)=(n/d)R_n(\theta_n)
                  =O_s(n^{d+1}u_n).
```

从零积到该点，或把 $`D'(\theta_n)=0`$ 从 (3) 中减掉再积，得到

```math
 \theta_n\sim e^{-nc_n/d},\qquad
 D(0)-D(\theta_n)=\frac dn\theta_n+O_s(n^d\theta_n^2). \tag{5}
```

所以即便不化简 $`c_n`$，也已有相对误差趋于零的公式。接下来须排除别的层同时加入。

## 2. 一条支撑线，排除其余全部层

令 $`b_l^\circ=F_l+\theta_n G_l`$，在正密度 $`b^\circ`$ 处记

```math
 V_{k,n}=\frac1n\sum_{l=0}^{n-1} f_k(l)\log b_l^\circ .
```

记 $`L_n`$ 为经过 $`(1/m,V_{m,n})`$ 与 $`(1/(m+1),V_{m+1,n})`$ 的直线。驻点式正是 $`V_{1,n}=L_n(1)`$。关键是

```math
 \sup_{2\le k\le n}|V_{k,n}-\Phi(1/k)|\longrightarrow0 . \tag{6}
```

**证明。** 对固定 $`k\ge2`$，$`l<d`$ 的总概率为 $`O_{k,d}(n^{-k})`$，而 $`|\log\theta_n|=O_s(n)`$，故末位贡献消失。$`l\ge d`$ 时把 $`\log b_l^\circ`$ 换成 $`\log F_l`$ 的误差一致趋零；与 (4) 同理得到所需积分极限。另一方面，$`b_l^\circ`$ 是非负层混合，随 $`l`$ 不减。随机次序中多放一个候选，最早名次只会提前，因此 $`V_{k,n}`$ 关于 $`k`$ 不减。最末端 $`V_{n,n}=\log b_{n-1}^\circ\to\log F(1)=\Phi(0)`$。固定 $`k_0`$ 后，$`k\ge k_0`$ 的全部项都夹在分别趋于 $`\Phi(1/k_0)`$ 和 $`\Phi(0)`$ 的上下界之间。再令 $`k_0\to\infty`$，就证明了 (6)。

由 (6)，$`L_n\to L`$ 在 $`[0,1]`$ 一致成立。除掉 $`1/m,1/(m+1)`$ 后，由 $`1/k`$（$`k\ge2`$）及其极限点零组成的紧集上，$`\Phi-L`$ 有严格正的最小值。因此其余层均有 $`V_{k,n}>L_n(1/k)`$。对任意同首猜率的层权，熵差泛函的切平面给出的费用不低于 (1) 的费用；只要用到其他层便更高。由于 $`x\log x`$ 严格凸且名次变换按反向名次是对角非零的三角变换，最优层权唯一。

## 3. 从指数里取出准确的幂因子

还需算 $`c_n`$ 到 $`o(1/n)`$，否则误差在指数里不能忽略。以下只用有界区间积分及固定阶乘，写

```math
 A=am,\quad B=(1-a)(m+1),\quad
 L_0(x)=\log(A+Bx),\qquad L_1(x)=\frac{B[(d+1)x-d]}{A+Bx}.
```

为免混淆，以下 $`L_0,L_1`$ 不是前节割线。定义

```math
 \begin{aligned}
 E_r(x)&=\tfrac r2\big[r(r-1)x^{r-1}-(r-1)(r-2)x^{r-2}\big]\quad(r\ge2),\\
 G_1(x)&=-m^2 E_m(x)+(m^2-1) E_{m+1}(x),\\
 T_1(x)&=\frac{d(d+1)}2-\frac{d(d-1)}{2x},\\
 R(x)&=(G(x)-1)d\log x+G(x)L_0(x),\\
 R_1(x)&=G_1(x)\log F(x)+(G(x)-1)T_1(x)+G(x)L_1(x).
 \end{aligned}
```

在零点用连续延拓定义 $`R(0)`$。式 (2) 中的常数为 $`C=e^{-D/d}`$，其中

```math
 D=\sum_{r=0}^{d-1}\left(1+r+\tfrac12\log(2\pi)-\log((d-r-1)!)\right)
 +(\tfrac12-d)R(0)-\tfrac12 R(1)+\int_0^1 R_1(x)\,dx . \tag{7}
```

**核对这个常数。** 对 $`l\ge d`$ 写 $`x=l/n`$，

```math
 T_l=\sum_{r=0}^{d-1}\log\frac{l-r}{n-1-r},\qquad
 L_l^\circ=\log\left(A+B\,\frac{l-d}{n-1-d}\right).
```

于是 $`\log F_l=T_l+L_l^\circ`$。先把裸的 $`T_l`$ 单独抽出。对每个 $`r`$，由阶乘的 Stirling 公式，

```math
 \begin{aligned}
 \sum_{l=d}^{n-1}\log\frac{l-r}{n-1-r}
 &=\log\frac{(n-1-r)!}{(d-r-1)!}-(n-d)\log(n-1-r)\\
 &=-n+(d-r-\tfrac12)\log n+1+r+\tfrac12\log(2\pi)\\
 &\hspace{12mm}-\log((d-r-1)!)+O_d(1/n).
 \end{aligned}
```

所有 $`\log n`$ 的系数相加恰为 $`d^2/2`$。

剩下的是 $`(G_l-1)T_l+G_l L_l^\circ`$。下降幂展开及对数展开给出

```math
 \begin{aligned}
 G_l&=G(x)+G_1(x)/n+O_s(n^{-2}),\\
 L_l^\circ&=L_0(x)+L_1(x)/n+O_s(n^{-2}),\\
 T_l&=d\log x+T_1(x)/n+O_d(l^{-2}).
 \end{aligned}
```

前两式是固定次数多项式及远离零的光滑函数展开；最后一式中 $`r/l\le(d-1)/d`$。因此剩下的项等于 $`R(x)+R_1(x)/n`$ 加上绝对和 $`o(1)`$ 的误差。最靠近零处用 $`|G_l-1|\ll_s x^d`$，于是 $`l^{-2}`$ 余项之和为 $`O_s((1+\log n)/n)`$；交叉项用 $`1/(nl)`$，多项式误差至多再乘 $`1+|\log x|`$。

$`R`$ 绝对连续且导数可积，$`R_1`$ 至多有可积的对数奇点。故

```math
 \sum_{l=d}^{n-1} R(l/n)
 =n\int_0^1 R+(\tfrac12-d)R(0)-\tfrac12 R(1)+o(1),
 \qquad
 \frac1n\sum_{l=d}^{n-1} R_1(l/n)=\int_0^1 R_1+o(1).
```

第一式可逐小区间对导数积分；权 $`1-\{nx\}`$ 与每个可积函数相乘后的积分趋于该函数积分的一半，先对阶梯函数验证再按绝对积分逼近即可。

由 $`-d+\int R=c`$，合并各项即

```math
 nc_n=nc+\frac{d^2}{2}\log n+D+o(1).
```

代回 (5) 得证。

**这笔钱来自哪儿？** 确定层能独自在最末 $`d`$ 个位置上制造质量，获得对数级的边际收益，但它在这些位置的总出现概率只有 $`d/n`$。恰好要小到指数尺度，才抵得上在其余位置的固定代价 $`c`$。这里的指数差来自概率为零的格子；在[临界曲线](kappa/README.md)上，指数差来自远处的极点。两边的证明互不借用，也都说明仅有幂次展开还不足以证明精确取等。
