# 给每个方向留出一笔可转用的投影费

**目的。** 单看普通截长熵，旧证明在 $`3.55132\ldots`$ 遇到一道真障碍。现在给每根截线加上错位费。把一根悬空线段移到底部时，它的错位费也被抹掉了，所以不能直接照搬旧证明。这里先假设收费方向已压到底，证明一个比“成本非负”更强的不等式。下一步再用这笔余量[把压缩撤掉](wall-payment.md)。

以下 $`1\lt p\lt\infty`$，$`\gamma=1-1/p`$。取 $`c,d\gt0`$ 满足[法向条件 (4)](normal-price.md)，即对每个 $`0\lt v\le1`$，
```math
h_p(v)=\gamma\frac{1-v}{v}(1-(1-v)^p)
\le-\log v+\min\{c,d(1-v)/v\}.
\qquad (1)
```
本篇任意维数的结论只依赖 (1)，不使用后文的常数分段。所有集合、截线和包含关系都按零测差异理解。

## 1. 要留出多少钱？

对正象限内有界可测集 $`H`$，一根截线 $`A`$ 的长度记 $`\ell`$。写
```math
\delta(A)=\min_{t\ge0}\left[c|A\setminus[0,t]|+d|[0,t]\setminus A|\right],\qquad
L^*(A)=\ell\log\ell-\delta(A),\qquad 0\log0=0 .
```
沿第 $`j`$ 轴逐线积分 $`L^*`$，记为 $`\mathcal L_j^*(H)`$。不扣 $`\delta`$ 的版本记为 $`\mathcal L_j(H)`$。两者都不是实付的边界费用，而是各行之间转移费用的记账量。

固定一行，收费方向为 $`i`$，单价 $`w(x)=(\sum_j a_j|x_j|^p)^{1/p}`$，$`a_j\gt0`$。令 $`U_i=1`$，其余为独立的 $`[0,1]`$ 均匀数。设
```math
F=\mathbb E w(U),\quad q_j=\mathbb E[U_j\partial_j w(U)]\ (j\ne i),
\quad Q=\sum_{j\ne i}q_j,\quad
T=\sum_{j\ne i}a_jU_j^p .
```
把每个 $`q_j`$ 分成法向所需的 $`\widehat q_j`$ 与可用余量 $`b_j`$：
```math
\boxed{\quad
\widehat q_j=\mathbb E\left[a_j U_j^p\int_0^1
       \frac{a_i\,dt}{(a_i+tT)^{1+\gamma}}\right],\qquad
 b_j=q_j-\widehat q_j>0 .\quad}
\qquad (2)
```
对 $`t`$ 积分可知这正是[法向证明 §2](normal-price.md)的 $`\mathbb E B_j/\gamma`$。不把 $`\widehat q_j`$ 换成 $`q_j`$ 是本篇的关键。

假设 $`H`$ **只沿 $`i`$ 轴压到了底部**，即 $`H=\{(x_i,y):0\lt x_i\lt f(y)\}`$，$`y=x_{\widehat i}`$。不要求 $`f`$ 单调。令 $`D=\{f\gt0\}`$。对 $`j\ne i`$，$`L_j^D`$ 表示 $`D`$ 的第 $`j`$ 向截长；$`\ell_j^H`$ 表示 $`H`$ 的相应截长。定义
```math
\begin{aligned}
J_w^*(H)&=\int_D w(f(y),y)\,dy-F|H|
   +Q\mathcal L_i(H)-\sum_{j\ne i} q_j\mathcal L_j^*(H),\\
R_j^*(H)&=\int_D L_j^D\,dy-|H|+\mathcal L_i(H)-\mathcal L_j^*(H).
\end{aligned}
```
注意 $`\int_D L_j^D`$ 是截长平方在低一维底面上的积分。$`R_j^*\ge0`$：由 $`\ell_j^H\le L_j^D`$ 和 $`\delta\ge0`$，有
```math
R_j^*(H)\ge\int_D\left[L_j^D-f+f\log(f/L_j^D)\right]\,dy\ge0
```
（$`1-z+z\log z\ge0`$）。零长截线在 $`D`$ 内只占零测集。

**定理。** 对每个这样的 $`H`$，
```math
\boxed{\displaystyle J_w^*(H)\ \ge\ \sum_{j\ne i} b_j R_j^*(H).}
\qquad (3)
```
这不是把 $`w`$ 本身拆成线性权加另一个范数。余量是对整个投影的积分估计。

## 2. 截于立方体，分面求导

对维数归纳。一维两边均为零。把 $`H`$ 截成 $`H_t=H\cap(0,t)^n`$，对 (3) 两边关于 $`t`$ 求导。在每一张面都约去共同的 $`t^{n-1}`$，把面缩到单位大小。$`\delta`$ 一次齐次，截长熵的 $`\log t`$ 项在每一对方向中抵消。

这些操作只需几乎处处的 $`t`$。具体地，对一条截线的前缀，截长与 $`\delta`$ 绝对连续，熵导数的绝对积分有限，见[法向证明 §1](normal-price.md)。每个外层底点自 $`t_0=\max x_{\widehat j}`$ 起参与，将积分写成入场值加从 $`t_0`$ 起的导数积分，再用 Fubini。$`\int_D L_j^D`$ 的情形相同，内层只是截长平方；图高 $`f`$ 截成 $`\min(t,f)`$。这给出局部绝对连续性和各最大坐标的分面贡献，不需要给 $`H`$ 假设光滑迹。细节也可对照[普通熵版 §4](../high-limit/row-entropy.md)。所有项在 $`t\downarrow0`$ 时趋于零。

### 法向面 $`x_i=t`$

设 $`S=\{u\in(0,1)^{n-1}:f(tu)\gt t\}`$，$`g(u)=\partial_i w(1,u)`$，$`\bar g=F-Q`$。左边的导数贡献为
```math
\int_S(g-\bar g)-\sum_{j\ne i}q_j\mathcal L_j^*(S).
```
每个 $`R_j^*`$ 的对应贡献为 $`-\mathcal L_j^*(S)`$，因为投影在这一面不变。由[法向定理 (5)](normal-price.md)，这里正好可以留出每个 $`b_j`$。

### 切向面 $`x_k=t`$，$`k\ne i`$

在本节的单位面上用 $`u`$ 表示余下 $`n-2`$ 个坐标。记
```math
r(u)=\min\{1,f(y_k=t,y_{\widehat k}=tu)/t\},\quad
B=\{(z,u):0<z<r(u)\},\quad D_0=\{r>0\}.
```
$`z`$ 是缩放后的 $`i`$ 坐标。以下 $`w(r,1,u)`$ 的坐标顺序为 $`i,k,`$ 其余。令
```math
T_w=\int_{D_0}w(r,1,u)\,du-(F+q_k)|B|
+Q\mathcal L_i(B)-\sum_{j\ne i,k}q_j\mathcal L_j^*(B).
\qquad (4)
```
则 $`J_w^*`$ 的实际贡献为 $`T_w+q_k Z_k`$，$`Z_k\ge0`$。这里 $`Z_k`$ 是在第 $`k`$ 向增长的截线上，以 $`1+\log t`$ 代替该线 $`L^*`$ 的实际导数所多计的量，按相同尺度积分；它与单价无关，非负性来自[前缀导数界 (3)](normal-price.md)。

若 $`j\ne i,k`$，$`R_j^*`$ 的贡献正好为 $`R_j^*(B)`$。对 $`j=k`$，令 $`\rho(u)\in[0,1]`$ 表示该投影截线在 $`(0,t)`$ 内的长度除以 $`t`$；截长平方的导数给出 $`2\rho`$。故 $`R_k^*`$ 的贡献为
```math
\int_{D_0}\big[2\rho-2r+r\log r\big]\,du+Z_k
\ \le\ Y_k:=\int_{D_0}[2(1-r)+r\log r]\,du+Z_k .
\qquad (5)
```
此处有两个 $`-r`$，一个来自体积，一个来自第 $`k`$ 轴截长熵的导数。**实际贡献未必非负**；右边 $`Y_k`$ 则非负。下面控制的是这个较大的量。

## 3. 合并两个坐标，检查余量是否缩水

设
```math
w'(z,u)=w(z,z,u),\qquad G(u)=w'(1,u),\qquad
\theta=\frac{a_k}{a_i+a_k}.
```
对合并行以撇号表示相应各量。则
```math
F'=F+q_k,\quad q'_j=q_j-D_j,\quad
D_j=-\mathbb E[U_kU_j\partial_{kj} w(U)]\ge0\quad(j\ne i,k).
```
且
```math
A:=\theta(F'-Q')=\mathbb E_u\partial_k w(1,1,u)
\ge 2q_k+\sum_{j\ne i,k}D_j .
\qquad (6)
```
前两式沿 $`U_k`$ 分部积分得到。最后一式积分 $`\partial_k(U_k^2\partial_k w)`$，用 $`\sum_\ell U_\ell\partial_{k\ell}w=0`$ 和非对角混合偏导非正。另有投影界
```math
\int_{D_0}G\ge (F'-Q')|D_0|+\sum_{j\ne i,k}q'_j\int_{D_0} L_j^{D_0}.
\qquad (7)
```
将 $`D_0`$ 逐轴压到底，左边下降，右边的截长平方积分上升。对所得下集，把各坐标逐一换成独立均匀数乘以原截长，再在单位参数处取凸切线，即得 (7)，详见[普通熵证明 §5.1](../high-limit/row-entropy.md)。

幂平均给出
```math
w(r,1,u)=\big[(1-\theta)w'(r,u)^p+\theta G(u)^p\big]^{1/p}
\ge(1-\theta)w'(r,u)+\theta G(u).
```
代回 (4)，减去 $`(1-\theta)J_{w'}^*(B)`$，用 (7)。下式各和均遍及 $`j\ne i,k`$：
```math
\begin{aligned}
T_w-(1-\theta)J_{w'}^*(B)\ \ge\
&\theta\sum_j q'_j R_j^*(B)
   +A\int_{D_0}(1-r)\\
&+\left(q_k+\sum_jD_j\right)\int_{D_0}r\log r
   -\sum_jD_j\mathcal L_j^*(B).
\end{aligned}
```
由 (6) 及 $`L_j^{D_0}\le1`$，每个 $`D_j`$ 配到的 $`1-r`$ 至少是 $`L_j^{D_0}-r`$。给 $`q_k`$ 保留两份 $`1-r`$，并加回 $`q_k Z_k`$，于是
```math
T_w+q_k Z_k\ge (1-\theta)J_{w'}^*(B)
+\sum_j(\theta q'_j+D_j)R_j^*(B)+q_kY_k .
\qquad (8)
```

最后核对归纳。合并后的自系数是 $`a_i+a_k`$。式 (2) 给出
```math
(1-\theta)\widehat q'_j\le\widehat q_j,
```
因为消去分子中的 $`1-\theta`$ 后两边分子相同，而对每个 $`0\le v\le1`$，
```math
a_i+a_k+v(T-a_kU_k^p)\ \ge\ a_i+vT .
```
故 (8) 经归纳后，$`R_j^*(B)`$ 的系数至少为
```math
(1-\theta)b'_j+\theta q'_j+D_j
=q_j-(1-\theta)\widehat q'_j\ge b_j .
```
又 $`q_kY_k\ge b_kY_k`$，由 (5) 可支付 $`k`$ 向所需的贡献。无剩余自由坐标时按单点质量 1、空和 0 处理。每张面的导数比较都成立，积分直到立方体覆盖 $`H`$，即得 (3)。

至此只完成了沿 $`i`$ 轴压到底后的证明。撤掉这次压缩还要计入真实的额外端点，并利用不同截线的交叠，见[错位费的支付](wall-payment.md)。
