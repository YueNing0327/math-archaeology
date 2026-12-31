# 不取极限也能解：最坏差距应该按 d−2 定位

[本辑总论](README.md) · [有限修正的显式系数](Shift.md) · [半轴精确解](kappa/README.md) · [任意阶数的一阶夹逼](Transfer.md)

令 $`M_d(R)`$ 为[迁移篇](Transfer.md)中的有限问题：归一化行参数不超过 $`R`$，删位边际相同，格频的二至 $`d`$ 次幂和相同，求两表最优命中率差的上确界。使用允许输入位数、共同步长增长的口径，不是固定样本量和固定单位格的问题。

**结论。** 存在绝对常数 $`R_0`$，对于每一个 $`R\ge R_0`$ 和每一个整数

```math
 2\le d\le 2+\sqrt R/4 ,
```

有限问题的最优值和唯一归一化多项式势，都由下文两个标量方程精确给出。更具体地，存在与 $`d,R`$ 无关的实解析函数 $`\Lambda(a,h)`$，定义在 $`[0,1/4]\times\{0\}`$ 的某邻域内。以下两式分别对上述 $`R,d`$ 和 $`0\le a\le1/4`$ 成立：

```math
 \boxed{ M_d(R)=\Lambda\left(\frac{d-2}{\sqrt R},\frac1R\right),
 \qquad \Lambda(a,0)=\lambda(a). }
```

这里 $`R_0`$ 未给出实用数值。结论覆盖的是整个起始区间，而不只是固定某个 $`d`$。

因此在该区间一致地有

```math
 M_d(R)=\lambda((d-2)/\sqrt R)+O(1/R).
```

上辑的极限按 $`d-1`$ 或 $`d-2`$ 定位都一样；要看清下一阶，两者就不同。特别地，对固定的 $`d\ge2`$，

```math
 \boxed{\displaystyle
 M_d(R)=\frac13-\frac{4\sqrt2(d-2)}{9\sqrt R}
  +\frac{14(d-2)^2-12}{27R}+O_d(R^{-3/2}).}
```

二次配平没有 $`R^{-1/2}`$ 修正，第三次才第一次出现。

## 1. 把直线相位弯成多项式

本篇的有限对偶问题是找 $`\deg P\le d-1`$，$`P(0)=0`$，满足

```math
 \operatorname{clip}(x-y,-1,1)\le l(x+y+1)+P(x)-P(y)
 \qquad(0\le x,y\le R). \tag{1}
```

最小 $`l`$ 就是 $`M_d(R)`$。置

```math
 m=d-2,\quad a=m/\sqrt R,\quad h=1/R,\quad
 w=r+1,\quad D=R-w,\quad B=\sqrt{D+k^2}.
```

未知参数为 $`r,k`$。定义

```math
 t=\operatorname{arsinh}\sqrt{v/D},\qquad
 F(v)=k\cosh t\cosh(mt)+B\sinh t\sinh(mt),\quad L(v)=F(v)^2 .
```

取下列方程组在[半轴解](kappa/README.md)附近的分支：

```math
 F(r)=\sqrt2,\qquad L(r+1)=2+r-k^2 . \tag{2}
```

答案是

```math
 l=\frac1{3+2(r-k^2)},\qquad P(u)=1+l+lu-2l L(w-u). \tag{3}
```

(2) 立即给出 $`P(0)=0,\ P(1)=1-2l`$。

关键是 $`m`$ 为整数。由双曲加法公式，$`\cosh(mt)`$ 与 $`\sinh(mt)`$ 来自 $`(\cosh t+\sinh t)^m`$ 的偶次和奇次部分。用 $`\sinh^2t=v/D,\ \cosh^2t=1+v/D`$，可知 $`m`$ 为偶数时 $`F`$ 是 $`\cosh t`$ 乘次数至多 $`m/2`$ 的多项式；$`m`$ 为奇数时 $`F`$ 本身就是次数至多 $`(m+1)/2`$ 的多项式。两种情形 $`L`$ 都是次数至多 $`m+1`$ 的多项式，且在变量 $`v`$ 下系数非负。因此 $`P`$ 的次数合格。

在 $`w\le u\le R`$ 上，令

```math
 \theta=\arcsin\sqrt{(u-w)/D},\quad z^2=u-w,\quad
 b=B\sin\theta,\quad c=k\cos\theta .
```

由 $`b^2+c^2=z^2+k^2`$ 以及 $`F(-z^2)=c\cos(m\theta)-b\sin(m\theta)`$ 得

```math
 P(u)=\frac{3+l}{2}
 +l\big[(b^2-c^2)\cos(2m\theta)+2bc\sin(2m\theta)\big]. \tag{4}
```

保住振幅 $`z^2+k^2`$ 的同时，相位在右端恰好走完整数个半波。这是直接把半轴公式中的自变量替换成反正弦还不够的原因。

## 2. 两个方程为什么有一致的解析分支

令

```math
 T(v,r,h)=
 \frac{\sqrt v}{\sqrt{1-wh}}\,
 \frac{\operatorname{arsinh}\sqrt{vh/(1-wh)}}{\sqrt{vh/(1-wh)}} .
```

于是 $`mt=aT`$ 且

```math
 F(v)=k\sqrt{1+\frac{vh}{1-wh}}\cosh(aT)
   +\sqrt{1+\frac{k^2 h}{1-wh}}\sqrt v\,\sinh(aT).
```

展开中的根号按组合后的整幂理解。右侧对 $`a,h,r,k,v`$ 在所需紧集附近实解析，包括 $`h=0`$。在 $`h=0`$ 它正好是半轴篇的 $`k\cosh(a\sqrt v)+\sqrt v\sinh(a\sqrt v)`$，不只形式上相似。

半轴篇证明 $`0\le a\le1/4`$ 上，先由第一式解 $`k`$ 时对 $`k`$ 的偏导严格为正，代入后的第二式对 $`r`$ 的总导数严格为负。因此雅可比不退化。由解析隐函数定理和紧性，分支在整段的一个共同邻域内存在并局部唯一。各局部分支由零轴上的一致性及局部唯一性粘合。以 (3) 定义 $`\Lambda(a,h)=l`$。

对充分大的 $`R`$，一致有 $`0<r<4,\ k>0,\ l>0`$，且 $`L''(v)<1`$ 在 $`[0,w]`$ 上成立：这些严格界在半轴解的紧集上成立，导数也一致连续。在实际的整数 $`m`$ 上，由非负系数还有 $`L',L''\ge0`$。下文求 $`L'`$、$`L''`$ 时固定参数，只对 $`v`$ 求导。

## 3. 可行性：从两个等式到所有有序点对

写 $`A(u)=P(u)+lu,\ B_0(u)=P(u)-lu`$。由平方公式有 $`B_0(u)\le1+l`$；在 $`u\ge w`$ 时由 (4) 得 $`A(u)\ge2`$。在 $`[0,w]`$ 上，$`P`$ 凹且

```math
 l\le P'(u)\le l+2lL'(w)\le1.
```

最后一步用 $`L'(w)\le L(w)-L(w-1)+1=r-k^2+1`$。特别地 $`A\ge0`$ 处处成立。

若 $`x\ge y`$ 且 $`x\ge w`$，直接由 $`A(x)-B_0(y)+l\ge1`$ 得 (1)。若 $`x\le w,\ x-y\ge1`$，令 $`v=w-x`$，只需 $`L(v+1)-L(v)\ge v-k^2`$；两边之差在 $`v=r`$ 为零，导数严格负。若 $`x\le w,\ x-y\le1`$，固定 $`y`$ 后余量对 $`x`$ 凹，验两端即可。

反向在 $`x-y\ge1`$ 或 $`y\ge w`$ 时由带界直接得到；余下只需 $`P(x)-P(y)\le x-y`$。跨过 $`w`$ 的一段由

```math
 k^2-F(-z^2)^2\le
 \big[k^2(1+m^2)+2kBm\big]\sin^2\theta=L'(0) z^2
```

控制。这里用 $`|\sin(m\theta)|\le m\sin\theta`$，再从双曲式在 $`v=0`$ 求导。故 $`P(x)-P(w)\le[l+2lL'(0)](x-w)\le x-w`$，其余部分用局部导数界。可行性得证。

## 4. 有限插值给出最优性和唯一性

先设 $`m\ge1`$。令

```math
 \Phi(\theta)=2m\theta-2\arctan(c/b).
```

由连续延拓，在 $`[0,\pi/2]`$ 上从 $`-\pi`$ 严格增加到 $`m\pi`$，导数为 $`2(m+kB/(b^2+c^2))`$。取相位 $`j\pi`$ 的点 $`\theta_j`$，$`0\le j\le m`$；置 $`z_j=\sqrt D\sin\theta_j,\ x_j=w+z_j^2`$。末点 $`x_m=R`$。偶数点在上边，奇数点在下边。下一节将证 $`x_1-x_0>1`$；于是以下行都取等：

```math
 (1,0),\qquad (0,x_j)\ (j\text{ 偶}),\qquad
 (x_j,x_0)\ (j\text{ 奇}).
```

令

```math
 W(u)=\cot\theta\,
 \big[(b^2-c^2)\sin(2m\theta)-2bc\cos(2m\theta)\big].
```

因 $`\sin(2m\theta)/\sin(2\theta)`$ 是 $`\cos(2\theta)`$ 的 $`m-1`$ 次多项式，$`W`$ 是 $`u`$ 的次数至多 $`m+1`$ 的多项式。它在 $`w`$ 取值 $`-2mk^2-2kB<0`$，在上述 $`m+1`$ 点全为零，故这些就是全部根，且 $`W(1)<0`$。对内点由相位求导，在末点按 $`\pi/2-\theta`$ 展开，得到

```math
 W'(x_j)=(-1)^j e_j\,\frac{m(z_j^2+k^2)+kB}{z_j^2},\qquad
 e_j=1\ (j<m),\quad e_m=2 .
```

末点的 2 来自 $`\cot\theta`$ 与 $`\sin\Phi`$ 同时一重消失，而 $`R-u`$ 对角距离为二次。

任意竞争势之差 $`H=Q-P`$ 满足 $`H(0)=0`$。对次数至多 $`m`$ 的 $`H(u)/u`$ 在 $`x_j`$ 上做 Lagrange 插值，有

```math
 H(1)=-W(1)\sum_{j=0}^m(-1)^j c_j H(x_j),\qquad
 c_j=\frac{z_j^2}{e_j x_j(x_j-1)[m(z_j^2+k^2)+kB]}.
```

令 $`\beta_0=c_0-\sum_{j\text{ 奇}}c_j,\ \beta_j=c_j`$（$`j\ge1`$）。下一节证明 $`\beta_0>0`$。按上面所列行，记 $`T_*,T_j`$ 为竞争势在代价 $`l'`$ 下的余量，$`N_j`$ 为相应行的 $`x+y+1`$。则精确地

```math
 T_*-W(1)\sum_j\beta_j T_j
 =(l'-l)\left[2-W(1)\sum_j\beta_j N_j\right].
```

原因是星行的势差 $`H(1)`$ 被其余行的线性组合恰好消掉。所有乘子都正，故 $`l'\ge l`$；若取等，先得各偶数点 $`H=0`$，再得各奇数点也为零，插值推出 $`H=0`$。

## 5. 权重正性为什么对所有阶数同时成立？

只需沿任意 $`R\to\infty`$ 的序列取子列，使 $`a=m/\sqrt R\to a_*\in[0,1/4]`$，检查两个严格条件最终成立。令 $`t_0=m/\sqrt D`$。当 $`j\ge1`$，

```math
 z_j\ge j/t_0,\qquad c_j\le1/(m z_j^4).
```

第一式由 $`\theta_j\ge j\pi/(2m)`$ 和正弦弦线下界得到。

若 $`a_*>0`$，每个固定 $`j`$ 的 $`z_j`$ 都趋向半轴篇对应的格点：在有界正 $`z`$ 区间上，$`\Phi`$ 趋向 $`2a_*z-2\arctan(k_*/z)`$，它严格递增，$`k_*`$ 是该分支的极限参数。因此 $`x_1-x_0>1`$ 最终成立。并且 $`\sqrt D c_j`$ 趋向半轴篇 (9) 的正权，$`j\ge1`$ 时由 $`t_0^3/j^4`$ 控制（超出范围的项补零）。故 $`\sqrt D\beta_0`$ 趋于半轴篇严格为正的首权。

若 $`a_*=0`$，首点满足 $`\tan\theta_0\tan(m\theta_0)=k/B`$。因 $`m\theta_0<\pi/2`$，有 $`(m\theta_0)^2\le mk/B\to0`$，从而

```math
 z_0^2\sim k/t_0,\qquad c_0\sim t_0/(2\sqrt D\,k^2).
```

同时 $`z_1^2\ge1/t_0^2`$，且 $`\sum_{j\ge1} c_j=O(t_0^3/\sqrt D)`$。所需两项结论仍成立。这里允许 $`m`$ 固定为 1，也允许 $`m`$ 以任意慢于 $`\sqrt R`$ 的速度增长。

若 $`m=0`$，式 (2) 直接给 $`k^2=2D/(R-1)`$、$`r-k^2=2/(R-1)`$，于是 $`l=(R-1)/(3R+1)`$。此时 $`P`$ 线性，代入 $`(1,0)`$ 和 $`(0,R)`$ 两行即得匹配下界和唯一性，不需要首点估计。

## 6. 从精确公式读出有限修正

解析性给出 $`\Lambda(a,h)=\lambda(a)+h\,\partial_h\Lambda(a,0)+O(h^2)`$，误差在整段一致。由 $`m=0`$ 的恒等式，$`\partial_h\Lambda(0,0)=-4/9`$。再用[半轴解的三阶展开](kappa/README.md)，固定 $`d`$ 时令 $`a=(d-2)/\sqrt R,\ h=1/R`$，即得开头的二阶有限公式。特别地，对固定 $`d\ge2`$，

```math
 \lim_{R\to\infty}\sqrt R\big[M_d(R)-M_{d+1}(R)\big]=4\sqrt2/9 .
```

这个极限并不能由上辑的逐点极限直接相减得到；两个被减数原本都趋于 $`1/3`$。
