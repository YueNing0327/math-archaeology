# 从无穷半轴回到有限表，只差一阶

[本辑总论](README.md) · [第七辑的极限曲线](../07/kappa/Curve.md) · [本辑的起始段精确解](kappa/README.md)

上辑证明了一个极限：表的规模参数 $`R`$ 很大时，把配平的最高次幂 $`d`$ 换算成 $`(d-1)/\sqrt R`$，最坏的命中率差就落在同一条曲线上。本篇不取极限，直接把**任意有限表的最坏值**夹在这条曲线相隔一个阶数的两个位置之间。

## 1. 两个方向的非渐近不等式

沿用上辑的口径。两张二元表删掉任一位后的边际相同，令 $`M_d(R)`$ 为格频的二至 $`d`$ 次幂和也一致时，最优命中率差的上确界。不加同熵，允许输入位数及公共步长增长。假设 $`R>0`$，$`d\ge2`$ 为整数，写

```math
 s=\sqrt R,\qquad n=d-1,\qquad
 g(x,y)=\operatorname{clip}(x-y,-1,1),\qquad N=x+y+1.
```

由[上辑对偶表示](../07/kappa/Curve.md)，$`M_d(R)`$ 等于使下式成立的代价 $`l`$ 的下确界：

```math
 g(x,y)\le lN+P(x)-P(y),\qquad P(0)=0. \tag{C}
```

有限问题取 $`0\le x,y\le R`$、实多项式 $`\deg P\le n`$；极限问题取全部 $`x,y\ge0`$，允许 $`F(z)=P(z^2)`$ 为实偶整函数，满足

```math
 |F(z)|\le C_F(1+|z|^2)e^{2a|\operatorname{Im}z|}.
```

后一问题的最小代价记为 $`\lambda(a)`$。

**定理。** 对上述全部 $`R,d`$，

```math
 \boxed{\lambda\!\left(\frac{d-1}{\sqrt R}\right)-\frac4{\pi^2R}
 \ \le\ M_d(R)\ \le\
 \lambda\!\left(\frac{d-2}{\sqrt R}\right)+\frac2R.} \tag{1}
```

两侧的横坐标只差 $`1/\sqrt R`$，正是增加一阶。误差常数不依赖 $`d`$，不必先固定频率区间。

## 2. 正向：把整条半轴折回有限区间

给定有限问题的可行势 $`P`$，令

```math
 h(u)=R\sin^2\sqrt{u/R},\qquad \widetilde P(u)=P(h(u)).
```

实半轴上 $`0\le h(u)\le\min(u,R)`$。而 $`\widetilde P(z^2)`$ 是频率最高为 $`2n/s`$ 的偶三角多项式，故是型合格的整函数。

记 $`X=h(x),Y=h(y)`$。我们只需控制 $`g(x,y)-g(X,Y)`$ 的上界。因 $`h'(u)=\operatorname{sinc}(2\sqrt{u/R})\le1`$，$`x<y`$ 时这个差不为正。设 $`x\ge y`$。

- 若 $`X\ge Y`$，对 $`\cos t\ge1-t^2/2`$ 积分得 $`h'(u)\ge1-2u/(3R)`$，故 $`X-Y\ge(x-y)(1-(x+y)/(3R))`$。截断后损失至多 $`(x+y)/(3R)`$：当 $`(x+y)/(3R)\ge1`$ 时直接由同号得到，否则分别看 $`x-y\le1`$ 和大于 1 即可。
- 若 $`X<Y`$，则 $`\sqrt x+\sqrt y\ge\pi\sqrt R`$，因为在此之前用正弦平方差公式可知 $`X-Y\ge0`$。所以 $`x+y\ge\pi^2R/2`$，即使损失 2 也至多为 $`4(x+y)/(\pi^2R)`$。

因此用 $`h(x),h(y)`$ 代入原约束后，因 $`l\ge0`$，代价加上 $`4/(\pi^2 R)`$ 就得到半轴上的 (C)，故 (1) 左侧成立。

## 3. 反向：把无限势变成多项式，仍保住一次矩

取 $`b=(n-1)/s`$，给定半轴问题型参数为 $`b`$ 的可行 $`F(z)=P(z^2)`$。置

```math
 G(z)=\sum_{k\in\mathbb Z}
  \operatorname{sinc}^{4}(z/s+k\pi)\,F(z+k\pi s),
 \qquad \operatorname{sinc} v=\sin(v)/v .
```

这个选择同时做了两件事：复平面里只留下有限频率；实轴上保留原始行质量的期望。以下分别核对。

**为什么最高频率不是 $`n+1`$？** 级数在紧集上按 $`O((1+|k|)^{-2})`$ 正常收敛，故 $`G`$ 是实偶整函数，周期 $`\pi s`$。在一个周期的竖条内，当 $`|v|\to\infty`$，

```math
 |G(u+iv)|\le C\,e^{(2b+4/s)|v|}
 \sum_{k\in\mathbb Z}\frac{1}{v^2+(u+k\pi s)^2}
 =O\!\left(\frac{e^{2(n+1)|v|/s}}{|v|}\right).
```

最后的级数与实轴上的相应积分比较即可；这里的常数可依赖 $`F,R`$。对频率 $`2j/s`$ 的 Fourier 系数，把积分线移向适当的上或下半平面。$`|j|>n+1`$ 时指数衰减，**$`|j|=n+1`$ 时还有 $`1/|v|`$**，因此这些系数全为零。偶性给出

```math
 G(z)=Q(R\sin^2(z/s)),\qquad \deg Q\le n,
```

因为 $`\cos(2jz/s)`$ 是 $`\cos(2z/s)`$ 的 $`j`$ 次多项式。又 $`Q(0)=F(0)=0`$。

**为什么加权后仍可用于成对的行？** 对 $`0\le x\le R`$ 取 $`\theta=\arcsin\sqrt{x/R}`$，在半轴上放置下列质量：

```math
 p_k=\operatorname{sinc}^4(\theta+k\pi),\qquad
 u_k=R(\theta+k\pi)^2.
```

由 $`\sum_k\operatorname{sinc}^2(\theta+k\pi)=1`$，有

```math
 \sum_k p_k\le1,\qquad
 \sum_k p_k u_k
 =R\sin^2\theta\sum_k\operatorname{sinc}^2(\theta+k\pi)=x.
```

平方和恒等式可对 $`[-1,1]`$ 上的 $`e^{i\theta t}`$ 用 Fourier 基 $`e^{ik\pi t}`$ 的 Parseval 公式，内积按区间长度归一化。零点按连续性解释。将缺少的概率质量放在 0，所得非负随机变量 $`U_x`$ 满足

```math
 \mathbb E U_x=x,\qquad \mathbb E P(U_x)=Q(x).
```

所以行质量 $`x+y+1`$ 与势差都能**精确**传递，不需分别估计尾部各项。$`|P(u)|\le l(u+1)+1`$ 保证期望存在。

## 4. 只剩截断差的误差

以任意耦合取 $`U_x,U_y`$，例如独立取值。主位置为

```math
 h_*(x)=R(\arcsin\sqrt{x/R})^2.
```

有

```math
 (\sin\theta/\theta)^2\ge\cos\theta .
```

事实上，对 $`2\log(\sin\theta/\theta)-\log\cos\theta`$ 求导后，符号由
$`\theta(1+\cos^2\theta)-2\sin\theta\cos\theta\ge0`$ 决定；零端和右端取极限。因此离开主位置的概率至多 $`1-\cos^2\theta=x/R`$。两边只要有一边离开，概率至多 $`(x+y)/R`$。

- 若 $`x\ge y`$，因 $`h_*'(x)=\theta/(\sin\theta\cos\theta)\ge1`$，两边皆取主位置时截断差不会变小；其余情况亏损至多 2。
- 若 $`x<y`$，两边皆取主位置时亏损至多 $`y/R`$。确实，$`h_*'(u)\le1/(1-u/R)`$，所以原间距至少是新间距的 $`1-y/R`$ 倍，截断后仍然成立；$`y=R`$ 时直接用同号。其余情况，因原截断差非正，亏损至多 1。

合起来，

```math
 g(x,y)-\mathbb E g(U_x,U_y)\le 2N/R .
```

对半轴 (C) 取期望，得有限多项式 $`Q`$ 的代价至多 $`l+2/R`$。取最小值即证。

## 5. 反过来：给定命中率容差，能把所需阶数圈到多窄？

对 $`1/8<\theta<1/3`$，记 $`a_\theta`$ 是 $`\lambda(a)=\theta`$ 的唯一解，$`d_\theta(R)`$ 是使 $`M_d(R)\le\theta`$ 的最小整数 $`d\ge2`$。当 $`\theta-2/R`$ 与 $`\theta+4/(\pi^2R)`$ 都在开区间内时，(1) 直接给出

```math
 \boxed{
 1+\left\lceil s\,a_{\theta+4/(\pi^2R)}\right\rceil
 \le d_\theta(R)\le
 2+\left\lceil s\,a_{\theta-2/R}\right\rceil .} \tag{2}
```

若 $`\lambda`$ 在 $`a_\theta`$ 可导且导数非零，则两个取整号内的数均为 $`s a_\theta+O_\theta(1/s)`$，特别地

```math
 d_\theta(R)=\sqrt R\,a_\theta+O_\theta(1).
```

只要 $`\sqrt R\,a_\theta`$ 距最近整数超过足够大的 $`C_\theta/\sqrt R`$，上下界就只隔一个整数单位。这个结论至少覆盖[本辑精确解](kappa/README.md)中紧靠 $`1/3`$ 的一段容差。它不是说所有 $`\theta`$ 都已证明反函数可导，也不能把 (2) 直接用于 $`1/8`$ 端点。

另一个统一推论：起始段解析性与[上辑的缩放不等式](../07/kappa/Curve.md)合起来，说明 $`\lambda`$ 在整个非负半轴 Lipschitz 连续。于是

```math
 \sup_{d\ge2}|M_d(R)-\lambda((d-1)/\sqrt R)|=O(R^{-1/2}).
```

这给上辑只有趋零结论的统一误差加上了速率。整个构造不需要求解某一张表，更不需要列举行形。


[有限精确解](FiniteCurve.md)进一步表明：在曲线起始的一整段里，(1) 右侧的横坐标才是精度达到 $`O(1/R)`$ 时正确的选择。
