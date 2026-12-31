# 二值输出的最低费用：多数结果占满一个矩形

[固定输出律的最低费用](Cabinet.md) · [相反方向的双钟上界](Duality.md) · [总论](README.md)

保持记录与输出的联合律，用独立公共种子实现确定解码。给定二值输出的边际概率和互信息，最便宜的系统是什么样？答案只需要两个独立的开关：**两个开关都打开，才给出那个更常见的结果。**

## 1. 公式和全部取等情形

用自然对数，$`h(u)=-u\log u-(1-u)\log(1-u)`$，端点连续延拓。将较常见的结果记为 $`1`$，写

```math
 p=\Pr(X=1)\ge\tfrac12,\quad W=\Pr(X=1\mid C),\quad
 t=I(C;X),\quad d=h(p)-t=\mathbb E h(W).
```

$`H^*`$ 是保留原联合律，在 $`U\perp C,\ X=g(C,U)`$ 的表示中最小的 $`H(X\mid U)`$。

**矩形定理。** 对 $`0\le t\le h(p)`$，取唯一的 $`a,b\in[p,1]`$ 满足

```math
 ab=p,\qquad a h(b)=d .
```

则在指定 $`p,t`$ 的所有系统中，

```math
 \boxed{\qquad \min H^*= b h(a).\qquad} \tag{1}
```

取独立的两位开关 $`A(C),B(U)`$，打开概率分别为 $`a,b`$，输出 $`X=A(C)B(U)`$ 就达到下界。因而这里是最小值，不只是下确界。$`a h(b)=p h(b)/b`$ 随 $`b`$ 从 $`p`$ 走到 $`1`$ 严格递减，因为 $`(h(b)/b)'=\log(1-b)/b^2`$；$`p=1`$ 时直接取 $`a=b=1`$。

若 $`1/2<p<1`$ 且 $`0<t<h(p)`$，最优的 $`W`$ 律唯一：

```math
 \Pr(W=b)=a,\qquad \Pr(W=0)=1-a .
```

若 $`p=1/2`$，还可以将上述 $`W`$ 换成 $`1-W`$，没有第三种最优律。端点 $`t=0`$ 迫使 $`W=p`$ 几乎处处，$`t=h(p)`$ 迫使 $`W\in\{0,1\}`$ 几乎处处。

等价地，设

```math
 f(x)=e^x h(e^{-x}),\qquad x\ge0 .
```

$`f(0)=0`$，$`f'(x)=-e^x\log(1-e^{-x})>0`$ 对 $`x>0`$ 成立，且 $`f(x)\to\infty`$。于是每个二值系统都满足

```math
 \boxed{\qquad
 f^{-1}(d/p)+f^{-1}(H^*/p)\ \ge\ -\log p .
 \qquad} \tag{2}
```

矩形的两项正好是 $`-\log b`$ 与 $`-\log a`$。在固定 $`p`$ 时，(1) 给出的从 $`d`$ 到最低费用的函数还是它自己的反函数：把矩形横过来即可。

## 2. 把系统画成递减的阶梯

先说明为什么只需研究 $`W`$ 的分布。令

```math
 S(v)=\Pr(W\ge v),\qquad 0<v<1.
```

则

```math
 H^*=\int_0^1 h(S(v))\,dv. \tag{3}
```

事实上，用均匀种子 $`U`$，取 $`X=\mathbf1_{\{U\le W\}}`$ 就得到右边。记录有限时按阈值切段，种子也可取有限个值。反过来，对任一表示记 $`Z=\Pr(X=1\mid U)`$。任取种子事件 $`D`$，设其概率为 $`m`$，则由独立性

```math
 \mathbb E[\mathbf1_D Z]\le \mathbb E\min(m,W)=\int_0^m S(v)\,dv.
```

取 $`D=\{Z>r\}`$，减去 $`mr`$ 后得 $`\mathbb E(Z-r)_+\le\int_0^1(S(v)-r)_+\,dv`$。两边随机量的均值均为 $`p`$，故对凹函数 $`h`$ 取期望不等号反向（先用分段线性凹函数，再一致逼近）。这证明 (3)。

令 $`w`$ 为 $`W`$ 的递减分位函数，在单位正方形中涂满 $`0<v<w(u)`$ 的区域。它的横、纵截长是 $`w,S`$，边界取舍不影响积分。定义

```math
 P(w)=\int_0^1 w,\qquad D(w)=\int_0^1 h(w),\qquad
 Q(w)=\int_0^1 h(S(v))\,dv
     =\int_0^1 h'(u)w(u)\,du .
```

最后一式把 $`h(S)=\int_0^S h'(u)\,du`$ 换序，$`h'`$ 绝对可积。现在要求 $`P=p,\ D=d`$ 时的最小 $`Q`$。转置图形便交换 $`D,Q`$，面积不动。

允许 $`W`$ 取任意 $`[0,1]`$ 上的概率律也不妨。固定两矩的律集弱紧，尾函数在极限律的连续点收敛，所以 (3) 由有界收敛连续，最小值存在。且 (3) 对 $`W`$ 的**律**严格凹：两个不同的律有在正长度集合上不同的尾函数。故每份最优律都至多有三个支撑点。否则取四个互不相交的正质量集，在这四块上分别以常数倍微扰原律，使 $`1,W,h(W)`$ 三个积分不变。四个未知数、三条齐次等式有非零解，足够小的正负微扰就把原律写成两个不同可行律的平均，矛盾。

以下只看 $`0<p<1,\ 0<d<h(p)`$。还有一个方便的事实：**最优图形的转置也是它自己所对应问题的最优图形。** 否则转置后改进，再转回来，得到同面积且 $`Q`$ 不变、$`D`$ 更小的递减函数 $`\widetilde w`$。将它沿

```math
 w_\lambda=(1-\lambda)\widetilde w+\lambda p
```

推向常数。$`D`$ 连续地走到 $`h(p)>d`$，中间必经过 $`d`$；而 $`Q`$ 恰变成 $`(1-\lambda)Q(\widetilde w)`$，严格下降。这里原 $`Q>0`$，因为 (3) 为零只可能是 $`W`$ 几乎处处恒定。

## 3. 关键变分：两级相邻的内部台阶不可能最优

若最优图形有两个不同的内部高度，就取相邻的两个，记为 $`1>x>y>0`$，分别占据区间 $`[l,z]`$、$`[z,r]`$，两段长度 $`u=z-l,\ v=r-z`$ 都为正。其余部分不动。这一节只要证明：**移动接缝 $`z`$，同时调整 $`x,y`$ 守住面积与行熵，任何驻点都是严格向下弯的。**

这三项的可变部分为

```math
 \begin{aligned}
 P&=ux+vy,\qquad D=u h(x)+v h(y),\\
 Q&=x[h(z)-h(l)]+y[h(r)-h(z)] .
 \end{aligned}
```

约束 $`P,D`$ 对 $`x,y`$ 的雅可比行列式是 $`uv[h'(y)-h'(x)]>0`$。所以 $`z`$ 可双向微动，$`x,y`$ 由两条约束光滑确定，且仍保持原来的严格次序。

### 3.1 写出受约束的二阶导数

记

```math
 \begin{gathered}
 A=\frac{h(z)-h(l)}u,\quad B=\frac{h(r)-h(z)}v,\quad
 k=h'(y)-h'(x),\quad \Delta=x-y,\quad
 c=\frac{h(x)-h(y)}{\Delta},\\
 \alpha=\frac{h'(y)-c}{k},\qquad \beta=\frac{c-h'(x)}k,\qquad
 m(t)=-h''(t)=\frac1{t(1-t)}.
 \end{gathered}
```

严格凹性给出 $`\alpha,\beta>0,\ \alpha+\beta=1`$。沿约束曲线对 $`z`$ 求导，直接解两条线性方程得到

```math
 u x'=-\Delta\alpha,\qquad v y'=-\Delta\beta .
```

在驻点，令 $`\mathcal L=Q+\lambda D-\nu P`$ 的一阶导数全为零，则

```math
 A+\lambda h'(x)=B+\lambda h'(y)=h'(z)+\lambda c=\nu .
```

特别地，$`\lambda=(A-B)/k>0`$，并且

```math
 A-h'(z)=\lambda k\beta,\qquad h'(z)-B=\lambda k\alpha .
```

沿曲线的 $`Q''`$ 等于 $`\mathcal L`$ 的海森矩阵在 $`(x',y',1)`$ 上的二次型。对角项为 $`-\lambda u m(x),-\lambda v m(y),-\Delta m(z)`$；两个与 $`z`$ 交叉的项为 $`-\lambda k\beta,-\lambda k\alpha`$，其余交叉项为零。因此

```math
 \frac{Q''}{\Delta}
 =-m(z)+\frac{A-h'(z)}u R_x+\frac{h'(z)-B}v R_y,\tag{4}
```

其中

```math
 R_x=2\alpha-\frac{\Delta m(x)\alpha^2}{k\beta},\qquad
 R_y=2\beta-\frac{\Delta m(y)\beta^2}{k\alpha}.
```

### 3.2 符号来自两条初等不等式

第一条是二值相对熵的上界。记

```math
 K(a,b)=h(b)-h(a)+h'(b)(a-b)
 \ \le\ (a-b)^2m(b),\qquad 0<b<1 .
```

左端即 $`D(\operatorname{Bern}(a)\Vert\operatorname{Bern}(b))`$，逐项用 $`\log t\le t-1`$ 即得右端，$`a=0,1`$ 也适用。由此

```math
 0<\frac{A-h'(z)}u=\frac{K(l,z)}{u^2}\le m(z),\qquad
 0<\frac{h'(z)-B}v=\frac{K(r,z)}{v^2}\le m(z).
```

又有 $`\Delta k\beta=K(y,x)\le\Delta^2m(x)`$ 及
$`\Delta k\alpha=K(x,y)\le\Delta^2m(y)`$，故

```math
 R_x\le2\alpha-\alpha^2<1,\qquad R_y\le2\beta-\beta^2<1.
```

第二条用的是**曲率倒数的严格凹性**。在 $`[y,x]`$ 上以 $`m(t)/k`$ 为概率密度，记相应变量为 $`T`$。对弦斜率作一次积分得

```math
 \alpha=\mathbb E\frac{x-T}{\Delta},\qquad
 \beta=\mathbb E\frac{T-y}{\Delta}.
```

因为 $`1/m(t)=t(1-t)`$ 严格在弦的上方，

```math
 \frac{\beta}{m(x)}+\frac{\alpha}{m(y)}
 <\mathbb E\frac1{m(T)}=\frac{\Delta}{k}.
```

再用 Cauchy 不等式，

```math
 \frac{m(x)\alpha^2}{\beta}+\frac{m(y)\beta^2}{\alpha}
 \ \ge\ \frac{(\alpha+\beta)^2}{\beta/m(x)+\alpha/m(y)}
 \ >\ \frac{k}{\Delta}.
```

这就给出 $`R_x+R_y<1`$。结合各自小于一，甚至有
$`(R_x)_++(R_y)_+<1`$。代入 (4) 得 $`Q''<0`$，排除了局部最小值。$`\square`$

因此最优的 $`W`$ 只能有一个内部取值，另可带端点 $`0,1`$。两个端点不能同时有正质量：若三种值 $`0,b,1`$ 都出现，转置后的两段高度为 $`\Pr(W\ge b)`$ 和 $`\Pr(W=1)`$，是两个不同的内部高度，与转置最优性及刚证的结论矛盾。

剩下的图形只有两类：涂色部分是矩形，或空白部分是矩形。还需决定究竟哪一类更省。

## 4. 同样的行熵，为什么矩形要留给多数结果？

写 $`q=1-p`$，$`A=-\log p,\ B=-\log q`$，所以 $`0<A\le B`$。关键比较是

```math
 f\!\left(\frac AB x\right)\le\frac qp f(x),\qquad 0\le x\le B .\tag{5}
```

若 $`p>q`$，在内部严格。

**证明。** 令 $`R(x)=xf'(x)/f(x)`$。取 $`u=e^{-x}`$，直接计算得

```math
 \frac1{R(x)}
 =\frac{h(u)}{(-\log u)(-\log(1-u))}
 =\frac{u}{-\log(1-u)}+\frac{1-u}{-\log u}
 =\int_0^1\big[u^v+(1-u)^v\big]\,dv .
```

右端关于 $`u`$ 对称且严格凹。因此 $`R(x)`$ 在 $`0<x\le\log2`$ 上严格下降，在 $`x\ge\log2`$ 上严格上升，且 $`R(A)=R(B)`$。令 $`\rho=A/B`$。当 $`0<x\le A`$ 时，$`R(\rho x)\ge R(x)`$ 来自单调性；当 $`A\le x\le B`$ 时，$`\rho x\le A`$，故 $`R(\rho x)\ge R(A)\ge R(x)`$。若 $`A<B`$ 且 $`0<x<B`$，比较严格。于是

```math
 \frac{d}{dx}\log\frac{f(\rho x)}{f(x)}
 =\frac{R(\rho x)-R(x)}x\ge0.
```

在 $`x=B`$ 处，$`f(A)/f(B)=(h(p)/p)/(h(q)/q)=q/p`$，即得 (5)。$`\square`$

现在若空白是面积为 $`q`$ 的矩形，记两边长为 $`e^{-x},e^{-y}`$，$`x+y=B`$。因为 $`h(1-u)=h(u)`$，可以取合适的边次序，使

```math
 d=qf(x),\qquad H^*=qf(y).
```

由 (5) 及 $`f`$ 的严格递增性，

```math
 f^{-1}(d/p)+f^{-1}(H^*/p)
 \ \ge\ \rho x+\rho y=A .
```

若 $`p>q`$ 且两边都短于一，严格大于。相反，涂色部分是面积为 $`p`$ 的矩形时，上式恰取等。第 3 节已排除其余最优图形，这就证明了 (1)、(2) 和所有最优 $`W`$ 律的分类。$`\square`$

**不仅条件律是两级的。** 若最优律为 $`W=b\,\mathbf1_A`$，则任何达到最低费用的种子表示本身也必须是矩形，差别至多在零概率集上。确实，$`X=1`$ 只能出现在 $`A`$ 内，故 $`Z=\Pr(X=1\mid U)\le a`$，$`\mathbb E Z=ab`$。弦不等式给

```math
 \mathbb E h(Z)\ge\mathbb E[Z h(a)/a]=b h(a).
```

取等迫使 $`Z\in\{0,a\}`$。在 $`Z=a`$ 的种子上，独立性给出的全部 $`A`$ 行都必须输出 $`1`$；其余种子上全为零。故 $`X=\mathbf1_A(C)\mathbf1_{\{Z=a\}}(U)`$ 几乎处处。$`p=1/2`$ 时的另一类交换结果名称即可。
