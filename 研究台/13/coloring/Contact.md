# 唯一接触在反射接缝，消失阶恰为二

[唯一分界与脱离尺度](Transition.md) · [图染色主文](README.md)

以下沿用[分界篇](Transition.md)的未归一化记号；$`h=1/2`$，$`c=\log 2`$，$`a=1+c/2`$。

**接触定理。** 在分界处，

```math
 \boxed{\qquad \mathcal T=\{1/2\},\quad k=2,\quad
         a<\lambda_*<\tfrac53-\tfrac1{60}.\qquad}
```

因此 $`\lambda_*`$ 是 $`a<\lambda<2`$ 中唯一满足 $`D(\lambda,1/2)=0`$ 的乘子；真图最优损失满足

```math
 \log\frac{1}{C(F_\lambda)-\Gamma(F_\lambda)}
       \asymp (\lambda-\lambda_*)^{-1/2}
       \qquad(\lambda\downarrow\lambda_*) .
```

前 3 节证明接缝的局部非退化性。后半篇排除内点：在上述乘子上界以内，凡第一色质量已经高于原值，内驻点就只能是**严格极大点**。证明不搜索驻点，也不扫描乘子。关键是把第二色失去的质量当作时钟。调和能对这个时钟的变化率有一个可控的导数，熵的曲率则能支付余下的全部颜色价格变化。

## 接缝的局部结论

**定理。** 对任意 $`a\le\lambda\le 2`$，若 $`b_1(h)\ge 1`$，则

```math
 \boxed{\qquad D_{tt}(\lambda,h)=0
             \quad\Longrightarrow\quad
             D_{tttt}(\lambda,h)<0 .\qquad} \tag{1}
```

因此，若 $`h`$ 是分界接触点，则该点的消失阶**恰为二**。更一般地，在这些前提下，右端点若是单侧局部极小点，就一定是非退化的。

要点是分开两种曲率：先把各色价格冻在端点，计算两侧的输运；再把颜色律本身引起的熵曲率扣掉。光看前一项不能判号。下面给出的比较在全乘子区间严格成立。

## 1. 密度的一个局部曲率不等式

记 $`r=(\log f)'`$，则

```math
                    3r'(c)+r''(c)<0. \tag{2}
```

给出证明。设

```math
 g(s)=\tfrac12\coth(s/2)-1/s,\qquad
 d(s)=(\lambda-1)/s-1/2-r(s),\qquad
 J(s)=s/(2\sinh(s/2)).
```

这里的 $`d`$ 是密度对数斜率的余项，不是乘子导数。由分界篇第 3.1 节的卷积式及零端展开，

```math
 d(s)=\mathbb E_s g(sV),\qquad
 d\Pr_s(V=v)=\lambda(1-v)^{\lambda-1}J(sv)
 \exp\!\left(\int_{s(1-v)}^s d(w)\,dw\right)dv,\quad 0<v<1 .
 \tag{3}
```

这是把卷积变量写成 $`sv`$；由 $`d`$ 的定义积分得到密度的比值。特别地 $`d`$ 在零端可去。

在 $`0\le s\le c`$ 上有

```math
 0\le g(s)\le s/12,\qquad 1/13\le g'(s)\le1/12,\qquad g''(s)\ge-s/48 .
 \tag{4}
```

确实，$`g'=(1-J^2)/s^2`$，并且 $`1-z\le J\le (1+z)^{-1}`$，其中 $`z=s^2/24`$。这是将 $`\sinh(s/2)/(s/2)`$ 与首两项和几何级数比较；$`c^2<1/2`$ 给出所列常数。又

```math
 g''=\frac2{s^3}\bigl(J^3\cosh(s/2)-1\bigr),
 \qquad (1-z)^3(1+3z)\ge1-6z^2 ,
```

得到末式。

(3) 的对数密度对 $`s`$ 的导数是

```math
 A=d(s)-v g(sv)-(1-v)d(s(1-v)).
```

由 $`0\le d(s)\le s/12`$ 有 $`|A|\le s/12`$。对 (3) 求导，得

```math
 d'=\mathbb E_s[Vg'(sV)+Ag(sV)],\qquad
 \frac1{14}\mathbb E_s V<d'\le 1/10 .
```

下界用 $`1/13-c^2/144>1/14`$。故
$`A'=d'(s)-v^2g'(sv)-(1-v)^2d'(s(1-v))\ge-1/10`$。再求一次导，

```math
 \begin{aligned}
 d''&=\mathbb E_s[V^2g''(sV)+2AVg'(sV)+(A^2+A')g(sV)]\\
 &\ge -s\,\mathbb E_s V\left(\frac1{48}+\frac1{72}+\frac1{120}\right).
 \end{aligned}
```

求导由 (3) 中的解析因子在紧段上的有界性保证。因此 $`3d'(c)+d''(c)>0`$；代回

```math
 3r'(c)+r''(c)=(\lambda-1)(2-3c)/c^3-3d'(c)-d''(c)
```

及 $`c>2/3`$ 即得 (2)。

## 2. 冻结价格下只需控制一个整数矩

固定 $`b_j=b_j(h)`$，用

```math
 a_j=\log(b_j/b_{j+1}),\qquad
 L(s)=\sum_{i\ge0} a_{i+1}e^{-is},\qquad
 P(s)=f(s)L(s)
```

表示相邻颜色价差、几何等待的平均价差及其密度加权值。这里 $`i`$ 是非负整数下标。切在接缝时，

```math
 b_{j+1}=\int_0^c e^{-(j-1)s} f(s)\,ds,\qquad j\ge1.
```

所以 $`a_2\ge a_3\ge\cdots>0`$，由矩序列对数凸性即得。由 Jensen 不等式以及 $`f(s)/s^{\lambda-1}`$ 不增，

```math
 a_2\le\frac{\int_0^c s f(s)ds}{\int_0^c f(s)ds}
      \le\frac{c\lambda}{\lambda+1}.
 \tag{5}
```

再由 $`b_1\ge1,\ b_2\le q_2=e^{-\lambda}`$，有 $`a_1\ge\lambda`$。

设整数变量 $`I`$ 的概率正比于 $`a_{i+1}2^{-i}`$，记均值 $`m`$、方差 $`V`$、三阶中心矩 $`T`$。有

```math
 mL(c)\le 2a_2,\quad m\le \frac{2c}{\lambda+1}<2/3,\qquad
 \boxed{\quad 3V-T\le 2m(1+m)^2 .\quad} \tag{6}
```

最后一式用到整数性：对任意正整数 $`i`$，
$`(3+3m)i-i^2\le2+6m`$，因为与右边的差是 $`-(i-2)(i-1-3m)`$。乘以 $`i`$ 取平均，得

```math
 3V-T=(3+3m)\mathbb E I^2-\mathbb E I^3-3m^2-2m^3
 \le 2m+3m^2-2m^3 .
```

还需比较密度与第二色质量。由 $`r(s)\ge(\lambda-1)/s-1`$ 及 $`e^{c-s}\le2-s/c`$，

```math
 b_2\le f(c)\int_0^c (s/c)^{\lambda-1}(2-s/c)\,ds
      =cf(c)\frac{\lambda+2}{\lambda(\lambda+1)}.
```

与 (5) 合用，给出严格间隙

```math
                      4a_2<\frac{3f(c)}{2b_2}. \tag{7}
```

这只要求 $`8c^2(\lambda+2)<3(\lambda+1)^2`$，而 $`c^2<1/2`$ 且 $`\lambda>1`$。

## 3. 熵曲率吃掉全部四阶收益

令 $`u=h-t`$，$`\Delta=b(h-u)-b(h)=V_2 u^2+O(u^3)`$。先只计算线性价格项

```math
 B(u)=-\sum_j\Delta_j\log b_j.
```

由分界篇 (5) 的端点导数或对几何等待价差求和，有

```math
 B'(u)=\frac{P(y)-P(x)}{h+u},\qquad
 x=-\log(h+u),\qquad y=-\log(h-u).
```

因 $`b'(h)=0`$，真实熵与 $`B`$ 到三阶相同。故 $`D_{tt}(\lambda,h)=0`$ 等价于 $`P'(c)=0`$，亦即 $`r(c)=m`$。此时

```math
 x=c-2u+2u^2+O(u^3),\qquad y=c+2u+2u^2+O(u^3)
```

给出

```math
 B(u)=\tfrac43[3P''(c)+P'''(c)]u^4+O(u^5).
```

由于 $`(\log L)'(c)=-m,\ (\log L)''(c)=V,\ (\log L)'''(c)=-T`$，在 $`P'(c)=0`$ 下，由 (2)、(6)、(7)，

```math
 \begin{aligned}
 3P''(c)+P'''(c)
 &= f(c)L(c)[3r'(c)+r''(c)+3V-T]\\
 &\le 4 f(c)a_2(1+m)^2\\
 &< \frac{3 f(c)^2}{2b_2}(1+m)^2 .
 \end{aligned}
```

另一方面，第二色单项就给出 $`(V_2)_2=b_2''(h)/2=2f(c)(1+m)`$，其中导数取自随阈值变化的 $`b_2(t)`$。于是

```math
 \begin{aligned}
 D(\lambda,h-u)-D(\lambda,h)
 &= B(u)-\frac{u^4}2\sum_j (V_2)_j^2/b_j+O(u^5)\\
 &\le \left[\tfrac43(3P''(c)+P'''(c))
                   -2 f(c)^2(1+m)^2/b_2\right] u^4+O(u^5).
 \end{aligned}
```

方括号严格为负，证明 (1)。与分界篇一样，端点附近的各阶变动按颜色编号指数衰减，故逐项求导与展开合法。

分界接触要求 $`D\ge0`$ 且 $`D(h)=0`$，同时由分界篇 (7) 有 $`b_1(h)>1`$。所以 (1) 排除了端点二阶导数为零。此论证只用到接缝处的局部量，**不把端点是接触点当成已知**，也不把端点的消失阶自动当作全部接触点的最大值。

## 4. 内点的记号与两条密度比较

以下另记

```math
 p=t,\quad q=1-p,\quad s=pq,\quad l=q-p,\qquad
 x=-\log q,\quad y=-\log p,\quad u=y-x,\quad v=\log(y/x).
```

$`p<h`$ 时 $`u>0`$，随 $`u`$ 增大，$`p`$ 从 $`h`$ 降至零。下标 $`u`$ 表示对它求导，故 $`p_u=-s,\ x_u=-p,\ y_u=q`$。第 1 节的函数 $`d,g,J`$ 用 $`z`$ 作自变量。引入

```math
 w=f(y)/f(x),\qquad \zeta=v-u-\log w,\quad
 \mathcal D=\int_x^y d(z)\,dz,\qquad \mathcal G=\int_x^y g(z)\,dz.
```

由 $`J(z)=z/(2\sinh(z/2))`$ 与 $`J'/J=-g`$，

```math
 \mathcal G=3u/2-v,\quad
 \log w=(\lambda-1)v-u/2-\mathcal D,\quad
 \zeta=(5/3-\lambda)v+\mathcal D-\mathcal G/3.
 \tag{8}
```

### 4.1 全轴夹逼

在 $`a\le\lambda\le2`$ 时，

```math
 \boxed{\qquad \frac{g(z)}3\le d(z)\le \frac{z}{12(\lambda+1)}
                   \qquad(z>0).\qquad} \tag{9}
```

先记 $`b=\lambda+1`$。由分界篇 (9)，$`d`$ 不减，而 $`g`$ 严格递增。把 (3) 中 $`V`$ 的密度除以基准密度 $`\lambda(1-v)^{\lambda-1}`$，所得比值在零处为 1，对 $`v`$ 的对数导数是
$`z[d(z(1-v))-g(zv)]`$，严格递减。因此比值先升后降，只能从上往下穿越 1。故 $`V`$ 的任意递增函数的期望都不超过基准期望。特别地 $`\mathbb E V\le 1/b`$。由 $`g'(z)=(1-J^2)/z^2\le 1/12`$ 得右侧；后一个界在 $`z^2\ge 12`$ 显然，其余仍用 (4) 的论证。

反过来，把密度除以正比于 $`(1-v)J(zv)`$ 的密度，所得比值不减。这是因为 $`\lambda\le2`$，且 (3) 的指数因子递增。所以 $`d(z)`$ 至少是后一密度下 $`g(zV)`$ 的期望。写 $`I(z)=\int_0^z J(r)dr`$，分部积分得

```math
 d(z)\ge\frac{\int_0^z(z-r)J(r)g(r)dr}{\int_0^z(z-r)J(r)dr}
         =\frac{z-I(z)}{\int_0^z I(r)dr}.
```

令 $`B=(1+z^2/36)^{1/2}`$。将 $`J^{-2}=2(\cosh z-1)/z^2`$ 的系数与 $`(1+z^2/36)^3`$ 比较得 $`J\le B^{-3}`$。因此 $`I(z)\le z/B`$，分母不超过 $`36(B-1)`$，即 $`d(z)\ge z/(36B)`$。最后 $`G=z/(12B)`$ 满足

```math
 G'+2G/z+G^2-1/4=(2B-1)(B-1)/(12B^3)\ge0,
```

而换成 $`g`$ 时等号恒成立。对两式之差乘正积分因子 $`z^2\exp(\int_0^z(G+g))`$ 即得 $`G\ge g`$，证明 (9)。

### 4.2 导数的配对比较

下文用

```math
 \bar\lambda=5/3-1/60=33/20,\qquad
 \Omega=\mathcal G_u-\mathcal G/u=v/u-v_u,\qquad
 \Xi=\mathcal D_u-\mathcal D/u.
```

我们将证，对整个 $`a\le\lambda\le\bar\lambda`$，

```math
 \boxed{\quad 0\le\Omega\le ul/24,\qquad
       \Xi\ge0,\qquad y\le3\ \Longrightarrow\ \Xi\ge\Omega/3.\quad}
 \tag{10}
```

常数 $`3`$ 给出一个有限的局部曲率区间；第 7 节表明外侧不用曲率比较就没有相关驻点。因
$`v_u=p/x+q/y`$，由分界篇所用的凹性 $`v_u`$ 递减，所以 $`\Omega\ge0`$。对任一光滑函数 $`j`$，有恒等式

```math
 q j(y)+p j(x)-u^{-1}\int_x^y j(z)\,dz
       =u\int_0^1(r-p) j'(x+ru)\,dr . \tag{11}
```

$`g'`$ 递减且至多 $`1/12`$，与递增函数 $`r-p`$ 负相关，故 $`\Omega\le ul/24`$。

给出余下比较的证明，先备几个全轴导数界：

```math
 e^{-z^2/20}\le 12g'(z)\le (1+z^2/20)^{-1},\qquad
 -z/120\le g''(z)\le-zJ(z)^3/120 .
 \tag{12}
```

由 $`J^{-2}\ge1+z^2/12+z^4/360`$ 得
$`12g'\ge (1+z^2/30)/(1+z^2/12+z^4/360)`$，再用指数函数的头三项。右界把 $`12(1+z^2/20)(J^{-2}-1)\le z^2J^{-2}`$ 按幂比较即可。对 $`g''`$，只需

```math
 z^4/240\le J^{-3}-\cosh(z/2)\le (z^4/240)J^{-3}.
```

以 $`z/2`$ 为变量，$`J^{-3}`$ 的偶次系数为 $`c_n=(3^{2n+3}-3)/(4(2n+3)!)`$。前两项与 $`\cosh`$ 相同，从二次下标开始差非负，$`n=2`$ 时差为 $`1/15`$；$`n\ge3`$ 时 $`c_n/c_{n-2}\le 1/15`$，由此即得。

**卷积导数的下界。** 记 $`b=\lambda+1`$，有

```math
 12d'(z)\ \ge\ b^{-1}e^{-\kappa z^2},
 \qquad
 \kappa=\frac{29\lambda+24}{30(\lambda+1)(\lambda+2)(\lambda+3)} .
 \tag{13}
```

事实上，先对未缩放的卷积变量 $`zV`$ 求期望的导数（同分界篇第 3.1 节）：

```math
 d'(z)=\operatorname{Cov}_z(g(zV),r(z-zV)).
```

这里 $`r=(\log f)'`$，而不是 (11) 的积分变量。去掉 $`r`$ 中的 $`-d(z-zV)`$ 这一递增项只使协方差变小。取独立同分布的 $`V,W`$，以两点差写协方差，得

```math
 d'\ge\frac{\lambda-1}2
 \mathbb E_z\!\left[
 \frac{(V-W)^2}{(1-V)(1-W)}
       \int_0^1g'(z(tV+(1-t)W))dt\right].
```

将两个分布改回第 4.1 节的基准密度，必须各乘一个 (3) 的比值。此比值至少是 $`J(zV)\ge e^{-z^2 V^2/24}`$，由 $`g(r)\le r/12`$ 积分。其余权重
$`(\lambda-1)(V-W)^2/[2(1-V)(1-W)]`$ 在双基准下的积分为 $`1/b`$，归一化以后记期望为 $`\mathbb E_0`$。用 (12) 及 Jensen，便得 (13)，其中

```math
 \kappa=\mathbb E_0\left[\frac{V^2+W^2}{24}
                       +\frac{V^2+VW+W^2}{60}\right].
```

为明确常数，展开 $`(V-W)^2`$ 并用
$`\int_0^1 t^j(1-t)^{\lambda-2}dt=j!/\prod_{i=0}^j(\lambda-1+i)`$ 即得

```math
 \mathbb E_0(VW)=\frac2{b(b+1)},\qquad
 \mathbb E_0(V^2+W^2)=\frac{4(4\lambda+3)}{b(b+1)(b+2)}.
```

**导数不会骤降。** 对全部 $`z>0`$，$`d''(z)\ge-3d'(z)`$。先处理靠近原点所需的较强估计。在 $`0<z\le5/3`$，

```math
 0.026<d'(z)<0.04,\qquad
 12d''(z)\ge -0.061z. \tag{14}
```

文中有限小数均为确切有理界。这里 $`4/3\le\lambda\le5/3`$，$`\kappa\le1/16`$，故下界由 (13) 得到；上界用第 1 节求导式中的 $`A\le d(z)`$，即

```math
 12d'\le b^{-1}(1+z^2/(12b)).
```

又 $`A\ge-v g(zv)\ge -zv^2/12`$，$`A'\ge d'(z)-v^2/12-0.04(1-v)^2`$。在第 1 节 $`d''`$ 的式子中使用 (12) 以及
$`(1-z^2/60)z\le12g(z)\le z`$，得到

```math
 \frac{12d''(z)}z\ge
 -\frac7{20}\mathbb E_z V^3
 -0.04\,\mathbb E_z[V(1-V)^2]
 +0.026(1-z^2/60)\mathbb E_z V.
```

由基准比较，$`\mathbb E_z V^3\le6/[b(b+1)(b+2)]\le 162/910`$，中间期望至多 $`4/27`$；而由 (3)，$`\mathbb E_z V\ge(1-z^2/24)/b>0.33`$。代入即得 (14)。

在 $`z\ge5/3`$，对卷积核本身求导（包括上端点项），给出另一恒等式

```math
 d'=\mathbb E_z[g'(zV)-g(zV)^2]+d^2-\lambda d/z.
```

确实，卷积分母是 $`zf(z)/\lambda`$，核的对数斜率为 $`-1/2-g`$，分母的上端点项贡献 $`\lambda/z`$，分子的上端点项为零。由 (12) 在 $`z\le2`$ 有 $`g''\ge-g'`$；在 $`z\ge2`$ 则由
$`g''+g'=(z-2)/z^3+1/[2(e^z-1)\sinh^2(z/2)]`$ 得到。同 $`0\le g<1/2`$ 合用可知 $`g'-g^2+2g`$ 不减。故上式中期望项的导数至少为 $`-2d'`$：仍用对未缩放卷积变量求导的协方差式。于是 $`d''\ge-(2+\lambda/z)d'\ge-3d'`$。小 $`z`$ 部分由 (14) 补上。

现在 $`e^{3z}d'(z)`$ 不减。在 (11) 中用正权 $`e^{-3ur}`$ 作比较，这个权下 $`r`$ 的均值满足

```math
 \frac1{3u}-\frac1{e^{3u}-1}\ge p=\frac1{e^u+1}.
```

化简即 $`\sinh(2u)+\sinh u\ge3u\cosh u`$，由 $`2^{2j+1}+1\ge 3(2j+1)`$ 逐项可得。再乘递增权 $`e^{3(x+ru)}d'(x+ru)`$ 只会提高均值。故 $`\Xi\ge0`$。

**局部加强。** 令 $`B(z)=12d'(z)-4g'(z)`$。在 $`0\le z\le3`$ 上，由 (12)、(13)，

```math
 B(z)\ge e^{-0.053z^2}\big(3/8-e^{0.012z^2}/3\big)>0.
 \tag{15}
```

理由是 $`b^{-1}e^{-\kappa z^2}`$ 对 $`\lambda\in[4/3,5/3]`$ 递减：由 (13) 的显式式子，$`0<-\partial_\lambda\kappa<0.036`$，且 $`9\cdot0.036<3/8`$。取 $`5/3`$ 时 $`\kappa<0.053`$。另有 $`\log(1+z^2/20)\ge0.041z^2`$ 于 $`z\le3`$，用凹性和 $`\log(29/20)>0.369`$ 即可。

我们需要的不是 $`B`$ 自身递增，而是如下有方向的比较：

```math
 0\le z_1\le c,\qquad z_1\le z_2\le3
 \quad\Longrightarrow\quad e^{2z_2}B(z_2)\ge e^{2z_1} B(z_1).
 \tag{16}
```

在 $`[0,3/2]`$，由 (14)、(12) 和 $`J\ge1-z^2/24`$，得到
$`B'\ge -0.037z`$，而 (15) 给 $`B>0.028`$，故 $`B'+2B>0`$。在 $`[3/2,3]`$，将 (15) 右边乘 $`e^{2z}`$ 是对数凹函数，两个端点都大于 $`1/2`$。可用
$`e^{0.027}<1.028,\ e^{0.108}<1.115,\ e^{2.88}>16,\ e^{5.5}>150`$
直接核对；前两式用 $`e^w\le1+w+w^2/[2(1-w/3)]`$，后两式取指数级数正项。另一方面 $`z_1\le c`$ 时 $`e^{2z_1}B(z_1)<1/2`$，由 (12) 及 (14) 证明中的 $`12d'`$ 上界即得。这证明了 (16)。

最后令 $`z_0=x+pu=-q\log q-p\log p\le c`$，在 (11) 的正负两段配对

```math
 z_-=z_0-pu t,\qquad z_+=z_0+qu t,\qquad 0\le t\le1 .
```

若 $`y\le3`$，则 (16) 给出 $`B(z_+)\ge e^{-2u}B(z_-)=(p/q)^2 B(z_-)`$。故

```math
 \Xi-\Omega/3=\frac u{12}\int_0^1 t
      [q^2 B(z_+)-p^2 B(z_-)]\,dt\ \ge\ 0 .
```

至此证明了 (10)。

## 5. 把分界留在有余量的那一侧

上界 $`\bar\lambda=5/3-1/60`$ 的作用是由 (8)、(9) 留下正余量 $`\zeta\ge v/60`$。这里证明 $`\lambda_*<\bar\lambda`$，只在接缝用一次不等式，不涉及阈值或乘子的试搜。

记第二色原质量为 $`q_2=e^{-\lambda}`$，$`A=b_2(h)=\int_0^c f`$，$`b=\lambda+1`$。由 (9)，

```math
 f(z)=C_\lambda z^{\lambda-1}\exp\!\left(-z/2-\int_0^z d\right),\qquad
 \frac{q_2}{C_\lambda}\ge
 \Gamma_{\rm E}(\lambda)(2/3)^\lambda(1-\lambda/54).
 \tag{17}
```

后一式用 $`q_2=\int e^{-z}f(z)dz`$ 和 $`\exp(-\int_0^z d)\ge1-z^2/(24b)`$ 积分。$`\Gamma_{\rm E}`$ 表示欧拉 Gamma 函数。

本节余下取 $`\lambda=\bar\lambda`$。由 $`e^{-z/2}\le1-z/2+z^2/8`$ 得

```math
 R_2:=A/q_2\le
 \frac{(3c/2)^\lambda}{(1-\lambda/54)\Gamma_{\rm E}(\lambda+1)}
 \left(1-\frac{c\lambda}{2(\lambda+1)}
       +\frac{c^2\lambda}{8(\lambda+2)}\right)<\frac8{13}.
 \tag{18}
```

记录常数的来处。$`0.693<c<0.694`$ 由反双曲正切级数即得；括号小于 $`0.812`$，$`(3c/2)^\lambda<1.069`$ 可用在 1 处到二阶的 Taylor 上界。
$`\Gamma_{\rm E}(\lambda+1)>1.46`$：利用对数凸性在 $`5/2`$ 的切线，
$`\Gamma_{\rm E}(5/2)=3\sqrt\pi/4`$，对数导数大于 $`2/3`$，因为在 $`3/2`$ 的对数导数为 $`2-2c-\gamma>0`$。后一个等式由 Gamma 函数的倍增公式及平移公式得到；$`\gamma<3/5`$ 可用
$`H_4-\log4-\gamma\ge1/10`$：对 $`k\ge5`$ 在 $`[k-1,k]`$ 上积分 $`1/t-1/k\ge(k-t)/k^2`$，再用 $`\sum_{k\ge5}k^{-2}\ge1/5`$。最后 $`e^{1/10}>1.105`$ 给出所用下界。

设 $`\mathscr L(t)=\sum_j H_{j-1}(b_j(t)-q_j)`$。由分界篇 (5) 及
$`\sum_{j\ge1}p q^{j-1}H_j=y/q`$，

```math
 \mathscr L(h)=\int_0^c f(x)\frac yq(1-e^{-\zeta})\,dx.
```

用 (8)、(9)、(12) 及 $`g(z)\ge z/12-z^3/720`$，

```math
 \zeta\le v/60
 +\left(\frac1b-\frac13\right)\frac{u(x+y)}{24}
 +\frac{u(x+y)^3}{8640}.
```

下面控制 $`\mathscr L(h)/A`$。令 $`r=\log(c/x)`$，有

```math
 v\le u/c,\quad
 u\le r+3/8-e^{-r}/3,\quad x+y\le r+2c,\quad
 y/q\le r+2c-(1-e^{-r})/2.
 \tag{19}
```

第一式来自 $`v_u\le1/c`$，第二式用 $`u=r-\log c-x/2+\log J(x)`$。第三式用 $`x+y=r+2x+(c-x)/2+\int_x^c g(z)dz`$。对最后一式注意 $`y/q\ge2c`$，因为 $`-\log(1-q)/q`$ 随 $`q`$ 递增。又 $`1/p-1/x=1/2+g(x)\le2-1/c`$。所以

```math
 \frac d{dr}(y/q)=x/p-x y/q
 \le1-(2c-2+1/c)x\le 1-e^{-r}/2.
```

用 $`x=c e^{-r}`$ 换元，$`f(x)dx`$ 的条件律就是对率 $`\lambda`$ 的指数变量 $`r`$ 乘权 $`\exp(-x/2-\int_0^x d)`$ 再归一。该权至多为 1，均值至少
$`1-(c/2+c^2/(24b))\lambda/(\lambda+1)>0.77`$。以 $`\mathbb E`$ 表示乘权前期望，则

```math
 \begin{aligned}
 \mathbb E[(y/q)u]
 &\le\mathbb E[(r+7/5)(r+3/8-e^{-r}/3)-r(1-e^{-r})/2]<9/5,\\
 \mathbb E[(r+7/5)^2(r+3/8)]&<6.3,\qquad
 \mathbb E[(r+7/5)^4(r+3/8)]<66.
 \end{aligned}
```

第一行用 $`u\ge r`$；这些有理界直接用
$`\mathbb E[r^j e^{-kr}]=\lambda j!/(\lambda+k)^{j+1}`$。因此

```math
 \frac{\lambda\mathscr L(h)}A
 \le \frac{\lambda}{0.77}\left[
   \frac{9/5}{60c}
  +\left(\frac1b-\frac13\right)\frac{6.3}{24}
  +\frac{66}{8640}
 \right]<0.135.
```

另一方面，$`D=\lambda\mathscr L-\sum_j q_j K(b_j/q_j)`$，其中 $`K(z)=z\log z-z+1`$。由 (18)，仅第二色就有

```math
 \frac{q_2 K(R_2)}A
 \ge\frac{(1-R_2)^2}{2R_2}
 \left(1+\frac{1-R_2}3+\frac{(1-R_2)^2}6\right)>0.138.
```

这里是 $`K`$ 在 1 处的正项展开。因此 $`D(\bar\lambda,h)<0`$，由分界定理，$`\lambda_*<\bar\lambda`$。

## 6. 用第二色失去的质量作时钟

从现在起 $`a\le\lambda\le\bar\lambda`$。只考虑 $`0<p<h`$、$`b_1(p)>1`$ 且 $`D_t(\lambda,p)=0`$ 的点。分界篇 (7) 说明所有可能的内点接触都在这个范围。

记

```math
 \delta_j=b_j(p)-q_j,\quad X=\delta_1,\quad Y=-\delta_2,\quad
 c_j=\log(b_j(p)/q_j),\quad \tau=-c_2.
```

由分界篇第 2 节，$`0<X\le Y,\ 0<\tau<\log3`$。在驻点先把整列价格冻住，定义

```math
 L_b(z)=\sum_{j\ge1} z(1-z)^{j-1}
                 \log\frac{b_1(p)}{b_{j+1}(p)} .
```

由端点导数，$`D_t=(f(x)L_b(p)-f(y)L_b(q))/q`$，故

```math
 w=\frac{L_b(p)}{L_b(q)}>1.
 \tag{20}
```

严格性因等待越长价格越高，且 $`b_1>b_2`$。又由 (8)、(10)，$`\log w/u`$ 随 $`u`$ 递减。于是当切点由 0 走向 $`p`$ 时，$`X'(t)`$ 的符号至多从负变正一次；这里和下文撇号作用在切点函数时指 $`t`$ 导数。故 $`X(t)\le X(p)`$ 对 $`0\le t\le p`$ 成立。由 $`\delta_3'(t)=-t(1-t)X'(t)`$ 分部积分，得 $`\delta_3(p)\le0`$。

合并分界篇的 $`-\delta_3\le Y/4`$、$`q_j\le b_j(p)\le q_{j-1}`$（$`j\ge4`$），有

```math
 0<c_1\le q_2\tau,\qquad 0\le-c_3\le3\tau/5,\qquad
 0\le c_j\le\lambda/(j-1)\quad(j\ge4).
 \tag{21}
```

第二式用 $`q_2/(4q_3)=e^{\lambda/2}/4<3/5`$ 与 $`-\log(1-r)`$ 的凸性。又因 $`b_{j+1}\le q_j`$ 以及所有 $`c_{j+1}\ge-\tau`$，得到

```math
 L_b(p)\ge\lambda y,\qquad
 L_b(q)\le\lambda x/p+c_1+\tau .
 \tag{22}
```

下面改变时钟。由 (20) 及分界篇 (5)，

```math
 Y'=f(x)(qw-p)/q>0,\qquad
 A=\frac{X'}{Y'}=\frac{w-1}{qw-p},\qquad
 R=\frac{\mathscr L'}{Y'}=\frac{y/q-wx/p}{qw-p} .
```

本节起 $`A`$ 不再表示接缝第二色的质量。由 (8)、(9)，$`\zeta\ge v/60>0`$，从而 $`w<py/(qx)`$，故 $`R>0`$。写

```math
 U=\int_0^1\frac{dz}{1-z+s z^2}=\frac ul,\qquad
 W=\int_0^1\frac{z\,dz}{1-z+s z^2}=\frac{y/q-x/p}{l}.
```

两次部分分式分解即得；代入 $`R`$ 给出

```math
 R=W-AU,\qquad 0<A<W/U<1,\qquad
 1-qA=\frac{l}{qw-p}. \tag{23}
```

记 $`m_j=\delta'_j/Y'`$。再写

```math
 H_n^*=\sum_{i=0}^n q^i p^{n-i}\quad(n\ge0),\qquad H_{-1}^*=0 .
```

为免与调和数混淆，星号始终表示这组多项式。由分界篇 (5) 逐项得到

```math
 \begin{aligned}
 &m_1=A,\quad m_2=-1,\quad m_3=-sA,\\
 &m_{n+4}=s(H_n^*-A H_{n+1}^*)
           =s[(1-A)H_n^*+As H_{n-1}^*]\ge0 \qquad(n\ge0).
 \end{aligned}
 \tag{24}
```

第二等式用 $`H_{n+1}^*=H_n^*-sH_{n-1}^*`$。故新时钟下的熵导数是

```math
 T=\frac{D_t}{Y'}=\lambda R-\tau-A c_1+sA c_3
                      -\sum_{n\ge0}m_{n+4}c_{n+4}. \tag{25}
```

在驻点 $`T=0`$，特别地 $`\lambda R\ge\tau`$。全部导数等式在驻点邻域仍可使用，涉及切点导数的级数在这样的邻域按颜色下标指数衰减。

## 7. 为什么只需第 4 节的局部加强

若 $`y\ge3`$，则 $`p\le1/20,\ q\ge19/20`$。我们说明此时 (25) 不能为零。

首先，$`R`$ 的等价形式为

```math
 R=\frac1s\left(\frac u{e^{v-\zeta}-1}-x\right)
 =\frac{xy}{us}\frac{e^\zeta-1}{1-(x/u)(e^\zeta-1)} .
```

由 (8)、(9) 及 $`\lambda(5/3-\lambda)\ge11/400`$，又 $`x\ge p`$ 且
$`v\ge y+\log(yq)>y+1`$，可知

```math
 \lambda R\ge\frac{11}{400}\frac{xyv}{us}>\frac{0.11}{q}.
 \tag{26}
```

其次，$`Y/q_2\le\int_0^p \frac{f(-\log v)}{(1-v)q_2}\,dv`$，这是因为第二色失去的质量不超过高端刚转入第一色的总量。这一上界随 $`\lambda`$ 递增：由分界篇 (8)，$`\partial_\lambda\log(f(z)/q_2)`$ 在 $`z\ge3`$ 时至少为

```math
 1-\tfrac15-\tfrac35\lambda+\int_c^3 e^{-r/2}\,dr>0 .
```

故上界可用 $`\lambda=\bar\lambda`$ 的密度。对该密度，应用
$`f(y)\le f(x) p y/(q x)`$、(17)、$`x\ge p`$ 及 $`\bar\lambda<2`$，

```math
 \frac{f(y)}{q_2}\le
 \frac{(3/2)^{\bar\lambda}}{\Gamma_{\rm E}(\bar\lambda)(1-\bar\lambda/54)}
        \frac{p^{\bar\lambda-1}y}{\sqrt q}
 \le 2.32\,\frac{p^{\bar\lambda-1}y}{\sqrt q}.
```

最后一步用第 5 节的切线下界
$`\Gamma_{\rm E}(\bar\lambda)>1.46/\bar\lambda`$ 及
$`(3/2)^{\bar\lambda}<(3/2)^{5/3}<1.97`$。积分即得

```math
 Y/q_2\le\frac{2.32}{q^{3/2}}\,\frac{e^{-\bar\lambda y}}{\bar\lambda}
                    (y+1/\bar\lambda)<1/25,
 \qquad \tau\le1/24 .
```

含 $`y`$ 的因子递减，末式只需 $`e^{-4.95}<0.0071`$，由指数级数得出。

由 (20)–(22)，$`(1+q_2)/\lambda<1`$，故
$`w\ge y/(x/p+\tau)\ge10y/11`$，$`qw-p\ge5y/6`$。由 (24) 的等价形式

```math
 m_{n+4}=s\,\frac{q^{n+1}-w p^{n+1}}{qw-p}
```

及 (21)，

```math
 \sum_{n\ge0} m_{n+4}c_{n+4}
 \le\frac{\lambda s}{qw-p}\frac{y-q-q^2/2}{q^2}
 \le\frac{1.98}{q}\,p\left(1-\frac7{5y}\right)
 \le\frac{0.0528}{q}.
```

最后 $`e^{-y}(1-7/(5y))`$ 在 $`y\ge3`$ 递减。又 $`q_2<4/15`$，故
$`\tau+A c_1-sA c_3\le(1+q_2+3s/5)\tau\le1.3/24`$。
两项之和小于 (26)，与 $`T=0`$ 矛盾。因此所有需要处理的内驻点均有 $`y<3`$。

## 8. 调和能的增长率

固定满足第 6 节条件的驻点。我们要证

```math
                  \boxed{\quad R_u\ge 5lR/24.\quad} \tag{27}
```

将第 7 节 $`R`$ 的等价形式反解为

```math
 \zeta=h_R(u),\qquad
 h_\rho(u)=\log\frac{1+\rho s/x}{1+\rho s/y},\qquad
 \frac{h_\rho(u)}u=\int_0^\rho \frac{dr}{xy/s+r(x+y)+r^2s}.
 \tag{28}
```

先说明 $`R<3/2`$。由 $`\sum_{n\ge0}m_{n+4}=1-A+sA\le1`$ 与 (21)、(25) 得

```math
 R\le\frac{(1+q_2+3s/5)\tau}{\lambda}+\frac13
 <\frac{(1+4/15+3/20)\log3}{1+c/2}+\frac13<\frac32 .
```

对 $`0\le r\le R`$，(28) 的分母对 $`u`$ 的对数导数至少为 $`l/4`$。分两项证明。第一项

```math
 (\log(xy/s))_u=l-(p/x-q/y)\ge l/4 .
```

事实上 $`(p/x-q/y)/l`$ 是
$`(q^v-p^v)/l`$ 对 $`0\le v\le1`$ 的均值。后者是 $`v z^{v-1}`$ 在关于 $`1/2`$ 对称区间 $`[p,q]`$ 上的均值，因凸性随区间扩大而递增。所以只需在 $`p=e^{-3}`$ 处说明上界。此时 $`p/x\le1/(1+p/2)`$、$`q/y=q/3`$；由 $`1/21<p<1/20`$ 得 $`(p/x-q/y)/l<3/4`$。
第二项 $`r(x+y)+r^2s`$ 的导数为 $`rl(1-rs)`$。所需的
$`4-5rs\ge x+y=-\log s`$ 由 $`r\le3/2`$ 与 $`1/23<s\le1/4`$ 立即得到：$`4-15s/2+\log s`$ 凹且两端为正。故固定 $`\rho\le R`$ 求偏导，有

```math
 h_\rho/u-\partial_u h_\rho\ge l h_\rho/4 .
```

对 (28) 的第一式作全导数。由 (8)–(10)，

```math
 \zeta_u-\zeta/u=\Xi-(2-\lambda)\Omega
 \ge -(5/3-\lambda)\Omega
 \ge -\zeta\,\Omega/v \ge -l\zeta/24,
```

其中 $`v\ge u`$ 可由 $`v_u=p/x+q/y\ge q+p`$ 得到。因此

```math
 R_u\left.\partial_\rho h_\rho\right|_{\rho=R}
 =\zeta_u-\left.\partial_u h_\rho\right|_{\rho=R}
 \ge \frac{5l}{24} h_R .
```

因为 $`h_\rho`$ 对 $`\rho`$ 递增且凹，$`h_0=0`$，所以得到 (27)。

## 9. 内驻点必为严格极大点

现在对 (25) 求 $`u`$ 导数。先把因 $`A`$ 改变带来的价格合并：

```math
 B_0=c_1-sc_3-s\sum_{n\ge0}H_{n+1}^*c_{n+4},\qquad
 -\lambda/3\le B_0\le(q_2+3s/5)\tau .
```

下界用 $`\sum_{n\ge0}H_n^*=1/s`$。由 (23)，

```math
 A_u=A_0-R_u/U,\quad
 A_0=\frac{sl}{U}\int_0^1\frac{z^2(z-A)}{(1-z+s z^2)^2}dz,\qquad
 0\le A_0\le\frac{l(1-A)}U .
```

非负性是因 $`A<W/U`$，用正比于 $`(1-z+s z^2)^{-1}`$ 的密度再乘递增权 $`z^2/(1-z+s z^2)`$ 会提高 $`z`$ 的均值。上界用
$`s\int_0^1 z^2/(1-z+s z^2)^2\,dz\le1`$，换元 $`v=(1-z)/z^2`$ 即得。

记 $`\partial_u^0`$ 表示把 (24) 中 $`A`$ 当作常数求导。由
$`(c_j)_u=-sY'm_j/b_j`$，有精确恒等式

```math
 T_u=(\lambda+B_0/U)R_u-A_0 B_0-sl A c_3
       -\sum_{n\ge0}(\partial_u^0 m_{n+4})c_{n+4}
       +sY'\sum_j m_j^2/b_j .
 \tag{29}
```

前三项合起来非负。若 $`B_0\le0`$ 则逐项成立；若 $`B_0>0`$，用 $`U\ge2`$、$`q_2<4/15`$ 和 (27)，得到

```math
 A_0 B_0\le l(4/15+3/20)\tau/2
          =5l\tau/24\le\lambda R_u .
```

### 9.1 尾部价格的变化

令 $`H(z)=(1-z+s z^2)^{-1}`$，其系数为 $`H_n^*`$。把 (24) 写成生成函数并在 $`A`$ 固定时求导：

```math
 \sum_{n\ge0}\frac{\partial_u^0 m_{n+4}}{sl}z^n
 =-(1-A)H-2As zH+s z^2(1-A+Asz)H^2 .
```

前两项系数非正。对最后一项用 (21)，系数乘 $`1/(n+3)`$ 求和就是乘 $`z^2`$ 从 0 积到 1。于是

```math
 \begin{aligned}
 \sum_{n\ge0}\frac{\partial_u^0 m_{n+4}}{sl}c_{n+4}
 &\le\lambda(1-A+As)s\int_0^1 z^4H(z)^2 dz\\
 &\le\frac{\lambda(1-qA)}{1+4s}.
 \end{aligned} \tag{30}
```

最后不等式再用 $`v=(1-z)/z^2`$。有 $`|dz/dv|=z^3/(2-z)\le1/(1+4v)`$，化简即 $`(1-z)^2(2-z)\ge0`$。故

```math
 s\int_0^1 z^4H(z)^2 dz\le
 \int_0^\infty\frac{s\,dv}{(s+v)^2(1+4v)}
 =\int_0^1\frac{r\,dr}{4s+(1-4s)r}\le\frac1{1+4s},
```

最后对均匀 $`r`$ 用凹性。

### 9.2 只用第二色就能严格支付尾部价格

(29) 的末项除以 $`sl`$ 后至少为

```math
 \frac{Y'}{l b_2}=\frac{f(x)e^\tau}{q q_2(1-qA)} .
```

故与 (30) 比较只须证明

```math
 \frac{f(x)}{q q_2}\,(1+4s)\,M^2>\lambda,\qquad
 M=e^{\tau/2}\frac{qw-p}{l}.
 \tag{31}
```

这里有两个同时成立的下界：

```math
             M\ge1,\qquad M\ge \frac{\sqrt e}2\,\frac{py}{x}.
 \tag{32}
```

两式都用 $`(qw-p)/l=w+p(w-1)/l\ge w>1`$。对第二式，再由 (20)、(22)，
$`w\ge y/(x/p+\tau)\ge py/[x(1+\tau)]`$，再用
$`e^{\tau/2}/(1+\tau)\ge\sqrt e/2`$ 即得。

由 (9)、$`q_2\le C_\lambda\Gamma_{\rm E}(\lambda)(2/3)^\lambda`$ 和
$`\Gamma_{\rm E}(\lambda)\le1`$（在 1、2 之间对数凸），有

```math
 \frac{f(x)}{q q_2}\ge
 \frac32\,\min\{1,(3x/2)^{2/3}\}\frac{e^{-x^2/56}}{\sqrt q}.
 \tag{33}
```

两式 (32) 分别适合 $`p`$ 较大和较小的一端。它们的保证范围在 $`h^2`$ 处重叠：

* 若 $`p\ge1/4`$，则 $`x\ge\log(4/3)>2/7`$，$`1+4s\ge7/4`$，$`q\le3/4`$，$`e^{-x^2/56}>0.99`$。直接用 $`M\ge1`$，(31) 左边大于
  $`(3/2)(3/7)^{2/3}(2/\sqrt3)\cdot0.99\cdot(7/4)>5/3`$。
* 若 $`p\le1/4`$，则 $`x<0.3`$。用 (32) 第二式和 $`p/x\ge\sqrt q`$（对数均值至少为几何均值），(31) 左边至少为
  ```math
  (3/2)^{5/3}(e/4)e^{-1/500}\,P(y),\qquad
  P(y)=y^2 p^{2/3} q^{1/6}(1+4s).
  ```
  前面的系数大于 $`1.32`$。在 $`2c\le y\le3`$，$`P`$ 对数凹，因为
  ```math
  (\log P)''\le-2/y^2+\frac{4p(1-4p)}{1+4s}<0.
  ```
  这里 $`4p(1-4p)\le1/4`$，$`p>1/21`$ 且 $`q\ge3/4`$。两端均有 $`P>1.264`$：
  $`P(2c)>1.92\cdot0.396\cdot0.95\cdot(7/4)`$，
  $`P(3)>9\cdot(2/15)\cdot0.95\cdot(8/7)`$。
  因 $`1.32\cdot1.264>5/3`$，仍得 (31)。

因此 (29) 严格为正。由 $`du/dp=-1/s`$ 且 $`T=0`$，

```math
                    D_{tt}(\lambda,p)=-Y'T_u/s<0.
```

这证明了内驻点的严格极大性质。

## 10. 回到接触集

分界篇已经证明 $`\mathcal T`$ 非空，且其中每一点 $`b_1>1`$、$`D_t=0`$。第 5 节保证其乘子在上述范围内，第 7 至 9 节排除所有内点。因此 $`\mathcal T=\{h\}`$。第 3 节给出 $`D_{tt}(\lambda_*,h)>0`$，分界篇再给出 $`D_\lambda(\lambda_*,h)<0`$。所以上述 $`k`$ 确为 2，而不是某个尚待定位的有限整数。

分界篇的单向穿越表明 $`D(\lambda,h)=0`$ 在 $`a<\lambda<2`$ 中只有这个根。若写 $`\alpha=-D_\lambda(\lambda_*,h)`$、$`\beta=D_{tt}(\lambda_*,h)/2`$，分界篇第 6、9 节还给出

```math
 V(\lambda_*+\varepsilon)\sim
   \frac23\,\alpha^{3/2}\beta^{-1/2}\varepsilon^{3/2},\qquad
 \log\frac1{C(F_{\lambda_*+\varepsilon})-\Gamma(F_{\lambda_*+\varepsilon})}
       \asymp\varepsilon^{-1/2}.
```

第二式断言的是同阶，不把它升级为指数中的精确常数。
