# 保留原联合律时，有限个标号的损失有两次换挡

[双钟对偶](Duality.md) · [可改输出的精度](Precision.md) · [全名次损失](Spread.md) · [联合窗口](Joint.md)

同样给 $`n`$ 个输出标号，两种问题在不限规模时有同一条锐边界，靠近它的速度却不同。第一道分界在 $`s=1/2`$：方差不再有限，$`1/n`$ 换成带对数的过渡，再换成重尾幂律。第二道分界藏在 $`s`$ 接近 $`1`$ 的一端：两个问题的大项已经一样，比较剩下的缺口，还能看见 $`1/\sqrt{\log n}`$ 的尺度。

这里的 $`n`$ 限制**输出标号数**，不限制记录数，也不限制公共种子的取值数。全篇用自然对数。

## 1. 比较什么

$`d=H(X\mid C)`$，$`I=I(C;X)`$。$`H^*`$ 要保留原联合律，用独立公共种子做确定解码，取给定种子后的最低输出熵；$`\delta^*=H(X)-H^*`$。由[双钟对偶](Duality.md)，固定至多 $`n`$ 个输出标号，不固定输出边际时，对每个 $`s\ge0`$，两种读法的上确界分别都是

```math
 \sup(sH^*-I)=\sup(s d-\delta^*)=\Lambda_n(s)
 :=\mathbb E\log\left(\frac1n\sum_{i=1}^n e^{sG_i}\right),
 \quad G_i=-\log E_i-\gamma,
```

其中 $`E_i`$ 独立同服从单位指数律。两项是分别取上确界，不是逐个方案相等。对 $`0<s<1`$ 记

```math
 \Lambda(s)=\log\Gamma(1-s)-s\gamma,\qquad
 \Delta_n(s)=\Lambda(s)-\Lambda_n(s).
```

另一边，$`M`$ 只须遵守名单，允许改掉原输出律。由[联合窗口](Joint.md)的记号，设

```math
 W_n(\theta)=\sup[M-P(\theta)],\qquad \theta=1-s,\qquad
 E_n(s)=\Lambda(s)-W_n(1-s).
```

即 $`W_n`$ 是把 $`s d-\delta^*`$ 里的 $`H^*`$ 换成 $`M`$ 后的上确界。因 $`M\le H^*`$，有 $`0\le\Delta_n\le E_n`$。以下区分**上确界之间的差**与某个固定系统的 $`H^*-M`$。

## 2. 固定单价：精确首项与方差临界层

令 $`\alpha=1/s,\ \mu=\Gamma(1-s),\ L=\log n`$。对固定 $`0<s<1`$，

```math
 \boxed{\quad
 \Delta_n(s)\ \sim\
 \begin{cases}
 \displaystyle \frac1{2n}\left(\frac{\Gamma(1-2s)}{\Gamma(1-s)^2}-1\right),
       &0<s<1/2,\\[5pt]
 \displaystyle \frac{\log n}{\pi n},&s=1/2,\\[5pt]
 \displaystyle \frac{-\Gamma(1-\alpha)\Gamma(\alpha)}{\mu^\alpha}\,
                n^{1-\alpha},&1/2<s<1 .
 \end{cases}\quad} \tag{1}
```

第三行的 $`-\Gamma(1-\alpha)`$ 也可写作 $`\Gamma(2-\alpha)/(\alpha-1)>0`$。

中间一行不是左右两行直接代入。令 $`\varepsilon=2-\alpha`$，则在 $`|\varepsilon|\le1/8`$ 一致有

```math
 \Delta_n(s)
 =\frac{1}{n\mu^2}\frac{n^\varepsilon-1}{\varepsilon}
    +O\!\left(\frac{1+n^\varepsilon}{n}\right). \tag{2}
```

分式在 $`\varepsilon=0`$ 取 $`L`$。所以沿**任何** $`s\to1/2`$，写 $`z=(2-1/s)L`$ 都有

```math
 \Delta_n(s)\sim\frac{L}{\pi n}\frac{e^z-1}{z}.
```

这个相对等价不要求 $`z`$ 有界。

**标号数的实际差别。** [精度篇](Precision.md)和[全名次篇](Spread.md)给出 $`E_n(s)\asymp_s n^{-(1-s)}`$。对每个固定的 $`0<s<1`$，(1) 都给出 $`\Delta_n(s)=o(E_n(s))`$。例如要使上确界距无限规模边界小于 $`\eta\downarrow0`$，保留联合律所需的最少标号数依次为

```math
 \sim C_s/\eta,\qquad
 \sim\frac{\log(1/\eta)}{\pi\eta},\qquad
 \sim (C_s/\eta)^{s/(1-s)},
```

其中 $`C_s`$ 取 (1) 对应非临界行的首项系数。允许改输出那一侧则为 $`\Theta_s(\eta^{-1/(1-s)})`$。这是两个最坏情形上确界的逼近成本，不是说保留联合律能让同一张表解码更便宜。

### 证明：统一用一次拉普拉斯变换

以下两节的积分计算中暂用 $`X=E^{-s}`$ 表示单只钟的权重（不是输出标号），$`E`$ 为单位指数变量，$`\phi_s(u)=\mathbb E e^{-uX}`$，$`\bar X_n`$ 为 $`n`$ 个独立副本的均值。对任意 $`b>0`$，

```math
 \log b-\mathbb E\log\bar X_n
 =\int_0^\infty\frac{\phi_s(t/(nb))^n-e^{-t}}{t}\,dt. \tag{3}
```

这是对正数的对数差积分公式取期望。逐个样本下被积函数同号，绝对值积分为 $`|\log(\bar X_n/b)|`$，其期望有限，因为 $`\log\bar X_n`$ 夹在各 $`\log X_i`$ 的最小与最大之间。$`s=1`$ 虽无均值，(3) 仍成立。$`s<1`$ 时取 $`b=\mu`$，左侧就是 $`\Delta_n(s)`$。

记 $`T_s(x)=\Pr(X>x)=1-e^{-x^{-\alpha}}`$。则

```math
 R_s(u)=\mu u-(1-\phi_s(u))
 =u\int_0^\infty(1-e^{-ux})T_s(x)\,dx . \tag{4}
```

当 $`\alpha>2`$ 时，$`\log\phi_s(u)=-\mu u+\tfrac12\operatorname{Var}(X)u^2+o(u^2)`$。当 $`1<\alpha<2`$ 时，(4) 中换元 $`v=ux`$，因 $`T_s(x)\le x^{-\alpha}`$，支配收敛给出

```math
 \frac{R_s(u)}{u^\alpha}\longrightarrow
 \int_0^\infty(1-e^{-v})v^{-\alpha}\,dv
 =\frac{\Gamma(2-\alpha)}{\alpha-1}.
```

此时 $`\log\phi_s(u)+\mu u`$ 也有相同的 $`u^\alpha`$ 首项，因为取对数只再差 $`O_s(u^2)`$。

为核实可以代回 (3)，记 $`u=t/(n\mu)`$，$`A=n(\log\phi_s(u)+\mu u)\ge0`$。固定小 $`u_0>0`$，对 $`u\le u_0`$ 有 $`\phi_s(u)^n\le e^{-ct}`$；确实 $`\Pr(X\ge1)=1-e^{-1}`$，且这里 $`\mu`$ 有界（只在本节固定 $`s`$ 或靠近 $`1/2`$ 时使用）。因此

```math
 0\le e^{-t}(e^A-1)\le A e^{-ct},\qquad
 0\le e^{-t}(e^A-1-A)\le\tfrac12 A^2 e^{-ct}.
```

对 $`u\ge u_0`$，积分尾部指数小，因为
$`\int_{u_0}^\infty\phi_s(u)\,du/u\le\Gamma(1+s)/u_0`$，另 $`n-1`$ 个因子至多为 $`\phi_s(u_0)^{n-1}`$。故两种固定非临界情形下，用 $`A=O_s(n^{1-p}t^p)`$，$`p=\min(2,\alpha)`$，支配收敛后首项系数再乘 $`\int_0^\infty e^{-t}t^{p-1}dt=\Gamma(p)`$，正得 (1) 的两侧。

对中间层，在 (4) 的 $`x\ge1`$ 部分以 $`x^{-\alpha}`$ 代替 $`T_s(x)`$，误差为 $`O(u^2)`$，因差的绝对值至多 $`x^{-2\alpha}/2`$。$`x<1`$ 部分也为 $`O(u^2)`$。接着在 $`1\le x\le1/u`$ 用 $`ux`$ 代替 $`1-e^{-ux}`$，误差和 $`x>1/u`$ 的尾部都是 $`O(u^\alpha)`$。故一致有

```math
 \log\phi_s(u)+\mu u
 =u^2 K_\varepsilon(1/u)+O(u^2+u^\alpha),\qquad
 K_\varepsilon(y)=\int_1^y v^{\varepsilon-1}\,dv .
```

因 $`K_\varepsilon(1/u)=O(u^{-1/4})`$，上面的二次误差积分是 $`O(n^{-3/2})`$。线性项用
$`K_\varepsilon(n\mu/t)=K_\varepsilon(n)+n^\varepsilon K_\varepsilon(\mu/t)`$；后项对 $`t e^{-t}\,dt`$ 的绝对积分为 $`O(n^\varepsilon)`$，由 $`|\varepsilon|\le1/8`$ 直接得到。于是有 (2)。再用
$`(1+n^\varepsilon)/K_\varepsilon(n)=O(|\varepsilon|+1/L)`$，即得临界层相对等价及 (1) 中间一行。$`\square`$

## 3. 接近 $`s=1`$：先找准截断尺度

令 $`s\uparrow1,\ n\to\infty`$，暂限 $`s\le1`$，定义

```math
 \theta=1-s,\qquad r=\frac1s-1=\frac{\theta}{1-\theta},\qquad
 B=\Gamma(\theta)(1-n^{-r}),\qquad h_r=\frac r{n^r-1}.
```

在 $`\theta=0`$ 时按极限置 $`B=L,\ h_0=1/L`$。对上述任意联合极限，以下估计一致：

```math
 \boxed{\quad
 \Lambda_n(s)=\log B-s\gamma
     +h_r(\log B+1-\gamma)
     +O\!\left(h_r(r+h_r)(1+\log B)^2\right).
 \quad} \tag{5}
```

这里 $`B\asymp\min(L,1/r)\to\infty`$，$`r+h_r\asymp1/B`$，故误差为 $`o(h_r)`$。只要 $`s<1`$，同一公式可直接读成

```math
 \Delta_n(s)=-\log(1-n^{-r})-h_r(\log B+1-\gamma)+o(h_r).
 \tag{6}
```

请注意幂次是 $`r=1/s-1`$，不是 $`1-s`$。即使两者的比趋于一，放到 $`n`$ 的指数上也未必可以互换。

### 证明：保留两项会相互抵消的量

先令 $`0<r\le1/4`$。在 (4) 中，若把整条尾函数换成 $`x^{-1-r}`$，得到的主项是 $`c_r u^{1+r}`$，其中 $`c_r=\Gamma(1-r)/r`$。这一回误差也须一致：$`0<x<1`$ 的差至多贡献 $`O(u^2)`$；$`x\ge1`$ 的尾函数之差至多为 $`x^{-2}/2`$，在 $`1/u`$ 处分开，贡献 $`O(u^2\log(e/u))`$。所以

```math
 1-\phi_s(u)=\mu u-c_r u^{1+r}
             +O(u^2\log(e/u)),\qquad 0<u\le1 .\tag{7}
```

$`\mu=\Gamma(\theta)`$ 与 $`c_r`$ 都要发散，但 $`\mu-c_r u^r`$ 在 $`r=0`$ 的极限是 $`1-2\gamma-\log u`$。由连续性 (7) 也覆盖端点。

在 (3) 取 $`b=B`$，令

```math
 C=\frac{c_r}{\mu}B^{-r},\qquad
 j(t)=\frac{Ct^r-1}{n^r-1}.
```

在 $`r=0`$ 时取 $`j(t)=(\log t+2\gamma-1-\log B)/L`$。由 (7)，对 $`0<t\le n^{1/4}`$ 一致有

```math
 -n\log\phi_s(t/(nB))
 =t(1-j(t))+O\!\left(\frac{t^2}{n}(L+|\log t|)^2\right). \tag{8}
```

这里取对数的误差用到 $`1-\phi_s(u)\le C_0u\log(e/u)`$，它直接来自 $`T_s(x)\le\min(1,x^{-1})`$。

由 $`\Gamma(1+x)=1-\gamma x+O(x^2)`$，

```math
 \log(c_r/\mu)=(2\gamma-1)r+O(r^2).
```

所以当 $`n`$ 充分大且 $`r`$ 充分小时，$`C\le1`$。由 $`n^{r/4}-1\le(n^r-1)/4`$，上面一段积分区间内 $`j(t)\le1/4`$。并且对所有 $`t>0`$，

```math
 |j(t)|\le C_1 h_r\bigl(1+\log B+|\log t|\max(1,t^r)\bigr).
```

这是将 $`Ct^r-1=(C-1)+C(t^r-1)`$ 分开后的估计。两个界也都传到 $`r=0`$。

因此在 (3) 中把 $`\phi_s(t/(nB))^n-e^{-t}`$ 换成 $`t e^{-t}j(t)`$，积分误差至多为

```math
 O\!\left(\frac{L^2}n+h_r^2(1+\log B)^2\right).
```

确实，(8) 的误差在这段区间为 $`o(t)`$，指数展开的二次项除以 $`t`$ 后至多为常数乘 $`t e^{-t/2}j(t)^2`$。余下的 $`t\ge t_0=n^{1/4}`$ 部分指数小：在 $`t_0`$ 处由 (8) 拿出 $`n-1`$ 个因子，乘积至多 $`e^{-c t_0}`$，再用
$`\int_{t_0}^\infty\phi_s(t/(nB))\,dt/t\le n B\Gamma(1+s)/t_0`$。线性近似自身的尾部也指数小。因 $`r\le1/4`$ 时 $`h_r\ge c n^{-1/4}`$，$`L^2/n`$ 可吸收。

最后只剩一个积分：

```math
 \int_0^\infty e^{-t}j(t)\,dt
 =\frac{C\Gamma(1+r)-1}{n^r-1}
 =-h_r(\log B+1-\gamma)+O\!\left(h_r r(1+\log B)^2\right).
```

第二步用 $`\log\Gamma(1+r)=-\gamma r+O(r^2)`$ 及 $`r\log B\to0`$。按 (3) 的符号换回 $`\Lambda_n`$，得 (5)。$`\square`$

## 4. 用 $`\log n`$ 归一化：临界窗口能看见第二项

写

```math
 K(t)=\int_0^1 e^{-tx}\,dx,\qquad a(t)=\frac t{e^t-1},\qquad K(0)=a(0)=1.
```

令 $`s=1-t/L`$。对任意固定 $`T`$，在 $`|t|\le T`$ 上一致有

```math
 \boxed{\begin{aligned}
 \Lambda_n(1-t/L)
  ={}&\log L-\gamma+\log K(t)\\
     &+\frac{a(t)}L\,[\,\log L+\log K(t)+1-\gamma+t\,]
       +O_T\!\left(\frac{(\log L)^2}{L^2}\right).
 \end{aligned}} \tag{9}
```

特别地，

```math
 \Lambda_n(1)=\log\log n-\gamma+
 \frac{\log\log n+1-\gamma}{\log n}
 +O\!\left(\frac{(\log\log n)^2}{(\log n)^2}\right).
```

对 $`0\le t\le T`$，用 $`rL=t+t^2/L+O_T(t^3/L^2)`$ 和
$`B=L\,\Gamma(1+\theta)(1+r)K(rL)`$，

```math
 \log B-s\gamma=\log L-\gamma+\log K(t)+t a(t)/L+O_T(L^{-2}),
 \qquad h_r=a(t)/L+O_T(L^{-2}).
```

这用到 $`tK'(t)/K(t)=a(t)-1`$。代回 (5) 即得。负 $`t`$ 用[双钟互反](Duality.md)

```math
 \Lambda_n(s)=s\Lambda_n(1/s)+(s-1)L,
```

将窗口参数换成 $`-t/s`$，再用 $`K(-t)=e^t K(t)`$ 及 $`a(-t)=a(t)+t`$，即得同一展开。

**曲线上的读数。** 由凸性和 (9)，若 $`t_n\to t`$，则

```math
 \frac{\Lambda_n'(1-t_n/L)}L\ \longrightarrow\
 m(t)=\frac{\int_0^1 x e^{-tx}\,dx}{K(t)} .
```

证明只用两边的差商夹逼，不对误差项直接求导。端点还有精确式
$`2\Lambda_n'(1)=L+\Lambda_n(1)`$，由互反式求导即得。

若反过来固定 $`0<m<1`$，取唯一满足 $`m(t)=m`$ 的实数 $`t`$，记 $`J_n(d)=\sup_{s\ge0}(sd-\Lambda_n(s))`$。则

```math
 \begin{aligned}
 J_n(mL)={}&mL-\log L+\gamma-tm-\log K(t)\\
 &-\frac{a(t)}L[\,\log L+\log K(t)+1-\gamma+t\,]
 +O_m\!\left(\frac{(\log L)^2}{L^2}\right).
 \end{aligned} \tag{10}
```

事实上，$`m(t)`$ 由 $`1`$ 严格降至 $`0`$，导数为相应倾斜律的负方差。由斜率夹逼，最优窗口参数留在 $`t`$ 附近的固定紧区间。其上 $`u\mapsto mu+\log K(u)`$ 的二阶导数有正下界，而 (9) 写出的次项导数为 $`O_m((\log L)/L)`$。故将最优参数换回 $`t`$ 至多损失 $`O_m((\log L)^2/L^2)`$，再加一致余项，正得 (10)。这把联合窗口直接换回[双钟篇](Duality.md)的固定条件熵读法。

同一个展开也立即给出**固定互信息**时的最坏费用。由双钟互反，对 $`0\le u\le L`$，

```math
 J_n^{-1}(u)=\inf_{s>0}\frac{u+\Lambda_n(s)}s=L-J_n(L-u).
```

故以 $`I(C;X)=mL`$ 固定互信息时，用 $`m(-t)=1-m`$ 和 (10) 得

```math
 \begin{aligned}
 \sup H^*={}&mL+\log L-\gamma+tm+\log K(t)\\
 &+\frac{a(-t)}L[\,\log L+\log K(t)+1-\gamma\,]
   +O_m\!\left(\frac{(\log L)^2}{L^2}\right).
 \end{aligned}
```

这里 $`t`$ 仍由 $`m(t)=m`$ 决定，不是互信息本身。

## 5. 与允许改输出的边界相减

仍设 $`\theta=1-s\downarrow0`$，$`t=\theta L\ge0`$，$`r=\theta/(1-\theta)`$。由[联合窗口式 (1)](Joint.md)，允许改变输出的边界为

```math
 W_n(\theta)=\Lambda(s)+\log(1-n^{-\theta})+O(h_\theta),
 \qquad h_\theta=\frac{\theta}{n^\theta-1},
```

端点取合并后的极限。和 (5) 相减，得

```math
 \boxed{\quad
 \Lambda_n(s)-W_n(\theta)
 =\log\frac{1-n^{-r}}{1-n^{-\theta}}
    + h_r\log B+O(h_\theta).
 \quad} \tag{11}
```

右边第一项在 $`\theta=0`$ 置零。两项主值都非负，而且在任意联合极限中，余项都比它们的和小一阶。具体地：

**第一层，$`t=O(1)`$。** 一致有

```math
 \Lambda_n(s)-W_n(\theta)
 =a(t)\frac{\log L}{L}+O_T(1/L).
```

即两个边界中的 $`\log L-\gamma+\log K(t)`$ 相同，第一次分开是在 $`\log L/L`$，而不是 $`1/L`$。这里也包括不收内部随机性费用的 $`\theta=0`$。

**第二层，$`t\to\infty`$。** 令

```math
 q=(r-\theta)L=\frac{\theta^2\log n}{1-\theta}.
```

这时 $`B\sim1/\theta`$，故由 (6) 和联合窗口，

```math
 \boxed{\qquad
 \Delta_n(s)\sim e^{-t-q},\qquad E_n(s)\sim e^{-t},\qquad
 \frac{\Delta_n(s)}{E_n(s)}\sim e^{-q}.
 \qquad} \tag{12}
```

仍在 $`t=\theta\log n\to\infty`$、$`\theta\to0`$ 下，当 $`\theta\sqrt{\log n}\to c\in[0,\infty)`$，两种缺口之比趋于 $`e^{-c^2}`$；若该乘积趋于无穷，比值趋零。这是只看 $`\theta\log n`$ 不能分辨的另一道界线。

当 $`q\to0`$ 时，(12) 的两个首项几乎抵消，还应直接使用 (11)：

```math
 \Lambda_n(s)-W_n(\theta)
 \ \sim\ e^{-t}\left[1-e^{-q}
             +\theta e^{-q}\log(1/\theta)\right]\qquad(t\to\infty). \tag{13}
```

确实，第一项的对数比是 $`\int_{e^{-t-q}}^{e^{-t}}(1-u)^{-1}du`$，一致等价于 $`e^{-t}(1-e^{-q})`$；第二项直接代入。余项 $`O(\theta e^{-t})`$ 在 $`q\le1`$ 时被第二项吸收，在 $`q\ge1`$ 时被第一项吸收。特别在 $`q\to0`$ 而 $`t\to\infty`$ 时，(13) 还等价于 $`\theta e^{-t}(t+\log(1/\theta))`$。

**为什么会分开？** 保留联合律的极值允许直接使用双钟，有限规模的损失只剩独立重尾权重样本均值在取对数时的差额。允许改输出的问题中，真正的最低单价方案还必须遵守同一张名单的确定最优性；[全名次分账](Spread.md)说明，知道到达次序后仍消不掉到达时间的波动。因此无限规模的锐界虽相同，不能把任一方的有限标号误差直接移给另一方。
