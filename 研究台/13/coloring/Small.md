# 小图熵：补一层极罕见的子集，才能超过首项模型

[回到图染色主文](README.md) · [有限图回收](Bridge.md)

设 $`F`$ 是图熵，$`\Gamma(F)`$ 是所有有限带顶点概率的图中、图熵恰为 $`F`$ 时最小染色熵的上确界。全篇取自然对数。记

```math
 c=\log2,\qquad r=\frac F{2c},\qquad
 h(r)=-r\log r-(1-r)\log(1-r),\qquad H_*(F)=h(r)+F .
```

一个直观的极端模型是：绝大多数情形都能用第一色，少数情形来自入选率 $`1/2`$ 的伯努利子集。它给出 $`H_*(F)`$。**这个模型精确到任意固定幂次，但并不是最优的。**

**定理。** 令 $`F\downarrow0`$，

```math
 A=\log\frac{1-r}{r},\qquad \lambda=H_*'(F)=1+\frac{A}{2c}.
```

这里的 $`\lambda`$ 是小图熵模型的斜率，不是主文的名单乘子。充分小时 $`\Delta(F)=\Gamma(F)-H_*(F)>0`$，并且

```math
 \boxed{\displaystyle
 \log\frac1{\Delta(F)}
 =\lambda\,[\,\log\lambda+2\log\log\lambda+1-\log(2c)+o(1)\,].
 } \tag{1}
```

特别地 $`\Delta=o(F^q)`$ 对每个固定 $`q>0`$ 都成立。最坏图染色熵的第一项为 $`F\log(1/F)/(2\log2)`$，而不是名单问题的 $`F\log(1/F)`$。后者也可直接从调和能量的前两档 $`0,1`$ 与下一档 $`3/2`$ 读出：$`Z(s)=1+e^{-s}+O(e^{-3s/2})`$，$`-Z'(s)=e^{-s}+O(e^{-3s/2})`$，令 $`s\to\infty`$ 即得。尾项估计可固定抽出 $`e^{-2H_{j-1}}`$ 后用余下的指数衰减。

## 1. 两个准备

**基准分布。** 令 $`g_p(j)=p(1-p)^{j-1}`$，$`j=1,2,\ldots`$。由[主文第三节](README.md)，每个支撑在 $`(0,1/2]\cup\{1\}`$ 的分布 $`\mu`$ 都给出

```math
 \Gamma\left(\int-\log p\,d\mu\right)\ge H\left(\int g_p\,d\mu\right)
```

（积分有限）。尤其以 $`F/c`$ 的概率取 $`1/2`$，其余取 1，就有颜色律

```math
 Q_F(1)=1-r,\qquad Q_F(j+1)=r2^{-j}\quad(j\ge1).
```

其熵是 $`H_*(F)`$。这个下界是有限图的上确界结果，不要求某个有限图本身就产生无穷多色。

**截断的几何等待。** 记 $`J\sim g_p`$，$`0<p<1`$。对 $`B>0`$ 令

```math
 f(u)=\frac{1-e^{-u}}u,\qquad
 \left|\mathbb E\min(cJ,B)-B f(pB/c)\right|\le2c.
 \tag{2}
```

取均值 1 的指数变量 $`E`$，则 $`\lceil E/[-\log(1-p)]\rceil`$ 具有 $`J`$ 的分布。因 $`p\le-\log(1-p)\le p/(1-p)`$，此整数与 $`E/p`$ 之差绝对值至多 $`1+E`$。截断后取期望即得 (2)。

下面固定任意 $`\varepsilon>0`$，置

```math
 s_0=\log\lambda+2\log\log\lambda+1-2c-\log(2c),\qquad
 B_{\pm}=\lambda(s_0\pm\varepsilon).
```

我们证明对充分小的 $`F`$，

```math
 \frac{\varepsilon\lambda}{2}e^{-A-B_+}
 \ \le\ \Delta(F)\ \le\ Z(2)e^{-A-B_-}.
 \tag{3}
```

由于 $`A=2c(\lambda-1)`$，两边取对数后让 $`\varepsilon\downarrow0`$ 就是 (1)。

## 2. 上界：只改第一次试色，余下的价格在远处截断

令 $`B=B_-`$。对颜色编号赋价格

```math
 d_1=0,\qquad d_{j+1}=A+\min(cj,\ B+2H_{j-1})\quad(j\ge1).
```

则

```math
 \sum_i e^{-d_i}\le 1+e^{-A}(1+e^{-B}Z(2)).
```

若可给任意图安排一次随机合法染色，使平均价格不超过 $`\lambda F`$，用归一化的 $`e^{-d_i}`$ 作参考律就得

```math
 M_G\le\lambda F+\log(1+e^{-A})+e^{-A-B}Z(2)
     =H_*(F)+e^{-A-B}Z(2).
```

最后用了 $`\lambda F+\log(1+e^{-A})=h(r)+F`$。以下逐个最优分数覆盖概率 $`p`$ 证明平均价格不超过 $`\lambda\ell(p)`$，其中 $`\ell(p)=-\log p`$。

第一轮取[合法阈值试色](Bridge.md)，其阈值 $`\tau`$ 随机选择；以后各轮用新抽取的普通独立集。规定

```math
 G(t)=\Pr(\tau<t)=
 \frac{\lambda[-\log(1-t)]}{t(A+c/(1-t))}
 \quad(0<t\le1/2).
```

这是有效分布。$`G(1/2)=1`$，左端极限放作 0 处原子。$`[-\log(1-t)]/t=\int_0^1(1-vt)^{-1}dv`$ 的导数至少 $`1/2`$，函数值至多 2；分母中 $`A+c/(1-t)`$ 的对数导数至多 $`4c/A`$。故充分大 $`A`$ 时 $`G`$ 递增。首轮未命中率为

```math
 R(p)=
 \begin{cases}
 1-pG(p),&0<p\le1/2,\\
 (1-p)G(1-p),&1/2<p<1,\\
 0,&p=1 .
 \end{cases}
```

其余轮的等待服从 $`g_p`$。若暂不截断，平均价格即 $`R(p)(A+c/p)`$。

- $`p\ge1/2`$ 时，按构造这个价格恰为 $`\lambda\ell(p)`$。
- $`1/8\le p\le1/2`$ 时，令 $`U(p)=\lambda\ell(p)/(A+c/p)`$。所需不等式就是 $`U(p)+U(1-p)\ge1`$。在 $`[1/8,7/8]`$ 上，$`U`$ 连同前两阶导数一致趋向 $`\ell/(2c)`$，故充分大 $`\lambda`$ 时严格凸，又 $`U(1/2)=1/2`$。
- $`\lambda^{-1/2}\le p<1/8`$ 时，$`A+c/p\le 2c\lambda+c\sqrt\lambda<3c\lambda\le\lambda\ell(p)`$。

**最小概率段。** 现在 $`p<\lambda^{-1/2}`$。用 (2)、$`R(p)\le1`$ 和 $`\mathbb E_{g_p}H_{J-1}=\ell(p)`$，平均价格至多

```math
 A+2c+B f(pB/c)+2\ell(p).
```

写 $`s=B/\lambda=s_0-\varepsilon`$，$`z=p\lambda s^2/(2c)`$。目标价减去上述上界，再除以 $`\lambda`$，为

```math
 \begin{aligned}
 &(1-2/\lambda)\,[\,\log\lambda+2\log s-\log(2c)\,]-2c-s\\
 &\hspace{1cm}{}+s[1-f(2z/s)]-(1-2/\lambda)\log z .
 \end{aligned}
 \tag{4}
```

第一行趋于 $`-1+\varepsilon`$。第二行在允许范围 $`0<z<\sqrt\lambda\,s^2/(2c)`$ 上的下极限至少为 1。证明如下：沿任何可能趋近下确界的序列取子列。若 $`z`$ 趋向有限正数，因 $`1-f(u)\sim u/2`$，极限为 $`z-\log z\ge1`$；若 $`z\to0`$ 则趋于正无穷。若 $`z\to\infty`$，再令 $`z/s`$ 沿子列有广义极限。极限为零时第一项等价于 $`z`$，为有限正数时第一项与 $`s`$ 同阶而 $`\log z=O(\log s)`$，为正无穷时第一项等价于 $`s`$ 且 $`\log z\le(1/2+o(1))s`$。三种情形都趋于正无穷。

因此 (4) 最终一致为正。平均价格界成立，证明了 (3) 的右半边。

## 3. 下界：只额外掺入一种极低入选率

改取 $`B=B_+`$，$`s=B/\lambda=s_0+\varepsilon`$，

```math
 p=\frac{2c}{\lambda s^2},\qquad \delta=e^{-A-B}.
```

在第 1 节的基准混合中，把 $`p`$ 的概率设为 $`\delta`$，把 $`1/2`$ 的概率改为 $`(F-\delta\ell(p))/c`$，余量给 1。三者均非负，因为 $`\delta`$ 比 $`F`$ 的每个正幂都小。平均信息量仍**恰好**为 $`F`$。对应的首次命中律为

```math
 Q=(1-\delta)Q_{F'}+\delta g_p,\qquad F'=\frac{F-\delta\ell(p)}{1-\delta}.
```

上面的有限图回收保证 $`\Gamma(F)\ge H(Q)`$。

将熵按这两个分量拆开，第一部分的交叉熵至少是自身的熵，得

```math
 H(Q)\ge (1-\delta)H_*(F')+
              \delta\,\mathbb E_{g_p}[-\log Q(J)] .
```

由 $`H_*'(F)=\lambda`$ 与 $`H_*''(F)=O(1/F)`$，

```math
 (1-\delta)H_*(F')
 =H_*(F)-\delta\,\lambda\ell(p)+O(\delta).
```

这里 $`F'/F\to1`$，二次误差是 $`O(\delta^2\ell(p)^2/F)=o(\delta)`$，且 $`\lambda F-H_*(F)=\log(1-r)`$。

当 $`j\ge1`$ 时，$`F'<F`$ 给出

```math
 Q(j+1)\le r2^{-j}+\delta\le e^{-A-cj}+e^{-A-B},
```

故 $`-\log Q(j+1)\ge A+\min(cj,B)-\log2`$。由于 $`g_p`$ 在第一次失败后重新服从同一几何等待，(2) 给出

```math
 \begin{aligned}
 \mathbb E_{g_p}[-\log Q(J)]
 &\ge (1-p)\big[A+Bf(2/s)-2c-\log2\big]\\
 &= A+B-\lambda+o(\lambda).
 \end{aligned}
```

最后用了 $`f(2/s)=1-1/s+O(s^{-2})`$，以及 $`p(A+B)=o(\lambda)`$。于是

```math
 H(Q)-H_*(F)\ge
 \delta\lambda\,[\,2c+s-1-\ell(p)+o(1)\,]
 =\delta\lambda[\,\varepsilon+o(1)\,],
```

其中 $`\ell(p)=\log\lambda+2\log s-\log(2c)`$。这就证明 (3) 的左半边。

**为什么要保留这个小量？** 只用一半入选率和孤立顶点就能读出全部固定阶的幂次展开。但要回答那张简单图族是否已经给出了精确上包络，答案是否定的；第三种入选率把它严格抬高了。(1) 量出最先能看见这种差距的尺度。
