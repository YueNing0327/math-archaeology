# 要把单价边界逼近到给定精度，得准备多少个标号？

[完整锐边界](Frontier.md) · [全名次的必要代价](Spread.md) · [最低互信息的窗口](Window.md) · [总论](README.md)

同一族调和名单能逼近所有固定单价的锐界。但如果只关心**一项指定的单价**，还有快得多的办法。下文固定 $`0<s<1`$，内部随机性的单价为 $`\theta=1-s`$。令

```math
 E_n(s)=\Lambda(s)-\sup_{\#\text{标号}\le n}
                     [M-P(1-s)] .
```

则有

```math
 \boxed{\qquad E_n(s)\asymp_s n^{s-1}=n^{-\theta}.\qquad} \tag{1}
```

所以差距不超过 $`\eta`$ 所需的最少标号数为 $`\Theta_\theta(\eta^{-1/\theta})`$。下界对一切非对称系统都成立；上界用一种**只依赖单价、不依赖标号数**的名单大小律，截到 $`n`$ 再归一化。这里不把阶的相同说成常数也已相同。

[全名次篇](Spread.md)证明必要性。这一篇主攻构造。关键是挑一只时钟，使它的分位数恰好能读成真实名单的概率。

## 1. 第一次到达与最大分位数

设 $`A>0`$ 为待选随机变量，均值为 1。给每个标号一份独立权 $`A_i`$，再给它独立的单位指数钟 $`D_i`$。所有权与时钟都独立于记录。时刻 $`D_i/A_i`$ 的生存函数为

```math
 \phi(t)=\mathbb E e^{-tA}.
```

连续、严格下降，于是 $`U_i=\phi(D_i/A_i)`$ 独立均匀分布在 $`(0,1)`$。在给定非空名单 $`S`$ 中，第一次到达对应的是**最大**分位数 $`U=\max_{i\in S}U_i`$。

令

```math
 f(v)=\phi^{-1}(v)^{-s},\qquad
 C_s=\int_0^1 f(v)\,dv=\Gamma(1-s)\,\mathbb E A^s.
```

最后一步取 $`v=\phi(D/A)`$ 即得。用 $`p_i=A_i^s/\sum_l A_l^s`$ 作为试验标号律。因为给定权时最早时刻是速率 $`\sum_{i\in S}A_i`$ 的指数钟，取对数得到

```math
 \mathbb E[s\log\sum_{i\in S}A_i]
      =\mathbb E\log f(U)-s\gamma .
```

用[单价变分式](Soft.md)，对这份试价取平均，并以 Jensen 估计 $`\mathbb E\log\sum_i A_i^s`$，可知

```math
 P(1-s)\le\log n-\Lambda(s)-\mathbb E\log g(U),
 \qquad g=f/C_s .
 \tag{2}
```

以下只用对数可积的权；§2 的选择因 $`f(v)`$ 在零点呈一次、在 1 端呈 $`-s`$ 次幂，自动满足。

把名单大小的律记为 $`\alpha_k`$，条件于大小在 $`n`$ 个标号中均匀选取。按任一固定次序，最早名次的律记为 $`b`$。由[名次篇](Rank.md)，$`M=H(b)`$。若按 $`U_i`$ 从大到小排，次序是独立于顺序统计量的均匀置换，所以恰有

```math
 \mathbb E\log g(U)=\sum_j b_j \ell_j,\qquad
 \ell_j=\mathbb E\log g(U_{(j)}),
```

其中 $`U_{(j)}`$ 是从大到小的第 $`j`$ 个。于是

```math
 E_n(s)\le\Lambda(s)-[M-P(1-s)]
 \le\sum_{j:b_j>0} b_j\big[\log(n b_j)-\ell_j\big].
 \tag{3}
```

问题变成：能不能让最早名次正好长得像这只钟？

## 2. 反过来造钟

取

```math
 \phi(t)=1-\frac{t}{(1+t^s)^{1/s}},\qquad
 f(v)=(1-v)^{-s}-1,\qquad C_s=\frac{s}{1-s}.
 \tag{4}
```

这三个式子互相匹配。选择这个形状是为了兼得两种正性：$`\phi`$ 能由真正的随机权生成；$`f`$ 则只含正的幂级数系数。

**第一种正性。** 取[锐边界篇 §4](Frontier.md)的正变量 $`W`$，它满足 $`\mathbb E e^{-tW}=\exp[-\Gamma(1-s)t^s]`$。独立取 $`R`$ 有密度 $`r^{1/s}e^{-r}/\Gamma(1+1/s)`$，置

```math
 B=(R/\Gamma(1-s))^{1/s}W .
```

则 $`\mathbb E e^{-tB}=(1+t^s)^{-1-1/s}=-\phi'(t)`$，从零积分到无穷得 $`\mathbb E(1/B)=1`$。将 $`B`$ 的律乘以 $`1/B`$ 得 $`A`$ 的律，它的均值为 1，拉普拉斯变换正好是 $`\phi`$。

**第二种正性。** 写 $`(s)_r=s(s+1)\cdots(s+r-1)`$。令

```math
 g(v)=\sum_{k\ge2} k a_k v^{k-1},\qquad
 a_k=\frac{1-s}{s}\frac{(s)_{k-1}}{k!}.
```

积分知 $`\sum a_k=1`$；由 $`k a_k\asymp_s k^{s-1}`$（取乘积的对数，把 $`\log(1-(1-s)/j)`$ 与 $`-(1-s)/j`$ 作差即可），有

```math
 Z_n=\sum_{2\le k\le n} a_k=1-O_s(n^{s-1}).
```

用 $`\alpha_k=a_k/Z_n`$，$`2\le k\le n`$，就是承诺的名单模型。下文取 $`n\ge2`$。

## 3. 不放回名次只多付第一名量级的费用

$`f`$ 的系数非负，所以 $`z\mapsto\log g(e^z)`$ 在 $`z<0`$ 上凸，由 Hölder 不等式即得。第 $`j`$ 个顺序统计量有贝塔分布，且 $`\mathbb E\log U_{(j)}=h_{n-j}-h_n`$（也可将各个负对数看成单位指数钟，依到达次序把剩余速率的倒数相加）。用 Jensen 得

```math
 \ell_j\ge\log g(e^{h_{n-j}-h_n}).
```

特别地，$`\ell_1\ge s\log n-O_s(1)`$；若 $`j<n`$，调和数与对数积分比较给 $`\ell_j\ge\log g((n-j)/n)`$。

另一方面，由[不放回的最早名次公式](Rank.md)，

```math
 n b_j=Z_n^{-1}\sum_{k=2}^n
       k a_k \frac{\binom{n-j}{k-1}}{\binom{n-1}{k-1}}.
```

故 $`n b_1=O_s(n^s)`$，$`b_n=0`$。若 $`1<j<n`$，将组合数比逐因子比较，得到

```math
 n b_j\le Z_n^{-1} g\left(\frac{n-j}{n-1}\right)
       \ \ll_s\ n^s (j-1)^{-s}.
```

因此第一名的括号 $`\log(n b_1)-\ell_1`$ 至多为常数。其余位置用

```math
 \frac{d}{dv}\log g(v)=\frac{s}{(1-v)[1-(1-v)^s]}
                \le\frac1{v(1-v)} .
```

从 $`(n-j)/n`$ 积到 $`(n-j)/(n-1)`$，恰给

```math
 \log(n b_j)-\ell_j
 \le-\log Z_n+\log\frac{j}{j-1}.
```

回到 (3)，所有位置合计最多

```math
 O_s\left(
 b_1+1-Z_n+n^{s-1}\sum_{j\ge2}(j-1)^{-1-s}
 \right)=O_s(n^{s-1}).
```

配合[必要性](Spread.md)得 (1)。

这里没有让每张名单内都均匀输出。**对称的是记录分布，不必对称的是试验标号律。** 试价过程中抽取一组权只为了证明存在足够便宜的分配，并不把这组权的生成费用计入内部随机性。由 (2) 的平均上界，总有一组权固定下来即可使用。
