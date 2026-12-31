# 有限个标号，第一只钟就会留下缺口

[完整锐边界](Frontier.md) · [单价变分式](Soft.md) · [公共时钟](../12/Race.md)

[锐边界](Frontier.md)给出了允许名单系统无限增长时的准确上确界。只有 $`n`$ 个标号时，要扣下多少？有一笔损失与名单是否对称无关：在达到最低单价的方案中，胜负只看**次序**，而要把时钟不等式用满，还得看**时间**。

## 1. 第一名与其后的每一名

固定 $`0<s<1`$，即内部随机性的单价为 $`1-s`$。所有对数为自然对数。对一个至多有 $`n`$ 个标号的有限名单系统，记

```math
 L=\Lambda(s)-[M-P(1-s)],\qquad
 L_n(s)=\inf_{\text{至多 }n\text{ 个标号}}L,\qquad
 \Lambda(s)=\log\Gamma(1-s)-s\gamma.
```

这里 $`M`$ 是最低确定输出熵，$`P(1-s)`$ 是 $`H(X)-sH(X\mid C)`$ 的最低值。取任一最优随机方案的输出边际 $`p`$，只用其正质量支撑，大小为 $`m`$。有

```math
 \boxed{\quad
 L\ \ge\ -\log\!\left(1-(1-e^{-\Lambda(s)})\|p\|_{1/s}\right)
 \ \ge\ (1-e^{-\Lambda(s)})\,n^{s-1} .
 \quad} \tag{1}
```

下文把第一名换成所有名次，得到更强的系数，并证明了一条不能从范数比较看出的限制：近乎用满时钟不等式的最优方案，不能把趋于一的输出质量集中在一个固定倍数的概率带里。

记 $`h_j=\sum_{i\le j}1/i`$，$`h_0=0`$。定义

```math
 c_j=\frac{\Gamma(j-s)/\Gamma(j)-e^{s(\gamma-h_{j-1})}}
             {\Gamma(1-s)},\qquad C_s=\sum_{j\ge1}c_j .
```

本篇的 $`C_s`$ 只指这笔全名次损失，与[构造篇](Precision.md)的积分常数不同。各项为正，$`c_1=1-e^{-\Lambda(s)}`$。给标号独立运行速率为 $`p_x^{1/s}`$ 的指数钟，按到达顺序记为 $`\Pi`$，第 $`j`$ 名到达前还在运行的总速率为

```math
 S_j=\sum_{i=j}^m p_{\Pi_i}^{1/s}.
```

则有不要求交换对称性的**全名次下界**

```math
 \boxed{\qquad
 L\ \ge\ -\log\!\left(1-\sum_{j=1}^m c_j\,\mathbb E S_j^s\right).
 \qquad} \tag{2}
```

其中 $`S_1^s=\|p\|_{1/s}`$。即使丢掉后面的项，仅靠第一名就能得到 (1)。这不是对时钟边际的估计，而是利用了在次序已经给定以后还剩下的时间波动。

## 2. 一份保留全部时间损失的分账

设 $`r_c`$ 是最优条件律。由[单价变分式](Soft.md)，在每张名单上

```math
 r_c(x)=\frac{p_x^{1/s}}{\sum_{y\in A_c}p_y^{1/s}},\qquad x\in A_c.
```

给每个正质量标号一只独立单位指数钟 $`E_x`$，变为 $`Z_x=E_x/p_x^{1/s}`$。在名单上取最小的 $`Z_x`$，等于取最小的 $`E_x/r_c(x)`$，确实复现了方案。给定全局次序 $`\Pi=\pi`$，记 $`q_{\pi,j}`$ 为输出第 $`j`$ 名的概率。它只依赖次序，知道具体的各个到达时间不会再改变它。给定次序后，各次等待相互独立，且

```math
 Z_{\pi_j}=\sum_{i\le j}\frac{D_i}{S_i},
 \qquad D_i\ \text{独立同服从单位指数律}.
```

这是因为每次最小钟的等待时间独立于胜出者，其余各钟重启后速率不变。

写 $`P_0`$ 为真实的 $`(E,X)`$ 联合律，$`Q_s`$ 为[锐边界式 (4)](Frontier.md)的倾斜律。关于时钟原律乘标号计数测度，两份密度在 $`x=\pi_j`$ 处分别为

```math
 q_{\pi,j},\qquad
 p_x E_x^{-s}/\Gamma(1-s)=Z_{\pi_j}^{-s}/\Gamma(1-s).
```

令

```math
 a_{\pi,j}=\frac{\exp(-s\mathbb E[\log Z_{\pi_j}\mid\Pi=\pi])}
                   {\Gamma(1-s)},\qquad A_\pi=\sum_j a_{\pi,j}.
```

逐项取条件期望，得到

```math
 \begin{aligned}
 L
 &=H(X\mid E)-M+D(P_0\Vert Q_s)\\
 &=H(X\mid E)-M
   +\mathbb E D(q_\Pi\Vert a_\Pi/A_\Pi)-\mathbb E\log A_\Pi\\
 &\ge -\log\mathbb E A_\Pi .
 \end{aligned} \tag{3}
```

这里 $`A_\pi`$ 不一定逐点小于一；起作用的是平均。由于倾斜律为概率，

```math
 1-\mathbb E A_\Pi
 =\frac1{\Gamma(1-s)}\sum_j
 \mathbb E\left[\mathbb E[Z_{\Pi_j}^{-s}\mid\Pi]
      -\exp(-s\,\mathbb E[\log Z_{\Pi_j}\mid\Pi])\right].
```

固定次序，把 $`D_1,\ldots,D_j`$ 换成总和 $`T`$ 与比例 $`U_i=D_i/T`$。独立指数密度作变量替换后正比于 $`e^{-T}T^{j-1}`$ 乘单纯形上的均匀测度，所以 $`T`$ 服从形状 $`j`$、速率一的 Gamma 律，并与 $`V=\sum_{i\le j}U_i/S_i`$ 独立。于是 $`Z_{\pi_j}=TV`$，且 $`V\le1/S_j`$。这项算术与几何平均之差至少为

```math
 \big(\mathbb E T^{-s}-e^{-s\mathbb E\log T}\big)\mathbb E V^{-s}
 \ \ge\ \Gamma(1-s)c_j S_j^s .
```

其中 $`\mathbb E\log T=h_{j-1}-\gamma`$ 由 Gamma 递推式取对数导数得到。严格 Jensen 给出 $`c_j>0`$；由 Stirling 公式及调和数展开，
$`c_j\sim s^2 j^{-1-s}/(2\Gamma(1-s))`$，故 $`C_s`$ 有限。代入 (3) 即得 (2)，并由幂平均得 (1)。

## 3. 先不问标号总数，观察每个概率带

令 $`R=r_C(X)`$ 为已选标号在本记录中的抽中概率。沿任意 $`L\to0`$ 的最优方案序列，由[锐边界式 (7)](Frontier.md)，对每个连续函数 $`f`$，

```math
 \sum_x p_x\left|\mathbb E[f(R)\mid X=x]-\int f\,d\nu_s\right|\to0,
 \qquad \nu_s=\mathrm{Beta}(1-s,s).
```

故即使标号集合随系统而变，限制到该集合的误差也一致趋零。以下还会用到只有一个跳点的有界分段连续函数；用连续函数上下夹逼，因 $`\nu_s`$ 在跳点没有原子，结论仍成立。

记 $`F(z)=\Pr(p_X\le z)`$。取任意固定 $`0<\kappa<1`$，置

```math
 b=\kappa^{1/s},\qquad t=\frac1{1+b},\qquad
 \lambda_s(\kappa)=\frac{\int_0^b u^s/(1+u)\,du}
                           {\int_0^b u^{-s}/(1+u)\,du}.
```

在上述序列上，**一致于全部 $`z>0`$**，

```math
 \boxed{\qquad F(\kappa z)\ge \lambda_s(\kappa)F(z)-o(1).\qquad} \tag{4}
```

确实，一张名单最多有一枚标号 $`x`$ 满足 $`r_c(x)\ge t>1/2`$。若又有 $`p_x\le z`$，其余所有正质量标号 $`y`$ 都满足

```math
 r_c(y)\le1-t,\qquad
 p_y=p_x\big(r_c(y)/r_c(x)\big)^s\le\kappa z.
```

把同一张名单内其余标号的概率全加起来，恰为 $`1-r_c(x)`$。所以对任一有限系统的最优方案已经有

```math
 \Pr(p_X\le\kappa z,\ R\le1-t)
 \ \ge\ \mathbb E\left[\mathbf1_{\{p_X\le z,\ R\ge t\}}
                                   \frac{1-R}{R}\right].
```

代入分组极限，左端主项是 $`F(\kappa z)\nu_s([0,1-t])`$，右端主项是
$`F(z)\int_t^1(1-r)/r\,d\nu_s(r)`$。两侧分别令 $`u=r/(1-r)`$ 与 $`u=(1-r)/r`$，便得 (4)。

因而任意概率带 $`(\kappa z,z]`$ 内至多放得下 $`1-\lambda_s(\kappa)+o(1)`$ 的输出质量。即使把带宽选得很大但固定，仍有一笔不能忽略的质量。这里

```math
 \lambda_s(\kappa)\sim\frac{1-s}{1+s}\kappa^2\qquad(\kappa\downarrow0).
```

这不是说任意两条固定分位线都要越离越远。极限次序也是先固定倍数，再让系统趋优。

## 4. 速率不能太齐：一条凸序限制

全名次系数必须严格增加，而且增加到下面这个界时，整个标号谱只有一种可能。

```math
 \boxed{\quad\liminf_{n\to\infty} n^{1-s} L_n(s)
      \ \ge\ 2\left(\frac{s}{1+s}\right)^s C_s .\quad} \tag{5}
```

若沿某列系统 $`n^{1-s}L`$ 趋于右端，则把 $`p`$ 补零到 $`n`$ 项，**在标号中等概率取一个**，它的 $`np_x`$ 必依分布趋于 $`[0,2]`$ 上的均匀律。这里不是按 $`p`$ 抽取。下文只证必要性，不假设这样的系统存在。

只须考虑 $`n^{1-s}L`$ 有界的序列。把速率按统一单位改写，定义

```math
 a_x=(np_x)^{1/s},\qquad \mu_n=\frac1n\sum_{x=1}^n\delta_{a_x}.
```

由 (1)，$`\int a\,d\mu_n=(n^{1-s}S_1^s)^{1/s}`$ 有界。沿子列设 $`\mu_n`$ 弱收敛到 $`\mu`$。由 $`s<1`$，$`s`$ 次矩一致可积，故

```math
 \int a^s\,d\mu=1,\qquad b=\int a\,d\mu<\infty .
```

若 $`A`$ 服从 $`\mu`$，取 $`c=(1+s)b/s`$。我们将证明

```math
 \boxed{\qquad \mathbb E(x-A)_+\ \ge\ \mathbb E(x-A_0)_+
       \quad(x>0),\qquad A_0=c\,U^{1/s},\quad U\sim\mathrm{Unif}[0,1].\qquad}\tag{6}
```

二者有相同均值。这就是凸序：在平均速率固定时，极限律至少要像 $`A_0`$ 那样分散。

### 同一张名单上，先把每个标号都算一次

按原方案选中 $`X`$，则 $`(a_X,R)`$ 的联合律趋于 $`a^s\mu(da)\,\nu_s(dr)`$。这是因为按 $`p`$ 选取给 $`\mu_n`$ 乘上权 $`a^s`$，而 §3 中的分组收敛允许再乘任意一致有界的标号函数。先用乘积测试函数，再在紧集上一致逼近即可。

在同一张名单上，$`a_X/R`$ 等于该名单上全部速率之和，记为 $`V`$。若名单内正质量标号数为 $`k`$，则 $`1/R-2`$ 的行均值恰是 $`k-2`$。因极限中 $`R`$ 在 1 处没有原子，单标号例外消失。但不能就此对 $`1/R`$ 直接换极限。

取 $`0<\eta<1/2`$，改用 $`\min(1/R,1/\eta)-2`$。其行均值是 $`\sum_i\min(1,r_c(i)/\eta)-2`$。若最大概率不超过 $`1-\eta`$，则该值非负：没有截断时显然，有截断时最大项贡献 1，其余至少再贡献 1。例外行的总概率至多是 $`\Pr(R>1-\eta)/(1-\eta)`$，且行均值不低于 $`-1`$。乘任意非负紧支撑连续函数 $`f(V)`$，先取系统极限，再令 $`\eta\downarrow0`$，由单调收敛得

```math
 \int_{a>0}a^s\,\mu(da)
 \int_0^1(1/r-2)f(a/r)\,\nu_s(dr)\ \ge\ 0.
```

把 $`r`$ 换成 $`a/u`$，约去正的贝塔归一常数，上式变为

```math
 \int_0^\infty \frac{f(u)}{u}
 \int_{(0,u)}(u-2a)(u-a)^{s-1}\mu(da)\,du\ge0 .
```

取 $`f(u)=u\psi(u)`$，其中 $`\psi`$ 是正半轴上任意非负紧支撑连续函数。若 $`\mu`$ 在零处有质量，补入的项非负。故

```math
 K(u):=\int_{[0,u)}(u-2a)(u-a)^{s-1}\mu(da)\ \ge\ 0
                           \quad\text{对几乎处处 }u>0.\tag{7}
```

核在任意有界 $`u`$ 区间上绝对可积，故上面的换元与按测试函数判号不需要密度假设。

### 把不等式再积一次，分数幂全部消掉

对 $`0<u<x`$，把 (7) 乘 $`(x-u)^{-s}`$ 后积分。固定 $`a<x`$，代入 $`u=a+(x-a)t`$，得到

```math
 \int_a^x (x-u)^{-s}(u-2a)(u-a)^{s-1}du
 =\mathrm B(s,1-s)\,[sx-(1+s)a].
```

绝对值积分也不超过 $`x\,\mathrm B(s,1-s)`$，可以交换积分。令 $`D(x)=\mathbb E(x-A)_+`$，于是

```math
 (1+s)D(x)-xD'(x)\ge0\qquad\text{几乎处处}.
```

因 $`D`$ 局部绝对连续，$`D(x)/x^{1+s}`$ 非增。对 $`x\ge c`$ 用 $`D(x)\ge x-b`$，对 $`x<c`$ 用 $`D(x)\ge(x/c)^{1+s}(c-b)`$。两段恰好都是 $`\mathbb E(x-A_0)_+`$，证得 (6)。

## 5. 为什么连后面的名次也必须付这笔钱？

由 (6)，

```math
 1=\mathbb E A^s\le\mathbb E A_0^s=c^s/2,\qquad
 b^s\ge 2\left(\frac{s}{1+s}\right)^s>1. \tag{8}
```

确实，把 $`\mathbb E\min(A,x)=x-D(x)`$ 乘 $`s(1-s)x^{s-2}`$ 后在正半轴积分，即为 $`\mathbb E A^s`$。因此第一处取等必有两条连续曲线完全相同，分布也相同。最后的严格不等号来自 $`A_0`$ 不是常数和严格凹性。

由 (1)，$`\max_x p_x\le S_1^s=O(n^{s-1})`$，故支撑大小趋于无穷。对每个固定 $`j`$ 和任意次序，删去前 $`j-1`$ 个标号后，余下速率的平均仍满足

```math
 (n^{1-s}S_j^s)^{1/s}
 \ \ge\ \int\min(a,H)\,d\mu_n-\frac{(j-1)H}{n}
```

对任意固定 $`H>0`$ 成立。先取下极限，再令 $`H`$ 趋于无穷，得下界 $`b`$。这一截断特意允许少量极大的速率，未假定一阶矩一致可积。对 (2) 先取任意固定前段再令前段增长，得到沿上述子列

```math
 \liminf n^{1-s}L\ \ge\ b^s C_s .
```

代入 (8)，对每个 $`n`$ 取误差 $`o(n^{s-1})`$ 的方案，便得 (5)。若达到 (5) 的下界，任意收敛子列都必须在 (8) 取等，故 $`a^s`$ 的极限律必为 $`c^s U=2U`$。此时还有 $`\int a\,d\mu_n\to b`$：否则取一阶矩严格偏大的子列，(2) 的第一名因 $`c_1>0`$ 已会多收一笔，而其余任何固定前段的下界不变。

这条系数是一般非对称类的必要下界。它对凸序限制 (6) 已经精确，但从一个可能的标号谱反造全部名单，还需要保证同一张名单上的概率彼此兼容，并使 (3) 中其他各笔损失足够小。不能仅凭凸序反推这个系数可达。
