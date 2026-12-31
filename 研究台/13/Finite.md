# 有限标号离上包络多远？

[调和包络](Harmonic.md) · [预算同步增长](Window.md) · [名次变换](Rank.md) · [总论](README.md)

[上篇](Harmonic.md)允许标号越来越多，证明了分数价格 $`F=t`$ 时固定分配的熵 $`M`$ 可以逼近 $`\mathcal C(t)`$，但有限标号取不到。那么，多给标号到底有多大用？

记 $`\mathcal C_n(t)`$ 为**至多用 $`n`$ 个标号**、$`F=t`$ 时 $`M`$ 的上确界。记录可任意有限；合并名单相同的记录并不改变 $`F`$，也不改变 $`M`$：拆开后各自的选择可以看成合并后的随机分配，不能低于原来的确定最小值。下文取 $`n\ge2`$，$`0\le t\le\log n`$。

## 1. 有限规模定理

记 $`h_m=\sum_{i=1}^m 1/i`$，$`h_0=0`$。沿用上篇 $`Z(\lambda)`$、$`W_\lambda(j)=e^{-\lambda h_{j-1}}/Z(\lambda)`$。先给一个对所有 $`n`$ 有效的估计：对任何 $`\lambda\ge0`$，

```math
 \boxed{\quad\mathcal C_n(t)\le \lambda t+
 \log\sum_{j\ge1}e^{-\lambda h_{j-1}}(1-1/n)^{j-1}.\quad} \tag{1}
```

这里甚至允许 $`\lambda\le1`$，因为标号重复出现的影响不能省掉。

**固定 $`t>0`$。** 令 $`\lambda>1`$ 由 $`\sum_j W_\lambda(j)h_{j-1}=t`$ 决定，置 $`c_\lambda=e^{-\lambda\gamma}/Z(\lambda)`$。当 $`n\to\infty`$，

```math
 \boxed{\quad
 \mathcal C(t)-\mathcal C_n(t)=
 \begin{cases}
 \displaystyle\frac{\lambda}{2n}\mathbb E_{W_\lambda}(J-1)+o_t(n^{-1}),
                        &\lambda>2,\\[4pt]
 \displaystyle(c_2+o(1))\frac{\log n}{n},&\lambda=2,\\[4pt]
 \displaystyle\Theta_t(n^{1-\lambda}),&1<\lambda<2 .
 \end{cases}\quad} \tag{2}
```

第三行只断言有同阶的正上下界。临界价格为 $`\sum_j W_2(j)h_{j-1}`$，价格越高，$`\lambda`$ 越小。换形来自最优首达名次的**均值**何时变成无穷，而不是把调和代价截在第 $`n`$ 项。两者造成的误差并不等价。

## 2. 已经见过的标号不能第二次成为首达

按[调和篇](Harmonic.md)的最优 $`q`$ 抽取独立序列 $`U`$，记 $`D(U)`$ 为标号首次出现的位置集。固定 $`U`$，首达名次只能落在 $`D(U)`$ 内，故用该有限集合上的指数权重作相对熵比较，得到

```math
 M\le \lambda t+\mathbb E\log \sum_{j\in D(U)}e^{-\lambda h_{j-1}} .
```

右端将期望移进对数，并记 $`\rho=1-1/n`$。由于
$`\Pr(j\in D(U))=\sum_i q_i(1-q_i)^{j-1}`$，只须证明

```math
 \sum_i\sum_{j\ge1} q_i(1-q_i)^{j-1}e^{-\lambda h_{j-1}}
 \le \sum_{j\ge1}\rho^{j-1} e^{-\lambda h_{j-1}} . \tag{3}
```

这不要求逐项比较。前 $`l`$ 个位置的不同标号数的期望为
$`\sum_i[1-(1-q_i)^l]\le n(1-\rho^l)`$，由凹性即得。权重 $`e^{-\lambda h_{j-1}}`$ 非增，对前缀和作分部求和，便是 (3)。所以 (1) 成立。

对固定 $`t>0`$ 用 (2) 的 $`\lambda`$，下文简写 $`W=W_\lambda`$。于是

```math
 \mathcal C(t)-M\ge -\log\mathbb E_W[\rho^{J-1}]
 \ge\sum_{j\ge1}W(j)(1-\rho^{j-1}). \tag{4}
```

因 $`W(j)=c_\lambda j^{-\lambda}(1+O_\lambda(1/j))`$，当 $`1<\lambda<2`$ 时只看 $`j>n`$ 已得所需下界。当 $`\lambda=2`$ 时，$`j\le n`$ 上 $`1-\rho^{j-1}=(j-1)/n+O(j^2/n^2)`$，尾部质量 $`O(1/n)`$，所以右侧为 $`(c_2\log n+O(1))/n`$。

另有一条有用的必要条件。设 $`Q=\sum_iq_i^2`$。第二个位置上重复的概率就是 $`Q`$。于是直接用 (3) 左端与未删去任何位置的和比较得

```math
 \mathcal C(t)-M\ge W(2)Q . \tag{5}
```

只要想逼近上包络，最优 $`q`$ 就必须摊开，不能只加一批极罕见的标号。

## 3. 对均值有限的情形，连等待次序也要计价

当 $`\lambda>2`$ 时，(4) 只给出所需首项的 $`2/\lambda`$ 倍。为找回差额，改用连续时钟：对每个 $`q_i>0`$ 的标号设独立速率 $`q_i`$ 的指数钟，按响铃先后排成 $`\pi`$。记正质量标号数为 $`m`$，第 $`j`$ 声发生在 $`T_j`$。令

```math
 e_j(\pi)=\mathbb E[\log T_j\mid\pi]-\mathbb E\log V_1 ,
```

其中 $`V_1`$ 是单位指数变量。用 $`J'`$ 表示名单在这次序中第一次出现的名次。给定记录，$`T_{J'}`$ 是速率 $`q(A_c)`$ 的指数变量，故 $`\mathbb E e_{J'}(\pi)=t`$。这是因为记录独立于整组时钟，给定 $`\pi`$ 后 $`J'`$ 不再透露响铃时间。固定次序给出的仍是合法分配，于是

```math
 \mathcal C(t)-M\ge
 -\mathbb E_\pi\log\left[\sum_{j\le m}W(j)e^{-\lambda(e_j(\pi)-h_{j-1})}\right]. \tag{6}
```

令 $`Q_i=q_{\pi(1)}+\cdots+q_{\pi(i)}`$，$`Q_0=0`$。由指数分布的无记忆性，给定次序后各等待间隔为独立的单位指数 $`V_i`$ 除以相应的剩余总速率 $`1-Q_{i-1}`$。对 $`T_j/(V_1+\cdots+V_j)`$ 用对数凹性，利用 $`V_i/\sum_{r\le j} V_r`$ 的期望为 $`1/j`$，得

```math
 e_j(\pi)-h_{j-1}
 \ge \frac1j\sum_{i=1}^{j-1}-\log(1-Q_i)
 \ge R_j:=\frac1j\sum_{i=1}^{j-1}Q_i .
```

这里 $`\mathbb E\log(V_1+\cdots+V_j)-\mathbb E\log V_1=h_{j-1}`$，由密度 $`x^{j-1}e^{-x}/(j-1)!`$ 分部积分逐项相减即可。

给定前 $`i`$ 个标号，下一声选中的标号质量的条件均值为剩余质量平方和除以 $`1-Q_i`$，至少是 $`(1-Q_i)/(n-i)`$。归纳得 $`\mathbb E Q_i\ge i/n`$，故 $`\mathbb E R_j\ge(j-1)/(2n)`$。

考虑任意一列 $`n(\mathcal C(t)-M)`$ 有界的模型；没有这样的子列则所求下界自动成立。由 (5)，$`\max_iq_i\to0`$，从而 $`m\to\infty`$，每个固定 $`j`$ 的 $`R_j`$ 一致趋零。在 (6) 用 $`-\log z\ge1-z`$，对任一固定 $`l`$ 保留前 $`l`$ 个非负项，便得

```math
 \liminf n(\mathcal C(t)-M)
 \ge \liminf n\sum_{j\le l} W(j)\mathbb E(1-e^{-\lambda R_j})
 \ge \frac{\lambda}2\sum_{j\le l} W(j)(j-1).
```

令 $`l\to\infty`$。对逼近 $`\mathcal C_n(t)`$ 到 $`o(1/n)`$ 的模型使用此论证，就得到第一行所需的下界。

## 4. 构造：空名单不能扔掉

上界需要与 (2) 同阶甚至同常数。以下允许参数 $`\eta`$ 在 $`\lambda`$ 附近变化。记

```math
 t(\eta)=\mathbb E_{W_\eta}h_{J-1},\quad
 R(\eta,n)=\sum_{j>n}W_\eta(j),\quad
 v_\eta^{(n)}(j)=W_\eta(j)+R(\eta,n)/n\quad(1\le j\le n).
```

从[调和混合律](Harmonic.md) $`\nu_\eta`$ 取 $`s`$，让每个标号以概率 $`s`$ 独立入选。记选中数为 $`K_0`$。若全落空，就独立补一个均匀单标号。最终大小 $`K=\max(K_0,1)`$。记录只有这份最终名单，$`s`$ 不是额外要报告的内容。给定 $`K`$ 后名单均匀。

按优先次序读出的名次律恰为 $`v=v_\eta^{(n)}`$：补入的均匀标号正好接住 $`W_\eta`$ 右端被截去的全部质量。由对称模型的精确性，

```math
 F_n(\eta)=\mathbb E\log(n/K),\qquad M_n(\eta)=H(v).
```

并有下列两个独立的误差账：

```math
 \begin{aligned}
 0\le t(\eta)-\mathbb E_v h_{J-1}&=O_\lambda(R(\eta,n)),\\
 D(v\Vert W_\eta)&=O_\lambda(R(\eta,n)).
 \end{aligned} \tag{7}
```

这些界在 $`\eta`$ 的一个固定小邻域内一致。确实，$`W_\eta(j)\asymp_\lambda j^{-\eta}`$，故被截去的尾部质量为 $`\asymp_\lambda n^{1-\eta}`$，条件在尾部的 $`\log(J/n)`$ 均值有界。尾部的调和均值和前 $`n`$ 项均匀取名次的调和均值均为 $`\log n+O_\lambda(1)`$，前者更大。又 $`v(j)/W_\eta(j)=1+R/(nW_\eta(j))`$ 一致有界，由 $`\log(1+x)\le x`$ 即得第二式。

还需算实际价格与名次调和均值之间的差。条件在 $`K=k`$ 时，

```math
 \mathbb E[h_{J-1}\mid K=k]=h_n-h_k .
```

事实上，第 $`i`$ 个位置后仍无选中的概率只与前缀长度有关。用一次整次幂积分即可求和：

```math
 \begin{aligned}
 \mathbb E[h_{J-1}\mid k]
 &=\sum_{i=1}^{n-k}\frac1i\,\frac{\binom{n-i}k}{\binom nk}\\
 &=\int_0^1\sum_{i=1}^{n-k}\binom{n-k}{i}
          x^{i-1}(1-x)^{n-i}\,dx\\
 &=\int_0^1\frac{(1-x)^k-(1-x)^n}{x}\,dx=h_n-h_k .
 \end{aligned}
```

故置 $`a_k=h_k-\log k`$ 和

```math
 B_n(\eta)=F_n(\eta)-\mathbb E_v h_{J-1}
          =\mathbb E[a_K-a_n]\ge0 .\tag{8}
```

### 这笔差额的主项

由 $`a_k=\gamma+1/(2k)+O(k^{-2})`$（对 $`a_k-a_{k+1}`$ 展开并求尾和即可），即使 $`K_0=0`$ 也有

```math
 B_n(\eta)=
 \frac12\mathbb E\frac1{K_0+1}-\frac1{2n}
 +O\left(\mathbb E\frac1{(K_0+1)^2}\right). \tag{9}
```

这两项能直接从 $`W_\eta`$ 的截断矩估计。以下 $`J`$ 服从 $`W_\eta`$，$`R_i=\Pr(J>i)`$。条件于 $`s`$，对生成函数 $`(1-s+sx)^n`$ 作积分，得

```math
 \mathbb E\frac1{K_0+1}
 =\frac{\sum_{i=0}^{n} R_i}{n+1},\qquad
 \mathbb E\frac1{(K_0+1)(K_0+2)}
 =\frac{\sum_{i=0}^{n}(i+1)R_i}{(n+1)(n+2)} .
```

第二式是在被积函数上再乘 $`1-x`$。它的左边乘二就控制 (9) 的误差。由于
$`R_i=c_\eta i^{1-\eta}/(\eta-1)+O_\lambda(i^{-\eta})`$（$`i\ge1`$），就能同时控制两笔账。

## 5. 把横坐标准确调回原处

令 $`r_n`$ 依照 (2) 的三行分别为 $`1/n,(\log n)/n,n^{1-\lambda}`$。先限 $`|\eta-\lambda|\le(\log n)^{-2}`$。在这个邻域内，$`n^{\lambda-\eta}=1+o(1)`$，各项截断矩的主尺度都不变。由 (7)–(9)，

```math
 |F_n(\eta)-t(\eta)|=O_\lambda(r_n),\qquad
 B_n(\eta)=
 \begin{cases}
 (\mathbb E_{W_\lambda} J-1)/(2n)+o_\lambda(n^{-1}), &\lambda>2,\\
 (c_2/2+o(1))(\log n)/n, &\lambda=2,\\
 O_\lambda(n^{1-\lambda}), &1<\lambda<2.
 \end{cases}
```

具体地，$`\lambda>2`$ 时 $`\sum R_i`$ 一致可和，$`\sum_{i\le n}(i+1)R_i=o(n)`$；等于 2 时两和分别是 $`(c_2+o(1))\log n`$ 和 $`O(n)`$；小于 2 时只需第一和的 $`O(n^{2-\lambda})`$ 上界。

对每个固定 $`n`$，$`F_n(\eta)`$ 连续，因为有限二项概率只用到混合律的有限阶矩，即 $`W_\eta`$ 的尾概率。又 $`t'(\lambda)`$ 严格负。取足够大的固定 $`L`$，在 $`\lambda\pm Lr_n`$ 两端，$`F_n(\eta)-t`$ 异号。故存在 $`\eta_n=\lambda+O_\lambda(r_n)`$ 使 $`F_n(\eta_n)=t`$。

最后写 $`\eta=\eta_n`$。由 $`t=F_n(\eta)`$ 与 (8)，

```math
 \begin{aligned}
 \mathcal C(t)-M_n(\eta)
 &=\lambda B_n(\eta)+D(v_\eta^{(n)}\Vert W_\lambda),\\
 D(v_\eta^{(n)}\Vert W_\lambda)
 &=D(v_\eta^{(n)}\Vert W_\eta)
   +(\lambda-\eta)\mathbb E_v h_{J-1}+\log Z(\lambda)-\log Z(\eta)\\
 &= O_\lambda(R(\eta,n)+r_n^2).
 \end{aligned}
```

末行用了 $`(\log Z)'(\eta)=-t(\eta)`$，一次项因 (7) 抵消到所需精度。前两种情形相对熵都是 $`o(r_n)`$，第三种为 $`O(r_n)`$。结合前面的下界，(2) 得证。
