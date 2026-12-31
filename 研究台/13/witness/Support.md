# 有一份合格，和盲抽几乎总合格，要带的份数不同

[本篇总览](README.md) · [价格的定义](Price.md) · [真实图上的旋钮](Graph.md)

$`T(\varepsilon)`$ 是在输入出现前固定一份概率分布，使**每个**实偏置下抽中不合格标号的概率都不超过 $`\varepsilon`$，所需的最少支持数。允许任意不等权。支持若不够，下面的下界直接造出使它失效的输入。

**定理。** 固定 $`\eta>0`$。在 $`n`$ 点、最小度 $`\delta\ge\eta n`$ 的简单图上，允许全部边标号。对某个只依赖 $`\eta`$ 的常数 $`C_\eta`$，一致地有

```math
 \boxed{\qquad
 T(\varepsilon)=\Theta_\eta\!\left(
 \frac{n\log n}{\varepsilon\log(1+n\varepsilon)}\right),
 \qquad C_\eta/n\le\varepsilon\le1/2 .
 \qquad}
```

所以常数失败率只须线性份数。要把失败率压到充分大常数乘 $`1/n`$，则需要并只需要 $`n^2\log n`$ 阶的支持。这里没有说任意小的常数乘 $`1/n`$ 都能做到；[整数偏置下界](Graph.md)说明太小就无解。

## 1. 上界：一批标号同时服务全部偏置

[图上构造](Graph.md)给出一份随机标号，每个输入的失败率至多 $`c_\eta/n`$。独立取 $`t`$ 份，在这些份上等权抽样。对固定输入，失败份数超过 $`\varepsilon t`$ 的概率不超过

```math
 \left(\frac{e c_\eta}{n\varepsilon}\right)^{\varepsilon t}.
```

这是二项式指数矩界；也可对至少 $`\lceil\varepsilon t\rceil`$ 个失败号取并。取 $`C_\eta`$ 足够大，使 $`\log(n\varepsilon/(e c_\eta))\ge\tfrac12\log(1+n\varepsilon)`$。与[压缩后的偏置数](Graph.md) $`(n^4+1)^n`$ 相乘，选定理中量级的充分大倍数即小于 1。重复标号合并后支持数只会下降。

## 2. 下界：适用于任意有界整数分数，不用图结构

**引理。** 给任何在 $`[0,n^3]^n\cap\mathbb Z^n`$ 上、支持数为 $`t`$ 的分布 $`q`$。若对所有实偏置，$`w+y`$ 有任意同分点对的概率都不超过 $`\varepsilon`$，且 $`1/n\le\varepsilon\le1/2`$，则对绝对常数 $`c>0`$ 和充分大的 $`n`$，

```math
 t\ \ge\ c\,\frac{n\log n}{\varepsilon\log(1+n\varepsilon)} .
```

同分数向量可以归并，故引理也限制原标号数。特别之处在于每一份待选标号的各点分数是有界整数；[一般位置实平移](Price.md)不满足这个前提。

**思路。** 一半点先取随机偏置，作为锚点。对其余每个点，寻找能使它与锚点撞分的标号质量异常大的偏置。只找一个偏置不够：还须有很多可选值，才能避免不同点老是打中同一批标号。

### 第一步：先处理某一对点就能打中大量标号的情形

令 $`R=n^3,\ A=32,\ b=A\varepsilon/n`$。暂用 $`q'`$ 表示还没被打中的子概率，起初为 $`q`$。若剩余点中某一对 $`i,j`$、某个差值 $`d`$ 满足

```math
 q'\{y:y_i-y_j=d\}\ge b,
```

就固定 $`w_j-w_i=d`$，删去这两个点，并从 $`q'`$ 删去已打中的标号，不重新归一化。已定的点对互不相交，所有被删标号都必然失败。由假设至多能做 $`\varepsilon/b=n/A`$ 次。停止时剩余质量至少 $`1-\varepsilon\ge1/2`$，而对剩余任两点，任何单个差值的质量都不超过 $`b`$。

把剩余点分为锚点集 $`J`$ 和待调集 $`I`$，两边各至少 $`n/3`$ 点。各锚点 $`w_j`$ 独立均匀取自 $`1,\ldots,4R`$。对待调点 $`i`$ 考虑一段 $`2R`$ 个可选整数位置

```math
 \mathcal L=\{R+1,\ldots,3R\}.
```

以下反设 $`t\le c n\log n/[\varepsilon\log(1+n\varepsilon)]`$，常数 $`c`$ 最后取得充分小。

### 第二步：每个位置都有不太小的机会成为好位置

固定 $`i\in I,\ x\in\mathcal L`$。令

```math
 E_j=\{y:x+y_i=w_j+y_j\},\quad
 Z_j=q'(E_j),\quad S=\sum_{j\in J} Z_j,\quad
 U=q'\Big(\bigcup_{j\in J}E_j\Big).
```

随机性来自锚点。$`Z_j`$ 相互独立，$`0\le Z_j\le b`$。由于 $`x`$ 留出两边的余量，每个给定的 $`y`$ 恰有一个 $`w_j`$ 能命中它。因此

```math
 \mathbb E S\ge\frac{n}{24R},\qquad
 p_j:=\Pr(Z_j>0)\le t/(4R).
```

为了下界 $`\Pr(S\ge b)`$，只在证明中把每个 $`Z_j`$ 为正的概率改成 $`H p_j`$，其中 $`H=48A n\varepsilon`$，正值条件分布及独立性不变。反设保证 $`H p_j=O(\log n/n)<1`$。新律 $`Q`$ 下 $`\mathbb E_Q S\ge2b`$，且
$`\operatorname{Var}_Q S\le b\mathbb E_Q S`$。由 Cauchy–Schwarz，

```math
 Q(S\ge b)\ge
 \frac{(\mathbb E_Q S-b)^2}{\mathbb E_Q S^2}\ge\frac16 .
```

相对于原律 $`P`$ 的相对熵代价为

```math
 D(Q\Vert P)\le \sum_j H p_j\log H
 \le\frac{H\log H}{4n^2}\,t .
```

因为零值概率下降，二元相对熵的那一项非正。只保留事件 $`S\ge b`$，由二元相对熵下界
$`D(Q\Vert P)\ge Q(S\ge b)\log(1/P(S\ge b))-\log2`$，得到

```math
 P(S\ge b)\ge\exp[-6(\log2+D(Q\Vert P))].
```

在 $`n\varepsilon\ge1`$ 时，$`\log H/\log(1+n\varepsilon)`$ 一致有界。故可取绝对小常数 $`c`$ 使上式至少 $`3n^{-1/4}`$，对所有充分大的 $`n`$ 成立。

$`S`$ 还会重复计入同一标号。任一标号同时命中指定两锚点的概率为 $`(4R)^{-2}`$，故

```math
 \mathbb E(S-U)\le\binom n2/(4R)^2=O(n^{-4}).
```

用 $`b\ge A/n^2`$ 及 Markov 得 $`P(U\ge b/2)\ge2n^{-1/4}`$。称满足这个**不重复计重**条件的 $`x`$ 为好位置。

### 第三步：同一套锚点能给很多待调点留下很多好位置

令 $`Z(i)`$ 为 $`\mathcal L`$ 中好位置的比例。其均值至少 $`2n^{-1/4}`$。改变一个锚点，只会影响旧、新命中位置；每个标号各至多给一个，所以 $`Z(i)`$ 的变化至多 $`t/R`$。逐个揭示独立锚点，条件期望的相邻差绝对值至多 $`t/R`$，且这些差两两正交，因而

```math
 \operatorname{Var} Z(i)\le n(t/R)^2=O(\log^2 n/n).
```

于是 $`Z(i)<n^{-1/4}`$ 的概率为 $`o(1)`$。对 $`i`$ 求期望，无须假设不同待调点独立，即可固定一套锚点，使至少 $`n/4`$ 个待调点各有不少于 $`2R n^{-1/4}`$ 个好位置。

### 第四步：避免不同待调点重复打中相同标号

对上述待调点独立均匀抽取各自的好位置作偏置。固定一个标号 $`y`$，令 $`p_i(y)`$ 为它因点 $`i`$ 与某锚点相撞的概率。每个锚点只指定一个位置，故

```math
 p_i(y)\le\frac{n}{2R n^{-1/4}},\qquad
 \sum_i p_i(y)=O(n^{-3/4}).
```

给定 $`y`$ 和锚点，跨点命中事件独立。因此至少一次命中概率由前两项容斥下界为 $`(1-o(1))\sum_i p_i(y)`$，余量对 $`y`$ 一致。关于 $`q'`$ 求和，每个待调点只抽好位置，故平均打中的**不同**标号质量至少

```math
 (1-o(1))\frac n4\frac b2
   =(1-o(1))\frac A8\,\varepsilon>\varepsilon .
```

这已违背所有偏置下失败率至多 $`\varepsilon`$ 的假定，尚未算第一步删掉的质量。其他未用点的偏置任取即可。证毕。

## 3. 如果只算抽签分布的熵，能否靠许多极小权重省掉代价？

记 $`R(\varepsilon)`$ 为满足同一保底条件的概率分布 $`q`$ 的最小 $`H(q)`$。这是**未见偏置就盲抽一份标号**的熵，不是看见偏置后可以挑选时的 $`M_*`$。仍在上述稠密图上，令

```math
   D(\varepsilon)=\frac{n\log n}{\varepsilon\log(1+n\varepsilon)}.
```

有以下加性常数精度的换算，误差只依赖 $`\eta`$：

```math
 \boxed{\quad R(\varepsilon)=
 \begin{cases}
  \log D(\varepsilon)+O_\eta(1),
       & C_\eta/n\le\varepsilon\le1/\log n,\\
  (1-\varepsilon)(\log n+\log\log n)+O_\eta(1),
       & 1/\log n\le\varepsilon\le1/2 .
 \end{cases}\quad}
```

两式在分段处相容。特别地，失败率限为充分大的固定常数乘 $`1/n`$ 时，盲抽熵为 $`2\log n+\log\log n+O(1)`$。只把支持下界取对数本来推不出这个结论。

**小失败率。** 支持上界直接给熵上界。反向把可行的 $`q`$ 降序排列，令 $`k(u)`$ 为累计质量首次达到 $`u`$ 的位置，$`0<u\le1`$。截到此处并归一化，最坏失败率至多 $`\varepsilon/u`$。当 $`2\varepsilon\le u\le1`$ 时，应用第 2 节下界，得

```math
 k(u)\ge c D(\varepsilon/u)\ge c u^2 D(\varepsilon).
```

后一步用 $`\log(1+x/u)\le u^{-1}\log(1+x)`$。由 $`q_{k(u)}\le1/k(u)`$，

```math
 H(q)=\int_0^1-\log q_{k(u)}\,du\ge
 \int_{2\varepsilon}^1\log(cu^2D(\varepsilon))\,du
 \ge (1-2\varepsilon)\log D(\varepsilon)-O(1).
```

在这一段 $`\varepsilon\log D(\varepsilon)=O(1)`$，故与上界对齐。

**较大失败率。** 令 $`l=\lfloor(n-1)/2\rfloor`$，前 $`l`$ 项的质量为 $`a`$，接下来的 $`l`$ 项为 $`b`$。由[树上指定失败标号](Price.md)，$`a+b\le\varepsilon`$，否则能在同一次输入中击中超过预算的质量。第 $`l`$ 项后每项至多 $`1/l`$，第 $`2l`$ 项后每项至多 $`b/l\le(\varepsilon-a)/l`$。因此

```math
 H(q)\ge(1-a)\log l+(1-\varepsilon)\log\frac1{\varepsilon-a}
 \ge(1-\varepsilon)(\log l+\log\log l).
```

这里尾部仍有正质量，$`\varepsilon-a>0`$；末步令 $`z=(\varepsilon-a)\log l`$，用 $`z-(1-\varepsilon)\log z\ge0`$。

上界反而允许故意留一份重标号。令 $`\gamma=1/\log n`$，以概率 $`s=(1-\varepsilon)/(1-\gamma)`$ 使用失败率至多 $`\gamma`$、支持不超过 $`K_\eta n\log n`$ 的分布，其余时候固定抽任一份标号。最坏失败率至多 $`1-s+s\gamma=\varepsilon`$，熵至多 $`\log2+s\log(K_\eta n\log n)`$，即得所述上界。
