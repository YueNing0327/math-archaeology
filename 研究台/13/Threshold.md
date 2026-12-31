# 只知道首猜率：相邻两层何时仍然最优？

[有限标号的名次定理](Rank.md) · [不限制标号数的极限](Limit.md)

给定首猜率，随机输出的熵至少比最省的合法固定分配高多少？不限制输出标号数时，熵差的下确界由相邻两层给出。固定标号数后，这条规则会失效。首猜率超过一半时，要判断所有更高层能否改进答案，**只需检验第三层**。

## 1. 问题与单阈值定理

共有 $`n`$ 个输出标号。将每条记录的条件概率降序排列为 $`r_1,\ldots,r_n`$，补 $`r_{n+1}=0`$。定义层权及首猜率

```math
a_k=k\,\mathbb E(r_k-r_{k+1}),\qquad
s=\mathbb E r_1=\sum_{k=1}^n\frac{a_k}{k}.
```

层权非负且和为一。第 $`k`$ 层对应在 $`k`$ 个标号中均匀选一个。由[名次定理](Rank.md)，给定层权时的最小熵差为

```math
\delta_n(a)=\log n-H(b),\qquad
b_j=\sum_{k=1}^n a_k\frac{\binom{n-j}{k-1}}{\binom nk},
\qquad 1\le j\le n .
```

这里 $`b_j`$ 是均匀随机排列中，所选子集的最早名次为 $`j`$ 的概率。对数均为自然底，组合数在下标大于上标时为零。记录空间及其分布允许自选，所以任一层权都能由各层的均匀子集实现。

现在只固定 $`s\in[1/n,1]`$，在相应层权中最小化 $`\delta_n`$。所谓**相邻方案**，是取 $`m=\lfloor1/s\rfloor`$，在第 $`m,m+1`$ 层之间按首猜率作线性插值：

```math
a_m=m((m+1)s-1),\qquad a_{m+1}=1-a_m.
```

若 $`s=1/m`$，只用第 $`m`$ 层，不需要第 $`m+1`$ 层。

**单阈值定理。** 当 $`n\ge3`$，存在唯一阈值 $`s_n`$，使相邻方案最优当且仅当

```math
\boxed{\qquad s=1/n\quad\text{或}\quad s_n\le s\le1.\qquad} \tag{1}
```

具体地，对 $`z>0`$ 记

```math
\begin{aligned}
W_j(z)&=j\log\frac{j+z}{j-1+z},\qquad
\Delta W_j=W_{j+1}-W_j,\\
\Psi_n(z)&=\sum_{j=1}^{n-2} j
 \left(1-\frac jn\right)\left(1-\frac{j+1}n\right)\Delta W_j(z).
\end{aligned}
```

令 $`z_n`$ 为 $`\Psi_n(z)=0`$ 在 $`(1/2,1)`$ 内的唯一根。则

```math
\boxed{\quad s_n=\frac12+\frac{z_n}{n-1+2z_n},\qquad
\frac12+\frac1{2n}<s_n<\frac12+\frac1{n+1}.\quad} \tag{2}
```

即使在阈值处，最优层权也唯一。$`n=1,2`$ 时没有其他层权可选，相邻方案始终最优。

## 2. 为什么首猜率不超过一半时常常失效？

将 $`b`$ 反向排列，层权到名次分布的矩阵为三角矩阵，对角元为 $`1/\binom nk>0`$。因此 $`\delta_n=\log n+\sum_j b_j\log b_j`$ 是层权的严格凸函数。约束集紧且凸，最优层权唯一。

在 $`s=1/n`$ 和 $`s=1`$ 时，约束本身就只允许一层。若 $`1/n<s\le1/2`$，相邻方案只用大小至少为二的子集，于是最后一个名次永远不会出现，$`b_n=0`$。另取同一首猜率的第 $`1,n`$ 层混合，它给每个名次都分配正质量。在原方案中掺入比例 $`\theta`$ 的这个混合，原来为零的名次给熵带来正的 $`\theta\log(1/\theta)`$ 量级增益，原来为正的名次只改变 $`O(\theta)`$。故相邻方案严格不是最优解。

## 3. 首猜率超过一半：把所有可行方向写出来

下设 $`n\ge3,\ 1/2<s<1`$。相邻方案的第一层权重为 $`\lambda=2s-1`$，第二层为 $`1-\lambda`$。将名次 $`j`$ 改记为 $`x=n-j`$，则候选概率

```math
b_{n-x}=\frac{\lambda}{n}+\frac{2(1-\lambda)x}{n(n-1)}
       =\frac{2(1-\lambda)}{n(n-1)}(x+z),\qquad
z=\frac{(n-1)\lambda}{2(1-\lambda)} .
```

各项都为正。用 $`\mathbb E_k`$ 表示按概率 $`\binom{x}{k-1}/\binom nk`$ 对 $`x=0,\ldots,n-1`$ 取平均。若给第 $`k\ge3`$ 层增加一单位权重，要保住总量和首猜率，须同时给第一层增加 $`(k-2)/k`$，从第二层扣除 $`2(k-1)/k`$。每个方向都可以走一小步；任一其他可行点与候选的差恰是这些方向的非负组合，组合系数就是该点第 $`k\ge3`$ 层的权重。

对 $`\delta_n`$ 求方向导数，常量项相消，得到

```math
D_k=\left(\mathbb E_k+\frac{k-2}{k}\mathbb E_1
            -\frac{2(k-1)}k\mathbb E_2\right)\log(x+z).
```

由凸性，候选最优当且仅当每个 $`D_k\ge0`$。下文证明

```math
\boxed{\qquad D_3\ge0\quad\Longrightarrow\quad D_k\ge0\quad(3\le k\le n).\qquad} \tag{3}
```

### 两次分部求和

第 $`k`$ 层有 $`\Pr_k(x<j)=\binom jk/\binom nk`$。将 $`\log(x+z)`$ 写成初值加逐项增量，得到

```math
D_k=\sum_{j=1}^{n-1}\frac{W_j}{j}\left[
\frac{2(k-1)}k\frac{\binom j2}{\binom n2}
-\frac{k-2}{k}\frac jn-\frac{\binom jk}{\binom nk}\right].
```

置 $`A_k(0)=0`$，对 $`1\le j\le n-1`$ 置

```math
A_k(j)=\frac jk\left[
k-2-(k-1)\frac{j-1}{n-1}
 +\frac{\binom{j-1}{k-1}}{\binom{n-1}{k-1}}\right].
```

上式中 $`W_j`$ 的系数正是 $`(A_k(j-1)-A_k(j))/n`$，用 $`\binom jk/j=\binom{j-1}{k-1}/k`$ 即可核对。又 $`A_k(n-1)=0`$，故

```math
D_k=\frac1n\sum_{j=1}^{n-2}A_k(j)\Delta W_j,\qquad
A_3(j)=\frac{j(n-j)(n-1-j)}{3(n-1)(n-2)} . \tag{4}
```

### 较高层把相对权重移向后面

对每个 $`k\ge3`$，比值 $`A_k(j)/A_3(j)`$ 非负且随 $`j`$ 不减。为证这一点，记 $`L=n-1,\ m=k-1,\ x=j-1`$，把 $`A_k`$ 方括号内的量写成

```math
R_m(x)=m-1-\frac{mx}{L}+\frac{\binom xm}{\binom Lm}.
```

它在 $`L-1,L`$ 两点为零。取两次前向差分，再从右端求和还原，得到

```math
R_m(x)=\sum_{y=x}^{L-2}(y-x+1)\frac{\binom y{m-2}}{\binom Lm}.
```

所以 $`R_m/R_2`$ 是非降函数 $`\binom y{m-2}`$ 的加权平均乘一个正常数，权重正比于 $`y-x+1`$。从 $`x`$ 改为 $`x+1`$，原权重乘上 $`(y-x)/(y-x+1)`$，它随 $`y`$ 不减。两个同向单调函数的协方差非负，故平均不会下降。这也证明了 $`A_k/A_3=(3/k)R_m/R_2`$ 的断言。

### 增量的符号只能由负变正

把 $`W_j`$ 写成 $`\int_{z-1}^z j/(j+t)\,dt`$，可得

```math
\Delta W_j=\int_{z-1}^z\frac{t}{(j+t)(j+1+t)}\,dt . \tag{5}
```

从 $`j`$ 改为 $`j+1`$，被积式乘上随 $`t`$ 递增的 $`(j+t)/(j+2+t)`$。在负半轴上，乘数不超过它在零点的值；在正半轴则相反。因此

```math
\Delta W_{j+1}\ge\frac{j}{j+2}\Delta W_j .
```

于是 $`\Delta W_j`$ 的负项都在正项之前。若 (4) 中以 $`A_3`$ 加权的和非负，再乘上非负不减的 $`A_k/A_3`$，和仍非负：以正负分界处的比值为常数作比较，负项受到的放大不多于正项。若增量全部同号，结论直接成立。这证明了 (3)。

## 4. 阈值的位置与尺度

由 (4)，$`D_3=n\Psi_n(z)/[3(n-1)(n-2)]`$。当 $`z=1/2`$，将 (5) 中的 $`t,-t`$ 配对，负半边分母较小，故积分严格为负。当 $`z\ge1`$，积分严格为正。在 $`0<z<1`$ 内，积分的上端点为正、下端点为负，故对 $`z`$ 的导数严格为正。这就给出唯一根 $`z_n`$。由于 $`s=1/2+z/(n-1+2z)`$ 严格递增，(1)、(2) 得证。

更精确地，当 $`n\to\infty`$，

```math
\boxed{\quad s_n=\frac12+\frac1{2n}
        +\frac{1-\log2}{2n\log n}
        +O\!\left(\frac1{n\log^2 n}\right).\quad} \tag{6}
```

对数修正来自求导后出现的调和级数。事实上，在 $`1/2\le z\le1`$ 上由 (5) 一致有

```math
\partial_z\Delta W_j=\frac1{j^2}+O(j^{-3}),\qquad
\Psi_n'(z)=\log n+O(1).
```

第二式用了 $`\Psi_n`$ 中 $`j`$ 后面的两个因子之积与 $`1`$ 相差 $`O(j/n)`$。而在 $`z=1/2`$，(5) 的首项因奇对称消去，$`\Delta W_j=O(j^{-3})`$，且 $`W_j-1=O(j^{-2})`$。于是

```math
\Psi_n(1/2)
=\sum_{j\ge1}j\Delta W_j(1/2)+O((\log n)/n)
=-\sum_{j\ge1}(W_j(1/2)-1)+O((\log n)/n).
```

最后这个常数可以直接算出。将前 $`N`$ 项对数合并，得

```math
\sum_{j=1}^N(W_j(1/2)-1)
=N\log(N+1/2)-N-\log\frac{(2N)!}{4^N N!}
=\frac{1-\log2}{2}+O(1/N),
```

末步用带 $`O(1/N)`$ 余项的 Stirling 公式。由中值定理，
$`z_n=1/2+(1-\log2)/(2\log n)+O(1/\log^2 n)`$，代回 (2) 即得 (6)。

## 5. 为何不与无限标号的答案冲突？

[极限篇](Limit.md)中的目标为

```math
J(a)=\int_0^1 g(u)\log g(u)\,du,\qquad
g(u)=\sum_{k\ge1} a_k k u^{k-1}.
```

那里对每个固定 $`0<s\le1`$，相邻方案 $`a^{\rm adj}`$ 都最优。有限问题则有最后一个名次，它的概率恰为 $`a_1/n`$。对 $`n\ge3`$，当 $`s>1/n`$ 且相邻方案没有第一层，这个零概率就能被微量混合利用；在 $`1/2<s<s_n`$ 时，第一层虽已有正权重，引入第三层仍能改进答案。

尽管如此，固定 $`s`$，让 $`n`$ 充分大时有

```math
J(a^{\rm adj})\le
\min_{\sum a_k/k=s}\delta_n(a)
\le\delta_n(a^{\rm adj})\ \longrightarrow\ J(a^{\rm adj}).
```

左端是不限标号数时的普遍下界。右端的收敛来自固定层数下的组合数公式：$`n b_j=g(1-j/n)+O_s(1/n)`$ 对所有名次一致成立，再对连续函数 $`x\log x`$ 作黎曼求和，零点按连续值处理即可。故当 $`0<s\le1/2`$ 时，相邻方案可以在每个充分大的有限问题中都**严格不是最优解**，同时与最优值之差仍趋于零。
