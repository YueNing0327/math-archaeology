# 还剩一个四环时，怎样利用原权表少付角度费？

这里不再假设所有行都按最不利的角度系数付款。下面的检验不依赖面片，四环即使无法用两点、三点环完全替代，也仍有可能通过。更一般地，其中的对数估计可用于任意维的任意长度内部环。

## 1. 一根线上的缺口有一份精确的对数积分

取正长度有界截线 $`I\subset(0,\infty)`$，令 $`s=|I|`$，$`d(y)=|(0,y)\setminus I|`$。对任意尺度 $`x\gt0`$，
```math
\boxed{\quad
\frac{K^x(I)}{p-1}\le
\int_I\log\left(1+\frac{d(y)}s\right)dy .
\quad}\qquad (1)
```
这里 $`p\gt1`$，用的是[原始角度核](../cross-scale/min-coordinate.md)，包含 $`y\lt x`$ 的截断。首先 $`\omega_p(v)\le(p-1)v`$。再将右端的对数按空点逐个积分：
```math
\begin{aligned}
\int_I\log(1+d(y)/s)\,dy
&=\int_{u\notin I,\ u>0}\frac{|I\cap(u,\infty)|}{s+d(u)}\,du\\
&=\int_{u\notin I,\ u>0}\frac{|I\cap(u,\infty)|}{u+|I\cap(u,\infty)|}\,du.
\end{aligned}
```
第一步因 $`d'(u)=\mathbf1_{\{u\notin I\}}`$ 几乎处处成立，交换顺序即得。对 $`u\lt x`$，分式不少于 $`|I\cap(u,x)|/x`$：先把右侧占据长度降为 $`|I\cap(u,x)|`$，再用 $`u+|I\cap(u,x)|\le x`$。这就证完 (1)。

在只允许这一份对数的情况下系数不能改进。取 $`x=1`$，$`I=(0,1-2t)\cup(1-t,1)`$，$`t\downarrow0`$。左侧未除系数的核为 $`t\omega_p(t)`$，右侧为 $`t\log(1+t/(1-t))`$，它们之比趋于 $`p-1`$。这不是说完整几何价格的最佳系数只能如此。

## 2. 对数可以沿任意长环传递

对内部边 $`i\to j`$，记 $`M_{ij}=\mathcal B_j(D_i)+\mathcal B_j(E_i)`$，$`T_{ij}=\mathcal T_{ij}`$，即 $`A_{ij}=M_{ij}-T_{ij}`$。在 $`S`$ 中定义 $`R_j`$ 为 $`D_i`$ 中沿 $`j`$ 方向的本点坐标加未来截长。真实 $`j`$ 线 $`I`$ 包含在该投影线内，所以 $`R_j\ge\ell_j+d_I(x_j)`$。用 $`\mathcal B_j(D_i)=\int_S R_j/\ell_i`$，得
```math
M_{ij}\ge |S|+\int_S\log(\ell_j/\ell_i)+\frac{T_{ij}}{p-1}.
\qquad (2)
```
这里先用 $`r\ge1+\log r`$，再沿 $`j`$ 线用 (1)。在任意有向环上相加，所有对数原位相消。更强的是，在任何平衡流上按流量相加也直接相消，无需先找环。这条估计保留了真实位置，第二堵墙甚至尚未使用。

## 3. 给短环留下的余量定价

现在取 $`1\lt p\le R_5`$，$`P=131/10`$，记
```math
c=\frac{1-1/P}{1-1/p}>1,\qquad a=\frac1{p-1}.
```
对任意二点、三点环，可以把 $`T_{ij}`$ 的系数统一升到 $`c`$，仍然付得起：逐点有 $`\omega_P(v)\ge c\omega_p(v)`$，而[三角证明](../cross-scale/min-coordinate.md)和[二点估计](../binary-transfer/triangle.md)对 $`P`$ 有效。固定其他坐标逐切片即可。

对第一轮内部平稳流 $`b`$，按[对角交换](chords.md)解成短环和 $`\tau`$ 份唯一四环 $`H`$。这里先不用法向二点环换路。令 $`h_{ij}=\tau`$（边在 $`H`$ 上），其他取 0；若 $`\tau=0`$ 全取 0。于是单边的**角度额度**可以取为
```math
c(b_{ij}-h_{ij})+a h_{ij}.\qquad (3)
```
这是把所有短环按 $`c`$、唯一余环按 (2) 合算所得的总额度。不是逐边保证，也没有改变 $`M_{ij}`$ 的份数。

## 4. 原幂根真正要求多少？

固定法向 $`k`$。对第 $`i`$ 行，将 $`k`$ 合并到自身，得到合并行 $`w_i^*`$，$`\theta_i=a_{ik}/(a_{ii}+a_{ik})`$，$`q^*_{ij}`$ 与 $`\widehat q^*_{ij}`$ 按[位置行证明 §1](../binary-transfer/rank-chain.md)在合并行重算。该文 (8)–(10) 的推导先用 $`1-\theta_i`$ 倍的合并行角度核，最后才放宽。因此有更准确的行界
```math
W_i-G_i V-2q_{ik}|D_i|
\ge \sum_{j\ne i,k}
[q_{ij} M_{ij}-(1-\theta_i)\widehat q^*_{ij} T_{ij}] .
\qquad (4)
```
核系数确实为 $`(1-\theta_i)\widehat q^*_{ij}`$：合并行的常高度部分不扣角度费，第二堵墙用空切集，也不扣角度费；$`q_{ij}-q^*_{ij}`$ 乘的投影体积仍按 $`\mathcal B_j\le|\cdot|`$ 放宽。这一步不改变边际。并且 $`0\le (1-\theta_i)\widehat q^*_{ij}\le q_{ij}`$。

在第一轮只使用原行相应比例 $`\delta_i`$，故 (4) 的角度需求为 $`b_{ij}\eta_{ij}`$，其中 $`\eta_{ij}=(1-\theta_i)\widehat q^*_{ij}/q_{ij}`$。只要
```math
\boxed{\qquad b_{ij}\eta_{ij}\le c(b_{ij}-h_{ij})+a h_{ij}
\quad\text{对 }H\text{ 上四条边均成立，}\qquad}\qquad (5)
```
该面上的任意网格并都通过。其他边因 $`\eta_{ij}\le1\lt c`$ 自动满足。只在第一轮的内部份额使用 (4)，其他行份额仍按[抽流定理](routing.md)和[法向证明](rooted.md)处理。由此即使有残余四环，也可不看几何形状。

若不想计算 $`\eta`$，可以一律取 1。以 $`p\le R_5\lt9.411`$ 为例，只要每条所涉边上 $`\tau\le b_{ij}/30`$ 即可：$`c`$ 与 $`a`$ 随 $`p`$ 增大而下降，最小端只须验 $`29c+a\ge30`$。若完整保留原幂根系数，(5) 可比这个条件宽得多。例如当每条四环边都有 $`\eta_{ij}\le 1/(p-1)`$ 时，即使短环完全帮不上忙也足够。

(5) 与用法向二点环消去四环是两种独立可选的检验。若要合用，须对已经分流出去的边重算剩余角度额度；不可把同一份流量再计一次。
