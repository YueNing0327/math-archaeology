# 若最优解无限，尾部必须比任何固定指数衰减都快

[问题与结论](README.md) · [斜率和新增一行](Stationary.md) · [第十二辑截尾引理](../../12/Surface.md)

固定正间隙区 $`\mathcal U`$ 的任意紧子集。对其上的**每一份可数最优配对**，三侧概率分别递减排列后，都有

```math
 \boxed{\qquad p_i,\ q_i,\ r_i\ \le\ C\exp(-c\, i^{1+\delta})\qquad(i\ge1),\quad c,\delta>0.\qquad} \tag{1}
```

有限支撑在末尾补零。常数只依赖所取的紧集。以下证明没有假设任何预先的支撑上界。

记 $`N_Y(T)=\#\{i:A_i\le T\}`$，即质量至少 $`e^{-T}`$ 的行数；$`N_Z,N_X`$ 分别数列和颜色。其余记号见[斜率篇](Stationary.md)。三侧都是可数概率分布，每个固定 $`T`$ 的计数都有限。取固定 $`\beta<1`$ 使所有斜率满足 $`0<1-\beta\le\lambda,\mu\le\beta`$。各处常数均可依赖这个紧集及预先选定的误差参数。

## 1. 每种颜色都有一个不能忽略的格子

先证对每个 $`\alpha>0`$，三侧的 $`\alpha`$ 次幂和均一致有界。对于 $`0<\alpha\le1`$，写 $`Z_Y(\alpha)=\sum_i p_i^\alpha`$，另两侧同理。将[斜率篇式 (1)](Stationary.md)代入凸函数 $`\exp(-\alpha x)`$，再沿行相加，

```math
 e^{-\alpha(v-\lambda a)} Z_Y(\alpha\lambda)
 \le\sum_i\sum_j q_j r_{c(i,j)}^\alpha\le Z_X(\alpha).
```

最后一步因为同一列不会重色。列侧相同。又 $`Z_X(\alpha)\le Z_Y(\alpha)Z_Z(\alpha)`$，因为每个颜色的质量是它的格子概率之和。以 $`\alpha=1`$ 起步，依次降至 $`\beta,\beta^2,\ldots`$，由幂和单调性即可。

任意固定 $`\xi>0`$，一枚质量 $`e^{-U}`$ 的颜色在 $`U`$ 足够大时，一定含有概率

```math
 w=p_iq_j\ge e^{-(1+\xi)U} \tag{2}
```

的格子。否则取 $`(1+\xi)(1-\alpha)>1`$ 的小正 $`\alpha`$，该色总概率至多 $`e^{-(1+\xi)(1-\alpha)U}Z_Y(\alpha)Z_Z(\alpha)=o(e^{-U})`$。

## 2. 从一格追到整条行和列

选 (2) 的一格，原色为 $`z`$，质量 $`R=e^{-U}`$。对任何其他质量至少 $`R`$ 的颜色 $`z'`$，它必须已在该格的行或列里占据一个质量至少 $`w e^{-2\xi U}`$ 的格子。

反设不然。把这格改为 $`z'`$，并把同行同列至多两个冲突格各改成专用新色。最终配色合法。只算第一步时，从较轻色挪 $`w`$ 到较重色，熵至少下降 $`w^2/(2R)`$：从 $`x=0`$ 移到 $`w`$ 的瞬时下降率至少为 $`\log(R/(R-x))\ge x/R`$。即使两种颜色原来恰好等重，这个估计也成立。再把冲突格分出去，熵最多增加 $`h_2(m)+m\log2`$，其中 $`m\le2w e^{-2\xi U}`$ 为两格合计概率。由 (2) 此增量为 $`O(Uwe^{-2\xi U})=o(w^2/R)`$，与最优性矛盾。中间临时配色不要求合法，只比较最终合法配色的熵。

在 $`C_z\le T`$ 的颜色中，取 $`U=C_z`$ 最大的一枚；若 $`U`$ 有界，则 $`N_X(T)`$ 本身有界。否则，上述阻挡条件把每种其他颜色记到一个不同的格子中。同行者的列价不超过 $`B_j+2\xi U`$，同列者的行价不超过 $`A_i+2\xi U`$，而 $`A_i+B_j\le(1+\xi)U`$。于是对任意固定 $`\gamma>0`$（取 $`\xi=\gamma/5`$），

```math
 N_X(T)\le O_\gamma(1)+
 \max_{\substack{x,y\ge0\\x+y\le(1+\gamma)T}}
 \big[N_Y(x)+N_Z(y)\big]. \tag{3}
```

关键是两个截断点**共用一份 $`T`$**，而不是各自用掉一份。

## 3. 新增极小行：有效计数的一边

对任意固定 $`0<\varepsilon<1-\beta`$，

```math
 N_X((\lambda-\varepsilon)T)\le N_Y(T)+O_\varepsilon(1). \tag{4}
```

交换行列得到 $`\mu`$ 版本。

证明：设列中前 $`m`$ 个总概率至少 $`1-\varepsilon/4`$，若不足 $`m`$ 个就全取。$`m`$ 可一致选定，因为尾质量至多 $`b/\log m`$。若左边超过 $`N_Y(T)+m`$，则能依次给这些列各选一枚不同的颜色，价格不超过 $`(\lambda-\varepsilon)T`$，且在该列没有任何质量至少 $`e^{-T}`$ 的行使用它：每列至多排除 $`N_Y(T)`$ 枚，前面已选的至多 $`m-1`$ 枚。

现在以概率 $`\theta=\exp(-(1-\varepsilon/4)T)`$ 新增一行，将原行熵先下降 $`\Delta=(h_2(\theta)-\theta a)/(1-\theta)`$。沿斜率篇的局部路径可只动两条正概率不同的行；旧输出熵降为 $`v-\lambda\Delta+O(\Delta^2)`$。这些局部估计是统一的：由斜率篇 §3 的紧性，可选两行，其质量与两质量之差的绝对值都有统一正下界，否则极限为有限均匀行律。沿这两行一增一减，输入熵导数绝对值有统一正下界，输入、输出的二阶余项均统一有界。

给新行的所选列按刚才的安排上色，其余格用各不相同的新色。所选列与旧格如有冲突，先把冲突的旧格各移到新专用色；涉及的旧行原质量小于 $`e^{-T}`$，故不会是刚才调整的两行。总冲突质量不超过 $`e^{-T}`$，移开至多付 $`O_\varepsilon(T e^{-T})`$。调整旧行对任何颜色的质量只造成 $`1+O(\Delta)`$ 的乘性变化。每个安排好的旧色质量至少为 $`e^{-(\lambda-\varepsilon)T}`$，故清掉冲突后其价格仍至多 $`(\lambda-\varepsilon)T+O(1)`$。

缩放全部旧格质量至 $`1-\theta`$ 花 $`O(\theta)`$；给旧色增加新行的质量至多花新增量乘旧价格，这是 $`-x\log x`$ 的凹性。其余新色的熵至多 $`(\varepsilon/4)\theta\log(1/\theta)+\theta b`$。所以输出熵至多

```math
 v+\theta T\left[-\lambda(1-\varepsilon/4)
       +(\lambda-\varepsilon)+\varepsilon/4+o(1)\right].
```

括号严格负，矛盾。小 $`T`$ 时计数有统一界，故 (4) 成立。这里已明确支付清除极小冲突格的费用，并未把每列已经用过的颜色当成免费位置。

## 4. 把平均不等式还原成计数

记 $`G_X(T)=\int_0^T N_X(t)\,dt=\sum_z(T-C_z)_+`$，行列同理。对斜率方程用凸性，得

```math
 \lambda G_Y(x)\le G_X(\lambda x+c),\qquad c=v-\lambda a .
```

这是因为左端每个加数是
$`(\lambda x+c-\sum_j q_j C_{c(i,j)})_+`$，同一列的颜色又互不重复。另一方面，(4) 积分给

```math
 G_Y(x)\ge\int_0^x N_X((\lambda-\varepsilon)t)\,dt-O_\varepsilon(x).
```

给定任意小 $`\gamma>0`$。对 $`0\le x\le(1+\gamma)T`$，将前一个上界用于 $`x+\gamma T`$，后一个下界用于 $`x`$。

```math
\begin{aligned}
 \gamma T N_Y(x)
 &\le G_Y(x+\gamma T)-G_Y(x)\\
 &\le \frac{G_X(\lambda(x+\gamma T)+c)}{\lambda}
      -\frac{G_X((\lambda-\varepsilon)x)}{\lambda-\varepsilon}+O_\varepsilon(x)\\
 &\le \left(\gamma T+\frac{\varepsilon x+c}{\lambda}\right)
       N_X(\lambda(x+\gamma T)+c)+O_\varepsilon(x).
\end{aligned}
```

末步用 $`1/(\lambda-\varepsilon)\ge1/\lambda`$。先取 $`\varepsilon`$ 使 $`\varepsilon(1+\gamma)/((1-\beta)\gamma)`$ 充分小于 $`\gamma`$，再取 $`T`$ 足够大，即得

```math
 N_Y(x)\le (1+\gamma)N_X(\lambda x+2\gamma T)+O_\gamma(1). \tag{5}
```

列侧相同。

## 5. 两个更小尺度与超指数尾

将 (5) 用入 (3)。右侧两次对 $`N_X`$ 的调用点 $`x',y'`$ 非负，且

```math
 x'+y'\le [\beta(1+\gamma)+4\gamma]T=:\omega T .
```

选 $`\gamma`$ 充分小使 $`(1+\gamma)\omega<1`$。再取固定 $`0<\alpha<1`$ 充分接近 1，使 $`\kappa=(1+\gamma)2^{1-\alpha}\omega^\alpha<1`$。于是对大 $`T`$，

```math
 N_X(T)\le C_0+(1+\gamma)\max_{x'+y'\le\omega T}
      [N_X(x')+N_X(y')].
```

取 $`D`$ 充分大便有 $`N_X(T)\le DT^\alpha`$。严格地说，$`T`$ 充分小时三侧计数都为零：最大符号概率与 1 有统一正距离，否则紧性与无尾损会给出熵为零的最优输入，输出最大概率也不超过任一侧输入的最大概率。在初始有界区间上选 $`D`$ 覆盖计数，再按尺度每次扩至 $`1/\omega`$ 倍，用
$`(x')^\alpha+(y')^\alpha\le2^{1-\alpha}(\omega T)^\alpha`$
与 $`C_0\le(1-\kappa)DT^\alpha`$ 归纳。由 (5) 行列计数也有同一量级的上界。反解得 (1)，其中 $`1+\delta=1/\alpha`$。

**有限截断实际保证什么？** 各侧保留前 $`m`$ 个正概率符号并重新归一，令两边各自用独立二值私有变量补足所失的熵，输出也携带这两份补丁。由 (1) 和[无尾损篇的截尾界](../../12/Surface.md)，费用比 $`V`$ 至多多 $`C'\exp(-c' m^{1+\delta})`$，而两个输入字母表各不超过 $`2m`$、输出不超过 $`4m^2`$。这里取 $`m`$ 充分大，使所补的熵分别不超过 $`\log2`$。这仍是逼近界，不能单凭收敛快就断言在某个有限 $`m`$ 处费用必然等于 $`V`$。
