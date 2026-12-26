# 三维方向收费问题：长方体什么时候保证最省？

**研究推导。** 本文给出一个分界的正面证明。反面由一座薄台阶给出，二者使用同一个一元函数。证明针对下述精确的收费方式；不对首创性作判断。

## 1. 先把两个量词说清楚

给定实数 $`1\le p\lt\infty`$ 和逐项严格正的 $`3\times3`$ 矩阵 $`A`$。三个方向各有自己的位置单价：

```math
w_i(x)=\left(\sum_{\ell=1}^3 A_{i\ell}|x_\ell|^p\right)^{1/p}.
```

对体积 $`0\lt V\lt\infty`$ 的有限周长集合 $`E`$，令

```math
P(E)=\sum_{i=1}^3\int w_i(x)\,d|D_i\mathbf 1_E|(x).
```

对分片光滑边界，这就是对每小片的三个投影面积 $`|\nu_i|\,dS`$ 分别计费。目标是最小化 $`P(E)/V`$；由于一次齐次，等比例放缩不改变它。比较对象是所有上述集合，不限凸性、连通性或对称性。文中的“盒”指轴平行长方体。$`p`$ 改变的是**位置权**，不是法向范数。

对 $`0\lt r\le1`$ 记

```math
h_p(r)=\left(1-\frac1p\right)\frac{1-r}{r}\,[1-(1-r)^p],\qquad
G_p(r)=4\sqrt r-3r-rh_p(r).
```

**分界定理。** 下列条件等价：

1. 对**每一组**严格正的方向系数 $`A`$，至少有一个盒使单位费用在全部集合中最小。
2. 对**每一个** $`0\lt r\le1`$，$`G_p(r)\ge0`$。

条件成立时，给定体积的最优形状唯一（模零测集），是原点居中的盒，且有第 6 节的稳定性估计。条件失败时，**存在**一组严格正系数使所有盒都输给非盒；不是说每组系数都会失败。[临界值与反面证明](critical-exponent.md)给出 $`p_* \approx 32.03301528`$，条件成立恰在 $`1\le p\le p_*`$。所以整数指数 32 与 33 落在两侧。**以下的正面证明不依赖这个小数**。不同方向各有指数 $`p_i`$ 时，只要各自都满足条件，正面证明仍成立。

## 2. 先求最佳盒，再把它变成标准立方体

半边长为 $`s=(s_1,s_2,s_3)\gt0`$ 时，平移向量到费用的映射凸且偶，故居中不增费用。居中时直接积分各面，得

```math
F(s)=\sum_{i=1}^3\mathbb E\, w_i\big((s_\ell U_\ell/s_i)_{\ell=1}^3\big).
```

在第 $`i`$ 项令 $`U_i=1`$，其余坐标独立均匀分布于 $`[0,1]`$。

用 $`s_i=e^{v_i}`$ 并限制 $`\sum_i v_i=0`$。范数在正象限凸且逐坐标严格递增，指数函数严格凸；不同的 $`v`$ 至少改变一个坐标差，所以总成本严格凸。最大与最小坐标差趋于无穷时，对应项包含一个正系数乘以该差的指数，故极小点存在且唯一。最优边比不必等边。

令 $`D=\mathrm{diag}(s)`$ 为最优半边长矩阵。作 $`x=Dy`$，费用和体积公因子为 $`\det D`$，新单价为 $`w_i(Dy)/s_i`$，仍属同一类。以下在新坐标下工作并沿用符号 $`w_i`$。置

```math
F_i=\mathbb E\,w_i(U)\big|_{U_i=1},\quad
q_{ij}=\mathbb E[U_j\partial_j w_i(U)]\big|_{U_i=1}\quad (i\ne j),\qquad
C=\sum_iF_i .
```

最优盒现在是单位立方体 $`[-1,1]^3`$。对数边长求导说明每个坐标的收入等于流出：

```math
\sum_{j\ne i}q_{ij}=\sum_{j\ne i}q_{ji}.
```

每条有向边 $`i\to j`$ 的流量 $`q_{ij}`$ 严格为正。下文只用这个平衡，不假定逐对相等。

## 3. 检验一个坐标面上的所有矩形

固定最大绝对坐标 $`k`$，反射并等比例归一到 $`x_k=1`$，余坐标记作 $`i,j`$。设

```math
H=C-\sum_{\ell=1}^3\partial_\ell w_\ell,\qquad b_i=w_i|_{x_i=0,x_k=1}.
```

正象限上 $`\partial_\ell w_\ell\le w_\ell(e_\ell)`$，故 $`H\ge C-\sum_\ell w_\ell(e_\ell)\gt0`$。由[矩形切口引理](signed-bridge.md)，只须对矩形 $`A_i\times A_j\subset[0,1]^2`$ 验证

```math
\int_{A_i\times A_j} H
\le m_i\int_{A_j} b_i+m_j\int_{A_i} b_j . \qquad (1)
```

其中 $`m_i=1`$ 若区间 $`A_i`$ 下端为 0，否则 $`m_i=2`$，$`m_j`$ 同理。注意此处只用足够的保守版，实际内边缘可能更贵。**第二笔钱不能漏：** 一条不碰底的带子，在相应方向上有两堵侧墙。这是分界中系数 4 的来源。

设两区间长分别为 $`\alpha,\beta\gt0`$。将右边减左边除以 $`\alpha\beta`$，按三个方向分成 $`T_i-F_i,T_j-F_j,T_k-F_k`$。具体为

```math
T_i=\mathop{\mathrm{avg}}_{A_i\times A_j}\partial_i w_i
  +\frac{m_i}{\alpha}\mathop{\mathrm{avg}}_{A_j} b_i,\qquad
T_k=\mathop{\mathrm{avg}}_{A_i\times A_j}\partial_k w_k .
```

下面把每一项估计成流量乘以边价。

### 3.1 切向两行：底边与弯曲的代价

先看 $`T_i`$。由一元凸性，$`\partial_i w_i`$ 沿 $`x_i`$ 非减。将 $`A_i`$ 平移到底部只会降低这一积分。把一个 $`b_i`$ 与导数积分合并，再利用单价随 $`x_j`$ 非减，将 $`A_j`$ 也移到底部。若 $`u`$ 均匀于 $`[0,1]`$，则

```math
\alpha T_i\ge\mathbb E_u[\,w_i(\alpha,\beta u,1)
                  +(m_i-1)w_i(0,\beta u,1)\,],
```

这里三坐标按 $`i,j,k`$ 排列。令 $`A_{ik}'=\mathbb E_u\partial_k w_i(1,u,1)`$，$`A_{ij}'=\mathbb E_u[u\partial_j w_i(1,u,1)]`$。在 $`(1,u,1)`$ 取凸支撑平面，利用一次齐次，切平面是线性的。又由对 $`x_k`$ 分部积分，$`\mathbb E_u w_i(1,u,1)=F_i+q_{ik}`$，所以

```math
T_i\ge F_i+q_{ik}
 +\left(\frac{m_i}{\alpha}-1\right)A_{ik}'
 +\left(\frac{m_i\beta}{\alpha}-1\right)A_{ij}' .
```

记 $`D_{i\ell}=-\mathbb E[U_k U_\ell \partial_{k\ell}w_i(U)]`$（此处 $`U_i=1`$，另两项独立均匀，$`\ell=i,j`$）。对角加权幂范数的不同坐标交叉偏导非正，故 $`D_{i\ell}\ge0`$。由积分 $`\partial_k(U_k^2\partial_k w_i)`$、$`\partial_k(U_k U_j\partial_j w_i)`$ 以及 Euler 齐次关系，

```math
 A_{ik}'=2q_{ik}+D_{ii}+D_{ij},\qquad
 A_{ij}'=q_{ij}-D_{ij}.
```

这些等式在 $`p=1`$ 时直接用线性式；$`p\gt1`$ 时在正坐标积分后取端点极限，因本行 $`x_i=1`$，所需乘积均可积。代回，余项分别是 $`(m_i/\alpha-1)D_{ii}`$ 和 $`m_i(1-\beta)D_{ij}/\alpha`$，都是非负的。于是

```math
\boxed{T_i-F_i\ge
 (2m_i/\alpha-1)q_{ik}+(m_i\beta/\alpha-1)q_{ij}.} \qquad (2)
```

$`T_j`$ 交换 $`i,j`$ 即得。

### 3.2 法向一行：哪一次移动会造成损失？

$`\partial_k w_k`$ 在另外两个坐标上非增。整面平均由 Euler 公式等于 $`F_k-q_{ki}-q_{kj}`$。若对应区间从零开始，缩到该区间不会造成损失；不接零时，把它移到最外侧才可能最坏。先把所有不接零的坐标逐一移到高端，再处理接零的坐标。这样在估计每一次损失时，之前已移动的变量只会比原来的大。

例如固定别的变量，令 $`t=x_i`$，$`f(t)=w_k`$，$`g(t)=\partial_k w_k`$，其中 $`x_k=1`$。全区平均减去最上 $`\alpha`$ 段平均等于

```math
\int_0^1 K(t)(-g'(t))\,dt,\qquad
 K(t)=\min\left(t,\frac{(1-\alpha)(1-t)}{\alpha}\right).
```

对 $`p=1`$ 损失为零。对 $`p\gt1`$，Euler 关系和非正混合偏导给 $`0\le-g'(t)\le t f''(t)`$。分部积分可将上界写成

```math
\int_0^1 \left(-K'(t)-K(t)/t\right)t f'(t)\,dt.
```

括号内的函数非减：前一段为 $`-2`$，后一段为 $`(1-\alpha)(2-1/t)/\alpha`$，交界有向上跳跃。另一方面 $`t f'(t)`$ 与 $`t^p`$ 之比正比于 $`(a+bt^p)^{1/p-1}`$，是非增函数，其中 $`a,b\gt0`$。对概率密度 $`(p+1)t^p`$ 应用反向 Chebyshev 不等式（将两份独立样本上的函数差相乘即得），可把括号的加权平均上界换成它在该概率密度下的平均。直接积分得

```math
(p+1)\int_0^1(-K'-K/t)t^p\,dt=h_p(\alpha).
```

故损失不超过 $`h_p(\alpha)\int_0^1 t f'(t)\,dt`$。先前移到高端的其他坐标只会使 $`\partial_i w_k`$ 更小，因此将这个矩重新对其他坐标平均，可直接用原 $`q_{ki}`$。另一方向相同，于是

```math
\boxed{T_k-F_k\ge -(1+\eta_i)q_{ki}-(1+\eta_j)q_{kj},\qquad
\eta_i=\begin{cases}0&m_i=1,\\ h_p(\alpha)&m_i=2.\end{cases}} \qquad (3)
```

$`\eta_j`$ 同理。这里没有假定两个方向的独立损失都能同时达到上界。

## 4. 平衡流为什么只剩一种危险的环？

对式 (2)、(3) 求和。边上的非负流量平衡，故可拆为有向简单环：沿正流走到重复顶点，扣掉该环最小流，再继续；每次至少清掉一条正边。只须检查两个或三个顶点的环。

- $`i\to j\to i`$：边价之和至少 $`\beta/\alpha+\alpha/\beta-2\ge0`$。
- $`k\to i\to k`$：边价之和 $`2m_i/\alpha-2-\eta_i`$。若 $`m_i=1`$ 为非负；若为 2，用 $`h_p(\alpha)\le(1-\alpha)/\alpha`$ 即可。交换 $`i,j`$ 也成立。
- $`k\to i\to j\to k`$：边价之和为
  ```math
  m_i\beta/\alpha+2m_j/\beta-3-\eta_i.
  ```
  若 $`m_i=1`$，用 $`\alpha,\beta\le1`$ 得下界 $`\beta+2/\beta-3\ge0`$。若 $`m_i=2`$，用算术几何平均，得到
  ```math
  4/\sqrt{\alpha}-3-h_p(\alpha)=G_p(\alpha)/\alpha.
  ```
  方向相反的三环同理。

只要 $`G_p`$ 非负，便证得 (1)。由面到体的步骤不把竞争者预先限制成长方体。特别地，常用的 $`p=2`$ 不依赖临界值的数值核验：$`h_2(\alpha)\le 1-\alpha`$，而 $`4/\sqrt{\alpha}-3\ge1`$。

## 5. 这个充分条件为什么恰好也是必要的？

若 $`G_p(\alpha)\lt0`$，令台阶宽度 $`\alpha`$、另一个方向的长度 $`\beta=\sqrt\alpha`$。在三个方向上安排一条近似纯粹的环流。法向价取 $`(z^p+\lambda x^p)^{1/p}`$，两个切向价先取 $`2e y,2e z`$，其中 $`x,y,z`$ 指坐标绝对值，$`e`$ 是法向行对 $`x`$ 的盒边际。此时单位盒在所有盒中最优。把宽度为 $`\alpha`$ 的条带放在 $`x`$ 的外侧，把长度为 $`\beta`$ 的条带贴着 $`y=0`$。台阶高度从零增加时，“单位盒最优价乘新增体积减新增成本”的右导数，按八个象限归一再除以 $`e`$，在 $`\lambda\downarrow0`$ 时趋于

```math
\beta(3\alpha+\alpha h_p(\alpha))-2(\beta^2+\alpha)
=-\sqrt\alpha\,G_p(\alpha)>0 .
```

于是有一座足够薄的台阶胜过全部盒。最后把各行缺失的系数补成严格正的小数，盒子费用只增，固定台阶的胜差由连续性保留。详见[台阶公式及有理反例](terrace.md)与[临界值证明](critical-exponent.md)。这说明第 4 节最坏的三环并非证明中虚构的障碍。

## 6. 取等与形状稳定性

先从平衡流中同时取出两条往返环 $`k\leftrightarrow i`$ 与 $`k\leftrightarrow j`$，每条流量 $`\gamma=\min_{a\ne b}q_{ab}\gt0`$。每条对应的边价之和至少 $`m_i/\alpha-1`$ 或 $`m_j/\beta-1`$。因为 $`m_i=1`$ 时显然，而 $`m_i=2`$ 时由 $`\eta_i\le1/\alpha-1`$ 直接得到。剩余仍是平衡流，故 (1) 的未归一余量至少为

```math
\gamma\big[m_i\beta+m_j\alpha-2\alpha\beta\big].
```

在归一坐标下写 $`M(x)=\|x\|_\infty`$，取

```math
0<\epsilon<\min\left\{\gamma,\
\tfrac12(C-\textstyle\sum_i w_i(e_i)),\
\min_{a,b}w_a(e_b)\right\}.
```

把每一行单价减去 $`\epsilon M`$，并将 $`C`$ 换为 $`C-3\epsilon`$。新单价在正象限每张最大坐标面上仍随两个切向坐标非减，且处处非负；它本身不必是范数。新 $`H`$ 为 $`H-2\epsilon\ge0`$，底价为 $`b_i-\epsilon`$。上面的余量保证 (1) 仍成立。用同一个[分部积分引理](signed-bridge.md)便得到

```math
P(E)-C|E|\ge\epsilon\big(P_M(E)-3|E|\big)
```

（此式在归一坐标下）。用[最大范数位置权的稳定性估计](../research-next/cube-stability.md)，并注意同时对区域和盒作相同线性换元不改变相对体积。对原坐标中与 $`E`$ 等体积的最优盒 $`Q`$，令 $`\rho=|E\setminus Q|/|E|`$，则

```math
\boxed{\frac{P(E)}{|E|}-C\ \ge\
\frac{2\epsilon}{3(1+\rho)^{1/3}}\rho^2 .}
```

因此最优盒唯一到零测集，且距最优越近，盒外体积比例越小。这里没有声称 $`\epsilon`$ 的选取最优。
