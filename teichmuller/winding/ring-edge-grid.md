# 只许在格点上移动：边缘刻度仍由近邻权重决定

[加权刻度定理](ring-edge-family.md) · [宏观半圆和前四点反例](ring-edge-counter.md) · [有理核验](verify_ring_edge.py)

## 1. 格点与实数的共同结论

在 $`x_1\lt\cdots\lt x_N`$ 上最小化
```math
 \mathcal E_N=\frac N2\sum_i(x_i-\bar x)^2
 -\sum_{i<j}\log(x_j-x_i)-\eta_N\sum_{i<N}\log(x_{i+1}-x_i).
```
允许实数，或者要求所有位置在同一格距 $`0\lt h\le C/N`$ 的格上，$`C`$ 为任意固定常数。整体平移不改变能量。每行取任一全局最小点，减去均值后记作 $`x_i`$。写 $`d_i=x_{i+1}-x_i,\ \delta=d_1`$。设 $`0\le\eta_N\le M`$，$`M`$ 固定。

**结论。** 若 $`\eta_N\to\eta`$，则对每个固定 $`i`$，
```math
 \frac{x_i-x_1}{\delta}\longrightarrow A_i(\eta).
```
这里 $`A_i`$ 是[加权刻度定理](ring-edge-family.md)的同一族数。因不同权重给不同的列，即使不假设权重收敛，也有
```math
 \boxed{\begin{gathered}
 \text{所有固定编号的归一化位置都收敛到 Airy 刻度}\\
 \quad\Longleftrightarrow\quad\eta_N\to0 .
 \end{gathered}} \qquad (1)
```
如果右边不成立，取权重收敛到严格正数的子列即可。更一般地，整列位置逐坐标收敛当且仅当权重收敛。

实数情形已在加权稿 §5 证明。格点的难处在于，若有两个相邻点贴在一起，就不能假装它们能向任意方向作无穷小移动。下面先给一个只用局部稳定性的判据，再补全全局最小点所需的首隙条件。

## 2. 只要第一道间隙跨越越来越多格

本节只要求格点排列在每个合法的单点左移或右移一格时能量不降，且 $`\delta/h\to\infty`$。在这两个条件下连 $`h\le C/N`$ 也不需要。

设 $`c_{ij}=1+\eta_N{\bf1}_{|i-j|=1}`$，写 $`v_{ij}=x_i-x_j`$。可左移时、可右移时分别有
```math
 \begin{aligned}
 L_i&=\frac1h\sum_{j\ne i}c_{ij}\log\left|\frac{v_{ij}}{v_{ij}-h}\right|
       \ge Nx_i-(N-1)h/2,\\
 R_i&=\frac1h\sum_{j\ne i}c_{ij}\log\left|\frac{v_{ij}+h}{v_{ij}}\right|
       \le Nx_i+(N-1)h/2.
 \end{aligned} \qquad (2)
```
二次项余量来自移动一格后均值也相应改变。若 $`d=d_i\gt h`$，两端都可单独向空隙内移动一格。令 $`P_{ij}=(x_i-x_j)(x_{i+1}-x_j)`$，记 $`\sum_g`$ 为对现有的相邻间距 $`d_{i-1},d_{i+1}`$ 求和。直接相减得
```math
 \begin{aligned}
 0<N d-(N-1)h&\le L_{i+1}-R_i\\
 &=\frac{2(1+\eta_N)}h\log\frac d{d-h}
 -\frac1h\sum_{j\ne i,i+1}\log\left(1+\frac{h(d-h)}{P_{ij}}\right)
 -\frac{\eta_N}h\sum_g\log(1+h/g).
 \end{aligned} \qquad (3)
```
格距保证 $`P_{ij}\ge h(d+h)`$。用 $`\log(1+t)\ge t/2`$ 于 $`0\le t\le1`$，以及 $`\log[d/(d-h)]\le h/(d-h)`$，可知只要 $`d\ge2h`$，
```math
 Nd^2+d^2\sum_{j\ne i,i+1}1/P_{ij}\le C_M . \qquad (4)
```
相邻间距 $`g`$ 单独贡献 $`d^2/[g(g+d)]`$，故 $`g\gtrsim_M d`$。从首隙出发，此关系保证每个固定 $`i`$ 有 $`d_i/h\to\infty`$，再反向用一次就有 $`d_i\asymp_{M,i}\delta`$。

特别地，对固定 $`i`$，两侧都能移动，且 $`\sum_{j\ne i}|v_{ij}|^{-2}\lesssim_{M,i}\delta^{-2}`$：近邻用间距比，其余用 (4)，例如在 $`x_i`$ 左边 $`P_{ij}/v_{ij}^2=1+d_i/|v_{ij}|`$ 有界，在 $`x_{i+1}`$ 右边此比值不超过 1。由 (2) 及对数的泰勒余项，
```math
 |T_i-N x_i|\lesssim_{M,i} h(N+\delta^{-2})\lesssim_{M,i}h/\delta^2,
 \qquad T_i=\sum_{j\ne i}c_{ij}/v_{ij}.
```
于是 $`d_i(T_{i+1}-T_i)=N d_i^2+O_{M,i}(h/\delta)`$。这正是加权稿 (1)，故本节结论成立。

## 3. 全局最小点没有跑远的点

以下恢复 $`0\lt h\le C/N`$。当 $`C\le1`$ 时，可直接用[反例稿 §§1.3–1.5](ring-edge-counter.md)的半圆与首隙证明。这里另给不要求半圆的版本，因为格距过大时，宏观密度可能受限。

设 $`R=\max |x_i|`$。把一个达到 $`R`$ 的端点移走，剩下的点记作 $`y_j`$。在原格的 $`[-A,A]`$ 段中选新位置，$`A=10(1+C)`$，删去离任何 $`y_j`$ 小于 $`1/N`$ 的位置。至少还剩 $`A/h`$ 个候选：原有至少 $`2A/h-1`$ 个，删去至多 $`N(2/(Nh)+1)`$ 个。对剩余候选 $`t`$ 均匀平均，对每个 $`y_j`$ 有
```math
 \mathbb E\max(0,-\log|t-y_j|)
 \le \int_0^{\log N}\frac{2e^{-s}+h}{A}\,ds=O_C(1).
```
故可选到一个 $`t`$，所有新普通对数项合计至多 $`O_C(N)`$。被删除的普通项引起的增加至多 $`N\log(2R)`$（只需考虑 $`R\gt A`$）。重新排序时，额外的相邻对至多删掉两条、添两条，其增加至多 $`O_M(\log(2R)+\log N)`$，因为新连边均连到 $`t`$。二次项的变化至多 $`N(A^2-R^2)/2`$，这里还忽略了重新居中的负项。若 $`R`$ 过大，这个合法重排严格降能。故
```math
 R=O_{C,M}(1). \qquad (5)
```
这一步用到了全局最优；不能从仅允许移动一格的稳定性直接引述它。

## 4. 反设第一道间隙只跨有限格

以格为单位写 $`z_i=(x_i-x_1)/h`$，$`z_1=0`$。若 $`\delta/h`$ 有界，沿子列使 $`z_2`$ 固定，$`\eta_N\to\eta`$，再让每个固定的 $`z_i`$ 都趋于有限整数或 $`+\infty`$。由首点左移、(2)、(5) 得
```math
 \sum_{j>1}\log(1+1/z_j)\le -Nh x_1+(N-1)h^2/2=O_{C,M}(1).
```
故 $`\sum_{j\gt1}1/z_j`$ 一致有界。把极限中所有有限位置记成点集 $`0=Z_1\lt Z_2\lt\cdots`$，至少有两个点，且 $`\sum_{j\gt1}1/Z_j\lt\infty`$。可能是有限集。

取该集合中右侧一格为空的任意固定点 $`Z_i`$。有限行中它最终可右移。用 $`h(L_1-R_i)`$，(2) 给出的下界为 $`-Nh^2 z_i-(N-1)h^2\to0`$。两项**先相减再过极限**：足够远的普通点贡献差为 $`O_i(z_j^{-2})`$，尾和由一致的倒数和及 $`z_j\ge j-1`$ 控制；额外相邻项只有有限个，若邻居走到无穷远，对应项消失。故
```math
 \begin{aligned}
 \mathcal R_i
 &=\sum_{j\ne i}(1+\eta{\bf1}_{|i-j|=1})
    \log\left|\frac{Z_i+1-Z_j}{Z_i-Z_j}\right|\\
 &\le -\sum_{j>1}(1+\eta{\bf1}_{j=2})\log(1+1/Z_j)
 \le -\log(1+1/Z_2)<0 .
 \end{aligned} \qquad (6)
```
上式只对有限位置求和。有限点集的最后一点右移时 $`\mathcal R_i\gt0`$，立即矛盾。无限情形还要用一次稀疏性。

**稀疏点集中总有一个点，向右移动时受右边的阻碍任意小。** 记 $`n(R)`$ 为不超过 $`R`$ 的点数。由倒数可和，交换顺序得 $`\sum_{m\ge1} n(2^m)/2^m\lt\infty`$，故可取 $`R=2^m\to\infty`$ 使 $`n(R)\log R/R\to0`$，否则调和和发散。令 $`w=R/[3n(R)]`$，在前 $`n(R)`$ 个点中选取 $`Z_i-wi`$ 最小处。与首点比较知 $`Z_i\le R/3`$，并且
```math
 Z_j-Z_i\ge w(j-i)\qquad (i<j\le n(R)).
```
这里 $`w/\log R\to\infty`$，充分大时该点必可右移。右方所有距离的倒数和至多
```math
 \frac{1+\log n(R)}{w}+\frac32\sum_{Z_j>R}\frac1{Z_j}=o(1).
```
故 (6) 中右侧粒子的负贡献总和为 $`o(1)`$，左侧粒子的贡献非负，矛盾。选取顺序是先得到对每个合法固定点皆成立的 (6)，再在这张极限点集上选点，没有让有限行的一格误差随 $`i`$ 同时取极限。

于是全局最小点都有 $`\delta/h\to\infty`$。套用 §2 即证 (1)。

## 5. 边界

* 全局结论允许 $`C`$ 任意大但固定。格点结论只钉住相对位置，不声称当格距过粗时宏观仍为半圆，也不从本稿推出格点首隙的绝对常数。
* 只做局部检查时，须另行确认 $`\delta/h\to\infty`$。本稿没有假定每个格点局部最小点也是全局最小点。
* 这个加权模型与奇环不是同一个优化问题。二者可用同一个力差工具比较，并不建立两者全局冠军的对应关系。
