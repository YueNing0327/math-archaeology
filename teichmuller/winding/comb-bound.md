# 能同时控制多少条缝？共线构造的显式范围

这是[任意多条独立窄缝](comb.md)的定量补充。沿用其中符号、每对的先远后近编号及式 (1)–(10)。下面的阈值故意留有余量。

**定理。** 设 $`m\ge1`$，取
```math
 \boxed{L\ge256m,\quad \varepsilon=e^{-L},\quad
 M_j=N_j-\tfrac12\ge L,\quad N_j\in\mathbb Z.}
```
则能在单位盘内放置 $`2m+1`$ 个半径均为 $`\varepsilon`$ 的共线圆洞，使真最优绕数恰为
```math
 (0;\ 1-N_1,N_1;\ \ldots;\ 1-N_m,N_m)
```
及其整体互补。$`N_j`$ 可以独立指定，无需彼此可比；各对的中点和缝宽则要联合调节。在整个范围内 $`|E_*-L/4|\lt.01`$。

此处 $`\log(1/\varepsilon)`$ 只需随缝数线性增加，就足以支持独立控制。不是说线性增长是必要的，也不是说固定一个 $`\varepsilon`$ 就能装入任意多对。

## 1. 最小间距：在两个平衡点之间看一次零点

取原稿的
```math
 \frac{L}{8M_j}\le\sigma_j\le\frac L{2M_j},\quad
 d_j=\frac{\sinh\sigma_j}{\sigma_j}\in[1,2],\quad
 \xi_j=\sum_{k\ne j}\frac{d_k}{\xi_j-\xi_k}.
```
有序解的唯一性和连续性由原稿 §3 的严格凸势给出。记
```math
 T(z)=\sum_j\frac{d_j}{z-\xi_j},\qquad D=\sum_jd_j.
```
将平方交叉项部分分式分解，再用平衡方程，有
```math
 T(z)^2=\sum_j\frac{d_j^2}{(z-\xi_j)^2}+2(zT(z)-D).
```
相邻平衡点间有 $`T(z)=0`$。若间距为 $`s`$，零点距左端为 $`v`$，则
```math
 4m\ge2D\ge v^{-2}+(s-v)^{-2}\ge8/s^2.
```
同时将平衡方程乘 $`d_j\xi_j`$ 求和，得 $`\sum_j d_j\xi_j^2=\sum_{j\lt k}d_jd_k\le2m(m-1)`$。所以取 $`x_j=\xi_j+y_j`$、$`|y_j|\le1/(8\sqrt m)`$ 时，全盒内
```math
 |x_j|\le2m,\qquad |x_j-x_k|\ge1/\sqrt m\quad(j\ne k).
```
$`m=1`$ 时间距条件为空。由主稿 (5)，在 $`y_j`$ 的两面，$`G_j`$ 具有相应符号且绝对值至少为 $`1/(8\sqrt m)`$。

## 2. 所有误差常数保持一致

沿用 $`r=\sqrt\varepsilon,\ \ell=\sqrt{L\varepsilon r},\ \alpha=\ell/r,\ \beta=\varepsilon/\ell`$。有
```math
 \alpha=\sqrt L e^{-L/4}<L^{-10},\quad
 \beta=\alpha/L,\quad r=\alpha\beta .
```
第一条在 256 处成立，其后 $`L^{10.5}e^{-L/4}`$ 递减。记 $`a_j=r+\ell x_j`$。人工圈内、外半径分别取 $`4\varepsilon`$ 与 $`R=\ell/(3\sqrt m)`$。内圈包住本对，两圈之间无其他洞，且
```math
 \log\frac R{4\varepsilon}=\frac L4+\frac12\log(L/m)-\log12
 \ge L/4+\log(4/3). \qquad (A)
```
所有中点都在 $`(.99r,1.01r)`$ 内，各对连同人工圈互不相交。因 $`b_j=\varepsilon\cosh\sigma_j\lt2\varepsilon`$ 且 $`\sigma_j\gt0`$，同一对也严格分离。

**边界展开。** 沿用主稿的 $`U_0,V_j,U,W,P_j`$，有
```math
 \left\|W-2\beta\sum_jG_jP_j\right\|_\infty\le200m^3r,
 \qquad \|W\|_\infty\le13m^2\beta . \qquad (B)
```
具体地，在 $`z=a_j+\varepsilon w,\ |w|\le3`$ 处，$`U_0`$ 的展开用
$`|\log|1+v|-\Re v|\le |v|^2`$（$`|v|\le1/2`$），$`v=\alpha x_j+rw`$，故 $`|U_0+2\beta x_j|\le24m^2r`$。对 $`k\ne j`$，把 $`V_k`$ 写成
```math
 \frac1{\sigma_k}\int_{-c_k}^{c_k}\Re\frac{dt}{z-a_k+t},
 \qquad c_k=\varepsilon\sinh\sigma_k .
```
将分母替为 $`a_j-a_k`$ 后，主项是 $`2\beta d_k/(x_j-x_k)`$。因 $`|z-a_j|+c_k\le5\varepsilon`$，余项至多 $`40\varepsilon^2/|a_j-a_k|^2\le40m\beta^2`$。在中央及外圈上各项至多 $`8r`$。最大值原理给第一界，再用 $`|G_j|\le2m+2m\sqrt m\le4m^2`$ 给第二界。

**通量方程。** 由 (A) 的试探能量，$`C_{jj}\le4/L`$。主稿 §4 的能量下界 $`v^\top Cv\ge\|v\|_\infty^2/(L+\log 2)`$ 应用于 $`v=C^{-1}e_j`$，给出 $`(C^{-1})_{jj}\le L+\log2`$；正定性使非对角元的绝对值也不超过该数。所以 $`\|C^{-1}\|_\infty\le2mL`$。由 (B) 及 $`\partial_nP_j`$ 的绝对通量 $`2C_{jj}`$，
```math
 \left\|\frac{C^{-1}Q}{2\beta}-G\right\|_\infty
 \le1600m^4\alpha<\frac1{8\sqrt m}.
```
故所需面符号严格成立。

中央环领的均值斜率给
```math
 |LA/2-1|\le13m^2\beta/(1/2-\log2/L)\le39m^2\beta.
```
在本对以外各圈 $`|V_j|\le8\sqrt m\,\beta\lt1/2`$。远洞自身电容 $`C_{j,+}`$ 由双极场互易给 $`1/\sigma_j\ge C_{j,+}/2`$（本圈值 1、同对近圈值 $`-1`$）；其余显式场在本远洞上的净通量均为零。因此
```math
 |\sigma_jB_j-1|\le2\sigma_j C_{j,+}\|W\|_\infty\le52m^2\beta .
```
两条相对误差都小于 $`.01`$，故 $`J_j=B_j/(2A)`$ 与 $`L/(4\sigma_j)`$ 之比在 $`(.9,1.1)`$ 内。这保证 $`M_j-J_j`$ 在上下两面分别严格负、正。按主稿的矩形介值论证，存在同一构型使 $`Q=0,\ J_j=M_j`$。候选误差 $`E_c=1/(2A)`$ 满足 $`|E_c-L/4|\le 11m^2\alpha\lt.01`$。

## 3. 用一次对数能量估计排除所有非零团间转移

记真实竞争者的误差范数为 $`E\le E_c`$，中央周期为 $`p_0`$，各对净周期为 $`q_j\in\mathbb Z`$，$`q=\sum_jq_j`$。外环和中央领圈的对数宽度均为 $`L/2-\log 2`$，故半奇整数 $`p_0+q`$ 和 $`p_0`$ 的绝对值只能是 $`1/2`$。整体取补令 $`p_0+q=-1/2`$，则 $`q=0`$ 或 $`-1`$。

用主稿 §6 的洛朗分拆，但保留全部实际中点距离，不逐项吞进余量。令 $`T_j`$ 是第 $`j`$ 对半径 $`4\varepsilon`$ 人工圈的圆均值，$`C_*`$ 是外圈均值极限。则
```math
 T_j-C_*=-\tfrac L2p_0+q_j\log(4\varepsilon)
       +\sum_{k\ne j}q_k\log|a_j-a_k|+e_j,\qquad |e_j|<.01 . \qquad (C)
```
为核对误差，在外环、中央领圈和 (A) 各领圈直接对真实调和误差作傅里叶两端消元。各内外半径比小于 $`1/3`$，故外正则项及各主部的归一化系数模均不超过 $`3E`$。在 $`a_j`$ 读值时，外正则项、中央主部的级数公比分别为 $`a_j,\varepsilon/a_j`$，其几何和合计至多 $`5r`$；其他团主部的公比至多 $`4\sqrt m\,\beta`$，各几何和至多 $`8\sqrt m\,\beta`$。本团主部均值为零。加上 $`\log a_j`$ 换成 $`-L/2`$ 的误差，得
```math
 |e_j|\le2m\alpha+3E(5r+8m^{3/2}\beta)<.01.
```
这里完全没有对单个洞的绕数大小作先验假设。

令 $`S=\sum_j q_j^2`$。在每个半径 $`R`$、中心 $`a_j`$ 的圆上均布质量 $`q_j`$，再在半径 $`3m\ell`$、中心 $`r`$ 的大圆上均布质量 $`-q`$。这些小圆两两分开，且落在大圆内。总质量为零的有符号测度 $`\nu`$ 满足
```math
 \iint\log|z-w|\,d\nu(z)d\nu(w)\le0 .
```
确切地说，取 $`P(z)=\int\log|z-w|d\nu(w)`$，则 $`\Delta P=2\pi\nu`$。势在各圆上连续，在无穷远为 $`O(1/|z|)`$，分片积分后左边就是 $`-\int|\nabla P|^2/(2\pi)`$。每个均匀圆的势在内部等于质量乘对数半径，在外部等于中心点源。展开得
```math
 \sum_{j\ne k} q_j q_k\log|a_j-a_k|
 \le -S\log R+q^2\log(3m\ell).
```

把 (C) 乘 $`q_j`$ 再求和。用 $`|q|=q^2`$、$`\sum|q_j|\le S`$、$`-p_0q/2=q^2/4`$ 和 $`|T_j|,|C_*|\le E`$，得到
```math
 0\le \left[E+.01-\log\frac{R}{4\varepsilon}\right]S
      +\left[E+\tfrac L4+\log(3m\ell)\right]q^2.
```
第一项系数由 (A) 小于 $`.02-\log(4/3)\lt0`$。第二项系数不超过 $`-L/4+.01+\log(3L^{3/2})\lt0`$。所以 $`S=0`$，每一对的净周期都必须为零。由主稿 §2 的支撑点唯一性，只有指定绕法和整体互补能最优，证毕。

[标量复核](verify_comb.py)只验证估计中的常数和几个具体算例，不替代这个连续参数证明。
