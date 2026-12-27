# 把最坏漏差从目标函数中分离出来

[加托研究入口](README.md) · [数学考古首页](../README.md) · [第八轮结论](seven-signs.md)

[第五轮总述](witness-size.md) · [有限反证上界](finite-witness.md) · [有理数界与实算](compress.md)

给一条曲线，最多看 $`m`$ 个点，最坏会低估整段误差多少？可以先把目标函数从问题里拿掉。下面的公式只用一组向量之间的内积，因此不依赖加托核的特定形式。

## 1　设定与结论

$`I`$ 是非退化实闭区间，$`v:I\to H`$ 是到实 Hilbert 空间的连续映射，$`M=\sup_I\|v_x\|`$。模型输出 $`Af(x)=\langle f,v_x\rangle`$，预算 $`\|f\|\le R`$，$`R>0`$。加托模型取[位置响应](finite-witness.md) $`v_x(t)=\sum_{n\ge1}e^{-intx}/n!`$。记

```math
D(h)=\min_{\|f\|\le R}\|h-Af\|_{\infty,I},\qquad
D_m(h)=\sup_{1\le|X|\le m}\min_{\|f\|\le R}\|h-Af\|_{\infty,X},\qquad
\Delta_m=\sup_{h\in C(I,\mathbb R)}(D(h)-D_m(h)).
```

$`\Delta_m`$ 是允许根据 $`h`$ 自由选择 $`m`$ 个位置时，仍可能漏掉的误差，不是固定格点的误差。

任取互异位置 $`x_i`$、符号 $`s_i=\pm1`$ 以及概率向量 $`p`$。写 $`u_i=s_i v_{x_i}`$，$`U z=\sum_i z_i u_i`$。将 $`p`$ 拆成若干非负向量之和，每一份最多使用 $`m`$ 个位置。定义

```math
C_m(p;U)=
\min_{\substack{\sum_J z^J=p,\ z^J\ge0\\
\operatorname{supp}(z^J)\subset J,\ 1\le |J|\le m}}
\sum_J\|Uz^J\|.
```

同一位置的质量可以分给多组，但不能变号。相同支撑的组可以合并，所以是有限维紧集上的最小值。若位置总数不超过 $`m`$，费用就等于 $`\|Up\|`$。

**精确公式。**

```math
\boxed{\Delta_m=R\sup_{X,s,p}\{C_m(p;U)-\|Up\|\}.}\tag{1}
```

上确界取遍所有有限配置。右边比较的是分组后分别取模再相加，与整组合起来只取一次模的差。各项都可由相关矩阵直接求值。这是按人物研究得到的通用工具，不把它归于加托。

## 2　为何是等号

### 2.1 任意目标的漏差都受它控制

对有限点集 $`X`$，其最佳残差为

```math
D_X(h)=\max_{\sum_i|c_i|\le1}
\left[\sum c_i h(x_i)-R\left\|\sum c_i v_{x_i}\right\|\right].
\tag{2}
```

由预算球的取值像与误差盒作凸分离即可，见[九点误差半径](nine-radius.md)。整段 $`D`$ 是 $`D_X`$ 对有限 $`X`$ 的上确界：取不断加密的网格，用 $`h,v`$ 在紧区间上的一致连续性即可。

若 $`D_X>0`$，最大方向可选 $`\sum|c_i|=1`$。取 $`p_i=|c_i|`$，$`s_i=\operatorname{sign}c_i`$，零项删去。对任何一份 $`z^J`$，由 (2) 及齐次性，

```math
\sum_i z^J_i s_i h(x_i)\le R\|Uz^J\|+\|z^J\|_1 D_m(h).
```

求和，再取最小代价，即得 $`D_X-D_m\le R(C_m-\|Up\|)`$。当 $`D_X=0`$ 时上界自动成立。让网格加密即可。

### 2.2 每一份分组损失都能做出一条连续曲线来见证

在非负锥上延用同一 $`C_m`$，它凸、正齐次，并且关于 $`\ell^1`$ 距离的 Lipschitz 常数至多 $`M`$。确实，减质量时按该坐标各组的原份额同比减掉，补质量时用单点组，三角不等式给出改变量上界；再交换前后两向量。可只取 $`p_i>0`$（删去零项）。

在 $`p`$ 处取一个支撑线性泛函 $`\beta`$。由齐次性和 Lipschitz 性，

```math
\beta\cdot p=C_m(p;U),\qquad
|\beta_i|\le M,\qquad
\beta\cdot z\le \|Uz\|\quad(z\ge0,\ |\operatorname{supp}z|\le m).
```

最后一式表明：对任一组 $`J,\ |J|\le m`$，有 $`\|f_J\|\le R`$，使 $`\langle f_J,u_i\rangle\ge R\beta_i`$（$`i\in J`$）。否则将有限维紧凸取值像与 $`R\beta_J+\mathbb R_+^J`$ 分离，所得法向量非负，恰与最后一式矛盾。

固定 $`\tau>RM`$，在各节点指定 $`h_i=s_i(\tau+R\beta_i)`$。则

```math
\tau-2RM\le s_i(h_i-Af_J(x_i))\le\tau
\qquad(i\in J),
```

故这些节点的绝对误差不超过 $`\tau`$。

**不能只验证原来的节点，还要防住区间上的所有其他选点。** 由 $`v`$ 的一致连续性，可取共同小半径 $`b>0`$，使各节点邻域互不相交，且对 $`0\le r\le b`$，$`R\omega_v(r)\le\tau-RM`$。这里 $`\omega_v`$ 为 $`v`$ 的连续模。在第 $`i`$ 个邻域令 $`h(x)=\lambda(|x-x_i|)h_i`$，其余处为零。若 $`v`$ 是 Lipschitz 映射，可用三角帽 $`\lambda(r)=1-r/b`$，将 $`b`$ 再缩小到 $`R\,\mathrm{Lip}(v)b\le\tau-RM`$。一般连续情形取

```math
\lambda(r)=(1-r/b)\left[1-\frac{R\omega_v(r)}{\tau-RM}\right].
```

此时 $`R\omega_v(r)\le(1-\lambda(r))(\tau-RM)`$。对任意 $`m`$ 个测点，只把它们碰到的那些帽子的编号放进 $`J`$。沿用这组中心的 $`f_J`$，帽内有

```math
|h(x)-Af_J(x)|\le\lambda\tau+(1-\lambda)RM+R\omega_v(r)\le\tau .
```

帽外由 $`RM<\tau`$ 保证。故 $`D_m(h)\le\tau`$。而在全部中心用系数 $`p_i s_i`$ 检验，(2) 给 $`D(h)\ge\tau+R(C_m-\|Up\|)`$，下界得证。对 Lipschitz 映射，这里的 $`\tau`$ 可以统一取 $`2RM`$（$`M>0`$）；若 $`M=0`$ 公式显然成立。

## 3　不用枚举所有连续目标，怎样双向逼近

定义 $`W(X)`$ 为给定有限位置网格时，放入各位置的正负两个标签，在 (1) 中对 $`p`$ 取最大（暂不乘 $`R`$）。同位置同符号重复时可合并；拆回时每一组可按各重复质量的比例随机选一个标签展开成多个小组，保持费用及支撑大小。正负标签若在同一位置，不要直接抵消；把重合位置轻微错开，代价连续趋回原值。因此有限标签问题的值不大于 $`\Delta_m/R`$。

若各向量移动至多 $`\delta`$，不论怎样拆分，各份质量合计 1，故 $`C_m`$ 和 $`\|Up\|`$ 各变至多 $`\delta`$。网格填充距离为 $`b`$ 时，把任意配置按最近点舍入，保留符号标签，得到

```math
W(X)\le \Delta_m/R\le W(X)+2\omega_v(b).
```

再在概率单纯形上取 $`\ell^1`$ 网格，覆盖半径为 $`\eta`$，只再付 $`2M\eta`$。每个 $`C_m`$ 是一个有限二阶锥问题，也能只用枚举来夹逼：当 $`p_i`$ 有理，枚举每个坐标分给包含它的组的有理份额，用足够细的共同分母逼近，保持非负与总和；按全体坐标与分组的总 $`\ell^1`$ 舍入量乘 $`M`$ 控制误差。此方法不依赖被测曲线的连续模，但代价可能很高。这里算的是**最坏漏差本身**，不是从黑箱找出反证位置。

## 4　同一尺度上的几何上下界

令

```math
w_q=\inf_{\dim V\le q}\sup_{x\in I}\operatorname{dist}(v_x,V)
```

为位置响应集合的 Kolmogorov 宽度。令 $`n=m+1`$，则

```math
\boxed{
\frac{R w_m}{2(m+1)^3}\le\Delta_m
\le R\min_{0\le q<m}\frac{w_q}{\sqrt{\lfloor m/(q+1)\rfloor}}.
}\tag{3}
```

取 $`q=m-1`$ 就是[投影上界](finite-witness.md)；取 $`q=0`$ 给 $`RM/\sqrt m`$。下界只差一个多项式因子，在本问题的指数尺度上该因子不改变主阶。

**上界证明。** 取 $`\dim V\le q`$，正交投影 $`P`$，最大投影余量为 $`\delta`$。在保持总质量 1 和 $`PUz=PUp`$ 的非负向量多面体内，将 $`p`$ 写成极点的凸组合。每个极点至多 $`q+1`$ 个非零坐标，否则在支撑内沿约束零空间作两个方向的小扰动。按这些凸组合权重，独立抽 $`k=\lfloor m/(q+1)\rfloor`$ 次取平均 $`Z`$。它至多有 $`m`$ 个非零坐标且 $`\mathbb E Z=p`$。因每个极点的正交余部模至多 $`\delta`$，独立平均给出

```math
C_m(p;U)\le\mathbb E\|UZ\|
\le\sqrt{\|Up\|^2+\delta^2/k}
\le \|Up\|+\delta/\sqrt k .
```

首个不等式把每种结果乘其概率当成一份，再合并同支撑的份额。代入 (1) 并对 $`V`$ 取下确界。

**下界证明。** 若 $`w_m=0`$ 则无需证明。否则取使 $`n`$ 个向量 Gram 行列式最大的节点 $`x_1,\ldots,x_n`$；由紧性存在，且行列式为正。记 $`v_i=v_{x_i}`$，$`P_{-i}`$ 为投到其余 $`n-1`$ 个向量张成空间的正交投影，令

```math
r_i=\|(1-P_{-i})v_i\|,\qquad u_i=(1-P_{-i})v_i/r_i .
```

固定其余各点只换第 $`i`$ 个点，行列式等于其余向量的 Gram 行列式乘新点残差平方。故每个 $`r_i`$ 均不小于 $`w_m`$。

取符号 $`\sigma_i=\pm1`$ 使 $`w=\sum_i\sigma_i u_i`$ 的模最大。翻转任一符号不增模，展开模平方得 $`\sigma_i\langle w,u_i\rangle\ge1`$。写 $`w=\sum_i c_i v_i`$，$`B=\|w\|\le n`$。因 $`c_i=\langle w,u_i\rangle/r_i`$，

```math
 \sum|c_i|\le B^2/w_m,\qquad
0<q_*:=\max_i\|P_{-i}w\|\le\sqrt{B^2-1}.
```

其中 $`\sum_i|\langle w,u_i\rangle|=\langle w,\sum_i\sigma_i u_i\rangle=B^2`$；$`q_*>0`$ 因 $`n\ge2`$ 且 $`w`$ 不是零向量。

下面这一步对任何互异且线性无关的节点，以及系数均非零的任意 $`w=\sum c_i v_i`$ 都成立。设 $`q\ge q_*`$ 且 $`q<B`$。令

```math
h_i=\operatorname{sign}(c_i)\tau+R\langle w,v_i\rangle/q,\qquad \tau>RM .
```

每删去一个 $`i`$，取 $`R P_{-i}w/q`$ 就在其余位置达到误差 $`\tau`$。仍按第 2 节作帽子延拓，保证整段任取至多 $`m`$ 点也都通过。全部中心则用 $`c/\sum|c_i|`$ 见证

```math
\boxed{\Delta_m\ \ge\ R\frac{B^2/q-B}{\sum|c_i|}.}\tag{4}
```

在最大体积构造中取 $`q=q_*`$，有 $`B^2/q-B\ge B-q\ge1/(2B)`$。合并即得 (3)。

**平滑目标。** 帽子只保证连续。由于 $`D,D_m`$ 都对一致范数 1-Lipschitz，任意一致稠密的曲线族（如多项式）给出的最坏漏差上确界也完全一样。要求“任取少一个点连零误差都能过”时，应使用[正交均值的光滑构造](sharp-witness.md)，不能把帽子论证里用到的正容差直接设成零。
