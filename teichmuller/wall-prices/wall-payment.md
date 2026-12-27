# 怎样把移到底部省掉的墙补回来

**定理。** 在每个有限维数 $`n\ge2`$，对每张系数严格为正的矩阵和每个共同指数 $`1\le p\le5.011`$，都存在一个居中的轴平行盒，在所有正有限体积、有限周长的形状中使单位费用最小。特别地，$`p=4`$ 和 $`p=5`$ 时给定体积的最优形状唯一到零测差异。本篇不主张 $`5.011`$ 是临界点。

前一篇给的是压到底之后的保证。本篇证明撤销压缩不会毁掉它。诀窍是区分两种情况：如果只有少数线段悬在外面，它们通常跟贴底的邻居错开，能从交叠的减少中付费；如果大量线段同时悬空，就真会产生一整片额外的墙。两笔费用不能重复使用。

## 1. 要证的单行式

先固定 $`p=5.011`$ 或 $`p=5`$，各自使用[常数证明](price-constants.md)中同一套 $`c,d,a,S`$，置 $`\gamma=1-1/p`$。在正象限取有界集合 $`H`$，沿收费方向 $`i`$ 的截线记为 $`A_y`$，$`y=x_{\widehat i}`$，假设几乎每条线是有限个区间的并。零端点忽略；每个正端点按 $`w(x)=(\sum a_j|x_j|^p)^{1/p}`$ 收费，$`a_j\gt0`$。沿 $`y`$ 积分得 $`P_i^+(H)`$。这里无下标的 $`a`$ 是分段常数，带下标的 $`a_j`$ 是单价系数。

记 $`U_i=1`$，其余 $`U_j`$ 独立均匀于 $`[0,1]`$。仍用[投影余量定理](projection-rebate.md)的记号
```math
F=\mathbb E w(U),\quad q_j=\mathbb E[U_j\partial_j w(U)],\quad
Q=\sum_{j\ne i}q_j,\quad b_j=q_j-\widehat q_j,\quad
\widehat Q=\sum_{j\ne i}\widehat q_j .
```
目标是
```math
\boxed{\quad
P_i^+(H)-F|H|+Q\mathcal L_i^*(H)
-\sum_{j\ne i}q_j\mathcal L_j^*(H)\ge0.
\quad}
\qquad (1)
```
其中每根截线 $`A`$ 的报价为 $`|A|\log |A|-\delta(A)`$，
```math
\delta(A)=\inf_{t\ge0}\{c|A\setminus[0,t]|+d|[0,t]\setminus A|\}.
```
同一指数下，所有行必须共用这一个报价。下文调节的只是证明中费用如何拆分，**不**改动 $`\delta`$。

设 $`D=\{y:|A_y|\gt0\}`$，$`E\subset D`$ 为非初始区间的那些底点。令 $`r_y=|A_y|`$，$`g_y=\mathrm{ess\,sup} A_y-r_y`$ 为最远端之前的总空隙长。记 $`\Delta=\int_D\delta(A_y)\,dy`$。有
```math
\delta(A_y)\le\min\{c r_y,d g_y\},\qquad \delta(A_y)=0\quad(y\notin E).
```

把 $`H`$ 沿 $`i`$ 压到底得到 $`H^\circ`$。原来最远的端点足付 $`w(r_y,y)`$。对 $`y\in E`$，其余正端点至少一个，坐标之和不小于 $`g_y`$：每个空隙可由其右端控制。范数三角不等式和坐标单调性说明额外端点费至少是 $`w(g_y,y)`$。于是
```math
P_i^+(H)\ge\int_D w(r_y,y)\,dy+\int_E w(g_y,y)\,dy.
\qquad (2)
```

对 $`j\ne i`$，记 $`L_j^D,L_j^E`$ 分别为两个底集的第 $`j`$ 向截长。定义两个不含错位修正的量
```math
R_j(H)=\int_D L_j^D\,dy-|H|+\mathcal L_i(H)-\mathcal L_j(H),
\qquad B_j=\int_E L_j^E\,dy .
```
$`\mathcal L`$ 对每条线只积 $`|A|\log|A|`$。这里 $`B_j`$ 仅指坏底截长平方的积分，不是法向证明里的随机变量。

由[法向报价 §6](normal-price.md)，$`\mathcal L_j^*(H^\circ)\ge\mathcal L_j^*(H)`$。对 $`H^\circ`$ 用[投影余量定理 (3)](projection-rebate.md)。因 $`\mathcal L_i(H^\circ)=\mathcal L_i(H)`$，且
```math
R_j^*(H^\circ)+\mathcal L_j^*(H^\circ)-\mathcal L_j^*(H)
=R_j(H)+\int\delta(\text{第 }j\text{ 向截线})\ge R_j(H),
```
把截长报价增量中的 $`b_j`$ 部分并入上式，剩下的 $`\widehat q_j`$ 部分非负，可舍。因此只要证明
```math
\boxed{\quad Q\Delta\le\sum_{j\ne i} b_j R_j(H)+\int_E w(g_y,y)\,dy.\quad}
\qquad (3)
```

## 2. 交叠与额外墙：一个不带幂指数的配对引理

对任一 $`M\ge1`$，若 $`M\max(c,d)\le1`$，则每个 $`j\ne i`$ 都有
```math
M\Delta\le R_j(H)+(e^{Mc}-1) B_j.
\qquad (4)
```
固定其余 $`n-2`$ 个坐标，在 $`(x_i,x_j)`$ 平面内把 $`x_j`$ 简写作 $`y`$。仍用 $`D,E`$ 表示这一片的底集。设 $`L=|D|`$、$`b=|E|`$，$`\beta(x)=|\{y:x\in A_y\}|`$，$`x=x_i`$。略去 $`L=0`$ 的片。令 $`\psi(z)=1-z+z\log z`$。在本片，$`B_j=b^2`$，且
```math
R_j=\int_D L\psi(r_y/L)\,dy+\int\beta(x)\log\frac L{\beta(x)}\,dx .
```
后一项由 $`-\log u\ge 1-u`$ 及 Fubini 至少为
```math
\frac1{2L}\int_{D\times D}|A_y\triangle A_z|\,dy\,dz
\ \ge\ \frac{L-b}{L}\int_E M\delta(A_y)\,dy .
```
最后只保留一好一坏的配对，好线 $`A_z`$ 是初始区间，可作为 $`\delta`$ 的比较对象。

第一项只保留坏线。由 $`\psi(z)\ge Mc\,z-(e^{Mc}-1)`$（在 $`z=e^{Mc}`$ 处的切线），以及 $`\psi\ge0`$，
```math
\int_D L\psi(r_y/L)\,dy
\ge \frac bL\int_E M\delta(A_y)\,dy-(e^{Mc}-1)b^2 .
```
两式相加，恰好把坏线份额和好线份额拼成 1。对其他坐标积分即得 (4)。此论证只用总长和对称差，不要求悬空截线是完整单段。

## 3. 怎样同时用高度和投影，且不重复计费

令 $`r_0=a_i^{1/p}`$，$`W=w(1,\ldots,1)`$，$`s=r_0/W`$。对任意 $`0\le t\le1`$，令 $`K(t)=(1-t^{1/\gamma})^\gamma`$。二维 Hölder 不等式给出
```math
w(g_y,y)\ge t r_0 g_y+K(t)w(0,y).
```
还需要投影界
```math
\int_E w(0,y)\,dy\ \ge\ \sum_{j\ne i}q_j B_j .
\qquad (5)
```
证明与[投影余量 §3](projection-rebate.md)的投影界类似，但切点要选准。将 $`E`$ 逐轴压到底部，左侧只降，右侧各截长平方积分只升。对所得下集，$`w(0,\cdot)`$ 有递减差分，用[下集独立化](../norm-frontier/downsets.md)将各坐标换成 $`U_j L_j^E`$ 不增积分。接着用整个 $`w`$ 在 $`(1,U_{\widehat i})`$ 的凸支撑平面，而不是在 $`(0,U_{\widehat i})`$ 取切线。一次齐次性给出
```math
w(0,(U_jL_j^E)_j)\ge\sum_{j\ne i}U_jL_j^E\partial_j w(U).
```
取平均即证 (5)。所以
```math
\int_E w(g_y,y)\,dy\ge \frac{t r_0}{d}\Delta+K(t)\sum_{j\ne i}q_jB_j.
\qquad (6)
```

由 (4)、(6)，只需同时找到 $`M,t`$ 使
```math
M\max(c,d)\le1,\qquad
M(Q-\widehat Q)+t r_0/d\ge Q,\qquad
(e^{Mc}-1)b_j\le K(t) q_j\quad(j\ne i).
\qquad (7)
```
这里 $`M,t`$ 可以依赖整行，但不得随不同截线变动。

## 4. 两组参数为何覆盖任意矩阵和维数

令 $`X=w(U)^p/a_i\ge1`$。在 $`\widehat q_j`$ 与 $`q_j`$ 的期望内，被积函数之比为
```math
\frac{X^\gamma-1}{\gamma(X-1)}
\ \ge\ X^{\gamma-1}=\frac{r_0}{w(U)}\ge s .
```
第一步由凹函数的弦斜率不小于右端导数。因此 $`b_j\le(1-s)q_j`$。另由[法向系数公式](normal-price.md)与 Euler 公式，
```math
\widehat Q=\frac{r_0-\mathbb E\partial_i w(U)}{\gamma}\le \frac{r_0}{\gamma},
\quad Q=F-\mathbb E\partial_i w(U)\ge W/2-r_0 .
```
最后用了 $`\partial_i w\le r_0`$ 和 Jensen 不等式 $`F\ge w(\mathbb E U)\ge W/2`$。

- 若 $`s\ge S`$，取 $`M=1,\ t=d/\gamma`$。因 $`r_0/\gamma\ge\widehat Q`$，(7) 中间式成立。
- 若 $`s\lt S`$，令 $`u=s/[\gamma(1/2-s)]`$，则 $`0\le\widehat Q/Q\le u\lt1`$。取
```math
  t=a,\qquad M=1+(1-a\gamma/d)\frac{u}{1-u}.
```
  因 $`0\lt a\gamma/d\lt1`$，
```math
  (M-1)(Q-\widehat Q)\ \ge\ (1-a\gamma/d)\widehat Q
  \ \ge\ \widehat Q-a r_0/d .
```
  所以 (7) 中间式仍成立。

现在 (7) 只剩 $`M\max(c,d)\le1`$ 和 $`(1-s)(e^{Mc}-1)\le K(t)`$。下表两行分别通过[完整区间核验](price-constants.md)，每行还同时满足法向条件 (1)（见[投影余量](projection-rebate.md)）。**不要把两行的常数混用。**

| $`p`$ | $`c`$ | $`d`$ | $`a`$ | $`S`$ |
|---:|---:|---:|---:|---:|
| $`5`$ | 0.652 | 0.151 | 0.14 | 0.03 |
| $`5.011`$ | 0.65753 | 0.15112 | 0.1405 | 0.0336 |

这就证明了 (7)，依次得到 (3) 和单行式 (1)。这里没有用某个共同的维数上限，也没有假定一行中只能有两个非零系数。

## 5. 从单行回到所有形状

令 $`w_i`$ 是各方向自己的严格正系数行，所有行取同一个表内指数。先在轴平行盒中求最优半边比，再对角换元使最优盒成为单位盒。此过程保持幂范数类和单位费用；最优盒存在，并有
```math
\sum_{j\ne i}q_{ij}=\sum_{j\ne i}q_{ji},\qquad C=\sum_i F_i ,
```
其中 $`C`$ 是盒中最小单位费用，见[盒归一化与平衡流](../high-limit/threshold.md)。对同一个 $`H`$ 用每一行的 (1)，**每次都从原始截线出发**，而非依次改变形状。平衡使每个 $`\mathcal L_j^*(H)`$ 的总系数为零，故 $`\sum_i P_i^+(H)\ge C|H|`$。

对任意有限周长、正有限体积的全空间集合，按开象限反射到正象限，再截于 $`(0,R)^n`$。一维 BV 切片保证几乎每条线模零为有限个有界区间的并。截断在每条保留的射线上只会删掉一些端点，或把一个远端移近，不会使端点费用增加。各象限的严格正端点在原始整条直线上不重计，零处真跳点的费用非负可舍。因此原始总费至少为 $`C`$ 乘以截断后的体积。令 $`R\to\infty`$ 即得全空间结论，无需在无界集合上分别处理可能发散的熵。

最后用[指数单调性定理](../high-limit/threshold.md)从 $`5.011`$ 传到全部 $`1\le p\le5.011`$，并由该文 §8 得到所有严格低于 $`5.011`$ 的指数的唯一性和定量稳定性。单独列出 $`p=5`$ 的证书是为了给整数情况一条更短的独立路径；不能把这里的两组数值直接套到接近 1 的指数。

**为什么下界可以写成严格不等式？** 在 $`p=5.011`$ 那套证书中，固定 $`c,d,a,S`$ 和已用的多项式细分。对附近的 $`p\in(5,6)`$，[常数证明 §3](price-constants.md)使用的多项式上界仍有效，系数连续依赖 $`p`$。所有已验子区间上只有有限多个 Bernstein 系数，全部严格为正。两档参数的分母、单调性条件、指数与幂比较也只有有限个严格条件，关于 $`p`$ 连续。故存在与维数无关的 $`\varepsilon\gt0`$，同一证明对 $`5.011+\varepsilon`$ 仍成立。这也让 $`5.011`$ 本身落在稳定性定理的适用范围内。这里没有给 $`\varepsilon`$ 指定未经复算的数值。

结合[矩形台阶极限](../high-limit/rect-limit.md)，得到
```math
\boxed{\displaystyle 5.011<\inf_{n\ge2}p_n\le p_{\mathrm{rect}}<5.0749425176690578 .}
```
这回答了两个先前未定的整数，也把剩余问题压缩到了宽度不到 $`0.064`$ 的区间。没有声称已证明右端恰为真值。
