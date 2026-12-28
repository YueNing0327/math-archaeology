# 沿极值方向移动空球：一次秩一更新，兼管丢一轴的分支

[有理标量核验](shifted_ball.py) · [输出](shifted_ball.txt) · [上一轮球心余量](strict_variance.md) · [洛伦兹引理](lorentz_descent.md)

想象一条方向给出了每个小袋的最低报价。把长度平方以后，报价可以变成一族不能被合法小袋碰到内部的球。球心沿这条方向走，半径也跟着变化。**不必把球心选在整份配重的平均向量上。** 让球心再向前走一点，可以利用未中心化二阶矩里已经付过的那部分方向代价。

这里还有一个容易丢掉的分支。如果用来挑第一张面的二次型不正定，原来的空球法只能退回另一个上界。现在把这个坏方向从协方差中消掉，用同一个公式再算，两个分支可以一起排除。以下是本线推导，不是加托手稿原文。

## 1　结论与量词

采用[固定单位模型](quantitative-gaps.md)的记号，$`v_x(\omega)=\exp(e^{-i\omega x})-1`$，$`x=1+t/128`$。**以下把所有响应和长度放大 1000 倍**。令 $`U_i=1000s_i v_{x_i}`$，$`s_i=\pm1`$，$`C_7(q)`$ 为保持每点符号的非负分组费用，每袋至多七项、计算完整向量长度。$`P_0`$ 投到格号

```math
 (0,8,24,43,63,84,103,120,128)
```

的九个原响应张成空间。对任何固定有限清单和正交投影 $`P\succeq P_0`$，取

```math
 \delta=\max_{p\in\Delta}\{C_7(p)-\|PUp\|\}.
```

若 $`\delta>1`$，则**每个达到最大值的配重**满足下表。若同一例适用多行，取最小值。

| 投影 | 清单长度 | $`z=\\vert PUp\\vert `$ 严格小于 | 原单位 |
|---|---|---:|---:|
| $`P_0`$ | 任意有限 | 1.835 | .001835 |
| 任意 $`P\succeq P_0`$ | 任意有限 | 1.884 | .001884 |
| 恒等 | 至多九项 | 1.737 | .001737 |

这是极值配重的必要条件，不能说每个投影长度超过表值的配重都已过线。相较[上一轮单侧上端](one_sided_price.md)的 1.990，本表将区间进一步缩短，未给出全段千分线结论。

## 2　一次降到九个独立投影列

只考虑 $`z`$ 至少为表值的反设，故 $`z>0`$，删去零质量项。置 $`g=PUp/z`$。在 $`p`$ 处取 $`C_7`$ 的支撑线性泛函，减去 $`\|PUq\|`$ 后同样在 $`p`$ 取最大值。沿概率单纯形切面求导、再代 $`p`$ 定常数，得

```math
 C_7(q)\ge\delta+\langle g,Uq\rangle>1+\langle g,Uq\rangle \tag{1}
```

对这个正支撑上所有概率 $`q`$ 成立，见[上轮极值论证](empty_ellipsoid.md)。
取一个包含 $`g`$、值域包含于 $`P`$ 值域内的正交投影 $`J`$，写 $`Y_i=JU_i`$。这样 $`\langle g,Y_i\rangle=\langle g,U_i\rangle`$ 且 $`Yp=zg`$。沿用[八个相邻和](three-secants.md)的投影 $`W`$ 和[九维余长](two_constants.md)，记 $`E=0.617^2`$。各行的选择保证

```math
 \|Uq\|^2\le(1+\eta)\|Yq\|^2+D .\tag{2}
```

| 行 | $`J`$ 的值域 | $`\eta`$ | $`D`$ |
|---|---|---:|---:|
| 第一行 | $`\operatorname{ran}P_0`$ | .006 | .195 |
| 第二行 | $`\operatorname{span}(\operatorname{ran}W,g)`$ | 0 | $`E`$ |
| 第三行 | 全空间 | 0 | 0 |

第二行因为 $`W\preceq P_0\preceq P`$，且每列在 $`W`$ 外长度至多 $`0.617`$。第二行并不要求 $`J\succeq P_0`$。

在 $`Yb=g,\ b\ge0`$ 下最小化 $`\sum b_i`$，取一个顶点解。已有 $`p/z`$ 可行，故最小值至多 $`1/z`$，且因有界质量截面紧而能取到。正列必独立，否则沿零关系双向扰动，违背顶点性。归一化这个解，记新质量为 $`p'`$，有

```math
 Yp'=Zg,\qquad Z=1/\textstyle\sum b_i\ge z.
```

新支撑至多九项（第三行用原清单项数），仍有 (1)，但不要求 $`p'`$ 是原问题的极值。第一行中由[十六轮平方上界](directional_certificate.md)，记

```math
 A=2.34306^2,\qquad (1+Z)^2<C_7(p')^2\le A+Z^2,
```

故 $`Z<2.245`$；另外两行 $`\eta=0`$，不需要 $`Z`$ 上界。若新支撑至多七项，则 $`C_7(p')=\|Up'\|`$，由 (2) 和 (1) 立即矛盾。故只余八项或九项。

**未中心化谱量。** 设 $`M=\sum p'_iY_iY_i^*`$，$`F_j=e_j/e_{j-1}`$，其中 $`e_j`$ 是谱的第 $`j`$ 个基本对称式。需要的是

```math
 F_7(M)\le A .\tag{3}
```

确实，十六轮的价格矩阵 $`H`$ 在八根轴上取指定的正谱点对 $`F_7`$ 的八个偏导，其余方向取 1，且 $`\langle HU_i,U_i\rangle\le A`$。八个正谱后补零，在补零方向的偏导是 $`1-e_7e_5/e_6^2\le1`$。由凹性、一次齐次和迹重排，$`F_7(N)\le\operatorname{tr}(HN)`$ 对有限秩半正定 $`N`$ 成立（亦可在 $`H`$ 的特征基取对角再用切平面）。应用于 $`N=\sum p'_iU_iU_i^*`$；正交投影后各特征值不增，故有 (3)。这里不能把未中心化矩阵的秩一律说成八。

## 3　从平方支撑到两种协方差

给定 $`h>0`$，设 $`\tau=Z+h`$。对每个合法小袋 $`q`$，在 $`C_7(q)=\|Uq\|`$ 处用平方支撑，取 $`t=(1+\eta)\tau`$：

```math
 (1+\eta)\|Yq\|^2+D
 \ge C_7(q)^2
 \ge 2t C_7(q)-t^2
 >2t(1+\langle g,Yq\rangle)-t^2 .
```

因而

```math
 \|Yq-\tau g\|^2>L,\qquad L=2\tau-\eta\tau^2-D/(1+\eta).\tag{4}
```

不需要先假定 $`1+\langle g,Yq\rangle`$ 为正。以下均取 $`\Delta=L-h^2>0`$。以 $`Zg`$ 为原点，新顶点仿射包的方向空间为 $`S`$，维数 $`d`$ 是 7 或 8。记 $`\Sigma=M-Z^2gg^*`$，在 $`S`$ 上正定。

**移球判据。** 必存在 $`0\preceq K\preceq\Sigma`$，秩为 7 或 8，使

```math
 \boxed{\quad L\le\frac{e_7(K+h^2gg^*)}{e_6(K)}
             = F+\omega h^2,\qquad
 F=F_7(K),\quad \omega=\frac{e_6(K|_{g^\perp})}{e_6(K)} .\quad}\tag{5}
```

竖线表示正交压缩，$`K`$ 在其支撑外按零延拓。可取的 $`K`$ 只有下文两种。
**证明。** 令 $`\gamma=\operatorname{proj}_S g,\ R=\Sigma^{-1}`$（只在 $`S`$ 上求逆），$`m=d+1-7`$，故 $`m=1`$ 或 2。球与仿射包相交，在 $`S`$ 中得到中心 $`h\gamma`$、半径平方 $`a^2=\Delta+h^2\|\gamma\|^2`$ 的空球，原点在内部。按[洛伦兹引理 §5](lorentz_descent.md)，在其非中心式中使用 $`a^2 R`$ 和 $`y=h\gamma/a`$，除去正因子 $`a^{2m-2}`$，得到

```math
 \mathcal E(R,\gamma)=
 \Delta e_m(R)-e_{m-1}(R)+
 h^2\|\gamma\|^2 e_m(R|_{\gamma^\perp}).\tag{6}
```

$`\gamma=0`$ 时末项按零计。若 $`\mathcal E>0`$ 且沿所有非零 $`ss^*`$ 方向的一阶导数严格为正，洛伦兹引理会找出球内的合法小袋，违反 (4)。这是因为原引理中内点 $`(-y,1)`$ 的正交补方向正好对应 $`a^2R`$ 加 $`ss^*`$，在此步中 $`a,y`$ 固定。

1. 若 $`\mathcal E\le0`$，取 $`K=\Sigma`$。用倒谱恒等式

```math
 \frac{e_{m-1}(R)}{e_m(R)}=F_7(K),\qquad
 \frac{\|\gamma\|^2 e_m(R|_{\gamma^\perp})}{e_m(R)}=1-\omega,
```

便得 (5)。第二式可在 $`K`$ 的特征基中展开：每个正谱方向的贡献为 $`g_i^2\lambda_i e_5(\lambda_{-i})/e_6(\lambda)`$，核方向给零。

2. 否则有单位 $`s\in S`$ 使导数非正。$`m=1`$ 时仅首项的导数已为 $`\Delta>0`$，故必有 $`m=2`$。令 $`S'=S\cap s^\perp,\ R'=R|_{S'},\ \gamma'=\operatorname{proj}_{S'}\gamma`$，该导数正是

```math
 \Delta e_1(R')-1+h^2\|\gamma'\|^2 e_1(R'|_{(\gamma')^\perp}).
```

前两项直接求导。末项若 $`\gamma,s`$ 不共线，先将 $`s`$ 投到 $`\gamma^\perp`$，二阶基本对称式的导数就是投影长度平方乘共同正交补上的压缩迹，再乘 $`\|\gamma\|^2`$，用 $`\|\gamma\|^2\|\operatorname{proj}_{\gamma^\perp}s\|^2=\|\gamma'\|^2`$ 即得。共线时末项导数为零。于是这就是维数七时的 (6)。在 $`S'`$ 取 $`K=(R')^{-1}`$，其余方向补零；它是

```math
 K=\Sigma-\frac{\Sigma ss^*\Sigma}{s^*\Sigma s}\preceq\Sigma,
```

由分块消去或直接相乘可验。照第一支便得 (5)。

故不仅 $`K=\Sigma`$ 时可以用移球方向，就连失败的一阶导数也留下了同一形式的判据。注意 $`K`$ 可能随 $`h`$ 而变。

## 4　沿同一个方向加回均值

记

```math
 b=\frac{e_5(K|_{g^\perp})}{e_6(K)},\qquad
 f(s)=F_7(K+sgg^*)=\frac{F+s\omega}{1+sb},\qquad s\ge0.
```

秩一更新在基本对称式中只产生一次项。设 $`N=K+Z^2gg^*\preceq M`$。由 (3)，

```math
 F_7(N)=\frac{F+Z^2\omega}{1+Z^2 b}\le A .\tag{7}
```

以下证明在 $`F\ge4,\ Z\ge1.7`$ 时

```math
 \boxed{\quad \omega-F b\ \ge\ \alpha\omega^2,\qquad \alpha=0.52 .\quad}\tag{8}
```

**不变量。** 在 $`N`$ 处重算 $`F,\omega,b`$，记为 $`F',\omega',b'`$。由分式或 $`g^\perp`$ 压缩不变，

```math
 \omega'=\frac{\omega}{1+Z^2 b},\qquad b'=\frac{b}{1+Z^2 b},\qquad
 \omega'-F'b'=\frac{\omega-Fb}{(1+Z^2 b)^2}.
```

所以 (8) 可以在 $`N`$ 而不是 $`K`$ 上证明。这一步允许用 $`Z^2 gg^*\preceq N`$ 限制 $`g`$ 的方向。
**逐轴的损失。** 在 $`N`$ 的像空间内按正谱 $`\lambda_i`$ 递增排列，写 $`w_i=|g_i|^2`$，$`\sum w_i=1`$。置

```math
 \omega_i=\frac{e_6(\lambda_{-i})}{e_6(\lambda)},\quad
 b_i=\frac{e_5(\lambda_{-i})}{e_6(\lambda)},\quad
 \theta_i=\frac{e_7(\lambda_{-i})e_5(\lambda_{-i})}{e_6(\lambda_{-i})^2}.
```

展开余子式得 $`\omega'=\sum w_i\omega_i,\ b'=\sum w_i b_i`$。代入
$`e_j(\lambda)=e_j(\lambda_{-i})+\lambda_i e_{j-1}(\lambda_{-i})`$ 得

```math
 \omega_i-F'b_i=(1-\theta_i)\omega_i^2,\qquad
 \omega'-F'b'\ge\frac{(\omega')^2}{\sum_i w_i/(1-\theta_i)}.\tag{9}
```

后一步是 Cauchy。对长度 $`l\ge j`$ 的正数列，Newton 不等式给

```math
 \frac{e_{j-1}e_{j+1}}{e_j^2}\le
 \frac{j(l-j)}{(j+1)(l-j+1)}.
```

若 $`\operatorname{rank}N\le8`$，则 $`\theta_i\le3/7`$，已经够用。**不能直接把这个界用于全体**：$`g`$ 不一定在 $`K`$ 的像空间里，加回后可能有九个正方向。

**九个方向。** 仅当 $`\operatorname{rank}K=8`$ 才需此步，此时 $`K=\Sigma,\ N=M`$。令 $`\rho_i=1/\lambda_i`$ 降序。$`M`$ 像空间内可选单位向量垂直于 $`J(\operatorname{ran}W)`$，用沿此轴的各列内积不超过 $`0.617`$，有

```math
 \rho_1\ge1/E,\qquad
 Z^2\sum_i w_i\rho_i\le1,\qquad w_1\le E/Z^2 .
```

第二式由 $`Z^2gg^*\preceq M`$。第一轴只用 $`\theta_1\le4/7`$。任取 $`i\ne1`$，令 $`v`$ 是去掉 $`\rho_1,\rho_i`$ 的七个倒谱，$`S_j=e_j(v)`$，$`x=S_2/(\rho_1 S_1)`$。由于添加一个正数只会增加 $`e_3/e_2`$，

```math
 4\le F\le F'=\frac{e_2(\rho)}{e_3(\rho)}
 \le\frac{\rho_1 S_1+S_2}{\rho_1 S_2+S_3}
 \le S_1/S_2+1/\rho_1 .
```

故 $`x\le x_0=1/(4/E-1)`$。再用 $`S_2/S_1^2\le3/7`$ 与 $`S_1S_3/S_2^2\le5/9`$，

```math
 \theta_i=\frac{(\rho_1+S_1)(\rho_1 S_2+S_3)}{(\rho_1 S_1+S_2)^2}
 \le \frac{(3/7+x)(1+5x/9)}{(1+x)^2}.
```

右侧在 $`[0,x_0]`$ 递增，在 $`x_0`$ 取值小于 $`0.46253`$。于是 (9) 分母的倒数至少为 $`0.520065189`$，(8) 成立。

## 5　最后只需一元二次式

取下表的 $`Z_0`$ 为反设下端，各自只用一个 $`h`$：

| 行 | $`Z_0`$ | $`h`$ | $`L_0-h^2`$ 至少 | 二次式最小值至少 |
|---|---:|---:|---:|---:|
| $`P_0`$ | 1.835 | 1.34 | 4.300079271 | .015768770 |
| $`P\succeq P_0`$ | 1.884 | 1.36 | 4.257711 | .014769156 |
| 恒等且至多九项 | 1.737 | 1.31 | 4.3779 | .015871662 |

$`L_0`$ 是 (4) 在 $`Z_0`$ 的值，$`L`$ 在各行范围内递增。因 $`0\le\omega\le1`$，由 (5) 得

```math
 F\ge X=L_0-h^2\omega\ge4 .
```

(7)(8) 合起来要求

```math
 F(F-A)+Z^2\omega(F-A+\alpha A\omega)\le0 .\tag{10}
```

但令

```math
 q(\omega)=X(X-A)+Z_0^2\omega(X-A+\alpha A\omega),
```

代入 $`\alpha=0.52`$ 后，三行的二次项系数均正，判别式均负，最小值见表。因此 $`X-A+\alpha A\omega>0`$（若 $`X\le A`$，由 $`q>0`$ 的第二项必须为正；若 $`X>A`$ 则显然）。又 $`F(F-A)`$ 在 $`F\ge4`$ 递增，故 (10) 左侧至少为 $`q(\omega)>0`$，矛盾。

## 复算

新程序只做 (8) 系数和三行二次式的整数或有理复核，沿用前轮已证的八维余长、九维余长和方向价格。标准库 Python 3.10+：

~~~powershell
python -I -B -OO -X utf8 .\shifted_ball.py
~~~

旧量的核算入口分别见[八轴余长](three-secants.md)、[九维余长](two_constants.md)、[方向价格](directional_certificate.md)。

## 6　补充：如按外加谱窗继续优化，可只留下两根谱

(5) 还可以不经过统一的 $`\alpha`$ 就写成更细的必要条件。仍取 $`N=K+Z^2gg^*`$ 与 $`F'=F_7(N)`$。这里特征值用 $`\lambda_i`$，$`w_i=|g_i|^2`$。利用 §4 的不变量，(5) 等价于

```math
 F'+(h^2-Z^2)\omega'+L Z^2 b'\ge L .\tag{11}
```

设想固定谱，只将方向权重放宽为满足

```math
 w_i\ge0,\qquad \sum_i w_i=1,\qquad
 Z^2\sum_i w_i/\lambda_i\le1
```

的任意权重，最后一式来自 $`Z^2gg^*\preceq N`$。若 $`\operatorname{rank}N=\operatorname{rank}K+1`$，最后一式必取等（在 $`N`$ 像空间对 $`K=N-Z^2gg^*`$ 做合同变换）。

置 $`t_i=Z^2 w_i/\lambda_i`$，若原约束不是等式就在谱中补一根零，把缺少的总质量放在它上面。新的约束只有 $`\sum t_i=1,\ \sum\lambda_i t_i=Z^2,\ t_i\ge0`$。式 (11) 对这些变量仿射，故若有解，至少有一个顶点解。它只用两根 $`u\ge Z^2\ge v\ge0`$，或只用一根恰为 $`Z^2`$ 的根，后者可配任一其他根。
从谱中删去这两根，记剩下的列为 $`\nu`$。令

```math
 X=u+v-Z^2,\qquad q=uv/Z^2,\qquad C=L-h^2,
```

故 $`0\le q\le X`$。两个轴的权重有 $`w_u v+w_v u=q`$，包括 $`v=0`$、单根及同值根的情形。将 (11) 乘 $`e_6(N)`$，用

```math
 \omega'e_6(N)=e_6(\nu)+q e_5(\nu),\qquad
 b'e_6(N)=e_5(\nu)+q e_4(\nu)
```

及两次添根展开，$`e_4(\nu)`$ 项正好抵消。于是必有一对满足

```math
 e_7(\nu)+(X-C)e_6(\nu)-(LX-h^2q)e_5(\nu)\ge0.\tag{12}
```

本篇 $`C>0`$，所以 $`LX-h^2q\ge CX\ge0`$。若 $`e_6(\nu)=0`$，则原秩至少七迫使恰好删去两根正值，剩下五根正值；$`X\ge v>0`$，(12) 不可能。因此可除以 $`e_6(\nu)`$，得到

```math
 F_7(\nu)-\frac{LX-h^2q}{F_6(\nu)}+X-C\ge0.
```

固定 $`u,v,Z,h,L`$ 时，左边对剩余谱是凹函数，因 $`-1/x`$ 在正数上凹且递增。这样用切平面估计时，不必另处理单独一根小于 $`Z^2`$ 时可能出现的反号系数。这个补充不参与 §5 的数值证明。
