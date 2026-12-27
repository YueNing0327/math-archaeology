# 好坏行的交叠与坏行内的熵可以同时使用

沿用 [paths.md §§4–5](paths.md) 的第二层核 $`T_2`$，不使用带封顶项的旧核。取
```math
c=\log2,\qquad 1/6\le d\le0.173,\qquad \rho=d/(2c),\qquad H(t)=-t\log t,\quad H(0)=0.
```
设非空原行 $`I_y`$ 的底集 $`D`$ 长为 $`1`$，$`v(y)=\delta(I_y)/(2c)`$，坏行集 $`E=\{v\gt0\}`$，$`b=|E|`$，$`V_2=\int_Ev`$。记 $`\beta(x)=|\{y\in D:x\in I_y\}|`$，$`\mathcal H=\int H(\beta(x))\,dx`$。

**联合引理。** 若 $`1/2\le b\le1`$、$`1\lt p\le6`$，令 $`C_b=-2\log b`$、$`\kappa_b=1-\rho C_b`$，则
```math
\boxed{\quad
\mathcal H\ \ge\ C_b V_2+\frac{\kappa_b}{0.78}\,T_2
\ \ge\ C_b V_2+\frac{1-d}{0.78}\,T_2 .
\quad}\qquad (1)
```
所以在保留完整交叠项 $`C_bV_2`$ 的同时，$`d=1/6`$ 时至少还能用 $`(125/117)T_2`$，$`d=0.173`$ 时至少还能用 $`(827/780)T_2`$。两者都足以再用 $`T_2`$，更可只用 $`(0.58/0.78)T_2`$。换成修正熵 $`\mathcal H^*\ge\mathcal H`$ 同样成立。

## 1. 逐列分解

固定一列 $`x`$，令 $`g,u`$ 分别是好行 $`D\setminus E`$、坏行 $`E`$ 中占据这一列的比例，$`\beta=(1-b)g+bu`$。若 $`b=1`$，可取 $`g=0`$。有
```math
H(\beta)\ge (1-g)uH(b)+g(1-u)\rho b C_b+\kappa_b b H(u).\qquad (2)
```
左边关于 $`g`$ 凹，右边仿射，只验两端。$`g=0`$ 时直接用 $`H(bu)=uH(b)+bH(u)`$。

$`g=1`$ 时 $`\beta=1-b(1-u)`$。若 $`u=1`$，两边都为零；否则除以 $`b(1-u)`$，令 $`G(t)=H(t)/(1-t)`$，只需证明
```math
G(\beta)\ge \rho C_b+\kappa_b G(u).
```
在 $`[0,1]`$ 上按连续性延拓 $`G(0)=0,G(1)=1`$。由 $`-\log t\ge1-t+(1-t)^2/2`$，
```math
G(t)\ge t,\qquad G'(t)=\frac{-\log t-(1-t)}{(1-t)^2}\ge\tfrac12\qquad(0<t<1).
```
又由 $`-\log b`$ 在 $`[1/2,1]`$ 上的弦线界，
```math
0\le\rho C_b=d\,\frac{-\log b}{\log2}\le 2d(1-b)\le d.
```
因 $`2d\lt1/2`$，因此
```math
G(\beta)-\kappa_b G(u)
\ge\tfrac12(1-b)(1-u)+\rho C_b\,u
\ge \rho C_b.
```
这就证明了 (2)。固定 $`b`$，若保留前两项，令 $`g=1,\ u\uparrow1`$ 可见 $`\kappa_b`$ 已是 (2) 中可能的最大系数。这不主张 (1) 的系数最优。

## 2. 第二层估计对较大错位单价仍成立

[第二层熵估计](lower-second.md) 原取 $`d=1/6`$。这里固定上限 $`P=6`$，对全部 $`1/6\le d\le0.173`$ 验证同一上界 $`0.78`$。有
```math
\frac1{12\log2}\le\rho<\frac18 ,
```
因为 $`\log2\gt2(1/3+1/81+1/1215)\gt0.692\ge4d`$。该文 §1 的高度配对只用 $`a=1/2`$ 及 $`\rho=d/(2c)`$，对当前单价不变。§2 的三段分别如下：

* 短列仍有 $`2a\gt\rho`$。
* 中间列 $`\theta=\rho/(a+\rho)\lt1/5`$。为避免依赖 $`\theta`$ 的精细数值，改用更紧的 $`M`$ 上界。写 $`\gamma=1-1/P`$，由 $`m_P'(r)=0`$ 的唯一内点解，
  $`M=\max m_P=\gamma\,P(P+1)^{-1-1/P}\le6\gamma/7`$。
  故 $`\theta M\lt6\gamma/35`$，小于该文两端下界 $`3\gamma/10,\ \gamma(1-5^{-5})/5`$，分点 $`4/5`$ 无须移动。
* 长列中 $`u-t`$ 的系数为 $`a/(\rho P)\le 6\log2/P`$，原证明逐项适用。

得到的上界仍是 $`\max\{\rho(P-1),\sup_{0\lt q\lt1}m_P(q)/(2H(q))\}`$。第一项小于 $`5/8`$，第二项与 $`d`$ 无关，由 [原证书](verify_lower_second.py) 的 $`P=6`$ 行严格小于 $`0.775284724`$。所以 $`1\lt p\le6`$ 统一可取 $`0.78`$。

## 3. 积分与底长因子

当 $`b\lt1`$，分别从好行和坏行中独立、条件均匀地抽取 $`I_G,I_E`$。好行是初始区间（模零），故在 $`\delta(I_E)`$ 中试用 $`I_G`$ 得
```math
v(I_E)\le \tfrac12|I_E\setminus I_G|+\rho|I_G\setminus I_E|.
```
由于 $`H(b)=bC_b/2`$，(2) 前两项的积分恰为
```math
bC_b\,\mathbb E\!\left[\tfrac12|I_E\setminus I_G|+\rho|I_G\setminus I_E|\right]
\ge bC_b\,\mathbb E v(I_E)=C_bV_2 .
```
这一步与 [交叠界 §2.1](../../limit-closure/alternate.md) 一致。若 $`b=1`$，前两项和 $`C_bV_2`$ 均为零，无须抽取好行。

最后只看坏行 $`E`$。用概率测度 $`dy/b`$ 归一化行，不改变 $`x`$ 轴、各 $`I_y`$ 和高度 $`v`$。此时列长即 $`u(x)`$，第二层底长为 $`1`$，高度 $`t`$ 的层长为 $`\ell(t)/b`$，其中 $`\ell(t)=|\{y\in E:v(y)\gt t\}|`$。由 §2，
```math
\frac{T_2}{b}
=\int_0^\infty m_p(\ell(t)/b)\,dt
\le 0.78\int H(u(x))\,dx,
\qquad m_p(q)=(1-1/p)(1-q)[1-(1-q)^p].
```
这里左侧仅除以 **一个** $`b`$，因为只归一化了行测度，未改高度。故 (2) 的末项积分至少为 $`\kappa_bT_2/0.78`$，与前两项相加即得 (1)，其中 $`\kappa_b\ge1-d\ge0.827`$。
