# 八维小相对价预算：用弦误差代替全段凹性

**结论。** 设
```math
\begin{gathered}
6.696\le p\le6.70,\qquad 0<z\le2.50,\qquad
c=\log2,\quad d=1/6,\quad A_0=12c,\quad \rho=1/A_0,\\
M=0.613,\quad F=1+M,\quad \mu=0.27,\quad
\alpha=0.55,\quad\eta=0.695,\quad A=11.63 .
\end{gathered}
```
沿用 [lower-small.md](lower-small.md) 的平面归一化和积分记号。设 $`P(0)=0`$，$`P`$ 非减且为 $`M`$-Lipschitz，$`P(x)\le e^x-1-x`$ 对 $`x\ge0`$ 成立。使用两个输入：物理端点允许按 $`A`$ 支付，以及冻结原纵线分母的压底估计
```math
\mathcal H_H^*-\mathcal P(H)\ge
\mathcal H_{H^\circ}^*-\mathcal P^\circ
-\mu\int_D\min\{l,A_0 v\}\,dy .
\qquad (C)
```
则以下两层预算成立。[八维跨层配对](eight-marginal.md) 在其价格条件下给出比 (C) 更小的误差系数 $`0.259`$。这里 $`4cM\gt F`$，不能沿用[九维证明](nine-small.md)中第一段的凹性判断。改用曲率上界，只需在两个非零端点多扣 $`0.006hv`$。

## 1. 平面预算与逐线下界

置 $`\Lambda=\eta A`$、$`Z=z^p`$、$`\gamma=1-1/p`$、$`r_L=(1+Z/L^p)^{-\gamma}`$、$`W=(1+1/Z)^\gamma`$、$`q=Zr_1=z/W`$。第二层行用 $`w_\Lambda`$，高度为 $`v/\eta`$。体积及 [纯高度核](paths.md) 都乘 $`1/\eta`$，底集的几何投影量 $`b^2`$ 不变。保留按原高 $`v`$ 计算的 $`V_2,T_2`$，则系数为
```math
\begin{gathered}
h=\frac{1-r_1}{\gamma q},\qquad h_2=\frac{\alpha A(1-r_\Lambda)}{\gamma q},
\qquad s=\frac{\alpha A r_\Lambda-r_1}q,\\
D_0=(1-\alpha)W+\alpha
\left(\frac{1+1/Z}{1+(\Lambda/z)^p}\right)^\gamma .
\end{gathered}
```
目标是
```math
1-\mathcal C(H)-h[1-\mathcal C(H_1)]+D_0b^2-h_2T_2+sV_2\ge0 .
\qquad (1)
```

记 $`a=1-h`$，$`\lambda=v/l`$，$`\xi=-\log l+2c\lambda`$，$`f(\lambda)=\log(1-\lambda)+2c\lambda`$，$`\psi(l)=1-l+l\log l`$。$`0\le\lambda\le1/2`$，$`f`$ 凹且两端取零，故非负。令
```math
A_M(x)=
\begin{cases}
0,&x\le0,\\
e^x-1-x,&0\le x\le\log F,\\
M-\log F+M(x-\log F),&x\ge\log F .
\end{cases}
```
$`A_M`$ 凸、非减且 $`P\le A_M`$。设 $`C_b=\min\{A_0(1-b),-2\log b\}`$ 对 $`0\lt b\le1`$，$`C_0=0`$；这是原图的交叠界，其中仍用 $`A_0`$，不是 $`A`$。

按 [lower-small.md §2](lower-small.md) 展开 (1)。原图的 $`a`$ 份用 $`\mathcal H_H^*\ge C_bV_2`$、$`\mathcal P(H)\le\int_D l A_M(\xi)`$；仅 $`h`$ 份用 (C) 并与第一层作差。删层时横向熵和保留点的分子变化至多耗费 $`(1+d+1.86M)V_2`$，因为 $`1+c+d\lt1.86`$；保留点的纵向分母变化至多耗费 $`\int_D M(l-v) f(\lambda)`$，被删点补差至多 $`\int_D vA_M(\xi)`$。再用 $`T_2\le(p-1)V_2\le5.70V_2`$，均分常数项给坏线，每根坏线只须验证
```math
\begin{aligned}
G_l(\lambda)={}&D_0 b+\psi(l)-h\psi(l-v)
-(a l+h v)A_M(\xi)-Mh(l-v)f(\lambda)\\
&+\big[s-2c-h(1+d+1.86M)-5.70h_2+a C_b\big]v
-\mu h\min\{l,A_0 v\}\ \ge0 .
\end{aligned}\qquad (2)
```
在 $`\lambda=0`$，即使不计 $`D_0b`$，也有 $`a[\psi(l)-l A_M(-\log l)]\ge0`$；这同时处理好线及 $`b=0`$。

## 2. 第一段允许略低于弦

固定 $`l`$。末项在 $`[0,\rho]`$、$`[\rho,1/2]`$ 上分别为仿射。$`(a l+h v)A_M(\xi)`$ 是两个非负非减凸函数的积，故凸。剩下的非仿射项满足
```math
\frac{d^2}{d\lambda^2}\big[-h\psi(l-v)-Mh(l-v)f(\lambda)\big]
=hl\left(4cM-\frac{F}{1-\lambda}\right).
```
置 $`\kappa=0.09,\ \varepsilon=0.006`$。有
```math
0<4cM-F<\kappa,\qquad
1/9<\rho<1/8,\qquad 4cM<9F/8 .
```

* 若 $`\lambda\ge\rho`$，则 $`1/(1-\lambda)\gt9/8`$，所以这一段的 $`G_l`$ 凹。
* 若 $`\lambda\le\rho`$，则 $`G_l(\lambda)-\kappa hl\lambda^2/2`$ 凹。用它在 $`0,\rho`$ 间的弦，令 $`\theta=\lambda/\rho`$，得
  ```math
  G_l(\lambda)\ge (1-\theta)G_l(0)+\theta G_l(\rho)
  -\tfrac12\kappa hl\lambda(\rho-\lambda).
  ```
  误差不超过 $`\varepsilon hv`$，因为 $`\kappa\rho/2\lt0.09/16\lt0.006`$。又 $`v=\theta l\rho`$，所以只需 $`G_l(\rho)\ge\varepsilon hl\rho`$ 即足以处理整段。

因此统一检验
```math
G_l(\lambda)-\varepsilon hv\ge0
\qquad\text{在}\quad \lambda=\rho,\ 1/2 .
\qquad (3)
```
在删半端点多扣这一份仅为统一记账。这里并未断言扣去线性项后第一段就变成凹函数。

## 3. 两个端点的标量条件

对 (3) 两端置
```math
\begin{gathered}
m=a+h\lambda,\qquad u=m e^{2c\lambda},\qquad w=Fm/\lambda,\qquad
t=l e^{-2c\lambda},\\
J=h[1+d+1.86M+\mu\min(1/\lambda,A_0)+\varepsilon]+5.70h_2,\\
Q_\lambda=Fh(1-\lambda)f(\lambda)/\lambda,\qquad
R_b=s-J-Q_\lambda+a C_b,\qquad X_b=a+D_0 b .
\end{gathered}
```

展开 $`\psi(l)-h\psi(l-v)=a+ml(\log l-1)-h(1-\lambda)l\log(1-\lambda)`$，用 $`1-m=h(1-\lambda)`$，合并 $`-2cv`$ 以及分母补差即得
```math
G_l(\lambda)-\varepsilon hv
=X_b+\lambda e^{2c\lambda}R_b t-u t[1-\log t+A_M(-\log t)] .
```
方括号乘 $`t`$ 后不超过 1，在 $`t=1/F`$ 等于 1。若 $`R_b\ge0`$，只需验 $`0\lt t\le1/F`$。令 $`x=Ft`$，这段的右侧等于
$`X_b+(uR_b/w)x-u x(1-\log x)`$；放宽到 $`x\gt0`$，最小值为 $`X_b-u\exp(-R_b/w)`$。所以 (3) 的充分条件是
```math
s-J-Q_\lambda\ge
\max\left\{0,\ w\log\frac{u}{a+D_0 b}-a C_b\right\}
\qquad(0<b\le1).
\qquad (4)
```
在 $`\lambda=1/2`$ 时 $`f=0`$；在 $`\lambda=\rho`$ 时 $`f=\log(1-\rho)+1/6`$，不可省去 $`Q_\lambda`$。

## 4. 连续区间证书

**$`0\lt z\le1/2`$。** $`Z\le1/64`$，$`1-\gamma\gt0.149`$。由 $`h`$ 的积分式，
```math
a=\int_0^1[1-(1+tZ)^{\gamma-1}]\,dt
\ge \frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}
>\frac{0.149 Z}{2(65/64)^2}>\frac Z{14}.
```
又 $`\Lambda\gt8`$，$`r_\Lambda\gt0.999`$，$`1-r_\Lambda\le\gamma Z/\Lambda^p`$，故
```math
sZ>5.39,\qquad
h_2\le(\alpha/\eta)\Lambda^{1-p}(1+Z)^\gamma<0.001 .
```
两端均有 $`1/\lambda\le A_0\lt9`$，$`f(\lambda)\le 2c\lambda`$，$`m\le1`$。所以 $`J+Q_\lambda\lt7`$，$`u\le2`$，$`w\lt15`$，式 (4) 右边至多 $`15\log(28/Z)`$。函数 $`Z[7+15\log(28/Z)]`$ 递增，右端用 $`\log1792\lt8`$ 即小于 $`5.39`$。

**$`1/2\le z\le2.50`$。** [verify_eight_small.py](verify_eight_small.py) 只复用 [ramp_constants.py](../../finite-threshold/ramp_constants.py) 的向外舍入整数区间运算，直接用
```math
D_0\ge(1-\alpha)W,\qquad h_2\le(\alpha/\eta)W(z/\Lambda)^{p-1},
\qquad s=\alpha A r_\Lambda W/z-1/Z .
```
因 $`h=((1+Z)^\gamma-1)/(\gamma Z)`$ 对 $`Z`$ 递减、对 $`\gamma`$ 递增，取相反端点即得上下界。以 $`h`$ 上界求 $`J+Q_\lambda`$ 上界及 $`a`$ 下界；以 $`h`$ 下界求 $`m=1-h(1-\lambda)`$ 上界，从而给出 $`u,w`$ 上界。此处不假定对数项关于 $`a`$ 单调。

记 $`a_-,D_-`$ 为 $`a,D_0`$ 的正下界，$`u_+,w_+`$ 为 $`u,w`$ 的上界，
```math
L(b)=w_+\log\frac{u_+}{a_-+D_-b}.
```
若原对数非正，式 (4) 的零支足够；若为正，则非零支至多 $`L(b)-a_- C_b`$。仿射支凸，只验 $`L(0)-a_-A_0,L(1)`$。令 $`\Delta=w_+-2a_-\gt0`$，对数支 $`L(b)+2a_-\log b`$ 的导数符号为 $`2a_-^2-\Delta D_- b`$ 的符号。在所有 $`b\gt0`$ 上求其最大值即得
```math
w_+\log\frac{u_+\Delta}{a_- w_+}
+2a_-\log\frac{2a_-^2}{D_-\Delta}.
```
用 $`s-J-Q_\lambda`$ 下界减去上述三项上界与零的最大值。每个 $`z`$ 片均覆盖整个 $`p`$ 段，以下为两端的最小认证余量（向下截断）。

| $`z`$ 闭区间数 | $`\lambda=\rho`$ | $`\lambda=1/2`$ |
|---:|---:|---:|
| 200 | 0.1949819 | 0.1043252 |
| 400 | 0.1996485 | 0.1096865 |
| 800 | 0.2019751 | 0.1123532 |

~~~sh
python -B verify_eight_small.py
python -B verify_eight_small.py --refine 1
python -B verify_eight_small.py --refine 2
~~~
