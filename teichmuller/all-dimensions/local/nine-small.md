# 九维小相对价预算：在压底误差的折点再验一次

**结论。** 取
```math
\begin{gathered}
6.409\le p\le6.42,\qquad 0<z\le2.3,\qquad
c=\log2,\quad d=1/6,\quad A_0=12c,\\
M=0.506,\qquad F=1+M,\qquad \mu=0.16,\qquad
\alpha=0.415,\quad\eta=0.77,\quad A=12.24 .
\end{gathered}
```
沿用 [lower-small.md](lower-small.md) 的平面记号。设 $`P(0)=0`$，$`P`$ 非减且为 $`M`$-Lipschitz，$`P(x)\le e^x-1-x`$ 对 $`x\ge0`$ 成立。以下以物理端点可支付 $`A`$ 和冻结分母的压底估计
```math
\mathcal H_H^*-\mathcal P(H)\ge
\mathcal H_{H^\circ}^*-\mathcal P^\circ
-\mu\int_D \min\{l,A_0v\}\,dy
\qquad (C)
```
为输入。则 [lower-small.md 式 (1)](lower-small.md) 对下述系数成立。[边际落差证明式 (2)](nine-marginal.md) 在其价格条件下给出更小的系数 $`0.146`$。与整份按 $`V_2`$ 扣款不同，(C) 的扣款在 $`v/l=1/A_0`$ 后不再增加；这就多出了一个必须检查的端点。

## 1. 两层缩放与分段凹性

置 $`\Lambda=\eta A`$、$`Z=z^p`$、$`\gamma=1-1/p`$、$`r_L=(1+Z/L^p)^{-\gamma}`$、$`W=(1+1/Z)^\gamma`$、$`q=Zr_1=z/W`$。第二层行用 $`w_\Lambda`$，高度为 $`v/\eta`$。将体积和 [纯高度核](paths.md) 按原高 $`v`$ 计时，系数中出现 $`\Lambda/\eta=A`$；底集投影项不作此缩放。于是
```math
\begin{gathered}
h=\frac{1-r_1}{\gamma q},\qquad h_2=\frac{\alpha A(1-r_\Lambda)}{\gamma q},
\qquad s=\frac{\alpha A r_\Lambda-r_1}q,\\
D_0=(1-\alpha)W+\alpha
\left(\frac{1+1/Z}{1+(\Lambda/z)^p}\right)^\gamma .
\end{gathered}
```
令 $`a=1-h`$，$`C_b=\min\{A_0(1-b),-2\log b\}`$ 对 $`0\lt b\le1`$，$`C_0=0`$。原图交叠和 (C) 的折点都由 $`A_0`$ 决定，不能换成物理支付 $`A`$。

记 $`\lambda=v/l`$，$`f(\lambda)=\log(1-\lambda)+2c\lambda`$，$`\xi=-\log l+2c\lambda`$，$`\psi(l)=1-l+l\log l`$。$`f`$ 凹且两端取零，故非负。令 $`A_M`$ 为 [lower-small.md §2](lower-small.md) 的凸上界：在负半轴取零，正半轴用指数补差至 $`\log F`$，再沿切线延伸。

如该文式 (4)，原图的 $`a`$ 份用原交叠界和正补差上界，仅 $`h`$ 份用 (C)。因 $`1+c+d\lt1.86`$，$`T_2\le(p-1)V_2\le5.42 V_2`$，把常数 $`D_0b^2`$ 平摊给坏线后，每根坏线只须证
```math
\begin{aligned}
G_l(\lambda)={}&D_0b+\psi(l)-h\psi(l-v)
 -(a l+h v)A_M(\xi)-Mh(l-v)f(\lambda)\\
&+\big[s-2c-h(1+d+1.86M)-5.42h_2+aC_b\big]v
-\mu h\min\{l,A_0v\}\ \ge0 .
\end{aligned}\qquad (1)
```
固定 $`l`$，末项在 $`[0,1/A_0]`$ 和 $`[1/A_0,1/2]`$ 上分别为仿射。$`(a l+h v)A_M(\xi)`$ 对 $`\lambda`$ 凸，而 $`-h\psi(l-v)-Mh(l-v)f(\lambda)`$ 的二阶导数是
```math
-hl\left[\frac{F}{1-\lambda}-4cM\right]<0 .
```
所以分段各自凹，不要求跨过折点仍凹。$`\lambda=0`$ 时，即便略去 $`D_0 b`$ 也有 $`a[\psi(l)-l A_M(-\log l)]\ge0`$，同时处理了好线。只剩两个非零端点。

## 2. 两个非零端点的同一公式

对 $`\lambda\in\{1/A_0,1/2\}`$，置
```math
\begin{gathered}
m=a+h\lambda,\qquad u=m e^{2c\lambda},\qquad
w=Fm/\lambda,\qquad t=l e^{-2c\lambda},\\
J=h\big[1+d+1.86M+\mu\min(1/\lambda,A_0)\big]+5.42h_2,\qquad
Q_\lambda=Fh(1-\lambda)f(\lambda)/\lambda,\\
X_b=a+D_0b,\qquad R_b=s-J-Q_\lambda+a C_b.
\end{gathered}
```
先展开 $`\psi(l)-h\psi(l-v)=a+ml(\log l-1)-h(1-\lambda)l\log(1-\lambda)`$。用 $`\log l=\log t+2c\lambda`$ 和 $`1-m=h(1-\lambda)`$，合并 $`-2cv`$ 后，额外的对数项为 $`-h(1-\lambda)l f(\lambda)`$。它与 (1) 中带 $`M`$ 的项合计恰为 $`-Q_\lambda v`$。由 $`\xi=-\log t`$，
```math
G_l(\lambda)=X_b+\lambda e^{2c\lambda}R_b t
             -u t\,[1-\log t+A_M(-\log t)] .
```

方括号乘 $`t`$ 后不超过 1，在 $`t=1/F`$ 取 1；故若 $`R_b\ge0`$，只验 $`0\lt t\le1/F`$ 即可。此段代 $`x=Ft`$ 后，末项为 $`-u x(1-\log x)`$，正线性项为 $`(uR_b/w)x`$。把 $`x`$ 放宽到全正半轴，最小值为 $`X_b-u\exp(-R_b/w)`$。因此充分条件为
```math
\boxed{\quad
s-J-Q_\lambda\ge
\max\left\{0,\ w\log\frac u{a+D_0b}-a C_b\right\}
\quad(0<b\le1).\quad}\qquad (2)
```
当 $`\lambda=1/2`$ 时 $`Q_\lambda=0`$；当 $`\lambda=1/A_0`$ 时 $`2c\lambda=1/6`$，须保留 $`Q_\lambda`$。

## 3. 连续区间证书

**$`0\lt z\le1/2`$。** 此时 $`Z\le1/64`$，$`1-\gamma\gt0.15`$。由 $`h`$ 的积分式，
```math
a=\int_0^1[1-(1+t Z)^{\gamma-1}]\,dt
\ge \frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}
>\frac{0.15 Z}{2(65/64)^2}>\frac Z{14}.
```
又 $`\Lambda\gt9`$，$`r_\Lambda\gt0.999`$，$`1-r_\Lambda\le\gamma Z/\Lambda^p`$，故
```math
sZ>4.07,\qquad
h_2\le(\alpha/\eta)\Lambda^{1-p}(1+Z)^\gamma<0.001 .
```
两端都有 $`1/\lambda\le A_0\lt9`$，$`f(\lambda)\le2c\lambda`$，$`m\le1`$，从而 $`J+Q_\lambda\lt6`$，$`u\le2`$，$`w\lt14`$。式 (2) 右边至多 $`14\log(28/Z)`$。函数 $`Z[6+14\log(28/Z)]`$ 递增，右端用 $`\log1792\lt8`$ 即小于 $`4.07`$。

**$`1/2\le z\le2.3`$。** [verify_nine_small.py](verify_nine_small.py) 仅复用 [ramp_constants.py](../../finite-threshold/ramp_constants.py) 的整数区间运算，用
```math
D_0\ge(1-\alpha)W,\qquad
h_2\le(\alpha/\eta) W(z/\Lambda)^{p-1},\qquad
s=\alpha A r_\Lambda W/z-1/Z.
```

**不能直接照用删半端点的单调性。** 固定 $`\lambda,b,D_0`$，写 $`Y=u/(a+D_0 b)`$，则
```math
\partial_a(w\log Y)
=\frac{F(1-\lambda)}{\lambda}\,[\log Y+1-Y e^{-f(\lambda)}].
```
当 $`f(\lambda)\gt0`$，方括号在 $`Y=e^{f(\lambda)}`$ 时为正。因此证书对每片分别包围 $`h`$ 的上下端：$`h=((1+Z)^\gamma-1)/(\gamma Z)`$ 对 $`Z`$ 递减、对 $`\gamma`$ 递增。用 $`h`$ 上界计算 $`J+Q_\lambda`$ 上界和 $`a`$ 下界，用 $`h`$ 下界计算 $`m=1-h(1-\lambda)`$ 上界，从而得到 $`u,w`$ 上界。

令 $`a_-,D_-`$ 为 $`a,D_0`$ 的正下界，$`u_+,w_+`$ 为 $`u,w`$ 的上界，置
```math
L(b)=w_+\log\frac{u_+}{a_-+D_-b}.
```
若原对数非正，(2) 的零支足够；若为正，则右边的非零支至多 $`L(b)-a_- C_b`$。对仿射支用凸性验 $`L(0)-a_-A_0,L(1)`$。对数支 $`L(b)+2a_-\log b`$ 的导数符号为 $`2a_-^2-(w_+-2a_-)D_-b`$ 的符号。令 $`\Delta=w_+-2a_-\gt0`$，在整个 $`b\gt0`$ 上取最大值得
```math
w_+\log\frac{u_+\Delta}{a_- w_+}
+2a_-\log\frac{2a_-^2}{D_-\Delta}.
```
脚本用 $`s-J-Q_\lambda`$ 的下界减去上述三项上界与零中的最大者。每个 $`z`$ 片均覆盖整个 $`p`$ 区间，分别认证两端。下表列出严格放小后的最小余量。

| $`z`$ 闭区间数 | $`\lambda=1/A_0`$ | $`\lambda=1/2`$ |
|---:|---:|---:|
| 180 | 0.2181844 | 0.1219792 |
| 360 | 0.2279137 | 0.1566278 |
| 720 | 0.2300278 | 0.1728706 |

~~~sh
python -B verify_nine_small.py
python -B verify_nine_small.py --refine 1
python -B verify_nine_small.py --refine 2
~~~
