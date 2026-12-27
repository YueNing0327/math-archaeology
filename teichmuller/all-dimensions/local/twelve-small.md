# 带半份压底误差的小相对价预算

**结论。** 令
```math
5.94\le p\le6,\quad 0<z\le2,\quad
c=\log2,\quad d=1/6,\quad K=1.86,\quad
M=0.334,\quad \alpha=0.57,\quad \eta=0.87 .
```
沿用 [lower-small.md](lower-small.md) 的记号和归一化。要求 $`P(0)=0`$，$`P`$ 非减、$`M`$-Lipschitz，且 $`P(u)\le e^u-1-u`$ 对 $`u\ge0`$ 成立。**不用该文的曲率条件或无误差超模结论**，而将下式作为输入：
```math
\mathcal H_H^*-\mathcal P(H)
\ge \mathcal H_{H^\circ}^*-\mathcal P^\circ-\tfrac12 V_2.
\qquad (C)
```
其中 $`\mathcal P^\circ`$ 仍冻结原纵线的分母。在此条件下，[lower-small.md 式 (1)](lower-small.md) 对以下缩放后的系数成立。

## 1. 缩放第二层，按原高结算

令 $`A_0=2c/d`$、$`B=\eta A_0`$、$`Z=z^p`$、$`\gamma=1-1/p`$、$`r_L=(1+Z/L^p)^{-\gamma}`$、$`W=(1+1/Z)^\gamma`$、$`q=Zr_1=z/W`$。第二层取高 $`v/\eta`$，行用 $`w_B`$。其体积和 [paths.md 式 (8)](paths.md) 的高度核都变成原来的 $`1/\eta`$ 倍（高度积分换元）；底集 $`E`$ 及其几何投影量 $`b^2`$ 不变。因此保留按原高 $`v`$ 计算的 $`V_2,T_2`$ 时，
```math
\begin{gathered}
h=\frac{1-r_1}{\gamma q},
h_2=\frac{\alpha A_0(1-r_B)}{\gamma q},
s=\frac{\alpha A_0r_B-r_1}{q},\\
D_0=\frac{(1-\alpha)z+\alpha B(Z/B^p)r_B}{q}
=(1-\alpha)W+\alpha\left(\frac{1+1/Z}{1+(B/z)^p}\right)^\gamma .
\end{gathered}
```
这里 $`B/\eta=A_0`$ 只用于体积和高度核的系数，$`D_0`$ 里没有额外的 $`1/\eta`$。原图交叠界仍为 $`C_b=\min\{A_0(1-b),-2\log b\}`$，也不把其中的 $`A_0`$ 改为 $`B`$。

## 2. 压底误差只乘一次 $`h`$

写 $`a=1-h`$。在 $`1-\mathcal C(H)`$ 中，$`\mathcal H_H^*-\mathcal P(H)`$ 的 $`a`$ 份用原图交叠和正补差上界，只有 $`h`$ 份与第一层作差时才用 (C)，故相较于 [lower-small.md §2](lower-small.md) 只多扣 $`hV_2/2`$。再用 $`T_2\le(p-1)V_2\le5V_2`$，以及 $`1+c+d\lt K`$，该文式 (4) 仍成立，只需改为
```math
J=h(1+d+MK+1/2)+5h_2 .
```
删层后的凹性条件 $`4cM\lt1+M`$ 仍严格成立。因此同该文 §3，$`b=0`$ 时直接成立，$`b\gt0`$ 时只须验证
```math
s-J\ge\max\left\{0,\ w\log\frac{u}{a+D_0 b}-aC_b\right\},
\qquad u=1+a,\quad w=(1+M)u .
\qquad (1)
```

## 3. 全区间核对

**$`0\lt z\le1/2`$。** 有 $`Z\le1/32`$，$`A_0\gt8`$，$`B\gt7`$。这次 $`\gamma`$ 可取到 $`5/6`$，但 $`1-\gamma\ge1/6`$ 仍足以保留原分母 13：
```math
a=\int_0^1[1-(1+tZ)^{\gamma-1}]\,dt
\ge\frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}
\ge\frac{Z}{12(33/32)^2}>\frac{Z}{13}.
```
由 $`r_B\gt0.999`$、$`1-r_B\le\gamma Z/B^p`$ 和 $`q\le Z`$ 得
```math
sZ>3.55,\qquad
h_2\le(\alpha/\eta)B^{1-p}(1+Z)^\gamma<0.001 .
```
从而 $`J\lt2.30`$，$`w\lt2.668`$。式 (1) 右边至多 $`2.668\log(26/Z)`$，而 $`Z[2.30+2.668\log(26/Z)]`$ 递增，右端用 $`\log832\lt7`$ 即小于 $`3.55`$。

**$`1/2\le z\le2`$。** [verify_twelve_small.py](verify_twelve_small.py) 调用 [共用区间算法](verify_fifteen_small.py)，只在 $`h`$ 的乘数中附加 $`1/2`$。按 [lower-small.md §4](lower-small.md) 以 $`a,D_0`$ 的正下界代入右侧，仿射支验 $`b=0,1`$，对数支验 $`b=\min\{1,2a^2/[(w-2a)D_0]\}`$。每个 $`z`$ 片均覆盖整个指数区间，含 $`p=6`$。默认 25 个闭盒，式 (1) 左减右的最小认证下界 $`\gt0.0127170`$；加密一次为 50 盒、$`\gt0.0242095`$，两次为 100 盒、$`\gt0.0298553`$。

~~~sh
python -B verify_twelve_small.py
python -B verify_twelve_small.py --refine 1
python -B verify_twelve_small.py --refine 2
~~~
