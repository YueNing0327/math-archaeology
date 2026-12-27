# 八维的跨层配对：边际落差小于 0.259

沿用[九维配对](nine-marginal.md)的定义，令 $`c=\log 2,\ d=1/6,\ A_0=2c/d`$。现设 $`\Psi`$ 一阶连续、有限分段二次可微，附加斜率 $`m=\Psi'-1`$ 在光滑段满足
```math
 0\le m\le M=.613,\qquad m'\ge-\frac{1-\kappa m}{\lambda},
 \qquad\kappa=.10,\quad\lambda=4.12 .
```
这些条件只约束价格，不要求任意冻结标签超模。

**结论。** 把平面有界可测集 $`H`$ 的每条纵线 $`I_y`$ 压到等长的初始区间，得 $`H^\circ`$。记 $`l=|I_y|,\ v=\delta(I_y)/(2c)`$；$`\mathcal P^\circ`$ 的分母仍用原纵线的修正长度。按 [lower-small.md §1](lower-small.md) 的记号，
```math
 \mathcal H_H^*-\mathcal P(H)
 \ge \mathcal H_{H^\circ}^*-\mathcal P^\circ
      -\mu |H\setminus H^\circ|
 \ge \mathcal H_{H^\circ}^*-\mathcal P^\circ
      -\mu\int\min\{l,A_0v\}\,dy,\qquad \mu=.259 .
```
因此小相对价预算可放宽用 $`.27`$，且只扣与第一层相减的 $`h`$ 份。这里并未证明其他预算、法向或环的条件。

## 1. 沿用配对，而不是沿用九维的数值界

令 $`\bar c=.6932\gt c,\ L_0=1+\bar c+d`$。对同一横格，在嵌套背景 $`X\subseteq Y`$ 上同步填充至相同长度。写 $`z=\log(\ell_Y/\ell_X)`$、$`r=e^{-z}`$、$`w=1-r`$、$`J=(L_0-1)w`$。因为
```math
 0<\kappa M<1,\qquad \kappa L_0<\lambda,\qquad L_0<\lambda ,
```
[九维配对 §1](nine-marginal.md) 对旧格斜率的保留下界和关于旧斜率的单调性仍成立。两背景的单位边际之差至多为
```math
 D(z)=L_0M-z-r(L_0-J)
 \left[\frac1\kappa-\left(\frac1\kappa-M\right)
 e^{\kappa(z+J)/\lambda}\right]_+ .
```
下节对全部 $`z\ge0`$ 证明 $`D(z)\lt\mu`$。沿填充量积分，对宽度 $`b_a`$ 的格 $`a`$，在 $`X`$ 上加入该格的收益减去在 $`Y`$ 上的收益至多为 $`\mu b_a`$。

取纵线按长度递减排序的前缀 $`P_{a-1}`$。同一格在多余层上的加入背景包含于 $`P_{a-1}`$，在缺失层上的加入背景包含 $`P_{a-1}`$，两组层长相等。按[九维配对 §3](nine-marginal.md) 逐格配对，故只对 $`H\setminus H^\circ`$ 计一次费，而非对整个对称差计费。余下放宽用 $`|I_y\setminus(0,l)|\le\min(l,\delta(I_y)/d)`$，可测极限同该节。

## 2. 新参数的连续证书

在 $`D`$ 的表达式里先固定 $`r,J`$。截零时关于显式变量 $`z`$ 的导数是 $`-1`$；方括号为正时，$`(1-\kappa M)e^{\kappa(z+J)/\lambda}\lt1`$，故导数至多 $`-1+L_0/\lambda\lt0`$。改取六次下界
```math
 Z=\sum_{i=1}^6 w^i/i\le -\log(1-w)=z,\qquad
 t=\kappa(Z+J)/\lambda .
```
整个 $`0\le w\le1`$ 上 $`t\in[0,2/3]`$，从三次项起以几何级数估计得 $`e^t-1\le E(t)=t+t^2/2+t^3/5`$。将 $`z`$ 换成 $`Z`$，再放掉正部，得到
```math
 D(z)\le U(w)=L_0M-Z-(1-w)(L_0-J)
 \left[M-\left(\frac1\kappa-M\right)E(t)\right] .
```

[有理验证器](verify_eight_marginal.py)只复用[九维脚本](verify_nine_marginal.py)的多项式运算和 Bernstein 基变换、二分函数。重新构造 $`\mu-U`$ 的 20 次 Bernstein 表示，并以 21 个不同的有理点独立核对多项式恒等式。**正性不靠这 21 个点**：逐次二分得到 64 个闭区间，所有 Bernstein 系数均 $`\gt.00018924`$；加密两次为 256 个闭区间，均 $`\gt.00018946`$。由基函数非负且和为 1 即得全区间正性。

~~~sh
python -B verify_eight_marginal.py
python -B verify_eight_marginal.py --refine 2
~~~
