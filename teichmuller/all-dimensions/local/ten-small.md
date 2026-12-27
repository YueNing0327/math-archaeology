# 十维小相对价预算

**结论。** 取
```math
6.208\le p\le6.21,\qquad 0<z\le2.05,\qquad
c=\log2,\quad d=0.173,\quad M=0.431,\quad
\alpha=0.52,\quad\eta=0.818 .
```
按 [lower-small.md](lower-small.md) 的记号，设 $`P(0)=0`$，$`P`$ 非减且为 $`M`$-Lipschitz，$`P(u)\le e^u-1-u`$ 对 $`u\ge0`$ 成立。以如下两项为输入：

* 第二层物理端点允许按 $`A=11.48`$ 支付；
* 冻结原纵线分母时有
  ```math
  \mathcal H_H^*-\mathcal P(H)\ge
  \mathcal H_{H^\circ}^*-\mathcal P^\circ-1.38V_2 .
  ```

则 [lower-small.md 式 (1)](lower-small.md) 对下述系数成立。这里保留完整的 $`1.38V_2`$ 压底误差，不需改小。

## 1. 从两层预算到标量条件

令 $`A_0=2c/d`$、$`\Lambda=\eta A`$、$`Z=z^p`$、$`\gamma=1-1/p`$、$`r_L=(1+Z/L^p)^{-\gamma}`$、$`W=(1+1/Z)^\gamma`$、$`q=Zr_1=z/W`$。第二层行用 $`w_\Lambda`$，高度为 $`v/\eta`$。体积和 [纯高度核](paths.md) 仍按原高 $`v`$ 记，故其系数中有 $`\Lambda/\eta=A`$；底集投影项无此缩放。具体为
```math
\begin{gathered}
h=\frac{1-r_1}{\gamma q},\qquad h_2=\frac{\alpha A(1-r_\Lambda)}{\gamma q},
\qquad s=\frac{\alpha A r_\Lambda-r_1}q,\\
D_0=(1-\alpha)W+\alpha
\left(\frac{1+1/Z}{1+(\Lambda/z)^p}\right)^\gamma .
\end{gathered}
```
原图交叠由错位费 $`c,d`$ 控制，不随物理支付提高。故
```math
C_b=\min\{A_0(1-b),-2\log b\},\qquad A_0=\frac{2\log2}{0.173},
```
**不是**在这里用 $`11.48`$。

写 $`a=1-h`$。只有与第一层作差的 $`h`$ 份需压底；$`a`$ 份仍用原图两界。由 $`1+c+d\lt1.867`$ 和 $`T_2\le(p-1)V_2\le5.21V_2`$，在 [lower-small.md 式 (4)](lower-small.md) 中取
```math
J=h(1+d+1.867M+1.38)+5.21h_2.
```
因 $`4cM\lt1+M`$，删层后的凹性及两个端点证明不变。好线自动成立；对 $`b\gt0`$，只须验
```math
s-J\ge\max\left\{0,\ w\log\frac{u}{a+D_0b}-aC_b\right\},
\qquad u=1+a,\qquad w=(1+M)u .
\qquad (1)
```

## 2. 连续区间证书

**$`0\lt z\le1/2`$。** 由 $`Z\le1/64`$、$`1-\gamma\gt0.16`$ 得
```math
a=\int_0^1[1-(1+tZ)^{\gamma-1}]\,dt
\ge\frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}
>\frac{0.16Z}{2(65/64)^2}>\frac Z{13}.
```
又 $`\Lambda\gt9`$，$`r_\Lambda\gt0.999`$，$`1-r_\Lambda\le\gamma Z/\Lambda^p`$，于是
```math
sZ>4.96,\qquad
h_2\le(\alpha/\eta)\Lambda^{1-p}(1+Z)^\gamma<0.0001 .
```
故 $`J\lt3.36`$，$`w\lt2.862`$，式 (1) 右边至多 $`2.862\log(26/Z)`$。函数 $`Z[3.36+2.862\log(26/Z)]`$ 递增，右端用 $`\log1664\lt8`$ 即小于 $`4.96`$。

**$`1/2\le z\le2.05`$。** [verify_ten_small.py](verify_ten_small.py) 只复用 [ramp_constants.py](../../finite-threshold/ramp_constants.py) 的整数区间运算。本段直接用
```math
D_0\ge(1-\alpha)W,\qquad
h_2\le(\alpha/\eta)W(z/\Lambda)^{p-1},\qquad
s=\alpha A r_\Lambda W/z-1/Z .
```
由积分式，$`h`$ 在 $`Z`$ 下端、$`\gamma`$ 上端有上界。按 [lower-small.md §4](lower-small.md) 的单调性，先把 (1) 右边的 $`a,D_0`$ 换成正下界 $`a,D`$，$`u,w`$ 随 $`a`$ 同换。记 $`L(b)=w\log(u/(a+Db))`$。仿射支凸，验 $`L(0)-aA_0,L(1)`$；对数支 $`L(b)+2a\log b`$ 的导数符号为 $`2a^2-(w-2a)Db`$ 的符号。因 $`w\gt2a`$，在整个 $`b\gt0`$ 上取最大值，得上界
```math
w\log\frac{u(w-2a)}{aw}
+2a\log\frac{2a^2}{D(w-2a)} .
```
脚本逐片验证 $`s-J`$ 的下界大于上述三项上界与零中的最大者。默认按 $`z`$ 等分为 155 个闭区间，每片覆盖全部 $`p`$，最小认证余量 $`\gt0.0211526`$；加密一次为 310 片、$`\gt0.0275235`$，两次为 620 片、$`\gt0.0306893`$。

~~~sh
python -B verify_ten_small.py
python -B verify_ten_small.py --refine 1
python -B verify_ten_small.py --refine 2
~~~
