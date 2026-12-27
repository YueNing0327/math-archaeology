# 十一维小相对价预算：区分端点支付和原图交叠

**结论。** 设
```math
6.06\le p\le6.08,\qquad 0<z\le2.1,\qquad
c=\log2,\qquad d=1/6,\qquad
M=0.377,\quad\alpha=0.57,\quad\eta=0.845 .
```
沿用 [lower-small.md](lower-small.md) 的平面归一化与价格记号，要求 $`P(0)=0`$，$`P`$ 非减且为 $`M`$-Lipschitz，$`P(u)\le e^u-1-u`$ 对 $`u\ge0`$ 成立。本节使用两项输入：

1. 第二层的物理端点允许按 $`A=A_0+2`$ 支付，其中 $`A_0=2c/d=12\log2`$。
2. 冻结原纵线分母的压底估计为
   ```math
   \mathcal H_H^*-\mathcal P(H)\ge
   \mathcal H_{H^\circ}^*-\mathcal P^\circ-1.20V_2 .
   ```

在这些条件下，[lower-small.md 式 (1)](lower-small.md) 对以下新系数成立。本节不要求无误差的超模性。

## 1. 增加的 2 放在哪里

置 $`\Lambda=\eta A`$、$`Z=z^p`$、$`\gamma=1-1/p`$、$`r_L=(1+Z/L^p)^{-\gamma}`$、$`W=(1+1/Z)^\gamma`$、$`q=Zr_1=z/W`$。与[十二维的缩放](twelve-small.md)相同，第二层用高度 $`v/\eta`$ 和行 $`w_\Lambda`$。高度核、体积均按原高 $`v`$ 记，故各自的系数要乘 $`1/\eta`$；底集投影量 $`b^2`$ 不变。于是
```math
\begin{gathered}
h=\frac{1-r_1}{\gamma q},\qquad h_2=\frac{\alpha A(1-r_\Lambda)}{\gamma q},
\qquad s=\frac{\alpha A r_\Lambda-r_1}q,\\
D_0=\frac{(1-\alpha)z+\alpha\Lambda(Z/\Lambda^p)r_\Lambda}{q}
=(1-\alpha)W+\alpha\left(\frac{1+1/Z}{1+(\Lambda/z)^p}\right)^\gamma .
\end{gathered}
```
**原图的错位费没有改变**，故原图交叠界仍用
```math
C_b=\min\{A_0(1-b),-2\log b\}\qquad(0<b\le1).
```
在这里加 2 会高估原图可用的熵。

令 $`a=1-h`$。对 $`\mathcal H_H^*-\mathcal P(H)`$，只有与第一层作差的 $`h`$ 份用到压底，所以加收的是 $`1.20hV_2`$。由 $`1+c+d\lt1.86`$ 和 [第二层高度核](paths.md) 的 $`T_2\le(p-1)V_2\le5.08V_2`$，取
```math
J=h(1+d+1.86M+1.20)+5.08h_2 .
```
因 $`4cM\lt1+M`$，删层后的凹性及切线续延证明同 [lower-small.md §§2–3](lower-small.md)。好线自动成立；对 $`b\gt0`$，充分条件为
```math
s-J\ge\max\left\{0,\ w\log\frac{u}{a+D_0 b}-a C_b\right\},
\qquad u=1+a,\qquad w=(1+M)u .
\qquad (1)
```

## 2. 独立区间证书

**$`0\lt z\le1/2`$。** 由 $`Z\le1/64`$、$`1-\gamma\gt0.16`$ 及 $`h`$ 的积分式得
```math
a\ge\frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}
>\frac{0.16 Z}{2(65/64)^2}>\frac{Z}{13}.
```
又 $`A\gt10`$，$`\Lambda\gt8`$，$`r_\Lambda\gt0.999`$，$`1-r_\Lambda\le\gamma Z/\Lambda^p`$，所以
```math
sZ>4.69,\qquad
h_2\le(\alpha/\eta)\Lambda^{1-p}(1+Z)^\gamma<0.0001 .
```
故 $`J\lt3.07`$，$`w\lt2.754`$。式 (1) 右边至多 $`2.754\log(26/Z)`$；$`Z[3.07+2.754\log(26/Z)]`$ 递增，在 $`Z=1/64`$ 用 $`\log1664\lt8`$ 即小于 $`4.69`$。

**$`1/2\le z\le2.1`$。** [verify_eleven_small.py](verify_eleven_small.py) 只从 [ramp_constants.py](../../finite-threshold/ramp_constants.py) 导入整数区间运算，不借用低指数证书。这里放掉 $`D_0`$ 的正项，并直接用
```math
D_0\ge(1-\alpha)W,\qquad
h_2\le(\alpha/\eta)W(z/\Lambda)^{p-1},\qquad
s=\alpha A r_\Lambda W/z-1/Z.
```
对每个闭盒，用 $`Z`$ 下端、$`\gamma`$ 上端代入 $`h=((1+Z)^\gamma-1)/(\gamma Z)`$ 得上界。由 [lower-small.md §4](lower-small.md) 的单调性，式 (1) 右侧的 $`a,D_0`$ 可分别换成正下界；以下仍写 $`a`$，把换后的 $`D_0`$ 记为 $`D`$，$`u,w`$ 随 $`a`$ 同换。

令 $`L(b)=w\log(u/(a+Db))`$。仿射支只验 $`L(0)-a A_0,L(1)`$。对数支 $`L(b)+2a\log b`$ 的导数符号为 $`2a^2-(w-2a)Db`$ 的符号。由 $`w-2a\gt0`$，把 $`b`$ 放宽到整个正半轴所得最大值为
```math
w\log\frac{u(w-2a)}{aw}
+2a\log\frac{2a^2}{D(w-2a)} .
```
因此只须用 $`s-J`$ 的下界减去这三项上界与零中的最大者。默认将 $`z`$ 等分为 64 个闭区间，每片覆盖整个 $`p`$ 段，最小认证余量 $`\gt0.0547849`$；加密一次为 128 片、$`\gt0.0676260`$，两次为 256 片、$`\gt0.0739426`$。

~~~sh
python -B verify_eleven_small.py
python -B verify_eleven_small.py --refine 1
python -B verify_eleven_small.py --refine 2
~~~
