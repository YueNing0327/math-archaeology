# 离 Airy 刻度还差多少？一行有限点的误差判据

[相邻力差定理](ring-edge.md)只需每个固定编号上的误差趋零。这里改用一个能从有限数据算出的量，换来**线性误差界**。

## 1. 带权力差

给定 $`N\ge2`$ 个严格递增的点，平移、缩放至 $`x_1=0,x_2=1`$。记
```math
 \begin{gathered}
 F_i=\sum_{j\ne i}(x_i-x_j)^{-1},\qquad
 e_i=F_i-F_1,\qquad S_p=\sum_{j=2}^N x_j^{-p},\\
 E=\sum_{j=2}^N\frac{|e_j|}{x_j^3},\qquad
 a=3S_2,\qquad b=4S_3,\qquad
 \alpha_i=|a_i|,\quad g=\alpha_2-\alpha_1 .
 \end{gathered}
```
这里 $`a_i`$ 是从原点向左数的第 $`i`$ 个 Airy 零点，$`E`$ 是误差指标，不是能量。

**定理。** 若 $`E\le1`$，则存在绝对常数使
```math
 \boxed{\displaystyle |a-\alpha_1 g^2|+|b-g^3|\le C E .} \qquad (1)
```
对每个固定 $`m`$，存在 $`c_m,C_m\gt0`$，使 $`E\lt c_m`$ 时自动有 $`N\ge m`$，且
```math
 \boxed{\displaystyle
 \max_{i\le m}\left|x_i-\frac{\alpha_i-\alpha_1}{g}\right|\le C_m E .} \qquad (2)
```
常数与点数无关，不主张对所有编号一致。下文给一般证明，未将 $`c_m,C_m`$ 数值化。

## 2. 把误差搬进微分方程

由[相邻力差恒等式](ring-edge.md)得
```math
 e_2=2-\sum_{j\ge3}\frac1{x_j(x_j-1)},\qquad
 1\le S_3\le S_2\le3-e_2\le3+E\le4. \qquad (3)
```
取 $`Y=z\prod_{j=2}^N (1-z/x_j)e^{z/x_j}`$，其对数导数 $`L=\sum_j1/(z-x_j)-F_1`$ 在 $`x_i`$ 处的有限部是 $`e_i`$。$`Q=L'+L^2`$ 只有简单极点，留数是 $`2e_i`$，在无穷远趋于 $`F_1^2`$，因而
```math
 Q=F_1^2+2\sum_{j\ge2}\frac{e_j}{z-x_j}.
```
在 0 处用 $`L=1/z-S_2z-S_3z^2-S_4z^3+\cdots`$，得三条精确恒等式
```math
 2\sum_{j\ge2}\frac{e_j}{x_j}=S_1^2+3S_2,\qquad
 \sum_{j\ge2}\frac{e_j}{x_j^2}=2S_3,\qquad
 2\sum_{j\ge2}\frac{e_j}{x_j^3}=5S_4-S_2^2. \qquad (4)
```
取出前两项得到
```math
 Y''+(a+bz)Y=D(z),\qquad
 D(z)=2z^2\sum_{j\ge2}\frac{e_jY(z)}{x_j^2(z-x_j)}. \qquad (5)
```
表面上的极点都可去。由 $`|(1-w)e^w|\le e^{|w|^2/2}`$（平方后用 $`1+t\le e^t`$），删去任意一个线性因子后，
```math
 \left|\frac{Y(z)}{1-z/x_j}\right|\le |z|e^{|z|+2|z|^2},
 \qquad |D(z)|\le 2E |z|^3e^{|z|+2|z|^2}.
```
这里用 (3)。因此每个固定紧集上的右端都是 $`O(E)`$，不需额外的最小间距假设。

## 3. 不靠猜测选定正确那一支

**先用无零点的负半轴。** 设 $`u(r)=-Y(-r)`$，则
```math
 r e^{-2r^2}\le u(r)\le r,\qquad |u'(r)|\le 1+4r^2,\qquad
 |D(-r)|\le2Er^3,\qquad r\ge0.
```
前两式由 $`\log(1+t)-t\in[-t^2/2,0]`$ 和对数导数得到，第三式将 (5) 中的 $`|z-x_j|`$ 下界为 $`x_j`$。取
```math
 v(r)=\mathrm{Ai}(b^{1/3}r-\alpha_1),\qquad
 v''=(br-\alpha_1 b^{2/3})v .
```
$`v(0)=0`$，其后为正，在正无穷与导数一起指数衰减。积分 $`(u'v-uv')'`$，两端边界项均为零，得
```math
 |a-\alpha_1 b^{2/3}|\int_0^\infty uv\,dr
 \le2E\int_0^\infty r^3v\,dr .
```
由 $`4\le b\le16`$，右端积分一致有界，左端积分单在 $`[1/4,1/2]`$ 上就有统一正下界。故 $`a=\alpha_1 b^{2/3}+O(E)`$。

**再用两个已知零点之间的正性。** 取 $`w(z)=-\mathrm{Ai}(-\alpha_1-gz)`$。它在 $`(0,1)`$ 上为正，端点为零，满足 $`w''+(\alpha_1g^2+g^3z)w=0`$。同样的积分给出
```math
 (a-\alpha_1g^2)\int_0^1Yw\,dz+(b-g^3)\int_0^1 zYw\,dz=O(E).
```
两个积分都有统一正下界（在 $`[1/4,1/2]`$ 用 $`\log(1-t)+t\ge-t^2`$，故 $`Y\ge z e^{-4z^2}`$），也有统一上界。代入第一步，两个主项同号，因为 $`b^{2/3}-g^2`$ 与 $`b-g^3`$ 同号，得 (1)。

用到的 Airy 性质见 [NIST 正轴渐近](https://dlmf.nist.gov/9.7#E5)和[负实零点](https://dlmf.nist.gov/9.9#T1)。

## 4. 系数控制变成位置控制

以 $`Y(0)=0,Y'(0)=1`$ 为初值，把 (5) 和 $`Y_*=w/w'(0)`$ 的方程相减。由 (1)、(5) 和紧区间上的一致界，在 $`[0,R]`$ 上有
```math
 \|Y-Y_*\|_{C^1[0,R]}\le C_R E .
```
例如写为两个一阶方程后积分，用格朗沃尔不等式。取 $`R`$ 介于标准化的第 $`m`$ 和第 $`m+1`$ 个零点之间。每个零点取一个互不相交的小邻域，使 $`|Y_*'|`$ 在其中有正下界；补集上 $`|Y_*|`$ 有正下界。$`E`$ 充分小时，每个邻域恰有一个零点，补集没有（首点恒为 0）。由中值定理得到 (2)。

## 5. 若排斥力与一个单调外场平衡

若 $`e_j\ge0`$，(4) 立刻给出
```math
 E=\tfrac12(5S_4-S_2^2),\qquad
 E\le3\max_{2\le j\le m}\frac{e_j}{x_j}+6\sqrt{3/m}\qquad(2\le m<N).
```
因为此时 $`S_2\le3`$，且 $`x_{m+1}\ge\sqrt{m/3}`$，远端用 $`\sum e_j/x_j^2=2S_3`$。第一式只需两个矩，确认符号条件后，算这两个矩只需线性次运算。**不能**在误差有正有负时仍把带符号的和当成 $`E`$。

如果整行满足 $`0\le e_j\le\tau x_j`$，则 $`E\le3\tau`$。这使一类[非线性幂次外场](ring-edge-power.md)无需先知道极限密度，就能给出固定编号的误差率。

[有理脚本](verify_ring_edge.py)复核有限行的力差和 (5)；[Airy 常数脚本](verify_ring_airy.py)核对前两个零点。它们不用于替代两个区间上的比较。
