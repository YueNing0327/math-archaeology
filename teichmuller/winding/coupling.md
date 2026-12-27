# 各层互相影响，为什么仍能按层计数？

这是[几何精度与信息量](precision.md)的核心估计。两个不同序列的校准域做比较时，没有改动整数的某一层，洞心也可能移动。这里证明：**只要两布局不同，移动最大的一层一定改动了整数。** 因而不能把很小的几何变化借其他层放大成新的可辨读数。另一个结论是：在大整数层，真实间距与忽略耦合的理想间距足够接近，连容量公式的第二项都不受影响。

## 1. 记号与目标

固定[镜像基准对](anchor.md)和[焦点公式](anchor-focus.md)中的参数：
```math
 T>0,\quad S=4T,\quad A=e^S,\quad B\ge512(1+S)^2A^2,\quad
 \delta_i=4^{-i},\quad x_i=1-\delta_i,\quad r_i=\delta_i/(4B).
```
正整数标签从 $`i=1`$ 开始，第 0 对是基准对。校准关系及位移为
```math
 \begin{aligned}
 M_0&=1/(2T),\quad M_i=(N_i-1/2)/T\quad(i\ge1),\\
 e_i&=s_iQ_{i,+}(U)-\lambda_i,\qquad
 \lambda_i=M_i-e_i\ge 1/S,\quad |e_i|\le b_*:=8A/B,\\
 t_i&=\cosh(1/\lambda_i)-1,\quad g_i=2r_it_i,\quad
 z_{i,\pm}=x_i\pm ir_i(1+t_i).
 \end{aligned}
```
其中 $`U`$ 在基准上洞取 $`s_0=1`$，其余上洞取 $`s_i=-1`$，外圆上半弧取 $`-1`$，下半域奇反射。与另一布局（加撇）比较，记
```math
 \Delta_i=|t_i-t_i'|,\qquad D_i=r_i\Delta_i,\qquad D=\sup_i D_i .
```
因为 $`D_i\to0`$，只要 $`D\gt0`$ 就有最大项。我们会证明
```math
 \boxed{r_i|e_i-e_i'|\le (9/B)D.} \qquad (1)
```
在证明 (1) 时只要几何满足 $`0\lt\sigma_i=1/\lambda_i\le S`$ 即可，不用假设都已校准。真正需要校准的是最后一步：若第 $`i`$ 项的目标相同，就有
```math
 D_i\le S^2\sinh S\, r_i|\lambda_i-\lambda_i'|
 = S^2\sinh S\, r_i|e_i-e_i'|
 \le \frac{9S^2\sinh S}{B}D<D\qquad(D>0). \qquad (2)
```
这里包括基准对。最后一个严格不等式直接来自 $`B`$ 的假设。

## 2. 一次只移动一对：先从窄缝里出来

先只移动第 $`j`$ 对。以下 $`w=(z-x_j)/r_j`$，$`t=\cosh\sigma-1`$、$`c=\sinh\sigma`$，省略 $`j`$，$`\Delta=|t-t'|`$。在 $`|w|\ge 2A`$ 展开双极场
```math
 V(w)=\frac1\sigma\log\left|\frac{w+ic}{w-ic}\right|
 =2\Re\sum_{n\ {\mathrm{odd}},\ n\ge1}\frac{(i/w)^n}{n}\,p_n(t),
 \qquad p_n(t)=\frac{\sinh^n\sigma}{\sigma}.
```
奇数次幂的好处在于对真实位移参数 $`t`$ 微分时不会在缝接触极限发散：
```math
 |p_n'(t)|\le n A^{n-1},\qquad |p_n(t)|\le A^n. \qquad (3)
```
事实上 $`p_1=\int_0^1\cosh(u\sigma)\,du`$，所以 $`0\le p_1'(t)\le1/2`$；再用 $`p_n=p_1[t(t+2)]^{(n-1)/2}`$ 和 $`p_1\le A`$。由 (3) 求和，$`|V-V'|\le3\Delta/|w|`$。

在新旧公共区域上取 $`Z=(s_jU-V)-(s_jU'-V')`$。在第 $`j`$ 对新旧圆上属于公共域边界的部分，一方残差为零，另一方由[长领圈屏障](anchor.md)至多为 $`2\log(1+\Delta)/\log B`$：该点到另一布局同侧圆心的归一化距离在 1 与 $`1+\Delta`$ 之间。在其他所有洞和外圆上，$`U,U'`$ 的边值相同，且 $`|w|\ge B`$，所以 $`|Z|\le3\Delta/B`$。由最大值原理，$`|Z|\le\Delta`$。外圆的两个例外端点按原稿用对数屏障处理。因此
```math
 |U-U'|\le3\Delta\qquad (|z-x_j|\ge R:=2A r_j). \qquad (4)
```
直接估计移动洞边上的 $`U-U'`$，会遇到窄缝内的巨大梯度；这里是先减掉两套布局各自的双极场。

## 3. 利用实轴与外壁相交处的直角

写 $`z=x+iy`$，先在上半域工作。去掉以 $`x_j`$ 为心、半径 $`R`$ 的半圆盘后，场差在其余边界上均为零，人工半圆上的界为 (4)。用上半单位盘的调和函数
```math
 P(v)=\frac2\pi\arctan\frac{2\Im v}{1-|v|^2},
 \qquad v=-R/(z-x_j)
```
作屏障：在上半圆弧为 1、直径为零且内部非负。对 $`|v|\le1/2`$ 有 $`P(v)\le2\Im v`$。于是
```math
 |U-U'|\le6\Delta R\,y/|z-x_j|^2
 \quad (|z-x_j|\ge2R). \qquad (5)
```
在 $`|z-x_j|=\delta_j/4`$ 上，这不超过 $`48A\Delta y/(B\delta_j)`$。

**还要利用外壁，而不仅是实轴。** 在上半单位盘，两个函数
```math
 L(z)=-\Im (1-z)^2=2(1-x)y,\qquad
 H(z)=\Im (1-z)^{-2}=\frac{L(z)}{|1-z|^4}
```
均为正调和函数。在刚才的人工半圆 $`|z-x_j|=\delta_j/4`$ 上，
$`L(z)\ge1.5\delta_j y`$，$`H(z)\ge.6y/\delta_j^3`$。所以在这条半圆之外，分别比较得
```math
 |U-U'|\le \frac{80A\Delta}B
 \min\left(\frac{L(z)}{\delta_j^2},\delta_j^2 H(z)\right).
```
这是两次独立比较，不需要假设最小值是调和函数。第 $`i\ne j`$ 对的采样圈 $`|z-x_i|=\delta_i/8,\delta_i/4`$ 均在此范围内，上半圈有 $`L(z)\le2\delta_i^2`$，$`H(z)\le2/\delta_i^2`$。同层采样圈直接用 (5)，下半圈用奇性。因此
```math
 \|U-U'\|_{\text{第 }i\text{ 层采样圈}}
 \le \frac{160A}{B}\,16^{-|i-j|}\Delta_j. \qquad (6)
```
这里的范数只在两条采样圈上取。衰减因子 $`16^{-|i-j|}`$ 比洞半径比例 $`4^{-|i-j|}`$ 多一重，这是接下来能在**物理长度单位**下估计整条无限序列的原因。

## 4. 求和与焦点读数

逐个改变所有坐标，用[逐坐标连续性](anchor.md)取极限；所有中间布局都满足相同隔离条件。代入 $`\Delta_j\le D/r_j`$ 得
```math
 \|U-U'\|_{\text{第 }i\text{ 层采样圈}}
 \le\frac{160A}{B}\frac D{r_i}
 \left(1+\frac13+\frac1{63}\right)
 \le\frac{216A}{B}\frac D{r_i}.
```
两个尾和分别是 $`\sum_{k\ge1}4^{-k}`$ 和 $`\sum_{k\ge1}64^{-k}`$。第 0 对也包括在内。

[焦点读数公式](anchor-focus.md)中，若正则部分为 $`\Re\sum_{n\ge1} A_n w^n`$，则
```math
 e_i=-s_i\Re\sum_{n\ {\mathrm{odd}}} A_n i_{\mathrm{c}}^{\,n} p_n(t_i),
 \qquad i_{\mathrm{c}}=\sqrt{-1}.
```
这里用 $`i_{\mathrm{c}}`$ 区别层号 $`i`$；实轴反射奇性使所有偶数项在虚轴上取零，故只用 (3) 的奇数项。系数模至多为 $`4/B^n`$，系数变化至多是此数乘两采样圈上的场差界。分开估计几何参数变化与系数变化，
```math
 |e_i-e_i'|\le
 \frac4{B(1-A/B)^2}\Delta_i
 +\frac{8A}{B}\frac{216A}{B}\frac D{r_i}.
```
用 $`4/(1-A/B)^2\le5`$、$`5+1728A^2/B\lt9`$，即得 (1)。

## 5. 大整数档位的近等距式

令 $`f(x)=\cosh(1/x)-1`$，理想位移
$`D_i^0=r_i|f(M_i)-f(M_i')|`$。当 $`i\ge1`$、$`n=\min(N_i,N_i')`$ 时，
```math
 \boxed{\displaystyle
 |D_i-D_i^0|\le C_{T,B}
 \left(\frac{D_i^0}{n}+\frac D{n^3}\right).} \qquad (7)
```
先同时将 $`M_i,M_i'`$ 减去同一个 $`e_i`$。两端及其间的逆双极长度均至少为 $`n/(4T)`$，因为 $`|e_i|\le b_*\lt1/(4T)`$。又
```math
 -f'(x)=\frac{\sinh(1/x)}{x^2},\qquad
 \left|\frac{d}{dx}\log(-f'(x))\right|=
 \frac2x+\frac{\coth(1/x)}{x^2}=O_T(1/n).
```
因此平移后导数在对应点的相对变化为 $`O_{T,B}(1/n)`$，积分给第一项。再把第二个平移量从 $`e_i`$ 改为 $`e_i'`$；利用 $`|f'|=O_T(n^{-3})`$ 和 (1) 得第二项。这里的常数与层号和其他所有标签无关，两端标签也不必同阶。

式 (2) 与 (7) 一起，才允许把[理想单层计数](levels.md)用到真正联合校准的无穷多洞上。
