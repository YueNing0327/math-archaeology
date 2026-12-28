# 奇环上二次原函数的最小振幅：为什么是 5/2，下一项为什么是 6？

给定奇数 $`k=2m+1\ge3`$，下标按 $`k`$ 循环，取 $`\sigma_i\in\{\pm1\}`$，$`\sum_i\sigma_i=1`$。记
```math
 \Delta^2 V_i=V_{i+1}+V_{i-1}-2V_i=\sigma_i-1/k,\qquad
 H_k=\min_\sigma\big(\max_i V_i-\min_i V_i\big).
```
右端和为零，先累加成一阶差分、减去这些差分的平均再累加，就得到周期解；它只差一个任意常数。本文证明
```math
 \boxed{\displaystyle H_k=\frac52-\frac{6+o(1)}{\sqrt k}} . \qquad (1)
```
这是沿**所有奇数**的极限。还可以只用 $`O(k)`$ 次整数运算和整数平方根，精确求出有限 $`k`$ 的最小值和一个取到它的词。

[居中构造 §2](ring-defects.md)已给出一致有界的原函数，[二次取整族 §5](ring-next-quadratic.md)在特定翻转位置出现了相差 $`5/2+o(1)`$ 的两种高度。这里改为对**全体词**优化振幅本身。它是[双峰上界](ring-next-pair.md)里 $`C-1`$ 的最小可能值；这并不说明使该上界最小的词会使原来的弦长积最大，也不涉及某个辅助能量的局部极值。

## 1. 单位区间里的相位怎样修成合法高度

取 $`Y=V/2,\ \delta=m/k`$。合法的二阶差分恰为
```math
 \Delta^2 Y_i\in\{\delta,\delta-1\}.
```
这两个值分别对应 $`\sigma_i=+1,-1`$，由周期性自动有 $`m`$ 个负号。写 $`x_i=\{Y_i\}\in[0,1)`$，则 $`\Delta^2 x_i\equiv\delta\pmod 1`$。问题在于，直接把每个 $`x_i`$ 都当成高度，二阶差分未必合法。

**一次修正引理。** 更一般地，在任意长度至少为 3 的环上，设 $`1/3\le\delta\le1/2`$，$`0\le x_i\lt1`$ 且 $`\Delta^2x_i\equiv\delta\pmod1`$。令
```math
 P=\{i\mid \Delta^2x_i=\delta+1\},\qquad
 N=\{i\mid \Delta^2x_i=\delta-2\}.
```
则
```math
 \boxed{\displaystyle \widehat Y_i=x_i+\mathbf1_{i\in P}} \qquad (2)
```
是所有满足 $`Y_i\ge0,\ Y_i\equiv x_i\pmod1`$ 的合法高度中**逐点最小**的一个。特别地 $`\max\widehat Y\lt1+(1-\delta)/2`$。

证明：因 $`-2\lt\Delta^2x_i\lt2`$，只有 $`P,N`$ 两类越界。若 $`j\in P`$，则 $`x_j\lt(1-\delta)/2`$，每个邻点 $`i`$ 都有 $`x_i\gt2x_j+\delta`$。因此 $`P`$ 中无相邻点。若 $`i`$ 有一个邻点在 $`P`$ 中，利用另一邻点小于 1，
```math
 \Delta^2x_i<1-(3x_i+\delta)/2<1-2\delta\le\delta .
```
若两个邻点都在 $`P`$ 中，则 $`\Delta^2x_i\lt-x_i-\delta\lt-2\delta\le\delta-1`$，故 $`i\in N`$。

反过来，若 $`i\in N`$ 却没有邻点在 $`P`$ 中，则 $`\Delta^2 x_{i\pm1}\le\delta`$。两式相加并用 $`x_{i\pm2}\ge0`$ 得 $`x_i-(x_{i-1}+x_{i+1})\le\delta`$，代入 $`\Delta^2x_i=\delta-2`$ 得 $`x_i\ge2-2\delta\ge1`$，矛盾。

所以同时把 $`P`$ 上的点抬高 1，各点二阶差分的变化为：$`P`$ 上减 2，$`N`$ 上加 1 或 2，原为 $`\delta-1`$ 的点至多加 1，原为 $`\delta`$ 的点不变。全部合法。任何非负整提升都只能把各点抬高；若不抬高某个 $`P`$ 点，它在该点的二阶差分仍至少是 $`\delta+1`$。这就证明了逐点最小性和高度界。

这个引理固定了单位区间的切口与零下界。它最小化的是最大高度；要最小化振幅，下面还须把切口放对。

## 2. 从全部符号词到 $`k`$ 个切口

设 $`t_i=\{Y_{i+1}-Y_i\}`$。有 $`t_{i+1}\equiv t_i+\delta\pmod1`$，将一周期的 $`t_i`$ 相加得 $`kt_0+m(k-1)/2\in\mathbb Z`$。因 $`k`$ 奇，必有 $`t_0=b/k`$，且
```math
 r_i=kt_i=[b+mi]_k,\qquad
 x_i=\left\{a+\frac{bi+m i(i-1)/2}{k}\right\},\quad b=0,\ldots,k-1 . \qquad (3)
```
这里 $`[s]_k=s-k\lfloor s/k\rfloor`$ 对实数也使用；$`r_i`$ 遍历 $`0,\ldots,k-1`$ 各一次。反之，(3) 取任何实数 $`a`$ 都是周期相位且满足引理的同余式。

对每个 $`(a,b)`$ 记 $`M(a,b)=\max_i\widehat Y_i`$。则
```math
 \boxed{\displaystyle H_k/2=\min_{0\le b<k}M(0,b)=\min_{a,b}M(a,b)} . \qquad (4)
```
一方面每次修正都给出合法高度，所以 $`M(a,b)\ge\mathrm{osc}\widehat Y\ge H_k/2`$。另一方面取最优的 $`Y`$，平移常数并循环移位，使 $`Y_0=\min Y=0`$。这时 $`a=0`$，由 (2) 得 $`M(0,b)\le\max Y=H_k/2`$。不必假设任意切口修正后仍然取到 0。

(4) 已是一种 $`O(k^2)`$ 的精确算法；$`a=0`$ 时所有高度乘 $`k`$ 都是整数。又 $`i\in P`$ 时 $`kx_i\lt(k+1)/4`$，故整数 $`kx_i\le(k-1)/4`$。因此每个奇数 $`k`$ 都有 $`H_k\lt5/2`$。

## 3. 折成一条抛物线

由 $`x_{i+1}=\{x_i+t_i\}`$、$`x_{i-1}=\{x_i+\delta-t_i\}`$ 得
```math
 \Delta^2 x_i=\delta-\lfloor x_i+t_i\rfloor-\lfloor x_i+\delta-t_i\rfloor .
```
于是
```math
 i\in P\iff x_i<\min(1-t_i,t_i-\delta),\qquad
 i\in N\iff x_i\ge\max(1-t_i,1+t_i-\delta). \qquad (5)
```
令
```math
 c=\frac{k+m}2,\quad A=k-c=\frac{k+1}4,\quad
 u=r_i-c,\quad h=\{-c\}\in\{0,1/2\},\quad q_u=kx_i .
```
则 $`u`$ 以步长 1 从 $`-c`$ 走到 $`A-1`$。因 $`r_{i-2}\equiv r_i+1\pmod k`$，相邻的 $`u,u+1`$ 满足
```math
 q_{u+1}-q_u\equiv -2r_i+3m=-2u-1\pmod k .
```
因此存在 $`Q\in[0,k)`$，使得
```math
 q_u=[A+Q-u^2]_k,\qquad i\in P\iff q_u<A-|u| . \qquad (6)
```
改变 $`a`$ 可实现任意 $`Q`$，即使固定 $`b=0`$ 也可以。只在 $`|u|\lt A`$ 有可能发生强制抬高；在这里每个 $`s\in(\mathbb Z+h)\cap[0,A)`$ 都能取到 $`|u|=s`$。

对固定 $`Q`$，定义最小缺口
```math
 D(Q)=\min\{D\mid D=s^2-Q-jk,\quad 0\le s\in\mathbb Z+h,\quad
             j\in\mathbb Z,\quad s<D\le A\} . \qquad (7)
```
确实，$`D=A-q_u`$，左端严格不等式就是 (6) 的抬高条件，右端允许 $`q_u=0`$。只要 $`P`$ 非空，修正后的最大高度必在 $`P`$ 中，等于 $`1+(A-D(Q))/k`$。

下一节证明 $`k\ge163`$ 时所有 $`Q`$ 都有 $`P`$ 点。此时由 (4) 得到
```math
 H_k=\frac52+\frac1{2k}-\frac{2D_*}k,\qquad
 D_*=\max_{0\le Q<k}D(Q)
     =\max_{u_0=-c,-c+1,\ldots,A-1} D([u_0^2-A]_k). \qquad (8)
```
最后一个等号用的是 $`a=0`$ 时 $`q_{u_0}=0`$，其中 $`u_0=b-c`$。这样既可以用连续的 $`Q`$ 来证明存在性，也可以只在有限表上算精确答案。

## 4. 有限算法：每个切口只查十七层

以下 $`k\ge163`$。对 $`j\ge0`$ 写
```math
 \lambda_j=\frac12+\sqrt{Q+jk+\frac14}.
```
在第 $`j`$ 层，$`s\ge0`$ 时 $`s^2-Q-jk\gt s`$ 当且仅当 $`s\gt\lambda_j`$。取格点 $`\mathbb Z+h`$ 上严格越过 $`\lambda_0`$ 的第一个 $`s`$，则
```math
 s<s^2-Q\le(\lambda_0+1)^2-Q=3\lambda_0+1
 <\frac52+3\sqrt{k+\frac14}<\min(A,4\sqrt k). \qquad (9)
```
与 $`A`$ 的比较平方后即 $`k^2-162k+45\gt0`$。这给出了每个 $`Q`$ 的可用点，也给出 $`\limsup D_*/\sqrt k\le3`$。

实现最小缺口的 $`s`$ 满足 $`s\lt D\lt4\sqrt k`$，故 $`j\le15`$；$`j\le-2`$ 时 $`D\gt k`$，也不可能。每层的 $`D`$ 随 $`s`$ 递增，所以：

* $`j=-1`$ 只需试 $`s=h,h+1`$，因为后者至少为 1，必满足 $`s^2+k-Q\gt s`$；
* $`j=0,\ldots,15`$ 只试第一个严格超过 $`\lambda_j`$ 的格点；
* 两种情形均只保留 $`s\lt D\le A`$ 的候选，再取最小值。

计算时取 $`S=2s,\ Q_4=4Q=[(2u_0)^2-(k+1)]_{4k}`$，则 $`S\equiv k+m\pmod2`$。检验
```math
 2S<4D=S^2-Q_4-4jk\le k+1 .
```
对 $`j\ge0`$，从 $`\lfloor\sqrt{1+Q_4+4jk}\rfloor+2`$ 起步，必要时加 1 调整奇偶；即使根号下是完全平方数也不会错收等号。最后把优胜的 $`Q`$ 代回 (6)，例如取 $`r_i=[mi]_k`$，按 (2) 修正并取二阶差分即可还原词。共 $`O(k)`$ 次算术运算及整数平方根，操作数位长 $`O(\log k)`$；未声称线性位复杂度。$`k\lt163`$ 直接用 (4)。

## 5. 下一项：同时避开九道门槛

还须证 $`\liminf D_*/\sqrt k\ge3`$。固定 $`0\lt\eta\lt1/4`$，取 $`Q=kz`$，$`z\in I=(1-\eta,1-\eta/2)`$。我们要求
```math
 0<\{\lambda_j-h\}<\eta,\qquad j=0,\ldots,8 . \qquad (10)
```
也就是说每道门槛都刚刚越过一个格点，使下一次可用的抬高尽量迟。

**存在性。** $`z`$ 在 $`I`$ 中均匀取值时，向量 $`(\sqrt k\sqrt{z+j})_{j=0}^8`$ 模 1 的分布趋于九维环面的均匀分布。为证此事，任取非零整数向量 $`\ell`$，写 $`F(z)=\sum_{j=0}^8\ell_j\sqrt{z+j}`$。它在闭区间附近实解析且不为常数：若某一点的一至九阶导数全为零，去掉每一行的非零系数，得到以 $`\ell_j/\sqrt{z+j}`$ 为未知量、节点 $`1/(z+j)`$ 互异的范德蒙德方程组，矛盾。故 $`F'`$ 在闭区间只有有限多个零点。去掉这些点的任意小邻域后，逐段分部积分得 $`\int e^{2\pi i\sqrt k F(z)}\,dz=O(k^{-1/2})`$，常数可依赖邻域和频率。再缩小邻域，便得原区间的非零频率积分趋于零。用三角多项式逼近连续函数即证。

现在 $`\lambda_j-h=\sqrt k\sqrt{z+j}+1/2-h+O_\eta(k^{-1/2})`$，误差一致，公共平移只有两种。故 (10) 的开盒在充分大的每个奇数 $`k`$ 上都有解。这里平均的是可自由选取的实参数 $`z`$，并未把离散的 $`k`$ 个切口当成独立随机数。

对这样的 $`Q`$，若 (7) 的某个候选 $`D\le3\sqrt k`$，则 $`s^2\lt9k`$，所以 $`j\le8`$；$`j\lt0`$ 又会给出 $`D\ge k-Q\ge\eta k/2`$，充分大时不可能。因此 (10) 迫使 $`s-\lambda_j\ge1-\eta`$。于是
```math
 D=\lambda_j+2\lambda_j(s-\lambda_j)+(s-\lambda_j)^2
 \ge (3-2\eta)\sqrt{(1-\eta)k}.
```
大于 $`3\sqrt k`$ 的候选当然也满足此界。先令 $`k\to\infty`$ 再令 $`\eta\downarrow0`$，结合 (9) 得 $`D_*/\sqrt k\to3`$，代回 (8) 即为 (1)。

## 6. 不修正会坏掉多少点？

对 (3) 的**任意**单位切口，即使 $`a,b`$ 随 $`k`$ 变化，也有
```math
 \frac{|P|}k\longrightarrow\frac1{16},\qquad
 \frac{|N|}k\longrightarrow\frac1{16}.
```
所以直接取小数部分，大约 $`1/8`$ 的二阶差分不合法；若保留零下界，任何合法整提升都必须抬高 $`P`$ 中的每个点，而 (2) 恰好只动这些点。

证明：$`(t_i,x_i)`$ 的经验分布趋于单位环面均匀分布。事实上，按 $`r=r_i`$ 枚举，(6) 给出 $`kx_i\equiv-r^2+2cr+\mathrm{const}\pmod k`$，其中 $`2c`$ 为整数。固定非零整数频率 $`(p,q)`$。若 $`q=0`$，则网格平均最终为零。否则，将相应指数和的模平方按两下标之差 $`d`$ 分组，对 $`r`$ 求和时只有 $`k\mid2qd`$ 的项能留下。因此归一化平均的模至多为 $`\sqrt{\gcd(k,2q)/k}`$，一致趋于零。再用三角多项式逼近即得所述分布。把 (5) 的 $`\delta`$ 换成极限 $`1/2`$ 后，两块三角形均底长 $`1/2`$、高 $`1/4`$，边界零测；移动边界造成的差可用固定的任意细邻域控制。两块面积都是 $`1/16`$。

## 7. 整数复核

[验证脚本](verify_ring_abstract_height.py)默认检查 9,142 组不同周期与参数的相位输入；对 $`3\le k\le19`$ 的所有奇数，枚举全部 125,475 个带标号定重词，直接从符号两次累加求振幅，与 (4) 核对；对 $`163\le k\le301`$ 的所有奇数，将十七层法与 (4) 核对。每个返回词还从符号独立重建原函数。极限 (1) 不是从这些数据拟合出来的。

~~~text
python -B verify_ring_abstract_height.py
python -B verify_ring_abstract_height.py 29 --word
python -B verify_ring_abstract_height.py 100001
~~~

例如 $`H_{29}=50/29`$，一个取到它的词为 00110011001100101010101010101（1 对应负号）。$`H_{100001}=248126/100001`$，此时 $`\sqrt k(5/2-H_k)`$ 在 $`[5.9339,5.9340)`$ 中。有限值并不要求单调逼近。
