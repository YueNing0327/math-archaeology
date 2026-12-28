# 有多少独立的迹？无偏移为 m 个，允许偏移为 2m 个

[每权数量级](ring-ladder-width.md) · [无偏移的递推](ring-ladder-plain.md) · [李矩阵定义](ring-bridge-poles.md) · [精确复核](verify_ring_ladder_traces.py)

设 $`m=n+1\ge2`$。这里研究的是**参数多项式**的代数独立性，尚未对常数取值。记
```math
 K^{[p]}=K_{\partial_{p+1}},\qquad
 T_{p,r}=\mathrm{tr}\big((K^{[p]})^r\big)
 \quad (p=2,4,6,8;\ 1\le r\le n).
```
矩阵的基是次数 $`n-1`$ 到 0 的分子。按[分块展开](ring-bridge-poles.md)，从分子 $`x^j`$ 到 $`x^i`$ 的矩阵元齐次于参数，次数为 $`p+1+j-i`$。沿闭合指标相加，故 $`T_{p,r}`$ 的次数是 $`(p+1)r`$。以下独立个数达到相应的参数总数。

## 1. 无偏移

取 $`T_{2,1},\ldots,T_{2,n}`$ 和 $`T_{4,1}`$。双线斜率 $`x,y`$ 时，代入基本切割得
```math
 K^{[2]}=xy(x+y),\qquad
 K^{[4]}=xy(x+y)(x^2+xy+y^2).
```
置 $`u=x+y,v=xy`$，则 $`uv,u^2-v`$ 的雅可比行列式为 $`-v-2u^2`$，取 $`(1,7)`$ 时非零，且 $`x\ne y`$。

加一条斜率 $`t`$。在 $`t=0`$，[无偏移递推](ring-ladder-plain.md)给出两个下块均为原下块加一维零本征值，故原有各迹保持。新 $`K^{[2]}`$ 的行列式在 $`t=0`$ 对所有旧斜率恒为零，而
```math
 \left.\frac{\partial}{\partial t}\det K^{[2]}_{\mathrm{new}}\right|_{t=0}
 =\left(\sum_i s_i^2\right)\det K^{[2]}_{\mathrm{old}}\ne0 .
```
所以用新行列式增加一行和一列后雅可比仍满秩。由 Newton 恒等式，最高次幂迹和行列式在已有幂迹上互为一次非退化换元。取足够小的正 $`t`$，可继续保持满秩和可逆性。这就得到 $`m`$ 个代数独立的迹。

## 2. 打开偏移，只需看微小斜率

令 $`d_0=0`$，用 $`i=0,\ldots,n`$ 标号。取
```math
 a_i=-A-d_i,\qquad s_i=\epsilon c_i,\qquad
 \alpha_i=\epsilon c_i-a_i .
```
固定非零 $`\epsilon`$ 时，这是 $`2m`$ 个参数的可逆线性换元。先取互异的 $`a_i`$，并将 $`N/B`$ 写成 $`\sum_i u_i/(x-a_i)`$，这里 $`\sum_i u_i=0`$，以 $`u_1,\ldots,u_n`$ 为坐标。由于
```math
 R=\prod_i\left(1+\frac{\epsilon c_i}{x-a_i}\right),
```
一次项只需权 $`p+1`$ 切割的单 1 部分。具体说，$`P_{\partial_{p+1}}`$ 的右上格在零阶是 $`\sum_j u_j(x-a_j)^p`$，对角格在一次是 $`\epsilon\sum_j c_j(x-a_j)^p`$；这是单 1 字的有符号二项式表。取 $`R(P_{\partial_{p+1}})_{12}-T(P_{\partial_{p+1}})_{11}`$ 的留数，再加对角常数项乘 $`u_i`$，得到
```math
 \begin{aligned}
 K^{[p]}&=\epsilon H_p+O(\epsilon^2),\\
 (H_pu)_i&= c_i\sum_{j=0}^n (d_i-d_j)^p u_j
   +u_i\sum_{j=0}^n c_j\big((A+d_j)^p-(d_i-d_j)^p\big).
 \end{aligned} \qquad (1)
```
右上格的高次修正自身是多项式，必须再乘 $`R-1`$ 才会贡献留数，故在这里不出现。

在 $`c_0=1,c_1=\cdots=c_n=0`$，$`H_p`$ 对角，特征值 $`A^p-d_i^p`$。固定 $`p`$，前 $`n`$ 个幂迹的微分是对角元微分乘矩阵
```math
 \left(r(A^p-d_i^p)^{r-1}\right)_{1\le r,i\le n},
```
一般点可逆。因而只须证明下列对角微分行在一般点满列秩。由 (1) 及 $`u_0=-\sum_{i\gt0}u_i`$，第 $`(p,i)`$ 行按列 $`A,d_j,c_0,c_j`$（$`1\le j\le n`$）为
```math
 \left(
 pA^{p-1},\
 -p\,\delta_{ij}d_i^{p-1},\
 A^p-d_i^p,\
 (A+d_j)^p-(d_i-d_j)^p-\delta_{ij}d_i^p
 \right). \qquad (2)
```
注意末尾的对角修正；若遗漏，等于在留数空间多算了一个自由坐标。

## 3. 任意维数缩成一个六阶行列式

$`n=1`$ 时取 $`A=2,d_1=1`$，按 $`p=2,4,6,8`$ 排列，(2) 的行列式为 $`-1036800`$。

$`n\ge2`$ 时只需 $`p=2,4,6`$。**只在多项式矩阵 (2) 中**暂取
```math
 A=d_1=1,\qquad d_2=\cdots=d_n=2 .
```
这里不是在重极点处取留数，也不是说这些重合的本征值能给可逆的幂迹变换。

考察核向量。对任意 $`i,j\ge2`$，相减两行，得到
```math
 -p2^{p-1}(\delta d_i-\delta d_j)-2^p(\delta c_i-\delta c_j)=0 .
```
取 $`p=2,4`$ 即知所有第二组的 $`\delta d_i`$ 相等，$`\delta c_i`$ 也相等。核向量至多只剩六个自由坐标。按 $`A,d_1,d_2,c_0,c_1,c_2`$ 的顺序（第二组共用同一增量），剩下六行依次取 $`p=2,4,6`$，每次取 $`x=1,2`$：
```math
 \left(
 p,-p\mathbf1_{x=1},-p2^{p-1}\mathbf1_{x=2},1-x^p,
 2^p-(x-1)^p-\mathbf1_{x=1},
 (n-1)(3^p-(x-2)^p)-2^p\mathbf1_{x=2}
 \right).
```
行列式为 $`3732480(n-1)`$。只有末列随 $`n`$ 仿射变化，分别在 2 和 3 检查 $`3732480,7464960`$ 已足够。于是核为零，(2) 有一个非零多项式子式。

微扰到互异的正 $`d_i`$，可同时保持该子式非零并恢复所有幂迹变换的可逆性。因此 $`\mathrm{tr}(H_p^r)`$ 中可选 $`2m`$ 个，雅可比非奇异。相应的 $`T_{p,r}`$ 除以 $`\epsilon^r`$ 后以这些多项式为常数项，故在足够小的固定非零 $`\epsilon`$ 下仍满秩。这就证明了原始参数空间内的代数独立性。这里没有从有限样本猜测任意维的秩。

~~~text
python -B -O verify_ring_ladder_traces.py
~~~
