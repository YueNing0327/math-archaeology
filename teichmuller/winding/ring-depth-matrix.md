# 三行矩阵检出任意深度：连续切 3，最后切 5

[无穷小三次扰动](ring-depth-cubic.md) · [代回固定 Airy 输入](ring-depth-specialize.md) · [矩阵和逐词交叉复核](verify_ring_depth_matrix.py)

要排除的不仅是某条化简公式，还要允许把任意多项浅层的 ζ 相乘。为此要让算子同时具备两个性质：能检测越来越深的嵌套，又能保持乘法法则。下面把任意长的切割压缩成两个固定大小的矩阵和一个一阶参数。

## 1. 要算的一个数

沿用[动机切割稿](ring-edge-motivic.md)的导子 $`\partial_3,\partial_5`$。定义
```math
 T_1=\partial_5\partial_3-\partial_3\partial_5,\qquad
 T_{m+1}=T_m\partial_3-\partial_3 T_m,\qquad
 N=3m+5,\quad m\ge1 .
```
算子复合按右边先作用。$`T_m`$ 是降权 $`N`$ 的导子。每个非零的奇数切段至少含一个 1（纯零段投影为 0），所以 $`T_m`$ 消灭一切深度不超过 $`m`$ 的词，以及由它们生成的整个代数。它也消灭权重较低的元素和所有单 ζ。

在 $`v^2=0`$ 的环中，令
```math
 R(z)=\frac{1+vz}{(1-z)(1-(1-v)z)},\qquad
 H(z)=\frac{z^2}{(1-z)(1-(1-v)z)}.
```
定义动机多重 ζ 的有限和，指标为严格降序求和的记法：
```math
 G_N(v)=\sum_{\substack{k_1+\cdots+k_d=N\\k_1\ge2,\ k_j\ge1}}
 \left([z^{k_1}]H(z)\right)
 \prod_{j=2}^d\left([z^{k_j}]R(z)\right)
 \zeta^{\mathfrak m}(k_1,\ldots,k_d).
```
这里 $`[z^k]`$ 只取所在因子的系数。要证明
```math
 \boxed{\displaystyle T_m G_N(v)=2^{m-1}\left(14-(7m+22)v\right).} \qquad (1)
```
特别是其中一次项始终不为零。这个有理式不是数值拟合，也没有使用未知高权多重 ζ 基。

## 2. 在字上如何表示切割？

以下先令 $`A,B`$ 是不交换的字母，代表 0 和 1。对二进制字 $`w`$ 记 $`w(A,B)`$ 为依序相乘，$`\overleftarrow w`$ 为反序。用 $`dt/(t-a)`$ 的约定，写
```math
 Z=\sum_w I^{\mathfrak m}(0;\overleftarrow w;1)\, w(A,B).
```
含空字，端点发散的字按洗牌正则化。升序积分字反转后，收敛的降序指标正对应
$`A^{k_1-1}B\cdots A^{k_d-1}B`$，其系数为 $`(-1)^d\zeta^{\mathfrak m}(k_1,\ldots,k_d)`$。所有形式运算可逐字长完成。

对 $`r=3,5`$，令 $`L_r`$ 是把 $`Z`$ 的长度 $`r`$ 部分的系数用 $`\partial_r`$ 读成有理数后所得的非交换多项式。定义字代数上的导子 $`\mathcal D_r`$ 和线性算子 $`\mathcal M_r`$：
```math
 \mathcal D_r(A)=0,\qquad \mathcal D_r(B)=[B,L_r],\qquad
 \mathcal M_r(X)=L_r X+\mathcal D_r X.
```
这里 $`[a,b]=ab-ba`$。由 [Brown 的连续切割公式](https://arxiv.org/pdf/1102.1310#page=11)，
```math
 \partial_r Z=\mathcal M_r Z . \qquad (2)
```
逐个插入位置即可验证：在反序字中左端补 1、右端补 0。相同的邻接字母不给贡献；左 1 右 0 时插入 $`+L_r`$，左 0 右 1 时为 $`-L_r`$。后一个负号来自反向路径，奇长切段的反序在模乘积的商中保持原系数（洗牌反极公式，或直接核查 3、5 的小表）。最左端由 $`L_r X`$ 供给，每个 $`B`$ 则在它后面插一次、前面减一次，正是导子。切割作用在**系数**上，$`\mathcal M_r`$ 作用在**字**上，二者交换。因此复合时顺序反过来：
```math
 T_1 Z=[\mathcal M_3,\mathcal M_5]Z,\qquad
 T_m Z=\mathrm{ad}_{\mathcal M_3}^m(\mathcal M_5) Z,\qquad
 \mathrm{ad}_X(Y)=[X,Y].
```
只看长度 $`N`$ 的部分，右边最后的 $`Z`$ 只需常数项 1。

## 3. 把所有长度交给两个三行矩阵

现在将字母代入
```math
 A=\begin{pmatrix}1&1&0\\0&1-v&0\\0&0&0\end{pmatrix},\qquad
 B=\begin{pmatrix}0&0&0\\-1-v&-2&-1\\0&0&0\end{pmatrix}.
```
取矩阵的第 1 行第 3 列。由于 $`B`$ 首行全零、$`A`$ 末列全零，非收敛字全被过滤。令 $`p=(0,1,0)^{\mathsf T},\ q=(1+v,2,1)`$，则 $`B=-pq`$。若 $`E_i`$ 为标准基，
```math
 \sum_{k\ge1}E_1^{\mathsf T}A^{k-1}p\,z^k=H(z),\qquad
 \sum_{k\ge1}qA^{k-1}p\,z^k=R(z)-1 .
```
用等比级数直接相乘即可。又 $`qE_3=1`$，每个 $`B`$ 的负号正好消去迭代积分的深度符号。所以长度 $`N`$ 的 $`Z`$ 在这一格给出的正是 $`G_N(v)`$。

对总共 $`2^3+2^5=40`$ 个字作[权 3、5 投影](ring-edge-motivic.md)，模 $`v^2`$ 得
```math
 L_3=\begin{pmatrix}
 2+v&2&4-v\\-2-2v&-2-v&-3-2v\\0&0&0
 \end{pmatrix},\qquad
 L_5=\begin{pmatrix}
 6+v&2&19-10v\\-6-6v&-6-v&-25/2-5v\\0&0&0
 \end{pmatrix}.
```
取 $`A_2`$ 为 $`A`$ 的左上二阶块，定义
```math
 K_3=\mathrm{diag}(2A_2+v I_2,2-v),\qquad
 K_5=\mathrm{diag}(2A_2+(4+v)I_2,6-v).
```
直接相乘可核查
```math
 [A,K_r]=0,\qquad [B,K_r]=[B,L_r],\qquad [K_3,K_5]=0 .
```
因此 $`\mathcal D_r`$ 和 $`X\mapsto[X,K_r]`$ 在两个字母上相同，都是导子，故对**一切**多项式在代入矩阵后的值相同。令 $`M_r=L_r-K_r`$，便有
```math
 \mathcal M_r(X)=M_r X+X K_r
```
（等式在矩阵代入后读取）。左乘与右乘交换，两个右乘也交换，所以所有非平凡嵌套交换子只剩左乘。

$`M_r`$ 左上二阶块分别为 $`2B_2,6B_2`$，左下块为零，右下角为 $`-k_r`$，其中 $`k_3=2-v,\ k_5=6-v`$。第一行末位分别为 $`l_3=4-v,l_5=19-10v`$。因此 $`[M_3,M_5]`$ 只有右上列可能非零，首行末位为
```math
 k_3l_5-k_5l_3=14-29v.
```
对任何只在右上列非零的矩阵 $`W`$，$`[M_3,W]_{13}=k_3 W_{13}`$，因为 $`B_2`$ 的首行全零。于是
```math
 T_m G_N(v)=(2-v)^{m-1}(14-29v)=2^{m-1}(14-(7m+22)v).
```
这就证明了 (1)。最初四次为 $`14-29v,28-72v,56-172v,112-400v`$。

## 4. 一次三次扰动为什么能碰到任意深度？

把[齐次化稿](ring-edge-jets.md)的算子换成 $`D=\varepsilon T_m`$，其中 $`\varepsilon`$ 只取权重零。令
```math
 F_N(X)=D\widetilde C_{N-1},\qquad
 G_{N,p}(X)=D\widetilde P_{N-2,p}.
```
后者带两个下标，与 §1 的 $`G_N(v)`$ 不是同一对象。$`F_N`$ 的变量次数恰为 $`N-1`$，$`G_{N,p}`$ 为 $`N-2-p`$，给 $`X_j`$ 赋次数 $`j`$。

* 线性输入 $`1+u q`$ 的间隙是 $`d_j=j^{-1}\prod_{l\le j}(1-u/l)^{-1}`$。将 $`\sum d_j^2`$ 按相同下标合并，取 $`u^{N-2}`$，恰为 $`G_N(0)`$。故 $`G_{N,0}(1,0,\ldots)=14\cdot2^{m-1}`$。
* [三次变分恒等式](ring-depth-cubic.md)给出：在 $`1+u q+\epsilon(1+u q)^3,\ \epsilon^2=0`$ 下，$`\epsilon u^{N-1}`$ 处的首点系数模掉单 ζ 和正权乘积后，等于 $`[v]G_N(v)/2`$。换 $`q=f(0)Q`$ 并把输入除以 $`f(0)`$，其一次变化只有线性、二次及三次项。前两种变化被 $`D`$ 杀掉，见[二次输入闭式](ring-edge-quadratic.md)。因此
  ```math
   \boxed{\displaystyle
    [X_1^{N-4}X_3]F_N=-2^{m-2}(7m+22).} \qquad (3)
  ```

这是对每个 $`m\ge1`$ 的等式，不只是在模素数意义下成立。整体符号随导子顺序改变；如果采用 $`\mathrm{ad}_{\partial_3}^m(\partial_5)`$，应再乘 $`(-1)^m`$。

## 5. 固定 Airy 列，而不是自由选系数的族

令 $`S_r(z)`$、$`X_r=S_0^{r-1}S_r`$ 如[齐次化稿 (1)](ring-edge-jets.md)，$`z=e^2`$。同一证明给出
```math
 D\sum_{r\ge1} C_r e^r=e^{N-1}F_N(X).
```
$`F_N(1,0,\epsilon,0,\ldots)`$ 的一次项由 (3) 非零。故[固定输入的齐次专门化定理](ring-depth-specialize.md)保证这个级数不为零，并且有无穷多个非零系数。$`s_r-C_r`$ 是有理数，结论完全相同。换句话说，无论事先把深度上限定得多高，固定的首点生成器都会无穷多次越过它。

这个证明没有说第一次越过界限一定发生在 $`r=N-1`$，因为取变量单项式与对固定输入取展开首项是两种不同运算。另一条[素数与增长路线](ring-depth-growth.md)将“无穷多次”加强为“充分大后每一次”，并覆盖两列临界系数。实数传递和导子在代数扩张上的论证见[动机稿](ring-edge-motivic.md)。
