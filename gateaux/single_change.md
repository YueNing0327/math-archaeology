# 正负号只换一次：把六维空间朝分界点倾斜

[加托研究入口](README.md) · [数学考古首页](../README.md) · [第八轮结论](seven-signs.md)

[第八轮总述](seven-signs.md) · [有理验证](single_change.py) · [输出](single_change.txt)

把一份带符号的长反证按位置从左到右排好。如果前半全正、后半全负，**不管分界在哪里、每边有多少点、权重如何偏斜**，都能缩到七点，损失不超过 $`0.000425`$。也允许全部同号、整体翻号。说的是证据的符号，不是原始读数的符号。

采用[加托单位模型](witness-size.md)。$`I=[1,2]`$，$`d=R=1`$，$`v_x(t)=\sum_{n\ge1} e^{-intx}/n!`$，内积权 $`e^{-2|t|}\,dt`$，$`G(x,y)=\langle v_x,v_y\rangle`$。归一化的权重 $`p_i\ge0,\ \sum p_i=1`$，$`U z=\sum z_i s_i v_{x_i}`$，$`B=\|Up\|`$。记 $`C_7`$ 为[七点分组最小费用](worst-gap.md)。

## 1　分隔函数和非均匀逼近

以下引理适用于一般 Hilbert 模型。若有一个范数不超过 1 的向量 $`f`$ 和一个维数至多六的线性空间 $`W`$，满足

```math
s_i\langle f,v_{x_i}\rangle\ge d(x_i)\ge0,\qquad
\operatorname{dist}(v_x,W)^2\le T^2+2T d(x)
```

（第二式只需在支撑上成立），那么 $`B\ge\sum p_i d(x_i)`$，由[正交余量方差界](widths.md)

```math
C_7^2\le B^2+\sum p_i\operatorname{dist}(v_{x_i},W)^2\le(B+T)^2 .
```

关键是不用处处把误差压到 $`T`$。只须在分界附近很准；在两边，符号分隔已经保证原向量有长度，容许逼近稍粗。

取使左右两侧符号相反的任意分界 $`r`$，全同号时取端点，分界处的符号任意。要用的参数是

```math
d(x)=0.53|x-r|,\qquad T=0.000425.
```

## 2　让一个单位方向在分界处穿零

写 $`A(x)=G(x,1),\ D(x)=G(x,2),\ F=A+D,\ R(x)=D(x)/F(x)`$；本节的 $`R(x)`$ 是比例，非预算。置

```math
c(u)=(1-u)v_2-u v_1 .
```

于是 $`\langle v_x,c(R(r))\rangle=F(x)(R(x)-R(r))`$。把这个方向归一化后，必要时翻号，即得到所需的 $`f`$。这里用到的整段界为

```math
 F>3.8,\quad |F'|\le1.5,\quad 0.43\le R(x)\le0.515,\quad
 \sup_{0.43\le u\le0.515}\|c(u)\|\le0.412,\quad
 3.8\inf R'/0.412>0.53 .
```

**核验方法。** 网格 $`x_j=1+j/128`$，步长 $`h=1/128`$。有 $`\|v_x\|<1.72,\ \|v'_x\|<2,\ \|v''_x\|<7`$，见[插值上界](finite-witness.md)。线性插值余项 $`e=7h^2/8`$，一格内导数与割线斜率之差至多 $`7h/2`$（把导数差积分平均）。据此核验 $`F,F'`$，向量和的模至多 3.44。$`\|c(u)\|`$ 只需查两端；再对 $`D-0.43F,\ 0.515F-D`$ 的网格最小值减去 $`0.412 e`$，验证非负。最后两次微分 $`FR=D`$：

```math
 |R'|\le2\cdot0.412/3.8,\qquad
 |R''|\le(7\cdot0.412+3\sup |R'|)/3.8 .
```

网格最小割线斜率减去 $`\sup |R''|h/2`$ 就给出所需的导数下界。

## 3　用同一张网格处理任意分界

用[六维宽度例](widths.md)的七个节点 $`a_i`$，取 $`b_i=v_{a_i}+v_{a_{i+1}}`$，$`V=\operatorname{span}(b_i)`$，$`H=\sum b_i`$，$`g(x)=\langle v_x,H\rangle`$。记 $`v_j=v_{x_j},g_j=g(x_j)`$。在 $`V`$ 内选网格近似 $`V_j`$，余量 $`E_j=v_j-V_j`$。以波浪线表示各量的分段线性插值。用到的离散证书是

```math
\begin{gathered}
g_j>23,\quad \max(g_j,g_{j+1})\le1.015\min(g_j,g_{j+1}),\quad \|E_j\|\le0.003,\\
\left\|E_i-\frac{g_i}{g_j}E_j\right\|^2
\le K|x_i-x_j|,\qquad K=0.000430 .
\end{gathered}\tag{1}
```

这次不要求 $`V_j`$ 为真投影。设

```math
k_r=\widetilde E(r)/\widetilde g(r),\qquad
W_r=\{z+\langle z,H\rangle k_r:z\in V\}.
```

这是线性像，仍至多六维。为避免舍入后的近似不再正交，在使用这个构造前，先把 $`E_j,V_j`$ 换成真投影余量 $`E_j^*=(1-P_V)v_j`$ 和 $`P_V v_j`$，并在 $`k_r,W_r`$ 中同步替换。因为 $`E_j^*=(1-P_V)E_j`$，式 (1) 的范数只可能减小。下文对真投影省略星号。

取 $`z=\widetilde V(x)`$，则 $`\langle z,H\rangle=\widetilde g(x)`$，故

```math
\operatorname{dist}(v_x,W_r)
\le e+\|\widetilde E(x)-\widetilde g(x) k_r\| .\tag{2}
```

程序给插值误差额外留了 $`(21\cdot0.003/23)e`$，不依赖这点余地。

**不同格。** 设 $`x,r`$ 的线性插值权重分别是 $`\alpha_i,\beta_j`$，则

```math
\widetilde E(x)-\widetilde g(x)k_r
=\sum_{i,j}\alpha_i\frac{\beta_j g_j}{\widetilde g(r)}
  \left(E_i-\frac{g_i}{g_j}E_j\right).
```

这是凸组合。用平方模的凸性及 (1)，得到的上界至多 $`1.015 K |x-r|`$：因为 $`g_j/\widetilde g(r)\le1.015`$，且两格有序，$`\sum\alpha_i\beta_j|x_i-x_j|=|x-r|`$。

**同一格。** 不能把绝对值拿到平均外。直接展开二阶行列式，分子
$`\widetilde E(x)\widetilde g(r)-\widetilde E(r)\widetilde g(x)`$
等于 $`(x-r)/h`$ 乘 $`E_{i+1}g_i-E_i g_{i+1}`$。对 (1) 取两个方向，向量模至多 $`\min(g_i,g_{i+1})\sqrt{Kh}`$。故除以 $`\widetilde g(r)`$ 后的平方不超过 $`K|x-r|^2/h\le K|x-r|`$。

两种情况合并，令 $`e'=(1+21\cdot0.003/23)e`$。由 Cauchy–Schwarz，

```math
\operatorname{dist}(v_x,W_r)^2
\le \left(e'+\sqrt{1.015 K |x-r|}\right)^2
\le\left[\frac{(e')^2}{T^2}+\frac{1.015 K}{2\cdot0.53 T}\right]
 (T^2+2T d(x)).
```

方括号不超过 $`0.984689644446<1`$，故第 1 节引理适用。

## 4　(1) 的数值保险量

在本目录用 Python 3.10+ 运行 `python -I -B -X utf8 single_change.py`，调用[上轮的核值程序](verify_widths.py)。网格和七个节点上的每个核值用 $`10^{-38}`$ 为单位向下近似，总误差小于 $`\epsilon=2\cdot10^{-38}`$。以该表解相邻和的正规方程，所得系数向下取到 $`10^{-14}`$ 的倍数，定义 $`V_i`$。若这些系数为 $`c_{il}`$，记 $`m_i=1+2\sum_l|c_{il}|`$。记 $`\widehat g_i`$ 为近似值，$`0\le g_i-\widehat g_i\le12\epsilon`$。

- $`\|E_i\|^2`$ 的计算补上 $`\epsilon m_i^2`$。
- $`\|\widehat g_j E_i-\widehat g_i E_j\|^2`$ 补上 $`\epsilon(\widehat g_j m_i+\widehat g_i m_j)^2`$。用 $`\min(\widehat g_i,\widehat g_j)^2 |x_i-x_j|`$ 作分母，同时核验两种顺序。
- 由近似 $`g`$ 换成真值时，分子向量移动至多 $`24\epsilon\cdot0.003`$。除以 $`23\sqrt{1/128}`$ 后的误差在开平方的比值上补足，再平方得到 (1)。

式 (2) 才是从有限点过渡到全段的依据。若符号改变多次，则一个分界的 $`f`$ 不再保证每一项贡献非负，需要别的分隔函数。
