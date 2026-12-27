# 一次配方管住整个矩阵乘积：第二小根的整系数构造

[改善次数总览](escape.md) · [前一个配平构造](balance.md) · [分层网格](layers.md) · [通用上界](lift.md)

**只用 27 阶的实对称仿射矩阵，就能让每条次数低于 1024 的非恒多项式弧在原点附近严格下降，而一条有理系数的 1024 次弧能向两侧严格上升。** 目标一直是升序第二小特征值。

本篇把[前一个构造](balance.md)中的两项工作分开：用矩阵乘积编写递推，再用一个恒等式控制乘积的误差。不必在乘积中消去来自其他块的高次项。

对每个整数 $a\ge1$，记

$$
m=a^2,\qquad c=2a-1,\qquad N=2a+c=4a-1,\qquad D=2^{m+1}.
$$

构造的阶数为 $n=2N+5=8a+3$，参数个数为 $8a^2-2a+2$。矩阵系数全为整数。记 $F(p)=\lambda_2^\uparrow(M(p))$，升序计重数。原点 $F(0)=0$，恰有一个负特征值。弧从参数原点出发，次数取各坐标次数的最大值。

1. 若非恒多项式弧次数小于 $D$，则对所有充分小的非零 $t$，有 $F(p(t))<0$。
2. 有一条次数恰为 $D$ 的有理系数多项式弧，对所有充分小的非零 $t$ 都有 $F(p(t))>0$。所以单侧、双侧的最低改善次数都是 $D$。

这给出任意 $n\ge11$ 时的最坏情形下界 $2^{\lfloor (n-3)/8\rfloor^2+1}$，余下阶数补常数单位阵即可。这里允许自由实参数的数目随矩阵阶数增加。

## 1　如何把 $E=UV^\top$ 写成仿射矩阵的检验

先不指定网格。取独立参数 $x,w$，两个自由实对称矩阵 $W_1,W_2$ 的上三角元，以及自由矩阵 $P$ 的全部元素。分块和尺寸为

$$
W_1=\begin{pmatrix}R&E\\E^\top&T\end{pmatrix}
 \in\mathbb S^{2a},\qquad E\in\mathbb R^{a\times a},\qquad
W_2\in\mathbb S^c,\qquad P=\binom{P_A}{P_B}\in\mathbb R^{2a\times c}.
$$

$\mathbb S^k$ 表示 $k$ 阶实对称矩阵空间。共 $2+a(2a+1)+c(c+1)/2+2ac=8a^2-2a+2$ 个参数。记 $z=E_{aa}$，$\tau=\operatorname{tr}W_1+\operatorname{tr}W_2$。

令 $U,V$ 为 $x,E$ 的任意**齐次线性**矩阵函数，各为 $a\times c$。置 $Q=\binom{U}{V}$。以下恒等式唯一确定关于 $P$ 的线性函数 $\alpha$ 和 $a\times a$ 矩阵函数 $B_0$：

$$
\langle P,Q(x,E)\rangle_F=\alpha(P)x+\langle B_0(P),E\rangle_F
\quad\text{对一切 }x,E .
$$

即把左边按自变量收集系数。令 $e_a$ 为末标准基向量，取

$$
B=B_0(P)+z e_a e_a^\top,\qquad
H=\begin{pmatrix}I_a&B\\B^\top&I_a\end{pmatrix}.
$$

**这里 $Q$ 只由 $x,E$ 指定，$P$ 完全自由。** 取四个对称块的直和：

$$
\boxed{
M(p)=
\begin{pmatrix}I_c&Q^\top\\ Q&W_1\end{pmatrix}
\oplus
\begin{pmatrix}H&P\\ P^\top&W_2\end{pmatrix}
\oplus
\begin{pmatrix}0&1&x\\1&0&-\alpha\\x&-\alpha&-\tau-w\end{pmatrix}
\oplus
\begin{pmatrix}1&z\\z&w\end{pmatrix}.}
\tag{1}
$$

原点按负、零、正计的惯性为 $(1,N+2,N+2)$。原点附近 $H\succ0$，第三块左上角的二阶阵自逆，消去各块的主元后，剩余项为

$$
S_1=W_1-QQ^\top,\qquad S_2=W_2-P^\top H^{-1}P,\qquad
\gamma=2x\alpha-\tau-w,\qquad \beta=w-z^2 .
$$

已消去的部分恰有一个负主元，故 $F\ge0$ 当且仅当 $S_1,S_2\succeq0$ 且 $\gamma,\beta\ge0$。同时改成严格不等式也成立。

### 核心恒等式

$$
\boxed{\quad
\operatorname{tr}(H S_1)+\operatorname{tr}S_2+
\big\|H^{-1/2}(P-HQ)\big\|_F^2+\gamma+\beta=z^2.
\quad}\tag{2}
$$

事实上，左边前三项展开恰为

$$
\operatorname{tr}(H W_1)+\operatorname{tr}W_2-2\langle P,Q\rangle_F
=\tau+2\langle B,E\rangle_F-2\langle P,Q\rangle_F
=\tau-2x\alpha+2z^2 .
$$

两份 $z^2$ 来自 $B$ 和 $B^\top$ 的末元。加上 $\gamma+\beta$ 就得到 (2)。

当 $F\ge0$，(2) 每一项都非负。缩小邻域使 $H\succeq I/2$，则

$$
z^2\le w\le 2z^2,\qquad
\|S_1\|_F\le\operatorname{tr}S_1\le 2z^2,\qquad
\|S_2\|_F\le z^2,\qquad P-HQ=O(|z|).
\tag{3}
$$

特别是 $S_1$ 的右上角**正好**是 $E-UV^\top$，故每个乘积方程的误差至多 $2z^2$。这个结论只利用了线性性，尚未选择乘积的具体内容。反过来，若已解出近零的 $E=UV^\top$，可由 $P=HQ$ 恢复 $P$：右边关于 $P$ 的线性部分在原点为零，因而移到左边所得线性方程组在近零处可逆。

## 2　在一个乘积中串起 $a^2$ 次平方

给格子 $(i,j)$ 编号 $\ell=(i-1)a+j$，其中 $1\le i,j\le a$。令

$$
x_1=x,\qquad x_{\ell+1}=E_{ij},\qquad x_{m+1}=z .
$$

$U,V$ 的列按 $1-a,\ldots,a-1$ 标记。每格把同一个输入写到两处：

$$
U_{i,i-j}=V_{j,i-j}=x_\ell,
$$

其余位置清零。同行和列标唯一确定格子，不会覆盖。要填 (1) 时只需计算

$$
b_\ell=(P_A)_{i,i-j}+(P_B)_{j,i-j},\qquad
\alpha=b_1,\qquad B_{ij}=
\begin{cases}
b_{\ell+1},&\ell<m,\\
z,&\ell=m .
\end{cases}
$$

这就是上节的收集系数规则，因为 $\langle P,Q\rangle_F=\sum_\ell b_\ell x_\ell$。至此 (1) 所有条目均已给出，且系数都是整数。

例如 $a=2$ 时

$$
E=\begin{pmatrix}x_2&x_3\\x_4&z\end{pmatrix},\qquad
U=\begin{pmatrix}x_2&x_1&0\\0&x_4&x_3\end{pmatrix},\qquad
V=\begin{pmatrix}0&x_1&x_3\\x_2&x_4&0\end{pmatrix}.
$$

于是精确乘积方程为 $x_2=x_1^2$、$x_3=x_2^2+x_1x_4$、$x_4=x_3^2+x_1x_4$、$z=x_4^2$。杂项会改动系数，却改不了连续翻倍的首项次数。

一般地，记 $y_{ij}=x_{(i-1)a+j}$。按共同列标求和有

$$
(UV^\top)_{ij}=x_\ell^2+\sum_{d\ne0}y_{i,j+d}\,y_{i-d,j},
\tag{4}
$$

只加下标合法的项。$d>0$ 时第一因子编号大于 $\ell$，$d<0$ 时第二因子编号大于 $\ell$。

## 3　低次多项式弧为什么连打平都做不到

取 $\epsilon=\max_{1\le i\le m+1}|x_i|$，$T_j=\max_{j\le i\le m+1}|x_i|$。若 $F\ge0$，由 (3)、(4) 以及 $z^2\le\epsilon T_{\ell+1}$，得到

$$
|x_{\ell+1}-x_\ell^2|\le C_a\epsilon T_{\ell+1}.
$$

在所有编号不小于 $\ell$ 的格子中取最大；后面每个纯平方也至多为 $\epsilon T_{\ell+1}$。所以

$$
T_{\ell+1}\le x_\ell^2+(C_a+1)\epsilon T_{\ell+1}.
$$

吸收小项后，$T_{\ell+1}\le2x_\ell^2$，再代回即得

$$
x_{\ell+1}=x_\ell^2(1+O(\epsilon)),\qquad
z=x^{2^m}(1+O(\epsilon)).
\tag{5}
$$

这些估计对精确方程 $E=UV^\top$ 也成立，不需要先证 $F\ge0$，因为那时误差项为零。

若 $x=0$ 且 $F\ge0$，则 $E=Q=0$。由 (3) 又有 $w=0$、$P=0$、$S_1=S_2=0$，故参数全零。于是近零处任一非零的未下降点都满足

$$
0<w\le 2z^2=O(|x|^D).
$$

沿任意非恒的实多项式弧，若有一列非零 $t\to0$ 使 $F\ge0$，去掉有限个弧回到原点的参数即可。此时 $x(t)=O(t)$，非零多项式 $w(t)$ 在这列点上是 $O(|t|^D)$，其最低非零项至少为 $D$ 次。故次数小于 $D$ 的弧在两侧充分近处必严格下降。

## 4　精确达到下界，只用有理运算

取 $x=t$，先解 $E=UV^\top$。在全零处左减右对 $E$ 的导数为恒等映射，故有唯一近零实解析解。由 (5)，$z^2=t^D(1+O(|t|))$。再取

$$
\sigma=\frac1{N+2},\qquad P=HQ,\qquad
W_1=QQ^\top+\sigma t^D I_{2a},\qquad
W_2=P^\top Q+\sigma t^D I_c,\qquad
w=(1+\sigma)t^D.
\tag{6}
$$

这里 $P$ 按 §1 的线性方程求解。$P^\top Q=Q^\top H Q$ 对称；$W_1$ 右上角仍为指定的 $E$。两项 Schur 补均恰为 $\sigma t^D I$。又 $\operatorname{tr}H=2a$，所以由 (2)

$$
\beta=(\sigma+O(|t|))t^D,\qquad
\gamma=2z^2-w-N\sigma t^D=(\sigma+O(|t|))t^D.
$$

因 $D$ 为偶数，向两侧都严格改善。消元所用的单位块三角阵及其逆均为 $I+O(|t|)$，而被消去的正特征值有统一的正下界。由[合同下正特征值的极小极大比较](second.md)，

$$
F(p(t))=(\sigma+O(|t|))t^D .
$$

各参数只截取到 $D$ 次，矩阵变化为 $O(|t|^{D+1})$，由有序特征值的扰动界仍保持同一首项。$w$ 本身就是非零的 $D$ 次单项式。最后，$E=UV^\top$ 右边为无常数项的两个矩阵相乘，$P=HQ$ 里依赖 $P$ 的部分也要乘无常数项的 $Q$；逐阶递推只用更低次的未知系数。故截断多项式全部系数都是有理数。

**最小例子可直接核对。** $a=1$ 时 $N=3,D=4,\sigma=1/5$。取 $x=t$、$z=t^2$、$Q=(t,t)^\top$，$P=(t+t^3,t+t^3)^\top$，$W_1=QQ^\top+t^4I_2/5$、$W_2=2t^2+11t^4/5$、$w=6t^4/5$。这次不必截断，四个消元余量都恰为 $t^4/5$ 乘相应的单位阵或标量 1。

### 固定参数步长时的最佳首项

按 §1 的独立参数取欧氏范数，每个对称块的上三角只计一次。此时

$$
\lim_{\rho\downarrow0}
\frac{\max_{\|p\|_2=\rho}F(p)}{(\rho/\sqrt3)^D}=\frac1{N+2}.
$$

沿 $F>0$ 的点，令 $\eta$ 为两个 Schur 补最小根和 $\gamma,\beta$ 中的最小值。由 (2) 和 $\operatorname{tr}H=2a$ 得 $(N+2)\eta\le z^2$；合同消元给 $F=(1+o(1))\eta$。又 (3)、(5) 给出 $Q=O(|x|)$，$P=Q+o(|x|)$，$W_1,W_2,w=O(x^2)$。$Q$ 中恰有两个位置为 $x$，其余是 $O(x^2)$，故 $\|p\|_2\sim\sqrt3\,|x|$。这证明上界。(6) 截断后达到同一首项，并由连续性经过每个充分小的球面，得下界。

## 5　复算与边界

从仓库根目录运行[有理数核验器](product.py)：

~~~sh
python -B kempe/observability/product.py
~~~

- $a=1,2$ 时，分别在 $t=\pm2^{-6},\ \pm2^{-32}$ 做原矩阵惯性检验。按负、零、正计数，完整多项式弧分别是 $(1,0,10)$、$(1,0,18)$；截去最高次后分别为 $(3,2,6)$、$(6,1,12)$。在 $0.99\sigma t^D$ 和 $1.01\sigma t^D$ 处平移后再验惯性，确认实际收益夹在两者之间。
- $a=1,2,3$ 时，逐项代回全部至 $D$ 次的 Taylor 系数，用余项范数和合同估计验证上述夹界分别对 $0<|t|\le2^{-33},2^{-90},2^{-1323}$ 成立。这里的步长只是充分条件。$a=3$ 不在非零参数处对 27 阶矩阵直接消元。

式 (2) 对任意齐次线性 $U,V$ 都成立，但最低改善次数还要看相应方程的解与误差如何传递，不能从配方本身读出。这里也没有把一般测量块替换成单标量读数。

若按矩阵阶数看，和[四次提升](lift.md)夹到同一量级的是最低次数的对数。与[前一个构造](balance.md)相比，取同样的 $a$ 和 $D$ 时矩阵由 $12a+2$ 阶降为 $8a+3$ 阶，且不再需要无理系数。此为独立构造，不声称最小阶数或优先权。
