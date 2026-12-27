# 二元四次式：连续秩二近似，半个单位的误差能逼近却取不到

单独给一张二元四次式，总能挑到一个秩至多二的实对称矩阵精确表示。要求选择随输入**连续**时，精确表示不行，但近似能严格胜过恒输出零。更微妙的是，最佳最坏误差只有下确界，没有最小值。

## 1　先说清楚用什么尺子

取二次式基和表示映射

$$
v=(X^2+Y^2,\ X^2-Y^2,\ 2XY)^\top,\qquad
\pi(H)=v^\top H v,\qquad H\in\operatorname{Sym}_3(\mathbb R).
$$

乘积张成实二元四次式空间 $V_4$，故核恰为 $\mathbb R J$，其中 $J=\operatorname{diag}(-1,1,1)$。逐点能精确表示的一个理由是：对任一原像 $M$，$\det(M+sJ)$ 是实三次多项式，必有实根。

本文取**上述基**下的 Frobenius 商范数

$$
\|f\|=\min_{\pi(M)=f}\|M\|_F .
$$

令 $\Pi$ 为向 $J^\perp$ 的正交投影。每个 $f$ 有唯一的最小范数代表 $A\in J^\perp$，所以 $\|\pi(H)-f\|=\|\Pi H-A\|_F$。注意：改基时合同保持秩，却不自动保持 Frobenius 范数。下面的精确常数不直接指单项式系数的普通欧氏范数。

**定理。** 令 $H$ 遍历单位球面上连续、处处秩至多二的实对称矩阵映射，矩阵不要求半正定。则

$$
\boxed{\qquad \inf_H\ \max_{\|f\|=1}\|\pi(H(f))-f\|=\frac12,\qquad
\text{且每个 }H\text{ 的最大误差都严格大于 }\frac12 .\qquad}
$$

以下均把输入写作 $A$。置

$$
P=\operatorname{diag}(2,1,1)/\sqrt6,\qquad W=\{J,P\}^\perp,\qquad E=e_1e_1^\top.
$$

$P$ 是单位阵 $I$ 在商空间中的方向。$W$ 是四维水平空间，其元素和单位球面的纬度坐标为

$$
B=\begin{pmatrix}0&u^\top\\u&S\end{pmatrix},\qquad
\operatorname{tr}S=0,\qquad
A=\cos\alpha\,B+\sin\alpha\,P,\qquad
\|B\|_F=1,\quad -\pi/2\le\alpha\le\pi/2 .
$$

除了两极，$B,\alpha$ 唯一。下界从赤道 $S(W)\cong S^3$ 出发；上界在每条固定 $B$ 的经线上作一维修正。

## 2　下界：把赤道轻推一下

非零半正定矩阵 $R$ 的输出方向，纬度至少为 $\pi/6$，即

$$
\langle P,\Pi R\rangle\ \ge\ \tfrac12\|\Pi R\|_F.
\tag{1}
$$

先看 $R=vv^\top$，这里 $v$ 是单位实向量，记 $z=v_1^2$。左边为 $(1+z)/\sqrt6$，而 $\|\Pi R\|_F^2=1-(1-2z)^2/3$，平方比较即得。再对秩一项相加，用三角不等式即可。非零半负定输出方向的纬度相应至多为 $-\pi/6$。

反设每点误差都不超过 $1/2$。则 $\Pi H(A)$ 非零，且它与输入 $A$ 的夹角不超过 $\pi/6$：单位向量到一条射线的距离若小于 1，夹角为锐角或零，距离等于夹角的正弦。两方向的纬度差不超过夹角。因此

$$
H(A)\succeq0\ \Longrightarrow\ \langle P,A\rangle\ge0,\qquad
H(A)\preceq0\ \Longrightarrow\ \langle P,A\rangle\le0 .\tag{2}
$$

若误差严格小于 $1/2$，赤道上的输出只能是秩二不定矩阵。等号时可以接触半定阵，所以要**稍微移动赤道**。对 $B\in S(W)$，令

$$
z(B)=-\epsilon\langle P,H(B)\rangle,\qquad
A_\epsilon(B)=\sqrt{1-z(B)^2}\,B+z(B)P .
$$

由紧性，取充分小的 $\epsilon>0$ 就有 $|z|<1/2$，且整个新赤道的 $H(A_\epsilon(B))$ 都不定。否则取 $\epsilon\downarrow0$ 和 $B\to B_0$ 的子列，使输出例如都半正定。极限 $H(B_0)$ 是非零半正定阵，故 $\langle P,H(B_0)\rangle>0$，于是子列上最终 $z(B)<0$，与 (2) 矛盾。半负定同理。

记 $P_W$ 为水平投影，$\nu$ 表示非零向量归一化。考虑映射

$$
B\ \longmapsto\ \nu(P_W H(A_\epsilon(B)))\quad:S^3\longrightarrow S^3.
$$

未归一化的向量与 $\sqrt{1-z^2}\,B$ 相差至多 $1/2$，故与 $B$ 内积为正。沿线段归一化即与恒等映射同伦，度数为 1。

但这不可能。理由如下：

1. 秩二不定阵的水平投影一定非零，因为 $W^\perp$ 只含 $\operatorname{diag}(a,b,b)$，其中没有秩二不定阵。因此可连续地把正、负特征值分别改到 $1,-1$，保持各特征空间不变，再做水平投影和归一化。全过程给出同伦。
2. 改完后的矩阵都可写成 $Q\operatorname{diag}(1,0,-1)Q^\top$，$Q\in SO(3)$。三个特征值互异，所以局部可连续选有向正交特征标架，恰有四种符号选择。这是一个四重覆盖。由于**参数赤道 $S^3$ 单连通**，映射可整体提升为一个连续的 $Q:S^3\to SO(3)$。
3. 余下从 $SO(3)$ 到水平单位球面的映射，对右乘 $\operatorname{diag}(-1,-1,1)$ 不变。这个对合无不动点，故该映射经过一个二重覆盖，模 2 度数为零。复合后也必须为零，与恒等映射矛盾。

这里的模 2 度数也可直接理解为闭连通三维流形最高维模 2 同调上的乘数。二重覆盖把基本类推成两份，模 2 就是零。覆盖提升与度数的背景参见 [Hatcher，命题 1.33](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=70) 与 [Robbin–Salamon，模 2 度数](https://people.math.ethz.ch/~salamon/PREPRINTS/difftop.pdf#page=50)。论证没有要求原来的全体输出都能连续选取特征向量，只在移过的赤道上这么做。

## 3　上界：先压平回折，再连续地反解

给定一条经线 $B$。以下 $\lambda_{\rm mid}$ 总指三阶矩阵的中间特征值。沿辅助角 $\theta\in[-\pi/2,\pi/2]$ 造一族秩至多二的矩阵：

$$
D_B(\theta)=\cos\theta\,B+\sqrt{3/2}\sin\theta\, E,\qquad
L_B(\theta)=D_B(\theta)-\lambda_{\rm mid}(D_B(\theta))I .
$$

$\Pi L_B$ 的水平分量是 $\cos\theta\,B$，竖直分量沿 $P$，系数为

$$
v_B(\theta)=\sin\theta-\sqrt{8/3}\,\lambda_{\rm mid}(D_B(\theta)).
$$

两端点的中间根为零，因此投影始终非零。用 $\phi_B(\theta)$ 表示投影的纬度，即平面向量 $(\cos\theta,v_B(\theta))$ 的有向角。它连续、两端固定，但中间未必单调。

### 3.1　向回最多折多少？

写 $S$ 的特征值为 $\pm r$，则 $r\le1/\sqrt2$。对内点置 $c=\sqrt{3/2}\tan\theta$，令

$$
\lambda(c)=\lambda_{\rm mid}(B+cE),\qquad
g(c)=c-2\lambda(c),\qquad
\phi_B(\theta)=\arctan\!\left(\sqrt{2/3}\,g(c)\right).
$$

由主子矩阵交错性，$-r\le\lambda(c)\le r$。又因为 $0\preceq E\preceq I$，对 $c_1<c_2$ 有 $0\le\lambda(c_2)-\lambda(c_1)\le c_2-c_1$。所以

$$
g(c_1)-g(c_2)\le\lambda(c_2)-\lambda(c_1)\le2r .
$$

固定区间长度时，$\arctan$ 在关于零对称的区间上增量最大，因其导数是偶函数且在正半轴递减。故对任意 $\theta_1\le\theta_2$，

$$
\phi_B(\theta_1)-\phi_B(\theta_2)
\le2\arctan\left(\sqrt{2/3}\,r\right)\le\pi/3 .\tag{3}
$$

端点由连续性包含。这个估计恰能取等：令 $u=0,\ S=\operatorname{diag}(1,-1)/\sqrt2$，中间根就是把 $c$ 截到 $[-r,r]$，于是辅助角从 $-\pi/6$ 增加到 $\pi/6$，输出纬度恰好从 $\pi/6$ 降到 $-\pi/6$。

### 3.2　一维修正

令

$$
m_B(\theta)=\tfrac12\left(
\max_{s\le\theta}\phi_B(s)+\min_{s\ge\theta}\phi_B(s)\right)
$$

（极值都在整个角区间内取）。两项都连续且非减，也随 $B$ 连续；例如把各自的可变区间线性参数化到固定的 $[0,1]$ 即可。$\phi_B(\theta)$ 夹在两项之间，由 (3) 两项之差不超过 $\pi/3$。所以 $|m_B-\phi_B|\le\pi/6$。

取 $0<\epsilon<2/5$，令

$$
F_B(\theta)=(1-\epsilon)m_B(\theta)+\epsilon\theta .
$$

这是两端固定的严格递增同胚。输入纬度为 $\alpha$ 时，令 $\theta=F_B^{-1}(\alpha)$。反解随 $(B,\alpha)$ 连续：紧区间内任一收敛子列的极限都必须是唯一的解。并且

$$
|\phi_B(\theta)-\alpha|\le\pi/6+5\pi\epsilon/6<\pi/2 .
$$

最后把矩阵沿原射线缩放到最靠近输入的位置：

$$
\boxed{\quad H(A)=
\frac{\cos(\alpha-\phi_B(\theta))}{\|\Pi L_B(\theta)\|_F}\,L_B(\theta).\quad}
$$

两极 $\alpha=\pm\pi/2$ 的输出分别为 $\pm\sqrt{3/2}\,E$，不依赖于 $B$。因此整个球面上连续。由平面投影公式，误差恰为 $|\sin(\alpha-\phi_B(\theta))|$，一致上界趋于 $1/2$。结合 §2 即证定理。这个构造还满足 $H(-A)=-H(A)$，因为同时翻转 $B,\theta$ 时纬度变号，过去最大值与未来最小值也交换并变号。

## 4　有限网格也能给出一致保证

在 $[-\pi/2,\pi/2]$ 取 $N$ 个等长小区间，只在节点上求 $\phi_B$，用前缀最大值和后缀最小值作 §3.2 的修正，再对节点上的 $F_B$ 作分段线性插值并反解。**最终矩阵仍以反解出的角代入原公式**，不对矩阵本身插值。这样保持秩限制和连续性。

$\phi_B$ 对 $\theta$ 一致 6-Lipschitz。事实上交错性给 $|v_B-\sin\theta|\le(2/\sqrt3)\cos\theta$，因此

$$
1\le\cos^2\theta+\left(|v_B|+(2/\sqrt3)\cos\theta\right)^2
\le (10/3)(\cos^2\theta+v_B^2).
$$

$B,E$ 在 Frobenius 内积下正交，故 $D_B$ 的速度至多 $\sqrt{3/2}$，中间特征值也是这个 Lipschitz 常数。因此 $v_B$ 至多 3-Lipschitz，平面向量速度至多 $\sqrt{10}$，除以其长度下界可知角速度至多 $10/\sqrt3<6$（几乎处处，积分即可）。

节点上的回折估计不变。角度在线性插值与真值间的差至多 $6\cdot(\pi/N)/2$，故总角误差至多

$$
\pi/6+5\pi\epsilon/6+3\pi/N.
$$

例如 $\epsilon=1/1000,\ N=4096$ 时，这个数的正弦小于 $0.505$。[核验脚本](quartic.py)只需 Python 标准库，复核这个界和若干经线；浮点抽样不代替全局证明。

~~~sh
python -B kempe/curve-rank/quartic.py
~~~

## 5　只问能否严格胜过零，不需要指定内积

给 $V_4$ 任意固定内积，令 $A=\pi^*f$，矩阵端用 Frobenius 内积。此时 $A$ 是对偶向量，不一定是最小范数原像。取任意生成核的矩阵 $K$，$\kappa=\lambda_{\rm mid}(K)\ne0$（核元可逆）。写

$$
\tau=\operatorname{tr}A,\qquad B=A-\tau K/\kappa,\qquad
H=B-\lambda_{\rm mid}(B)I .
$$

三阶中间根对正负标量都齐次，故 $|\lambda_{\rm mid}(B)+\tau|\le\|A\|_{\rm op}$。由 $\langle K,A\rangle=0$，

$$
\langle\pi H,f\rangle
=\|A\|_F^2-\tau\lambda_{\rm mid}(B)
\ge\|A\|_F^2+\tau^2-|\tau|\|A\|_F
\ge\tfrac34\|A\|_F^2>0
$$

对每个非零 $f$ 成立，最后用到 $\pi$ 满射。于是单位球面上将 $H$ 乘以同一个充分小的正数即可使最坏误差严格小于 1。直接取 $A-\lambda_{\rm mid}(A)I$ 则未必奏效：$A=\operatorname{diag}(1,1,0)\in J^\perp$ 时与 $A$ 的内积恰为零。

这里计算的是特定商范数下的连续近似下确界。特征值交错、覆盖提升和度数都是标准工具；不把此处组合论证视作已完成查新。
