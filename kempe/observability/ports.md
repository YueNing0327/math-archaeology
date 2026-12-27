# 只看第二小根，如何用少量参数传递高次幂

[分层网格](layers.md)能让 $p^2$ 个格子接连做 $d$ 次幂，但用了许多负主元。[乘积配方](product.md)只用一个负主元，却只传递二次乘积。把长路径中每个中间结果都改成新参数，会把省下的参数重新花掉。

这里用两个办法解开这个结：**让不同层共用同一张平方和表；只把输入、输出两个端口的一个线性组合压到近零。** 另一个组合留有固定的正余量。

## 1　规模和结论

任取整数 $p\ge1,d\ge2$。记

$$
m=p^2,\qquad b=\min\{4^j: j\ge0,\ 4^j\ge d\},\qquad
l=dp,\qquad h=[b+d(d^2-1)]l.
$$

下文构造一个实对称仿射矩阵族，阶数和自由实参数数目分别为

$$
n_0=(d+1)h+(d^3+5)p+4\le4pd^5,\qquad
k_0=2p^2+\frac{3p(p+1)}2+2\le7p^2 .
$$

第一条估计用 $b<4d$、$h\le p(d^4+3d^2)$ 和 $d\ge2$。**参数数目与层数 $d$ 无关。**

目标始终是升序第二小特征值，原点有一个负根，第二小根为零。令

$$
\boxed{\quad D_*=2d^{p^2}.\quad}
$$

对每条过原点、次数小于 $D_*$ 的非恒定实多项式弧，所有充分小的非零步长都使目标严格下降。反过来，有一条有理系数的 $D_*$ 次弧使目标在两侧都严格上升。因而单侧、双侧最低改善次数都恰好是 $D_*$。次数取各参数多项式次数的最大值，不要求起步速度非零。

## 2　把每层不同的平方和拼成同一张表

**原路径。** 在 $p\times p$ 网格上给行列从 0 编号，按 $i$ 递增、同行 $j$ 递减排序。第 $\ell$ 格带 $x_\ell$，另记 $z=x_{m+1}$。用一个 $p$ 阶方阵 $E$ 收集后继变量：

$$
E_{ji}=x_{\ell+1}\quad\text{若第 }\ell\text{ 格为 }(i,j).
$$

注意这里是**转置**存放。用[分层网格 §1](layers.md)的 $d$ 层连线：格 $(i,j)$ 在第 $t$ 层的位置是 $(d-t)i+tj$，相邻两层对应位置之间填 $x_\ell$，由此取得矩阵 $L_t$，$1\le t\le d$。内层只保留不同的位置，按升序排列。首末层的行、列按 $i,j$ 自然顺序。每一层位置数至多 $d(p-1)+1\le l$，全部向右、向下补零成 $l$ 阶方阵。

记 $P$ 为 $L_1\cdots L_d$ 的左上 $p$ 阶块。相邻两位置唯一确定格子，因为变换的行列式为 $d$。每层每格恰填一次，不发生覆盖，且

$$
P_{ij}=x_\ell^d+R_\ell,\qquad
R_\ell\text{ 中每一项都含有至少一个下标大于 }\ell\text{ 的因子}.\tag{1}
$$

简证：只许使用不晚于 $\ell$ 的格子时，第一步到达的位置不小于目标格的位置。如果某一步从第 $t\ge1$ 层沿格 $(i',j')$ 行进，与目标位置的差从 $\delta$ 变成 $((t+1)\delta-d(i'-i))/t$。由于 $i'\le i$，一旦领先就不能回到目标。全程保持差为零只能每步都用本格。

**公共平方和。** 将 $L_t$ 横分为 $d$ 组，每组 $p$ 列，记作 $F_{t,j}$，此处组号 $1\le j\le d$。把所有 $d^2$ 组按先层后组的顺序竖叠成 $d^3p\times p$ 矩阵 $F$。则

$$
\operatorname{tr}(F^\top F)=d\sum_{\ell=1}^m x_\ell^2
=d(x_1^2+\|E\|_F^2-z^2).\tag{2}
$$

要把每个 $L_t$ 加高成 $h\times l$ 的 $T_t$，保留最上面的原矩阵，同时使

$$
\boxed{\quad T_t^\top T_t=b I_d\otimes(F^\top F).\quad}\tag{3}
$$

具体做法：

1. 从 $[1]$ 开始，反复将 $H$ 换成 $\left(\begin{smallmatrix}H&H\\H&-H\end{smallmatrix}\right)$，到 $b$ 阶为止。其第一行全为 1，$H^\top H=bI$。对每一行 $u$，横排 $H_{u1}F_{t,1},\ldots,H_{ud}F_{t,d}$，将 $b$ 个行块竖叠。第一块就是 $L_t$，不同列组间的交叉乘积全部抵消。
2. 对每个组 $j$，逐个补上除 $(t,j)$ 外的所有 $(s,k)$：每次再加 $l$ 行，只在第 $j$ 组放 $\sqrt b\,F_{s,k}$，其余填零。这样各对角块都补成 $bF^\top F$。选用四的幂使 $\sqrt b$ 为整数。

叠完恰有 $h$ 行。新行只为补足平方和，不会多出从起点到终点的路径。

## 3　两个端口与一个仿射主元

令 $K$ 是有 $d+1$ 个块的下双对角矩阵，主对角块都是 $I_h$，第 $t$ 个次对角块为 $-[T_t,0]^\top$，其中向右补零至 $h$ 列。把 $p$ 个坐标分别嵌入第一块、最后一块的前 $p$ 个位置，嵌入矩阵依次记作 $D,C$。

从 $D$ 出发解下三角方程，每一步乘 $[T_t,0]^\top$，结果只有前 $l$ 个坐标可能非零。故下一步只会读到原 $L_{t+1}$，补行确实不会被使用。由于 $KC=C$，有

$$
C^\top(KK^\top)^{-1}C=I_p,\qquad
C^\top(KK^\top)^{-1}D=C^\top K^{-1}D=P^\top.\tag{4}
$$

问题是 $KK^\top$ 不仿射。它的非对角块已经是一次的，第一个对角块是 $I_h$，其余每个对角块是 $I_h$ 加上 (3) 向右、向下补零后的矩阵。引入**一个**自由 $p$ 阶对称阵 $G$，把这 $d$ 处的 $F^\top F$ 都换成 $G$，所得仿射矩阵记作 $A$。令

$$
S_G=G-F^\top F,\qquad \Delta=I_p-C^\top A^{-1}C .
$$

若 $S_G\succeq0$，则 $A-KK^\top\succeq0$，迹为 $bd^2\operatorname{tr}S_G$。在原点附近 $KK^\top$ 趋于单位阵。记 $J=(KK^\top)^{-1}-A^{-1}$，由
$0\preceq J\preceq (KK^\top)^{-1}(A-KK^\top)(KK^\top)^{-1}$
（将正定基块化为单位阵即可）得

$$
\begin{aligned}
&\Delta=C^\top JC\succeq0,\\
&\max\{\operatorname{tr}\Delta,\ \|C^\top A^{-1}D-P^\top\|_F\}
\le \operatorname{tr}J\le 4bd^2\operatorname{tr}S_G . \tag{5}
\end{aligned}
$$

这里第二项用 $\|C^\top JD\|_F\le\|J\|_F\le\operatorname{tr}J$。所以只要管住一张 $p$ 阶余阵 $S_G$，整个长传递的误差就受控。

## 4　五个仿射块，只用一个负方向

固定常数

$$
\alpha=8bd^2,\qquad q=\alpha d,\qquad
\beta=1/q,\qquad \varepsilon=1/(256q).
$$

参数是两个标量 $x_1,w$，两个任意 $p$ 阶方阵 $E,B$，以及三个任意 $p$ 阶对称阵 $U-I,G,Z$ 的上三角元。原点取 $U=I$，其余为零。以下各块的直和就是所需矩阵 $M$：

$$
\begin{aligned}
M_1&=\begin{pmatrix}
A&C-DB^\top&D\\
C^\top-BD^\top&U&E\\
D^\top&E^\top&2I
\end{pmatrix},\\[2mm]
M_2&=\begin{pmatrix}I&F\\F^\top&G\end{pmatrix},\qquad
M_3=\begin{pmatrix}I&B\\B^\top&Z\end{pmatrix},\\
M_4&=\begin{pmatrix}
-1/q&x_1\\
x_1&-\operatorname{tr}(U-I)-\alpha\operatorname{tr}G-(2+\beta)\operatorname{tr}Z-w
\end{pmatrix},\qquad
M_5=\begin{pmatrix}(q-\varepsilon)^{-1}&z\\ z&w\end{pmatrix}.
\end{aligned}\tag{6}
$$

大小依次为 $(d+1)h+2p,(d^3+1)p,2p,2,2$。在原点附近消去各块左上主元，只在第四块消掉一个负方向。记第一块余阵为 $S$，其余四块的余量依次为

$$
\begin{aligned}
S_G&=G-F^\top F,\qquad S_Z=Z-B^\top B,\\
\gamma&=qx_1^2-\operatorname{tr}(U-I)-\alpha\operatorname{tr}G
 -(2+\beta)\operatorname{tr}Z-w,\qquad
\delta=w-(q-\varepsilon)z^2.
\end{aligned}
$$

故 $\lambda_2(M)\ge0$ 等价于五个余量全非负（矩阵指半正定）。两边同时改成严格也成立。原点惯性按负、零、正为 $(1,3p+2,n_0-3p-3)$。

**为什么第一端偏偏用 $C-DB^\top$？** 在 $S$ 上再作一个可逆合同：

$$
\begin{pmatrix}I&B\\0&I\end{pmatrix}
 S\begin{pmatrix}I&0\\B^\top&I\end{pmatrix}
=\begin{pmatrix}R&J_0\\J_0^\top&T\end{pmatrix}.
$$

由于 $(C-DB^\top)+DB^\top=C$，直接得

$$
\begin{aligned}
R&=U-I+EB^\top+BE^\top+2BB^\top+\Delta,\\
J_0&=E+2B-C^\top A^{-1}D,\qquad
T=2I-D^\top A^{-1}D .
\end{aligned}\tag{7}
$$

于是要测的长乘积只出现在非对角位置。$T$ 趋于 $I$，不需要知道它的高阶展开。

## 5　一条恒等式把整个传递误差压到末变量的四分之一以内

由 (2)、(7) 和 $q=\alpha d,\ \beta q=1$，逐项相加得

$$
\boxed{\begin{aligned}
&\operatorname{tr}R+\alpha\operatorname{tr}S_G+(2+\beta)\operatorname{tr}S_Z\\
&\qquad +\beta\|B-qE\|_F^2+\gamma+\delta
=\varepsilon z^2+\operatorname{tr}\Delta .
\end{aligned}}\tag{8}
$$

其中 $2\langle B,E\rangle_F$ 由配方抵消；平方项里 $\|E\|_F^2$ 的系数是 $-\alpha d+\beta q^2=0$，$\|B\|_F^2$ 的系数是 $2-(2+\beta)+\beta=0$。这就是把所有层的输入按 (2) 合计的用处。

若 $\lambda_2(M)\ge0$，左边全非负。由 (5) 可用左边 $\alpha\operatorname{tr}S_G$ 的一半吸收右边的 $\operatorname{tr}\Delta$。于是

$$
\begin{aligned}
&\operatorname{tr}R\le\varepsilon z^2,\quad
(\alpha/2)\operatorname{tr}S_G\le\varepsilon z^2,\quad
\|B-qE\|_F\le\sqrt{q\varepsilon}\,|z|,\\
&(q-\varepsilon)z^2\le w\le qz^2 .
\end{aligned}
$$

不用逼 $T$ 趋于零。由于 $0\prec T\preceq2I$，余阵半正定已给出 $J_0J_0^\top\preceq2R$。再用 (5)、(7) 得

$$
\begin{aligned}
\|(1+2q)E-P^\top\|_F
&\le\|J_0\|_F+2\|B-qE\|_F+\|C^\top A^{-1}D-P^\top\|_F\\
&\le(\sqrt{2\varepsilon}+2\sqrt{q\varepsilon})|z|+\varepsilon z^2
\le |z|/4 .
\end{aligned}\tag{9}
$$

最后一步只需在原点附近取 $|z|\le1$。先把 $R$ 压到 $O(z^2)$，再开一次平方得到 $O(|z|)$，恰好够用。

### 低次弧不能打平

记 $c=1+2q,\ T_j'=\max_{u\ge j}|x_u|$（包括末变量），$\rho=T_1'$。由 (1)、(9) 知

$$
|c x_{\ell+1}-x_\ell^d|
\le C_0\rho^{d-1}T_{\ell+1}'+|z|/4
$$

其中 $C_0$ 只依赖网格和层数。对下标 $\ell,\ldots,m$ 的各式取尾部最大值，其余纯幂至多为 $\rho^{d-1}T_{\ell+1}'$，得到

$$
cT_{\ell+1}'\le |x_\ell|^d+
\big((C_0+1)\rho^{d-1}+1/4\big)T_{\ell+1}' .
$$

故 $T_{\ell+1}'\le 2|x_\ell|^d/c$，从而 $z=O(|x_1|^{d^m})$。若 $z=0$，从末格倒推，每格的交叉项和误差都为零，故所有 $x_\ell=0$。再由 (8) 的吸收估计得 $w=0,B=0,S_G=S_Z=R=0$，于是 $G=Z=0,U=I$。所以任何非原点的未下降点都满足

$$
0<w\le qz^2=O(|x_1|^{D_*}).\tag{10}
$$

若一条次数小于 $D_*$ 的非恒定多项式弧有一列非零步长趋零使目标不下降，可删去有限次回到原点的步长。因 $x_1(t)=O(|t|)$，沿该列非零多项式 $w(t)$ 既非零又是 $O(|t|^{D_*})$，与其最低次项矛盾。

## 6　恰好够用的弧

先令 $x_1=t$，解 $cE=P^\top$。由于 $P$ 是 $d\ge2$ 次齐次多项式，左减右对 $E$ 的导数在原点为 $cI$，有唯一的过零解析解。上节尾部估计也适用于这个精确方程，不必先假设目标不下降。误差项 $|z|/4$ 此时可删掉，于是

$$
x_{\ell+1}=c^{-1}x_\ell^d(1+O(\rho^{d-1})),\qquad
z=c^{-(d^m-1)/(d-1)}t^{d^m}(1+o(1)).
$$

再令

$$
\begin{aligned}
B&=qE,\qquad w=(q-\varepsilon/2)z^2,\qquad
\eta=\frac{\varepsilon z^2}{4p(\alpha+3+\beta)},\\
G&=F^\top F+\eta I,\qquad Z=B^\top B+\eta I,\\
U&=I-EB^\top-BE^\top-2BB^\top+\eta I .
\end{aligned}\tag{11}
$$

直接代入得

$$
S_G=S_Z=\eta I,\quad \delta=\varepsilon z^2/2,\quad
\gamma=\varepsilon z^2/2-p(\alpha+3+\beta)\eta=\varepsilon z^2/4 .
$$

由 (5)、(7)，$R=\eta I+\Delta\succeq\eta I$，而 $J_0=P^\top-C^\top A^{-1}D=O(\eta)$。$T\to I$，故消去它只需再扣掉 $J_0T^{-1}J_0^\top=O(\eta^2)$，留下的块至少为 $\eta I/2$。小的非零 $t$ 上五个余量全部严格达标。

上述消元和合同所用的矩阵及其逆在原点附近一致有界。消元后除一个负方向外，所有方向上的正块都至少为常数倍的 $z^2 I$。把这个余维一的正子空间拉回原坐标，极小极大原理给出 $\lambda_2(M)\ge c_1|t|^{D_*}$，其中 $c_1>0$ 可以依赖 $p,d$。

把全部参数截到 $D_*$ 次，仿射矩阵的算子范数误差是 $O(|t|^{D_*+1})$，故两侧仍严格改善。$w$ 的首项次数恰为 $D_*$。解 $cE=P^\top$ 时，每一阶系数只需用更低阶的系数相乘再除以 $c$，其余参数由 (11) 得到，所以这条弧的系数均为有理数。

## 7　复算时可以先消去补行

在 $A$ 的每层只保留前 $l$ 个坐标。其余坐标之间是单位阵，唯一可能的非零耦合是通向下一层前 $l$ 个坐标；$C,D$ 都不读它们。消去这些常正主元后，$A$ 缩成 $(d+1)l$ 阶，下副对角块为 $-L_t^\top$，首对角为 $I_l$，其余对角依次为

$$
I_l+L_t^\top L_t+b I_d\otimes S_G .
$$

因为消去的正好是 $T_t$ 的补行对平方和的贡献。这个缩小版用于**给定参数后的复算**，含二次项，不是定义中的仿射矩阵。

在仓库根目录运行 [ports.py](ports.py)：

~~~sh
python -B kempe/observability/ports.py
~~~

下表按负、零、正计数，已补回消去的常正主元。最后两列均用 (11) 的同一条解析弧，区别只是各参数保留到哪一次。

| $(p,d)$ | $n_0$ | $k_0$ | $D_*$ | $t$ | 截到 $D_*$ 次 | 截到 $D_*-1$ 次 |
|---|---:|---:|---:|---:|---|---|
| $(1,2)$ | 77 | 7 | 4 | $\pm2^{-5}$ | $(1,0,76)$ | $(3,2,72)$ |
| $(2,2)$ | 150 | 19 | 32 | $\pm2^{-60}$ | $(1,0,149)$ | $(4,1,145)$ |
| $(2,3)$ | 740 | 19 | 162 | $\pm2^{-7}$ | $(1,0,739)$ | $(3,5,732)$ |

**次数够了，步长仍需选小。** $(2,2)$ 同一条 32 次弧在 $t=2^{-40}$ 时惯性还是 $(2,0,148)$，第二小根严格为负。有限步长的核验不代替邻域证明。

## 附记　把反馈直接写成 $B=qE$，再去掉一个块

这是另一种配方，不是上表及脚本所用的版本。它保留末参数 $w$，最低次数仍恰好是 $2d^{p^2}$。在 (6) 中直接令 $B=qE$，删掉 $M_3$ 和变量 $Z$。取

$$
q=8bd^3,\qquad Q=2q^2+2q,\qquad
\alpha=Q/d,\qquad \varepsilon=1/(256q).
$$

此时 $\alpha\ge8bd^2$。保留 $M_1,M_2$，最后两个块改为

$$
\begin{pmatrix}
-1/Q&x_1\\ x_1&-\operatorname{tr}(U-I)-\alpha\operatorname{tr}G-w
\end{pmatrix}
\quad\text{和}\quad
\begin{pmatrix}(Q-\varepsilon)^{-1}&z\\z&w\end{pmatrix}.
$$

只剩 $x_1,w,E,U-I,G$，参数数目为 $2p^2+p+2\le5p^2$，阶数为 $n_0-2p$。

仍以 $\gamma,\delta$ 指这最后两块的消元余量。因为 (7) 变成 $R=U-I+QEE^\top+\Delta$，而 $\alpha d=Q$，现在只需

$$
\operatorname{tr}R+\alpha\operatorname{tr}S_G+\gamma+\delta
=\varepsilon z^2+\operatorname{tr}\Delta .
$$

吸收 (5) 后，(9) 右侧少了 $2\sqrt{q\varepsilon}|z|$ 一项，且 $(Q-\varepsilon)z^2\le w\le Qz^2$。故同一尾部估计排除所有低次弧。反向仍解 $(1+2q)E=P^\top$，取

$$
w=(Q-\varepsilon/2)z^2,\quad
\eta=\frac{\varepsilon z^2}{4p(\alpha+1)},\quad
G=F^\top F+\eta I,\quad U=I-QEE^\top+\eta I .
$$

这时 $R=\eta I+\Delta$，$J_0=O(\eta)$，$\gamma=\varepsilon z^2/4$，$\delta=\varepsilon z^2/2$。按 §6 截断即得同次数的双侧改善弧。

[回到固定第二小根](fixed-second.md) · [分层路径](layers.md) · [乘积配方](product.md)
