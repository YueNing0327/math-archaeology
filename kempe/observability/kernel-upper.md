# 原点有 $q$ 个零方向：只用 $q$ 个向量控制改善次数

[对应的下界](kernel-grid.md) · [核维总览](kernel.md)

[单根情形](simple-root.md)用一个试探向量压缩原参数。当零根有重数时，直接对最小特征值求导会遇到不可微点。改在正定部分上优化行列式，就能一次找出 $q$ 个试探向量：它们既给出原参数的方向，又能证明一整个子空间都严格为正。

## 1　上界与假设

设 $M(x)$ 是 $n$ 阶实对称仿射族，$x\in\mathbb R^k$ 在原点附近自由，$k$ 任意有限。减去原点的第二小特征值乘单位阵后，假定原点的惯性为

$$
(\#负,\#零,\#正)=(1,q,n-q-1),\qquad 1\le q\le n-1 .
$$

若任意近处都有第二小特征值严格为正的点，令

$$
N=nq-\binom q2+1 .
$$

**结论。** 有一条从原点出发的实多项式参数弧，使第二小根在所有充分小的正步长处都严格为正，且各坐标次数至多

$$
\boxed{\quad \min\left\{12^N,\ \frac65\,11^N\right\} .\quad}
$$

两侧都要改善时将上界乘 2 即可。因而所需次数至多 $2^{O(nq)}$，**参数个数不出现在指数里**。当 $q=1$ 时，[单根的专门推导](simple-root.md)常数更好；$q$ 接近 $n$ 时，也可以取[不分重数的通用上界](lift.md)与这里的较小者。原点没有负根的情况见末节。

## 2　压缩到一个 $q$ 阶行列式

只比较过零与否，故可先作固定实可逆合同。记 $p=n-q-1$，使

$$
M(x)=M_0+\sum_{i=1}^k x_i M_i,\qquad M_0=\operatorname{diag}(I_p,-1,0_q).
$$

令 $E$ 为前 $p$ 个坐标的嵌入列阵，$H(x)=E^\top M(x)E$。缩小邻域，取 $H\succeq I_p/2$、$\|M(x)\|_{\rm op}\le2$。$p=0$ 时所有关于这个主块的项都按空块处理。

固定一个行向量 $t\in\mathbb R^{1\times q}$，设

$$
D_0(t)=\begin{pmatrix}0_{p\times q}\\t\\I_q\end{pmatrix},\qquad
D(x,t)=D_0(t)-EH(x)^{-1}E^\top M(x)D_0(t),\qquad
S(x,t)=D(x,t)^\top M(x)D(x,t).
$$

因为 $E^\top M D=0$，在 $D$ 上再加 $EV$ 只会使最后的矩阵多出 $V^\top H V\succeq0$。这就是把正主元全部消去。

消去 $H$ 后，余下 $(q+1)$ 阶矩阵的首个对角元在原点为 $-1$，附近仍严格为负。对它继续消元，就是把负坐标写成剩余 $q$ 个坐标的某个线性函数 $t$，此时 $S(x,t)$ 在半正定序下最大。具体地，若余块为 $\left(\begin{smallmatrix}-a&b\\b^\top&C\end{smallmatrix}\right)$，$a>0$，则

$$
S(x,t)=C+b^\top b/a-a(t-b/a)^\top(t-b/a).
$$

所以第二小根严格为正，等价于存在 $t$ 使 $S(x,t)\succ0$。求导时固定 $t$，由 $E^\top M D=0$ 且 $D$ 的变动只在前 $p$ 行，有

$$
\partial_{x_i} S=D^\top M_i D. \tag{1}
$$

## 3　同一组向量同时完成驻点和验正

任取一个靠近原点的改善点 $x^{(0)}$，固定一个使 $S(x^{(0)},t)\succ0$ 的 $t$。在
$\|x\|\le\|x^{(0)}\|,\ S(x,t)\succeq0$ 上最大化

$$
\det S(x,t)\ \exp(-\|x\|^2).
$$

可行集紧，最大值严格为正，故取到它的 $x$ 有 $S\succ0$；而 $S(0,t)=-t^\top t$，故 $x\ne0$。局部只剩球约束。对目标取对数，若在球内，梯度为零；若在球面，梯度为外法线的非负倍数。用 (1) 和对数行列式的求导公式，得到

$$
\operatorname{tr}(S^{-1}D^\top M_iD)=\lambda x_i,\qquad
\lambda\ge2 .
$$

指数因子仅用来保证 $\lambda>0$。现在取 $Z=DS^{-1/2}$，可再右乘正交矩阵，使最后 $q$ 行成下三角形（对这些行组成的方阵的转置作 QR 分解）。令

$$
r_i(Z)=\operatorname{tr}(Z^\top M_i Z),\qquad
r(Z)=(r_1,\ldots,r_k).
$$

于是同时有三条精确关系：

$$
r(Z)=\lambda x,\qquad E^\top M(x)Z=0,\qquad Z^\top M(x)Z=I_q . \tag{2}
$$

第一条把可能很多的 $x_i$ 编码进 $Z,\lambda$。后两条说，消去正主元后，$Z$ 的列仍给出一个 $q$ 维的正方向空间。重要的是，**后面不要求沿弧精确求解这三组方程**。

### 让证书趋于原点

$S^{-1/2}$ 与 $\lambda$ 都可能很大。把 $(Z,\lambda)$ 同时改成 $(cZ,c^2\lambda)$，$c>0$，则 (2) 的第一、二式不变，末式右边变成 $c^2 I_q$，下三角零位不变。取唯一的 $c>0$ 使

$$
\|cZ\|_F^2+c^4\lambda^2=2\|x\|^2 .
$$

以后用 $Z,\lambda$ 表示缩放后的量。沿 $x^{(0)}\to0$，有 $x\to0$，缩放后的证书也趋于零。不能假定缩放后 $\lambda$ 还远离零。

## 4　十二次开条件

只保留 $Z$ 的下三角约定及标量 $\lambda$，共 $N$ 个实变量。定义多项式

$$
\begin{aligned}
Y&=\lambda M_0+\sum_i r_i(Z)M_i,\qquad
L=Z^\top Y Z,\qquad G=E^\top Y Z,\qquad \tau=\operatorname{tr}(L)/q,\\
A&=\lambda^2(\|Z\|_F^2+\lambda^2)-\|r(Z)\|^2,\\
B&=\tau^2-\|L-\tau I_q\|_F^2-\|G\|_F^2,\qquad P=AB.
\end{aligned}
$$

$Y,L,G$ 的次数至多为 $2,4,3$，故 $A,B,P$ 的次数至多为 $4,8,12$。即使 $k$ 很大，求和也不增加次数或变量数。考虑开集

$$
\Omega=\{A>0,\ B>0,\ \lambda>0,\ \tau>0\}.
$$

沿第 3 节的精确证书，$Y=\lambda M(x)$，$L=\lambda c^2I_q$，$G=0$，$A=\lambda^2\|x\|^2>0$，故 $\Omega$ 以原点为闭包点。且 $\Omega$ 是 $\{P\ne0\}$ 的若干连通分支之并：在 $A,B>0$ 的分支上，$\lambda$ 和 $\tau$ 都不能越过零。

### 为什么容许不精确的 $G$？

反过来，在 $\Omega$ 中令 $x=r(Z)/\lambda$，则

$$
\|x\|^2<\|Z\|_F^2+\lambda^2 .
$$

故证书趋零时 $x$ 也趋零。以下只考虑足够小的证书。此时 $Y=\lambda M(x)$，且

$$
0<\tau\le2\lambda\|Z\|_F^2/q\le\lambda/4.
$$

写 $a=\|L-\tau I_q\|_F$。由于 $B>0$，有 $0\le a<\tau$，所以

$$
L\succeq(\tau-a)I_q
=\frac{B+\|G\|_F^2}{\tau+a}I_q
\succeq\frac{B+\|G\|_F^2}{2\tau}I_q .
$$

在列阵 $[E,Z]$ 上考察二次型 $Y$，消去 $\lambda H(x)$，余下

$$
L-G^\top(\lambda H(x))^{-1}G
\succeq L-\frac{2\|G\|_F^2}{\lambda}I_q
\succeq \frac{B}{2\tau} I_q\succ0 . \tag{3}
$$

这里恰由 $\tau\le\lambda/4$ 付掉误差。于是整个压缩矩阵正定，自动说明这 $p+q=n-1$ 列独立。$\lambda>0$，故 $M(x)$ 至少有 $n-1$ 个正根，目标严格改善。该论证本身也适用于任意足够小的 $x,Z$ 和正的 $\lambda$：用 $Y=\lambda M(x)$ 计算 $L,G,\tau,B$，只要 $\tau,B>0$，就不再需要精确关系 $r(Z)=\lambda x$。

## 5　截断的是原参数，不是比值的分子和分母

$P(0)=0$，且有任意接近原点的正值。在 $N$ 个变量的 $P$ 与 $\Omega$ 上使用[极曲线引理 §1](lift.md)，得到过零解析弧 $(Z(s),\lambda(s))$，对小的 $s>0$ 有

$$
(Z(s),\lambda(s))\in\Omega,\qquad P=s^j,\qquad
1\le j\le\min\{12^N,\ (6/5)\,11^N\}.
$$

$x(s)=r(Z(s))/\lambda(s)$ 虽是商，但由 $A>0$ 有 $x(s)\to0$。分母不恒零，逐坐标比较解析函数的最低项可知奇点可去，且 $x(0)=0$。取它的 $j$ 次 Taylor 截断 $\widehat x(s)$。

不能只说“严格改善是开条件”就把弧截掉。此处用 $A\to0$ 和 $P=AB$ 可知 $B\ge s^j$。保持 $Z,\lambda$ 不变，沿 $x(s)$ 到 $\widehat x(s)$ 的线段取 $x'$，改用 $Y'=\lambda M(x')$ 计算 §4 的 $L',G',\tau',B'$。因为这是关于 $x',Z,\lambda$ 的多项式，在有界邻域内

$$
B'-B=O(s^{j+1}).
$$

故整条线段上 $B'>0$，$\tau'$ 也不能过零。用 (3) 的最后一句即知截断弧仍严格改善。代 $s=t^2$ 得双侧上界。证毕。

## 6　没有负根时

若平移后原点没有负根，$M_0\succeq0$，且第二小根为零，则 $q\ge2$。取任意改善点 $x_*$，$M(x_*)$ 在某个 $n-1$ 维子空间上正定。对 $0<s\le1$，

$$
M(sx_*)=(1-s)M_0+sM(x_*)
$$

在同一子空间仍正定。因此单侧一次、双侧至多二次就够，完全无需上面的压缩。

本篇给出存在性的次数上界，不是求最短改善弧的算法，也不控制系数大小或有效步长。论证只用固定合同、正定矩阵的对数行列式与已述极曲线引理；没有把这些通用步骤另算新结果。
