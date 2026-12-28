# 不再分裂：第一个非零矩给出的支撑下界

[任意满截面的消去权](nonsplit.md) · [分裂截面的窗口法](segres.md) · [研究入口](README.md)

分裂截面的方程能写成 $a_i(x)b_i(y)=0$，于是可以固定一部分下标，把问题缩进小窗口。对一般的双线性方程，根本没有这些下标。这里用另一种缩小方法：**将一条消去关系沿一侧逐次升阶，直到它第一次不再消去。此时所得张量自动落到了一个没有解的超平面上。**

## 1　结论和范围

在复数上，设 $U,V$ 维数为 $n+1,m+1$，$n,m\ge1$。$Z=\{([x_i],[y_i])\}$ 是 $\mathbf P(U)\times\mathbf P(V)$ 被 $n+m$ 个双线性式切出的有限约化满截面。**不要求任何一个方程分裂**。对 $0\le p\le m,\ 0\le q\le n$，考察双次数 $(p,q)$ 在 $Z$ 上的取值。

**定理。** 若 $\min(m-p,n-q)\le2$，每个不恒为零的取值向量都满足

$$
|\operatorname{supp}F|\ \ge\ \binom{n+m-p-q}{n-q}.
\tag{1}
$$

在允许变化满截面的意义下，此界由[分裂例子](segres.md)达到。不说每一张给定截面都能取等。特别地，$(p,q)=(1,1)$ 时，只要 $\min(n,m)\le3$ 就适用；配合[线性截面的扩张](nonsplit.md)，这也给出了这一范围内 Jorgenson 猜想 5.8 的结论。

若 $m=p$ 或 $n=q$，(1) 只说支撑非空。其余情形令

$$
a=m-1-p,\qquad b=n-1-q.
$$

取 $D=\operatorname{supp}F$。[满截面的临界消去权](nonsplit.md)给出一条关系

$$
\sum_{i\in D} c_i\,x_i^a\otimes y_i^b=0,\qquad
c_i\ne0 .
\tag{2}
$$

这里 $x_i^a$ 表示对称张量幂，特别地 $x_i^0=1$。确实，只需将 $F$ 乘任意双次数 $(a,b)$ 的测试式，所得次数正是 $(m-1,n-1)$；把临界权乘以 $F(x_i,y_i)$，就得到 $c_i$。以下只用 (2) 和原双线性方程的公共零点有限，不再使用其是否约化或是否满截面。

## 2　升阶：在无穷远处截住第一个非零矩

只在 $D$ 上看单侧的齐次取值空间，维数分别记为 $H_x(j),H_y(j)$。由 (2)，$x$ 侧的 $a$ 次取值空间与 $y$ 侧的 $b$ 次取值空间，关于非退化配对 $\sum_{i\in D}c_i u_i v_i$ 正交。因此

$$
|D|\ \ge\ H_x(a)+H_y(b).
\tag{3}
$$

两侧投影在 $Z$ 上都是单射：若同一个 $[y]$ 对应两个不同的 $[x]$，固定这个 $y$ 后所有方程都是线性的，两点连线全是解，矛盾。于是若 $a=0$，(2) 是不同 $y$ 点的一条 $b$ 次关系，必有 $|D|\ge b+2$。否则要隔离某一点，只需给其余各点各取一个避开该点的线性式再相乘，次数不足时补齐即可。这正是 (1)。$b=0$ 对称。

设 $a,b\ge1$。在 $V^*$ 里取线性式 $\lambda$，避开**全部** $y_i$，而不只是支撑上的点。归一化为 $\lambda(y_i)=1$，将缩放吸收到 (2) 的系数里。定义

$$
T_j=\sum_{i\in D}c_i x_i^a\otimes y_i^j
\ \in\ \operatorname{Sym}^a U\otimes\operatorname{Sym}^j V .
$$

从 $T_b=0$ 开始，取最小的 $t>b$ 使 $T_t\ne0$。它一定存在：高次齐次式可以逐点隔离 $[y_i]$。记 $T=T_t$，$V'=\ker\lambda$。现在有两件事同时成立：

1. 用 $\lambda$ 收缩最后一格，得到 $T_{t-1}=0$。由对称性，$T$ 的右侧全部落在 $V'$ 中，即 $T\in\operatorname{Sym}^a U\otimes\operatorname{Sym}^t V'$。
2. 原方程中任一个双线性式 $g$ 在左右各收缩一格，都得到零，因为每项都有因子 $g(x_i,y_i)$。而原方程在 $\mathbf P(U)\times\mathbf P(V')$ 上**没有公共零点**，这正是选择 $\lambda$ 时避开全部点的作用。

以下把 $T$ 当作从 $(\operatorname{Sym}^a U)^*$ 到 $\operatorname{Sym}^t V'$ 的线性映射，记其秩为 $\rho(T)$。这只是把左右两组指标各自合成一组后所得的矩阵秩，不是一般张量的分解秩。

## 3　降阶：一个高次秩怎样变成低次维数

设 $B$ 为 $D$ 中这些 $[y_i]$ 的齐次坐标环。各层取值空间的维数就是 $\dim B_j=H_y(j)$。乘 $\lambda$ 在 $B$ 上单射，因为它在每个点都非零。取 $A=B/(\lambda)$，则

$$
h_j:=\dim A_j=H_y(j)-H_y(j-1),\qquad H_y(-1)=0.
$$

**高次增量至少有 $\rho(T)$。** 任取 $a$ 次齐次式 $P$，用它收缩 $T$ 的左侧，所得的右侧张量在 $t$ 次测试式 $Q$ 上取值

$$
\sum_{i\in D}c_i P(x_i) Q(y_i).
$$

它显然消去 $D$ 右投影的消失理想，又消去所有 $\lambda Q'$，因为 $T_{t-1}=0$。所以它给出 $A_t$ 上的泛函。这里没有损失秩：每个泛函拉回到原来所有 $t$ 次式上就是原张量。因此

$$
h_t\ge\rho(T).
\tag{4}
$$

**Macaulay 倒推。** 若 $\rho(T)\ge\binom{a+t}t$，则

$$
h_j\ge\binom{a+j}j\quad(0\le j\le t),
\qquad
H_y(b)\ge\sum_{j=0}^b\binom{a+j}j=\binom{a+b+1}{b}.
\tag{5}
$$

这里只用 [Macaulay 增长定理，见 *Pure O-sequences: known results, applications, and open problems*，定理 2.1](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf#page=3)。具体地，$A$ 是由一次元生成的标准分次代数。对 $j\ge1$，若 $0<h_j<\binom{a+j}j$，写出它的 $j$ 阶二项式展开 $h_j=\sum_{i=e}^j\binom{k_i}i$，其中 $k_j>\cdots>k_e\ge e$。因为 $k_j\le a+j-1$，逐项有 $k_i\le a+i-1$。故

$$
h_{j+1}\le\sum_{i=e}^j\binom{k_i+1}{i+1}
\le\sum_{i=1}^j\binom{a+i}{i+1}
<\binom{a+j+1}{j+1}.
$$

最后一步用二项式求和；$h_j=0$ 时以后各层都是零。故只要第 $t$ 层达到阈值，前面就不可能有一层低于它自己的阈值。第零层本来就是一维。

## 4　左边只剩一次时，所需的秩一定够

以下小引理不涉及点集。

**无公共零点引理。** 设 $0\ne T\in U\otimes\operatorname{Sym}^t W$，$t\ge1$。一组双线性式在左右各收缩一格都消去 $T$，而在 $\mathbf P(U)\times\mathbf P(W)$ 上没有公共零点。则

$$
\rho(T)\ge t+1.
\tag{6}
$$

取 $U_0$ 为 $T$ 的左支撑，即用全部右侧泛函收缩得到的向量所张成的空间，维数 $r=\rho(T)$，记 $s=\dim W$。限制到 $\mathbf P(U_0)\times\mathbf P(W)$ 仍无公共零点。假设 $t\ge r$，将证明这些方程乘上所有 $(0,t-1)$ 次式能张满全部 $(1,t)$ 次式。那样 $T$ 作为泛函只能是零，矛盾。

若 $r=1$ 或 $s=1$，无公共零点说明这些方程在较大的那一侧张满一次式，结论直接成立。以下设 $r,s\ge2$。令 $G$ 是限制后的双线性式所张成的空间。在 $\mathbf P^{r-1}\times\mathbf P^{s-1}$ 上取这批方程的 Koszul 复形，因无公共零点，它局部总有一个单位元，故正合。扭转 $(1,t)$ 后第 $i$ 项为

$$
E_i=\bigwedge^i G\otimes\mathcal O(1-i,t-i),
\qquad E_0=\mathcal O(1,t).
$$

对 $i\ge2$，有 $H^{i-1}(E_i)=0$。逐项检查只用[射影空间线丛上同调](https://stacks.math.columbia.edu/tag/01XS)及[域上的 Künneth 公式，Stacks Project §33.29](https://stacks.math.columbia.edu/tag/0BEC)：

- 左侧扭转 $1-i<0$，只能贡献左边的最高次 $r-1$，且须 $i\ge r+1$。
- 若右侧贡献零次，则 $i-1=r-1$，与 $i\ge r+1$ 不相容。
- 若右侧也贡献最高次，则 $i=r+s-1$，但右侧非零又须 $i\ge t+s$，与 $t\ge r$ 不相容。

写 $Z_0=E_0$，$Z_i=\ker(E_i\to E_{i-1})$。短正合列 $0\to Z_i\to E_i\to Z_{i-1}\to0$ 给出 $H^1(Z_1)\hookrightarrow H^2(Z_2)\hookrightarrow\cdots$，一直进到零。所以 $H^0(E_1)\to H^0(E_0)$ 满射，正是所需的张满。引理证毕。

现在令 $a=1$，将引理用于 §2 的 $T$ 和 $W=V'$。我们同时得到

$$
H_y(b)\ge\binom{b+2}b,\qquad
H_x(1)\ge\rho(T)\ge t+1\ge b+2.
$$

前一个不等式来自 §3；后一个因为 $T$ 的左支撑包含在各 $x_i$ 的张成中。由 (3) 相加，$|D|\ge\binom{b+3}2$。这就是 (1)。$b=1$ 时交换两侧即可。结合 §2 的零次情形，定理证毕。

## 5　再高的双次数，究竟缺哪一条秩估计？

把点集也拿掉，留下这个问题。给 $a,t\ge1$，令 $0\ne T\in\operatorname{Sym}^a U\otimes\operatorname{Sym}^t W$。若收缩消去它的双线性式在 $\mathbf P(U)\times\mathbf P(W)$ 上没有公共零点，是否必有

$$
\boxed{\quad \rho(T)\ \ge\ \binom{a+t}{t}\ ?\quad}
\tag{7}
$$

**这是一般支撑下界的充分条件，不在这里假定已证。** 对固定的 $a,b$，只需它对两个方向实际出现的第一个非零矩成立。第一次保持 $a$，沿右侧升到某个 $t>b$，由 (5) 得 $H_y(b)\ge\binom{a+b+1}b$。第二次交换左右，重新归一化，保持 $b$，沿原左侧升到某个 $s>a$，得到 $H_x(a)\ge\binom{a+b+1}a$。用 (3) 相加就是

$$
|D|\ge\binom{a+b+2}{b+1}
=\binom{n+m-p-q}{n-q}.
$$

**如果成立，(7) 的常数不能提高。** 取 $U$ 为次数至多 $t$ 的一元多项式空间，$W$ 为次数至多 $a$ 的一元多项式空间。把对称张量写成对两组变量分别对称、对每个变量有对应次数上界的多项式，取

$$
T(z_1,\ldots,z_a;w_1,\ldots,w_t)
=\prod_{i=1}^a\prod_{j=1}^t(z_i-w_j).
$$

对任意 $\lambda$，在两边各取一格同时代入 $\lambda$，结果为零。对应的双线性式 $(P,Q)\mapsto P(\lambda)Q(\lambda)$ 没有射影公共零点，因为两个非零多项式之积不恒零。取 $a+t$ 个互异数，用每个 $a$ 元子集代入左侧、每个 $t$ 元子集代入右侧。得到的方阵恰在互补的子集对上非零，故秩为 $\binom{a+t}t$，已是两侧对称幂的全部维数。

**最小反例须连一个分裂的消去式也没有。** 若 (7) 有反例，先使 $a+t$ 最小，再将左右空间缩至 $T$ 的本质变量空间，即用其余各格收缩后单格输出的张成。此限制保持秩和无公共零点。若有非零线性式 $\ell,\mu$ 使 $\ell\mu$ 消去 $T$，记单格收缩为 $\partial_\ell,\partial_\mu$。则

$$
\rho(T)\ \ge\ \rho(\partial_\ell T)+\rho(\partial_\mu T).
$$

确实，$\partial_\ell T$ 的右像在 $T$ 的右像之内，还被 $\partial_\mu$ 杀掉；而 $\partial_\mu$ 在 $T$ 的右像上的秩正是 $\rho(\partial_\mu T)$。按本质变量的定义，两项都非零，且原消去方程仍消去这两个较小张量。由最小性及 Pascal 公式即得 (7)，矛盾。这里一次侧的情形已由 §4 排除。

## 6　张量问题的一个完整子族：本质变量数取到最小值

这一节单谈 (7)，不要求张量来自点集。令 $r=\dim U,s=\dim W$，已经缩到本质变量。将左侧收缩 $a-1$ 格，使剩下的张量非零。原方程依然消去它，故由 (6) 得 $r\ge t+1$。对称地 $s\ge a+1$。

**命题。** 如果 $r=t+1$ 或 $s=a+1$，(7) 一定取等。也就是说，变量数最少的一侧不损失任何次数为 $a$（相应地 $t$）的测试。特别地，若要寻找反例，至少需要 $r\ge t+2,s\ge a+2$。

只证 $r=t+1$。在消去方程中取 $r+s-1$ 个一般线性组合，仍可做到没有公共零点：乘积的维数为 $r+s-2$，每步可以同时避开在当前任一不可约分量上恒零的组合，使非空部分降维，最后避开全部余点。记 $G$ 为这些方程的标号空间，维数 $r+s-1$，其元素按线性组合解释为双线性式。

在 $\mathbf P(U)=\mathbf P^t$ 上有短正合列

$$
0\longrightarrow W\otimes\mathcal O(-1)
\xrightarrow{\ \psi\ }G^*\otimes\mathcal O
\longrightarrow Q\longrightarrow0,
\qquad \psi(w\otimes x)(g)=g(x,w).
$$

无公共零点恰保证左箭头在每根纤维上单射。故 $Q$ 是秩 $t$ 的向量丛，取行列式得 $\bigwedge^t Q\simeq\mathcal O(s)$，略去固定的一维常数因子。

取最后一项的第 $t$ 外幂，有一个正合列

$$
0\to E_t\to E_{t-1}\to\cdots\to E_0\to\bigwedge^t Q\to0,
\qquad
E_i=\operatorname{Sym}^i W\otimes\bigwedge^{t-i}G^*\otimes\mathcal O(-i).
$$

微分把一个对称因子经 $\psi$ 移到外幂里，对所有选择求和。为验证正合性，只需局部把短正合列分裂，按取了多少个 $Q$ 因子拆开。取足 $t$ 个的部分映到末项为恒等，其余都是固定正总次数的多项式微分复形：对称次数加外幂次数固定，微分与径向内乘的反交换子等于这个正总次数乘恒等，故正合。

对整个列扭转 $-a-1$。每个 $E_i(-a-1)$ 在次数 $0,\ldots,t-1$ 都没有上同调，故依次取连接映射得到

$$
H^0(\mathcal O(s-a-1))\simeq
\ker\big[H^t(E_t(-a-1))\to H^t(E_{t-1}(-a-1))\big].
$$

由[射影空间上同调的单项式描述](https://stacks.math.columbia.edu/tag/01XS)，右侧映射就是

$$
\operatorname{Sym}^a U\otimes\operatorname{Sym}^t W
\longrightarrow
\operatorname{Sym}^{a-1} U\otimes\operatorname{Sym}^{t-1} W\otimes G^*
$$

的双线性收缩映射，差一个非零常数。具体地，$H^t(\mathcal O(-t-1-a))$ 的 Laurent 单项式与 $a$ 次多项式相乘，取各指数全为 $-1$ 的系数，给出完美配对；线性式的乘法于是对偶于一格收缩。故 $T$ 对应一个非零的 $s-a-1$ 次多项式 $f_T$。

最后用任意 $a$ 次多项式 $P$ 乘整个扭转列，得到扭转 $-1$ 的列。连接映射的自然性说明，右侧把 $T$ 用 $P$ 收缩到 $\operatorname{Sym}^t W$，恰对应左侧把 $f_T$ 乘以 $P$。目标处是上面同一个计算取 $a=0$，此时 $H^t(E_{t-1}(-1))=0$。由于 $f_T\ne0$，乘法没有核。于是 $\rho(T)=\dim\operatorname{Sym}^a U=\binom{a+t}t$，如所要证。
