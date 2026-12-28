# 一侧投影上的第二个方程，最早能在几次出现？

[任意满截面的消去权](nonsplit.md) · [首个非零矩](moment.md) · [两端的维数预算](budget.md) · [研究入口](README.md)

一条消去关系未必告诉我们某侧投影落在哪个曲面上。它却限制了**第二个不由第一个生成的方程**能有多低的次数。关键是：如果两个方程互素，就把它们一起放回原乘积；如果不互素，就把公共因子乘进消去关系再做。

## 1　最低次方程控制一整段插值秩

在复数上，设 $n,m\ge1$，$D=\{([x_i],[y_i])\}$ 是 $\mathbf P^n\times\mathbf P^m$ 中一组双线性方程的有限公共零集的非空子集。取齐次代表，设有一条关系

$$
\sum_{i\in D} c_i\, x_i^{\otimes a}\otimes y_i^{\otimes b}=0,
\qquad a,b\ge0,\qquad c_i\ne0 .
$$

这里用 $i\in D$ 简记对点求和。零次张量幂取 1。等价地，任何双次数 $(a,b)$ 的式子在这些点上的取值，按 $c_i$ 加权求和都为零。[最后一刀](nonsplit.md)给出这种关系，其中 $n=b+2,\ m=a+2$。本篇不要求关系最短，也不要求原方程的交约化。

先看 $y$ 侧，**只要求 $m=a+2$**。记 $Y$ 为 $D$ 的右投影，$I_Y$ 为它的齐次消失理想，$H_y(j)$ 为 $j$ 次齐次式在 $Y$ 上的取值秩。下文的消失式都取齐次的。取 $I_Y$ 中一个最低次非零式 $f$，记 $d=\deg f$。置 $B_m(j)=\binom{m+j}m$（$j<0$ 时取零）。

**第二方程界。** 若 $g\in I_Y$ 不是 $f$ 的倍数，则 $d+\deg g\ge b+3$。因此

$$
\boxed{\qquad H_y(j)=B_m(j)-B_m(j-d)
\quad\text{当 }0\le j\le b+2-d .\qquad} \tag{1}
$$

确实，这一段的消失式恰好是 $f$ 乘任意 $j-d$ 次式。另有 $0\le j<d$ 时无条件 $H_y(j)=B_m(j)$；若 $2d>b+2$，不能由 (1) 推断最低次方程唯一。

交换两侧，当 $n=b+2$ 时，左投影的最低次方程与任何非其倍数的消失式，次数和至少为 $a+3$。相应地，若左侧最低次为 $d_x$，则 $H_x(j)=B_n(j)-B_n(j-d_x)$ 对 $0\le j\le a+2-d_x$ 成立。

## 2　为什么低次完全交会迫使全插值？

下面把余维二暂时换成任意余维 $k\ge1$，设 $m=a+k$。若 $Y$ 落在 $\mathbf P^m$ 中由 $k$ 个齐次式切出的**余维恰为 $k$** 的完全交上，记各式次数为 $d_1,\ldots,d_k$。断言

$$
\sum_{\nu=1}^k d_\nu \ \ge\ b+k+1 . \tag{2}
$$

反设总次数不超过 $b+k$。把这 $k$ 个右侧方程拉回 $P=\mathbf P^n\times\mathbf P^m$，交集维数为 $n+a$。再从原双线性方程中依次取 $n+a$ 个线性组合，使总交为有限概形 $W$，它包含 $D$。每步对当前每个正维不可约分量，原方程不可能全在其上消失，因为原公共零集有限。所以只需避开有限个真线性子空间，就能使正维部分的维数逐步下降。

**不需要 $W$ 横截。** 在 $W$ 的每个点，光滑乘积的局部环中有 $n+m$ 个方程切出零维商，故为[正则序列](https://stacks.math.columbia.edu/tag/02JN)；在 $W$ 外至少一个方程局部可逆。因此这些方程的[层 Koszul 复形](https://stacks.math.columbia.edu/tag/062D)分解 $\mathcal O_W$。这里说的是乘积上的局部正则性，不是说双齐次多项式在整个多项式环里构成正则序列。

用 $\mathcal O_P(a,b)$ 扭转。第 $i$ 项 $E_i$ 是下面这些线丛的直和，每个选法算一次：

$$
\mathcal O_P\left(a-j,\ b-j-\sum_{\nu\in J}d_\nu\right),
\qquad i=j+|J|,\quad 0\le j\le n+a,\quad J\subseteq\{1,\ldots,k\}.
$$

这里 $j$ 记选了几个双线性方程，$J$ 记选了哪些右侧方程。由[射影空间线丛上同调](https://stacks.math.columbia.edu/tag/01XS)和 [Künneth 公式](https://stacks.math.columbia.edu/tag/0BEC)，对每个 $i\ge1$ 都有 $H^i(P,E_i)=0$：

- 左侧若贡献最高次 $n>0$，必须 $j\ge n+a+1$，但总共只有 $n+a$ 个双线性方程。
- 因而只须考虑右侧贡献最高次 $m$、左侧贡献零次。这要求 $i=m$ 且 $j\le a$。由 $m=a+k=j+|J|$，只能 $j=a$ 且全部右侧方程都选上。此时右扭转次数至少为 $b-a-(b+k)=-m$，还没降到能出现最高次上同调的 $-m-1$。

于是 $H^0(P,\mathcal O_P(a,b))\to H^0(W,\mathcal O_W(a,b))$ 满射。具体说，记 $\mathcal B_i$ 为 $E_i\to E_{i-1}$ 的像层，从短正合列 $0\to\mathcal B_{i+1}\to E_i\to\mathcal B_i\to0$ 得到

$$
H^1(\mathcal B_1)\hookrightarrow H^2(\mathcal B_2)\hookrightarrow\cdots
\hookrightarrow H^{n+m}(\mathcal B_{n+m})=H^{n+m}(E_{n+m})=0 .
$$

有限概形是仿射的，故从 $W$ 再限制到它的约化子集 $D$ 仍满射。也就是说，双次数 $(a,b)$ 的式子能在 $D$ 上逐点任意插值，与开头的非零关系矛盾。(2) 得证。

## 3　公因子不必设法避开

回到 $m=a+2$。反设有 $g\in I_Y$ 非 $f$ 的倍数，$t=\deg g$，且 $d+t\le b+2$。取 $h=\gcd(f,g)$，$e=\deg h$。因 $e<d$，由 $f$ 的最低次性知 $h$ 不在 $Y$ 上恒为零。并且 $d,t\ge e+1$，故 $b-e\ge0$。

保留 $h(y_i)\ne0$ 的点，得到非空子集 $D'$。将 $h$ 乘进测试式，便有

$$
\sum_{i\in D'} c_i h(y_i)\,x_i^{\otimes a}\otimes y_i^{\otimes(b-e)}=0 .
$$

这些点的右投影同时落在 $f/h$ 和 $g/h$ 的零集里。两式互素，故公共零集没有余维一分量，确实切出余维二的完全交。可它们的次数和为

$$
d+t-2e\le b+2-2e\le (b-e)+2 ,
$$

违反了对 $D'$ 使用的 (2)。这就证明了第二方程界及 (1)。当 $h$ 是常数时，同一论证直接适用。

这里减掉公因子的好处是：两条几何方程的总次数降了 $2e$，而消去关系只损失 $e$ 次。既不用假定最低次式不可约，也不用另算被删掉了多少点。
