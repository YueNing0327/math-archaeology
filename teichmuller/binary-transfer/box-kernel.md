# 任意维的盒投影核：随机次序与保留缺口的二元报价

**结论。** [原来的二维投影核](../finite-threshold/finite-shape.md) 对任意有限维都成立，包括三维底集。还可把每根截线的普通长度换成一个不小于它、能看见原位空隙的长度。关键是先证明一条乘积不等式：各轴只保留随机次序中到第一个盒内标签为止的部分，再数剩下多少个逐轴局部极小点。

这里二元化的是**截线统计量**，不是把原权换成保流量、在每个原坐标点上实付的二元幂根之和。[角点反例](edge-split.md) 不与下列结论冲突。本文也没有单独证明任意固定维数的全矩阵盒最优性。

## 1. 先证一个比所需更强的乘积界

取 $`d\ge1`$。$`N\subset(0,\infty)^d`$ 有界可测，$`Q=\prod_{j=1}^d Q_j`$，每个 $`Q_j`$ 是有界可测集，$`0\lt r_j=|Q_j|`$。记
```math
A_j=A_j(x_{\widehat j})=\{s:(x_{\widehat j},s)\in N\},\qquad
L_j=|A_j|,\qquad e_j=|A_j\setminus Q_j|.
```
其中 $`s`$ 放回第 $`j`$ 个坐标。于是
```math
R_j=r_j+e_j=|A_j\cup Q_j|=L_j+|Q_j\setminus A_j|
\ge\max(r_j,L_j).
```
**随机次序引理。**
```math
\boxed{\displaystyle
|N\cap Q|\ \le\ \int_N\prod_{j=1}^d\frac{r_j}{R_j}\,dx .}
\qquad (1)
```
不要求 $`N`$ 包含 $`Q`$，也不要求各 $`Q_j`$ 是区间。

**有限乘积证明。** 先取每条轴上有限多个互不相交的标签，每个标签 $`a`$ 带正质量 $`w_{ja}`$。集合 $`N`$ 是若干标签元组，$`Q_j`$ 是轴上的若干标签。所有积分均按乘积质量计。给每个标签独立抽取一个速率 $`w_{ja}`$ 的指数变量，按变量从小到大排序。任一非空标签子集中，某标签排第一的概率等于其质量除以子集总质量，这由指数密度直接积分得到。等质量时就是均匀随机排列。

每条轴上，保留排序中**排在首个 $`Q_j`$ 标签之前的标签，以及这个首个标签本身**。将 $`N`$ 限制在各轴保留标签的乘积上，得 $`N'`$。各轴首个 $`Q_j`$ 标签组成的元组服从 $`Q`$ 上归一化的乘积质量，且其每个坐标都保留。因此
```math
\Pr(N'\ne\varnothing)\ge |N\cap Q|/|Q|.
```
在 $`N'`$ 中称一个点为局部极小点，如果只改变一个坐标、仍留在 $`N'`$ 中时，不能把该坐标换成排序更靠前的标签。只要 $`N'`$ 非空，选一个各坐标名次之和最小的点即可，所以局部极小点数的期望不小于上式右端。

反过来，固定 $`x\in N`$。它被保留且为局部极小点，**等价于**每个 $`x_j`$ 在 $`A_j(x_{\widehat j})\cup Q_j`$ 内排第一。若有更早的 $`Q_j`$ 标签，则 $`x_j`$ 不会保留；若有更早的截线标签，则它同样被保留，构成一次合法的单坐标改进。逆向也直接成立。对于固定的 $`x`$，各并集是抽签前确定的，事件逐轴独立。故局部极小点数的期望为
```math
\sum_{x\in N}\prod_j\frac{w_{j x_j}}{R_j(x_{\widehat j})}
=\int_N\prod_j R_j^{-1}\,dx .
```
两边乘 $`|Q|`$ 就得到 (1)。

**通过极限。** 在包含 $`N,Q`$ 的有界盒上，用网格并 $`N_h`$ 依测度逼近 $`N`$。每条轴上的小区间再按 $`Q_j`$ 及其补集细分成可测标签，丢弃零质量标签；这样 $`Q_j`$ 始终不变。沿任一方向有
```math
\int |e_j^{N_h}-e_j^N|\,dx_{\widehat j}\le |N_h\triangle N|.
```
因 $`r_j/(r_j+e)`$ 在 $`e\ge0`$ 上有界且 Lipschitz，乘积各因子可逐个取极限，得一般情形。尤其，当 $`Q_j`$ 都是长度 1 的初始区间且 $`N`$ 包含单位立方体时，
```math
\int_N\prod_j \max(1,L_j)^{-1}\,dx\ge1 .
```
这里对很短截线的截断是引理的一部分，不能只用普通的投影体积不等式代替。

## 2. 从乘积到可分别计费的各轴之和

置
```math
P(t)=\prod_{j=1}^d\min(1,r_j/t),\qquad
B_j(l)=\int_{\max(l,r_j)}^\infty P(t)\frac{dt}{t},\qquad m_j=B_j(0).
```
直接对 $`P`$ 分段求导再积分，$`\sum_j B_j(t)=P(t)`$，特别地 $`\sum_j m_j=1`$。以下 $`\int_{x_{\widehat j}}`$ 对该轴以外的底变量积分。

**任意维盒核。**
```math
\boxed{\displaystyle
|N\cap Q|
\le\int_N\prod_j\frac{r_j}{R_j}
\le\sum_j\int_{x_{\widehat j}} L_j B_j(R_j)
\le\sum_j\int_{x_{\widehat j}} L_j B_j(L_j).}
\qquad (2)
```
这恢复了二维公式中的 $`\varphi_j(l)=l B_j(l)`$。若 $`Q_j=(0,r_j)`$、$`N=(0,l)^d`$，三处不等号都取等，$`l\gt0`$ 任意。

只需逐点证明中间一步。选 $`T\ge\min_j r_j`$ 使
```math
\prod_j\max(T,r_j)=\prod_j R_j,
\qquad v_j=\max(T,r_j).
```
因 $`R_j\ge r_j`$，总能如此选取。$`z\mapsto B_j(e^z)`$ 在 $`z\ge\log r_j`$ 上凸，其导数为 $`-P(e^z)`$（左端取右导）。故
```math
B_j(R_j)\ge B_j(v_j)-P(v_j)\log(R_j/v_j)
\ge B_j(T)-P(T)\log(R_j/v_j).
```
若 $`v_j\gt T`$，第二步使用 $`v_j=r_j\le R_j`$ 及 $`P(v_j)\le P(T)`$；否则两表达式相同。求和时对数消失，剩下 $`P(T)=\prod_j r_j/R_j`$。在 $`N`$ 上积分即得 (2)。

## 3. 混合阈值时的有效长度

以下取 $`Q_j=(0,r_j)`$。给有界可测截线 $`A\subset(0,\infty)`$、$`0\lt u\lt1`$，定义 $`\Lambda_u(A)`$ 为方程
```math
\boxed{\quad (1-u)\Lambda=|A\cap(u\Lambda,\infty)|,\qquad
\text{即}\quad \Lambda=|A|+|(0,u\Lambda)\setminus A| \quad}
\qquad (3)
```
的唯一非负解。左式的左边严格递增，右边连续非增，所以定义良好，包括空线取零。有
```math
|A|\le\Lambda_u(A)\le\min\big\{|A|/(1-u),\ \mathop{\mathrm{ess\,sup}} A\big\},
\qquad \Lambda_u(sA)=s\Lambda_u(A)\quad(s>0)
```
（空线的上端按零计）。截线为 $`(a,b)`$ 时，$`\Lambda_u=\min((b-a)/(1-u),b)`$，所以初始区间保持原长，右移后的同长区间一般得到更大的长度。任意截线的 $`\Lambda_u`$ 随 $`u`$ 非减，这从 (3) 的第二式及唯一交点可见。可测性也可直接由
```math
t<\Lambda_u(A)\ \Longleftrightarrow\ (1-u)t<|A\cap(ut,\infty)|
```
看出。

固定 $`1\lt p\lt\infty,\ \gamma=1-1/p,\ \lambda_j\gt0`$，自系数归一成 1，写
```math
w(x,y)=\left(x^p+\sum_j\lambda_j y_j^p\right)^{1/p},\qquad
h(y)=1-\partial_x w(1,y)=1-\left(1+\sum_j\lambda_j y_j^p\right)^{-\gamma}.
```
令 $`U_j`$ 独立均匀于 $`(0,1)`$，
```math
Z=\sum_j\lambda_j U_j^p,\qquad
\pi_j=\lambda_j U_j^p/Z,\qquad H_Z(t)=1-(1+Zt^p)^{-\gamma}.
```
**保留缺口的幂核。** 对任意有界可测 $`N`$，
```math
\boxed{\displaystyle
\int_N h(y)\,dy\ \ge\
\sum_j\int_{y_{\widehat j}} |A_j|\,
 \mathbb E_U\!\left[\pi_j H_Z\big(\Lambda_{U_j}(A_j)\big)\right]dy_{\widehat j}.}
\qquad (4)
```
注意计算 $`Z,\pi_j,\Lambda_{U_j}`$ 时要用**同一个** $`U_j`$。把 $`\Lambda_{U_j}(A_j)`$ 放小成 $`|A_j|`$，就是[二维幂核式 (2)](../finite-threshold/finite-shape.md) 的全维版本。

**证明。** 取 $`T`$ 的密度为 $`s^{\gamma-1}e^{-s}/\Gamma(\gamma)`$，取彼此独立且独立于 $`T`$ 的标准指数变量 $`E_j`$，置 $`r_j=(E_j/(\lambda_j T))^{1/p}`$。于是 $`\Pr(y\in Q)=1-h(y)`$。用 (2) 的中间上界估计 $`|N\cap Q|`$，从 $`|N|=\sum_j m_j\int |A_j|`$ 中减去。对第 $`j`$ 轴的一条截线 $`A`$，除去因子 $`|A|`$ 后，得到的补集价格是
```math
\mathbb E_r\,[m_j-B_j(r_j+e_A(r_j))]
=\int_0^\infty
\mathbb E_r\!\left[
 P(t)\mathbf1_{\{r_j<t<r_j+e_A(r_j)\}}
\right]\frac{dt}{t},
\quad e_A(r)=|A\cap(r,\infty)|.
\qquad (5)
```
固定 $`T=s`$，在 $`r_j\lt t`$ 内作代换 $`r_j=tu`$。密度乘 $`P(t)`$ 中第 $`j`$ 个因子 $`r_j/t`$ 变成
```math
s p\lambda_j t^p u^p e^{-s\lambda_j t^p u^p}\,du .
```
对其余方向，$`\mathbb E[\min(1,r_i/t)\mid T=s]=\int_0^1 e^{-s\lambda_i t^p v^p}\,dv`$。于是各均匀变量合成 $`U`$，且 $`t\lt r_j+e_A(r_j)`$ 恰为 $`t\lt\Lambda_{U_j}(A)`$。再由 $`\mathbb E[T e^{-Tz}]=\gamma(1+z)^{-1-\gamma}`$，(5) 等于
```math
\mathbb E_U\int_0^{\Lambda_{U_j}(A)}
\gamma p\lambda_j U_j^p t^{p-1}(1+Zt^p)^{-1-\gamma}\,dt
=\mathbb E_U\pi_j H_Z(\Lambda_{U_j}(A)).
```
各积分非负，可用 Tonelli 交换。代回即得 (4)。

## 4. 端点图与尾链两步

取有界可测底集 $`D\subset(0,\infty)^d`$，有界图高 $`f\ge0`$。沿第 $`j`$ 轴固定其余底坐标，令
```math
A_j(t)=\{y_j:y\in D,\ f(y)<t\}.
```
由 $`w(f,y)-f=\int_f^\infty h(y/t)\,dt`$，逐层对缩放后的集合用 (4)，得到
```math
\boxed{\displaystyle
\int_D w(f,y)\,dy\ge \int_D f\,dy+
\sum_j\int_{y_{\widehat j}}\int_0^\infty
 |A_j(t)|\,\mathbb E_U\left[\pi_j H_Z\left(
\frac{\Lambda_{U_j}(A_j(t))}{t}\right)\right]dt\,dy_{\widehat j}.}
\qquad (6)
```
这只是下界，不是以原坐标 $`y_j`$ 为输入的二元行成本。若一条截线上有多个正端点，可分别对第几高端点的图使用 (6)，各用其存在的底集。自系数不是 1 时，先把各系数除以自系数，最后将整个估计乘回自系数的 $`1/p`$ 次幂。

舍掉缺口，把 (6) 中 $`\Lambda_{U_j}(A_j(t))`$ 换回 $`|A_j(t)|`$，便得到[图高分层式 (3)](../finite-threshold/finite-shape.md) 的任意维版本。那里 §§3–5 余下的推导只用逐线估计、积分和合并一对坐标，不再用底维是 2。因此式 (4)–(8) 也都能在任意有限底维成立。例如在固定面 $`x_k=1`$ 上，对切向行 $`i`$，记 $`W_i`$ 为正端点实费，$`G_i`$ 为归一化盒上自身导数均值，$`q_{ij}`$ 为该行边际流量；$`S`$ 为面上网格并，$`P_j`$ 为沿 $`j`$ 轴非空截线的底集体积。则舍掉非负的振荡项后，
```math
W_i-G_i |S|+\sum_{j\ne i,k}2 q_{ij}P_j
\ \ge\ 2 q_{ik}P_i+
\sum_{j\ne i,k} q_{ij}\int_S g_2(\ell_i),
\qquad
g_2(v)=\inf_{0<s\le1}\left(\frac{s}{v}+\frac2s\right).
```
这笔尾链报价仍需配足实际末边流量，并不授权重复使用同一末边预算。
