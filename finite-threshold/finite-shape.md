# 四维的一般切向行：二维投影核与尾链两步

在四维立方体的一张面上，切集可以是任意三维网格并。沿某个切向方向取端点后，底集还剩二维。本篇给出这个二维底集上的投影不等式，**不要求底集是下集，也不要求高度单调**。据此，在切向行有多个非线性输入时，仍能按 [有限链的函数 $`g_2`$](finite-chain.md) 给尾部两步报价。证明不限制有限指数 $`p\gt1`$，没有计算机辅助步骤。

这没有证明四维的全矩阵门槛等于矩形门槛。尾链两步的报价要用到末步预算；同一笔末步预算不能同时用于多条路径。最前面的一步还要与法向损失和第二堵墙配对。

## 1. 矩形的两种截长价格

设 $`N\subset(0,\infty)^2`$ 有界可测。固定另一坐标，记 $`L_j`$ 为沿第 $`j`$ 轴的截长；若被积量只含某一截长，$`\int \varphi_j(L_j)`$ 默认是对另一坐标积分。取 $`0\lt a\le b`$，令 $`r_1=a,\ r_2=b`$，
```math
P(t)=\min(1,a/t)\min(1,b/t),\qquad
\varphi_j(l)=l\int_{\max(l,r_j)}^\infty P(t)\frac{dt}{t}.
```
则
```math
\boxed{\displaystyle
 |N\cap([0,a]\times[0,b])|
 \le \int\varphi_1(L_1)+\int\varphi_2(L_2).}
\qquad (1)
```
两轴可以同时交换。正方形 $`N=(0,l)^2`$ 对任意 $`l`$ 都取等。

**证明。** 记 $`m_2=a/(2b),\ m_1=1-m_2`$。直接积分，
```math
\varphi_1(l)=
\begin{cases}
m_1 l,&0\le l\le a,\\
a-m_2 l,&a\le l\le b,\\
ab/(2l),&l\ge b,
\end{cases}
\qquad
\varphi_2(l)=
\begin{cases}
m_2 l,&0\le l\le b,\\
ab/(2l),&l\ge b .
\end{cases}
```
各斜率都至少为 $`-m_2`$，第 $`j`$ 条的斜率至多 $`m_j`$。把缺失的矩形部分加入 $`N`$，右边的增加量至多为新增面积乘 $`m_1+m_2=1`$。故只需证明已包含矩形的情形。

删去所有长度严格小于 $`a`$ 的横行。横行项减少 $`m_1`$ 乘删除面积，竖列项至多增加 $`m_2`$ 乘删除面积。再删去所有长度严格小于 $`b`$ 的竖列，竖列项减少和横行项可能增加的系数都是 $`m_2`$。两步都不减左边、不增右边。交替操作，取递减交集；由 Fubini 和支配收敛，仍包含整个矩形（按零测差异理解），右端趋于交集的价格。几乎每根非空截线长度至少是所属方向的阈值：若极限长度严格介于零与阈值之间，某个有限步骤已经会删掉它。

对最后的集合，设面积为 $`V`$，非空横行和竖列的平均长度为 $`u,v`$。则 $`u\ge a,\ v\ge b`$；两投影长分别为 $`V/u,V/v`$，所以 $`uv\le V`$。$`\varphi_j`$ 在 $`[r_j,\infty)`$ 上凸，故右边至少为
```math
V\left(\frac{\varphi_1(u)}u+\frac{\varphi_2(v)}v\right)
\ge v\varphi_1(u)+u\varphi_2(v).
```
若 $`u\ge b`$，最后一式除以 $`ab`$ 为 $`(v/u+u/v)/2\ge1`$；否则令 $`x=u/b\le1,\ y=v/b\ge1`$，所得为 $`y-xy/2+x/(2y)\ge(y+1/y)/2\ge1`$。这就证明了 (1)。

## 2. 把矩形混合成幂根

先把自系数归一成 1。置
```math
w(x,y)=\left(x^p+\lambda_1 y_1^p+\lambda_2 y_2^p\right)^{1/p},
\quad \lambda_j>0,\quad \gamma=1-1/p,\quad
h(y)=1-\partial_x w(1,y).
```
取 $`U_1,U_2`$ 独立均匀于 $`(0,1)`$，记
```math
Z=\lambda_1 U_1^p+\lambda_2 U_2^p,\quad \pi_j=\lambda_j U_j^p/Z,\qquad
S_j(l)=\mathbb E\pi_j\big[1-(1+Z l^p)^{-\gamma}\big].
```
对**任意**有界可测 $`N`$，
```math
\boxed{\displaystyle
 \int_N h(y)\,dy\ \ge\ \sum_{j=1}^2\int L_j S_j(L_j).}
\qquad (2)
```

取密度为 $`t^{\gamma-1}e^{-t}/\Gamma(\gamma)`$ 的 $`T\gt0`$，并取两个与其及彼此独立的标准指数变量 $`E_j`$。令 $`r_j=(E_j/(\lambda_j T))^{1/p}`$。先对 $`E_j`$ 后对 $`T`$ 积分可知
```math
\Pr\{y_j\le r_j,\ j=1,2\}
=(1+\lambda_1y_1^p+\lambda_2y_2^p)^{-\gamma}=1-h(y).
```
对这两个阈值用 (1)，按原始坐标编号，记 $`P(t)=\prod_j\min(1,r_j/t)`$。由于 $`\sum_j m_j=1`$，对矩形的补集得到各方向的价格
```math
m_j l-\varphi_j(l)
=l\int_0^l\mathbf1_{\{r_j<t\}}P(t)\frac{dt}{t}.
```
这里 $`m_j`$ 是该方向在短区间上的斜率，随阈值而变。

为核对平均价格，写
```math
H(s_1,s_2)=\mathbb E_U h(s_1 U_1,s_2 U_2)
=1-\mathbb E_r\prod_j\min(1,r_j/s_j).
```
在 $`s_1=s_2=t\gt0`$ 求第 $`j`$ 个偏导，右式给出 $`\mathbb E_r[\mathbf1_{\{r_j\lt t\}}P(t)]/t`$。阈值无原子，且在任何正的紧区间上差商一致有界。左式给出
```math
\mathbb E_U \pi_j\frac{d}{dt}\big[1-(1+Zt^p)^{-\gamma}\big].
```
从 0 积到 $`l`$ 即得 $`S_j(l)`$，各项非负可用 Tonelli 交换。于是 (2) 成立。

## 3. 对任意图高的三种读法

设 $`D\subset(0,\infty)^2`$ 有界可测，$`f\ge0`$ 为其上的有界可测函数。记 $`V=\int_D f`$。沿第 $`j`$ 轴，固定另一坐标，$`L=L_j`$ 为 $`D`$ 的截长，$`\ell(t)`$ 为其中 $`f\gt t`$ 的长度，$`M=M_j`$ 为这条线上 $`f`$ 的本质上确界；空线各项记零。写
```math
A_j=S_j(1),\quad G=\mathbb E\partial_xw(1,U)=1-\sum_j A_j,\quad
q_j=\mathbb E[\pi_j Z(1+Z)^{-\gamma}],\quad
\widehat q_j=A_j/\gamma.
```
由 $`(1+Z)^\gamma-1\le\gamma Z`$，$`0\le A_j\le\widehat q_j\le q_j`$。自系数未归一时，只需将 $`w,G,A_j,q_j,\widehat q_j`$ 同乘相应常数。

基本下界为
```math
\int_D w(f(y),y)\,dy
\ \ge\
 V+\sum_j\int_{y_{\widehat j}}\int_0^\infty
 (L-\ell(t))S_j\left(\frac{L-\ell(t)}t\right)\,dt\,dy_{\widehat j}.
\qquad (3)
```
事实上 $`w(f,y)-f=\int_f^\infty h(y/t)\,dt`$，因为 $`w(t,y)-t\to0`$。逐层对 $`D\cap\{f\lt t\}`$ 应用缩放后的 (2)，再用 Fubini 即得 (3)；严格与非严格截层之差在积分中为零。

### 3.1 只记每根线最高处

保留 $`t\ge M`$ 的部分。对任意 $`r\ge0`$ 有
```math
I_j(r,L):=\int_r^\infty L S_j(L/t)\,dt
=\mathbb E\pi_j L[(r^p+ZL^p)^{1/p}-r].
```
右端关于 $`r`$ 凸，在 $`r=L`$ 处的值为 $`(q_j-A_j)L^2`$，斜率为 $`-A_jL`$。于是 $`I_j(M,L)\ge q_j L^2-A_j LM`$，代入得
```math
\boxed{\displaystyle
\int_D w(f,y)\,dy-GV
\ \ge\ \sum_j\left[q_j\int L_j^2
-A_j\int_D(M_j-f)\,dy\right].}
\qquad (4)
```
特别是 $`f`$ 为常数时，没有振荡损失。

### 3.2 保留每一层的截长

记 $`h_p(v)=\gamma(1-v)[1-(1-v)^p]/v`$。则另有
```math
\int_D w(f,y)\,dy-GV
\ \ge\ \sum_j\left[q_j\int L_j^2
-\widehat q_j\int_{y_{\widehat j}}\int_0^\infty
 \ell(t)h_p\big(\ell(t)/L_j\big)\,dt\,dy_{\widehat j}\right].
\qquad (5)
```
零长乘积取零。写 $`r=1-\ell(t)/L`$。由 $`S_j`$ 关于输入的 $`p`$ 次方非减且凹，在 $`t\le L`$ 时
```math
Lr S_j(rL/t)\ge Lr^{p+1}A_j
=A_j(L-\ell(t))-\widehat q_j\ell(t)h_p(\ell(t)/L).
```
在 $`t\ge L`$ 时，$`Lr S_j(rL/t)\ge Lr^{p+1} S_j(L/t)`$；用 $`S_j(L/t)\le A_j`$，这又至少为
```math
L S_j(L/t)-A_j\ell(t)-\widehat q_j\ell(t)h_p(\ell(t)/L).
```
两式积分，用 $`I_j(L,L)=(q_j-A_j)L^2`$ 即得 (5)。它与[各维截断核](../limit-closure/capped-projection.md)不同，比较长度固定为该底线的 $`L`$，不是当前层的 $`t`$。

### 3.3 保留完整的端点分布

记 $`V_Z(t,u)=(t^p+Zu^p)^{1/p}`$，$`f^\uparrow(u)`$ 为这条线上 $`f`$ 的非减重排，$`0\lt u\lt L`$。式 (3) 的整个右边也等于
```math
\sum_j\int_{y_{\widehat j}}\mathbb E\pi_j\int_0^L
\left[V_Z(f^\uparrow(u),u)
+u\,\partial_2 V_Z(f^\uparrow(u),u)\right]du\,dy_{\widehat j}.
\qquad (6)
```
确实，$`L-\ell(t)`$ 是重排后满足 $`f^\uparrow\le t`$ 的初始区间长度。先将 $`u[1-\partial_1 V_Z(t,u)]`$ 写成从 0 到 $`u`$ 对第二变量的导数积分，导数非负。交换积分次序后，对 $`t`$ 从 $`f^\uparrow(u)`$ 积到无穷，得到方括号减 $`f^\uparrow(u)`$。因 $`\sum_j\pi_j=1`$，(3) 的 $`V`$ 恰抵消这一项。每根线的重排各自独立，**不表示**能在原集合上同时实现两种重排。

## 4. 带固定坐标的切向行

现在 $`n=4`$，固定面 $`x_k=1`$。令 $`S\subset(0,1)^3`$ 为正体积的网格并，$`V=|S|`$，$`\ell_i`$ 为过点的第 $`i`$ 向截长，$`D_i`$ 为该方向非空线的底集，$`P_i=|D_i|`$。固定 $`i\ne k`$，令 $`D=D_i,\ f=\ell_i`$，底坐标为 $`j\ne i,k`$ 的两个自由坐标。设
```math
w_i(x)=\left(\sum_h a_h x_h^p\right)^{1/p},\qquad
F_i=\mathbb E w_i(U),\quad q_{ih}=\mathbb E U_h\partial_h w_i(U)\ (h\ne i),
\quad G_i=F_i-\sum_{h\ne i}q_{ih},
```
其中 $`a_h\gt0,\ U_i=1`$，其余独立均匀。沿各条非空 $`i`$ 线，收每个正端点的 $`w_i`$ 之和，再沿底积分，称为 $`W_i`$。最远端点不低于 $`f`$，故 $`W_i\ge\int_D w_i(f,1,y)`$，坐标依次为 $`i,k,`$ 其余。

合并 $`i,k`$，记 $`w'(t,y)=w_i(t,t,y)`$，$`\theta=a_k/(a_i+a_k)`$。按第 3 节取这条合并行的 $`G',q'_j,A'_j`$。由[合并行公式](../wall-prices/projection-rebate.md)，
```math
D_j^*=q_{ij}-q'_j\ge0,\qquad
G'=G_i+2q_{ik}+\sum_j D_j^*,\qquad
\theta G'\ge2q_{ik}+\sum_j D_j^*.
```
前两式沿 $`U_k`$ 分部积分，末式对 $`U_k^2\partial_k w_i`$ 求导积分，再用 Euler 齐次公式与非对角混合偏导非正。幂平均给出
```math
w_i(f,1,y)\ge(1-\theta)w'(f,y)+\theta w'(1,y).
```
分别用 (4)，其中第二项图高恒为 1。常数项为
```math
G'V+\theta G'(P_i-V)
\ge G_i V+\left(2q_{ik}+\sum_j D_j^*\right)P_i .
```
由于 $`\int L_j^2\le P_i`$，且 $`(1-\theta)A'_j\le q_{ij}`$，于是
```math
\boxed{\displaystyle
W_i-G_i V\ \ge\
2q_{ik}P_i+
\sum_{j\ne i,k}q_{ij}\left[\int L_j^2-\int_D(M_j-f)\,dy\right].}
\qquad (7)
```
也可改用 (5) 保留各层而不取最高处。若有多个正端点，可以分别对第几高的端点函数使用 (3)，各自用其存在的底集；(7) 只需要最远端点。

## 5. 尾部两步的合计

令
```math
g_2(t)=\min_{0<s\le1}(s/t+2/s),\qquad
\Phi_2(t)=t g_2(t)=
\begin{cases}
2\sqrt{2t},&0\le t\le1/2,\\
1+2t,&1/2\le t\le1 .
\end{cases}
```
沿 $`j`$ 底线固定另一坐标，$`L=L_j,\ M=M_j`$。这条底线对应的 $`(i,j)`$ 平面内，投影到 $`i`$ 轴的长度至少为 $`M`$，即使各 $`i`$ 截线之间并不嵌套。积分得 $`P_j\ge\int M_j`$。又 $`\Phi_2`$ 的斜率至少为 2，且 $`L\Phi_2(M)\le L^2+2M`$（取 $`s=L`$）。因此逐线有
```math
\int_{D\ {\rm 的该线}}\Phi_2(f)
\le L^2+2M-2\int_{D\ {\rm 的该线}}(M-f).
```
代入 (7)，实际还可多留一份振荡项：
```math
\boxed{\displaystyle
W_i-G_i V+\sum_{j\ne i,k} 2q_{ij}P_j
\ \ge\ 2q_{ik}P_i+
\sum_{j\ne i,k}q_{ij}\left[\int_S g_2(\ell_i)\,dx+
\int_D(M_j-f)\,dy\right].}
\qquad (8)
```
写 $`d_i=W_i/V-F_i`$，舍掉最后的非负项即为
```math
d_i+\sum_{j\ne i,k}q_{ij}(2P_j/V-1)
\ \ge\ q_{ik}(2P_i/V-1)
+\sum_{j\ne i,k}q_{ij}\big[\mathrm{avg}_S g_2(\ell_i)-2\big].
```
左边的 $`2q_{ij}P_j`$ 对应配给边 $`i\to j`$ 的下一步 $`j\to k`$；若这一步有足够的流量，(7) 在该末边上已经给出其投影费。若没有，就不能凭空增加这笔预算。这里得到的是多输入行的局部尾段估计，不是任意平衡流的分解定理。

## 6. 另一种法向核：只向右数还剩多少面积

下面两节独立于前面的二维投影定理，维数任意。给定 $`1\lt p\lt\infty`$，置
```math
\omega(v)=\gamma[1-(1-v)^p],\qquad
\mathcal K(A)=\int_{[0,1]\setminus A}\omega\big(|A\cap(x,1)|\big)\,dx.
```
$`\omega`$ 非减且凹，$`\omega(0)=0`$。初始区间的价格为零；长度 $`v`$ 的末端区间价格恰是 $`(1-v)\omega(v)=v h_p(v)`$，也是该长度的最大价格。对函数 $`0\le u\le1`$，按超水平集平均定义 $`\mathcal K(u)=\int_0^1\mathcal K(\{u\gt s\})ds`$。在单位立方体上，$`\mathcal K_j`$ 表示对第 $`j`$ 向截线取此价格再对其余坐标积分。

**法向界。** 在固定面 $`x_k=1`$ 上记 $`g=\partial_k w_k`$，$`\bar g=\int g`$。对任意网格并 $`S`$，
```math
\boxed{\displaystyle
\int_S(\bar g-g)\le\sum_{j\ne k}\widehat q_{kj}\mathcal K_j(S),
\qquad \widehat q_{kj}\le q_{kj}.}
\qquad (9)
```
系数为[法向报价 §2](../wall-prices/normal-price.md)中的系数。对逐坐标上集，(9) 就是该文 §3 式 (6)，并不要求该文的一元熵条件。以下只需把一般面片变成上集的平均。

从 $`u=\mathbf1_S`$ 出发，逐轴作非减方向的相邻违序块合并（PAVA），记单轴算子为 $`T`$。使用[该算法的前缀、保序、保积分、正部收缩性质](../wall-prices/normal-price.md)：每次 $`\int(\bar g-g)u`$ 不减，先前的单调性保留。关键是每个 $`\mathcal K_j`$ 都不增。

**异轴。** 写 $`\omega(v)=\int_0^1\min(v,a)\,\mu(da)`$，其中 $`\mu(da)=-\omega''(a)\,da`$，这由 $`\omega'(1)=0`$ 得到。固定被计费的截线、点 $`x`$ 和 $`a`$，分层后的对应项为
```math
\int_{u(x)}^1\min\big(a,|\{y>x:u(y)>s\}|\big)\,ds
=\min_{u(x)\le b\le1}
\left[a(b-u(x))+\int_x^1(u(y)-b)_+\,dy\right].
```
沿层高从较小者为 $`a`$ 的部分切换到较小者为截长的部分即取等。沿另一坐标作 $`T`$，原最优参数列 $`b`$ 可换成 $`Tb`$，由保序仍可行。第一项的积分不变，第二项的积分由正部收缩不增。对 $`x,a`$ 及其余坐标积分即得。

**本轴。** 先处理二值输入。取任一最终常值块 $`I`$，长度 $`l`$，均值 $`m`$，块右侧的总质量为 $`V_+`$（合并前后相同）。原来此块内空点的总贡献至少为 $`l(1-m)\omega(V_+)`$。若 $`m\lt1`$，合并后该块贡献为
```math
l\int_m^1\omega(|\{y>\sup I: Tu(y)>s\}|)\,ds
\le l(1-m)\omega(V_+).
```
这是 Jensen 不等式，因为 $`(v-m)_+/(1-m)\le v`$。$`m=1`$ 时贡献为零。把各块相加即得二值情形。

一般输入需再证 $`u\mapsto\mathcal K(Tu)`$ 凸。因 $`Tu`$ 非减，令 $`\phi(x)=\gamma[(p+1)x^p-1]`$，有
```math
\mathcal K(Tu)=\int_0^1\phi\,Tu
=\phi(1)\int_0^1u-\int_0^1\phi'(x)\int_0^x Tu\,dt\,dx.
```
第一式是末端区间公式逐层积分。$`\int_0^x Tu`$ 是原前缀积分折线的最大凸下界：输出折线凸且在原线下方，又在各块两端与原线接触。它在每个 $`x`$ 对输入 $`u`$ 凹，因为两个凸下界的凸组合仍是组合输入的凸下界。故上式凸。将 $`u`$ 写成二值超水平集指标的平均，用 Jensen 和已证的二值情形，得到 $`\mathcal K(Tu)\le\mathcal K(u)`$。

如此逐轴合并后，最终函数的每个超水平集均为上集，逐层套用上集估计即得 (9)。对可测面片还可由网格逼近推广，因为 $`|\mathcal K(A)-\mathcal K(B)|\le(\gamma+p-1)|A\triangle B|`$。

## 7. 该核与有限链两行法相容

固定一张面 $`x_k=1`$。若法向行任意，切向行是绝对坐标的非负线性组合，且单位盒已满足边际平衡，则在 $`p\le R_n`$ 时，**这张面上的任意网格并均不能严格省钱**。这里给出一个不使用比值截断常数的证明。更一般地，只要切向行在每个切集上能按系数 $`q_{ij}`$ 给出下述首步和尾步的预算，论证相同。本节不是说换一张面后原来的法向行仍是线性行。

非负平衡流分解为简单有向环。对不经过 $`k`$ 的环，按[线性尾边估计](../high-limit/arbitrary-chain.md)每步每单位流的实费至少为 $`\int_S\ell_j/\ell_i`$，比值乘积为 1，算术几何平均即可。对经过 $`k`$ 的环写作 $`k\to1\to\cdots\to m\to k`$，这里只重排环上的坐标，其他坐标固定后再积分。(9) 和 $`\widehat q_{k1}\le q_{k1}`$ 说明，每单位流除去基价 $`(m+1)|S|`$，只须再付 $`\mathcal K_1(S)`$。若 $`m=1`$，逐线用 $`2\ge2v+(1-v)\omega(v)`$ 即可。

令 $`m\ge2`$。后 $`m-1`$ 步合计至少 $`\int_S g_{m-1}(\ell_2)`$，其中 $`g_d`$ 如[有限链 §2](finite-chain.md)。固定除 $`x=x_1`$ 和 $`x_2`$ 外的坐标，在这个平面内，沿 $`x`$ 方向的非空行所占底长为 $`L`$。初始单段行占 $`a`$，其余行占 $`b=1-a`$。第一步费用至少 $`L^2(1+b^2)`$，源自第一、第二堵墙各自压到底的第一矩。写
```math
\Phi(q)=q[m+1-g_{m-1}(Lq)],\quad \Phi(0)=0.
```
它是凸函数。按[任意切集两行法 §3](../high-limit/arbitrary-chain.md)，从两类中各随机选一行，分别记为 $`[0,r]`$ 和 $`D`$。两类比例固定时，$`\ell_2(x)/L`$ 恰是 $`a\mathbf1_{[0,r]}+b\mathbf1_D`$ 的逐点期望。新核的费用也是逐行平均，初始行价格为零。由 Jensen 只需证明
```math
\int_0^1\Phi(a\mathbf1_{[0,r]}+b\mathbf1_D)\,dx+b\mathcal K(D)
\le L(1+b^2).
\qquad (10)
```
缺少某一类时将相应权重取零即可。

固定 $`D`$ 在 $`[0,r]`$、$`[r,1]`$ 两段内的长度，把各自的部分移到该段最右端。第一项不变，第二项不减：在每段中空点总数不变，每个空点所能看到的右侧质量至多是该段及其后全部质量，右移后处处达到这个上界。于是 $`D=[y,r]\cup[1-\delta,1]`$。令 $`t=|D|=r-y+\delta`$，则 $`0\le\delta\le t\le1,\ 0\le y\le1-t`$；左端变成
```math
y\Phi(a)+(t-\delta)\Phi(1)+\delta\Phi(b)
+b\big[y\omega(t)+(1-t-y)\omega(\delta)\big].
```
固定 $`t,\delta`$，关于 $`y`$ 仿射，取 $`0`$ 或 $`1-t`$。若 $`y=0`$，固定 $`\delta`$ 再对 $`t`$ 取两端；若 $`y=1-t`$，固定 $`t`$ 再对 $`\delta`$ 取两端。因此只剩两类：两行互不重叠且第二行是末端区间；或第一行全满且第二行是末端区间。允许空行。

第一类中，初始行部分 $`r\Phi(a)\le La^2`$，由 $`m+1-g_{m-1}(La)\le La`$。末端行部分 $`t\Phi(b)+b(1-t)\omega(t)\le2Lb^2`$，因为
```math
h_p(t)\le B_m(t)=\min_{0<l\le1}\{2l/t+g_{m-1}(l)-(m+1)\}
```
可取 $`l=Lb`$，且 $`m\le n-1,\ p\le R_n`$。零权重时删掉该项。再用 $`a^2+2b^2\le1+b^2`$。

第二类恰为[任意切集 §4 的底行占满式](../high-limit/arbitrary-chain.md)，其中 $`A(y)=y\omega(1-y)\le y`$。简记左端减右端为
```math
J(b)=(1-y)\Phi(1)+y\Phi(1-b)+bA(y)-L(1+b^2).
```
两端点由单行不等式得 $`J\le0`$。若 $`\Phi(1)\lt0`$，由凸性 $`\Phi(1-b)\le0`$，保留第一项中 $`b`$ 所占的份和 $`bA(y)`$，得 $`J(b)\le 2bL-L(1+b^2)\le0`$。否则 $`\Phi'(1)\ge1`$，$`J'(0)\le0`$；又 $`\Phi''(q)`$ 在开区间上分段非增且接缝只向下跳，见所引文 §3，故 $`J'`$ 凸，最大值只需在 $`J`$ 的两端检查。$`m=2`$ 时在 $`b=1`$ 的可能向上跳跃不影响结论。于是 (10) 成立。

本节也解释了 (8) 的用处：在四维长环的**指定面**，若首步仍是线性行，后两步的合计只需给出 $`\int_S g_2(\ell_2)`$。因此在能为每条后继边配足末边预算的情况下，后两步可使用 (8)，无需逐步的线性比值界。
