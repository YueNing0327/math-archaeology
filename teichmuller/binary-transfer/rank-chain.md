# 保留位置的投影与真实截线的角度损失

在多变量幂根中，一条切向行的各个输入不一定能拆成二元幂根。这里换一种拆法：**只拆整张面上积分后的下界**，每个方向得到一项投影费和一项只涉及两根坐标轴的角度费。角度费使用原切集，既不假设各截线贴底，也不把不同方向的高度各自作独立重排。

下面的投影与端点定理适用于任意有限维、任意 $`1\lt p\lt\infty`$。它们是支付有限链所需的局部估计，本身不推出一般矩阵的临界指数。

## 1. 价格和单行的记号

在正象限写
```math
w(x,y)=\left(a_0x^p+\sum_{j=1}^d a_j y_j^p\right)^{1/p},
\qquad \gamma=1-1/p .
```
先假设各系数严格为正。$`U`$ 在单位 $`d`$ 维立方体上均匀。记
```math
F=\mathbb E w(1,U),\quad G=\mathbb E\partial_xw(1,U),\quad
q_j=\mathbb E U_j\partial_jw(1,U),\quad
\widehat q_j=\mathbb E\!\left[a_jU_j^p\int_0^1
\frac{a_0\,dv}{(a_0+v\sum_h a_hU_h^p)^{1+\gamma}}\right].
```
有 $`F=G+\sum_jq_j`$，$`0\le\widehat q_j\le q_j`$；后一比较见[法向报价 §2](../wall-prices/normal-price.md)。

对有界底集 $`D\subset\mathbb R_+^d`$，过底点的第 $`j`$ 向截长记作 $`L_j`$。定义
```math
\mathcal B_j(D)=\int_D(y_j+L_j/2)\,dy .
```
在一根截线 $`H`$ 上，$`L=|H|`$，价格为
```math
B(H)=\int_H y\,dy+\frac{L^2}2
=L^2+\int_H (y-|H\cap[0,y]|)\,dy .
\qquad (1)
```
后一项就是位移带来的余量。若 $`H\subset[0,t]`$，则 $`B(H)\le tL`$，因为固定长度时向右推至末端使一阶矩最大。随着右端增长到 $`t`$，若该点在截线上，价格的增长率为 $`t+|H\cap[0,t]|\le2t`$。空线价格为零。

取 $`\omega(v)=\gamma[1-(1-v)^p]`$。在长度 $`t`$ 的区间上，对 $`A\subset[0,t]`$ 定义
```math
K^t(A)=\int_{[0,t]\setminus A}\omega\left(\frac{|A\cap(y,t]|}{t}\right)dy.
```
这是[有向核](../finite-threshold/finite-shape.md)的等比例缩放。若 $`S\subset\mathbb R_+\times D`$，固定 $`x,y_{\widehat j}`$，令 $`A_x=\{y_j:(x,y)\in S\}`$；该记号暂省略其余底坐标。记
```math
\mathcal T_j(S)=
\int dy_{\widehat j}\int_0^\infty K^x(A_x\cap[0,x])\,dx .
\qquad (2)
```
注意截断的是 $`y_j\le x`$，分母为 $`x`$，不是底线长度 $`L_j`$。这使得在按最大坐标分面的计算里，本方向的侧面不会再产生角度费。

## 2. 加强的常高度投影

对任意可测 $`D\subset[0,1]^d`$，
```math
\boxed{\displaystyle
\int_D w(1,y)\,dy\ \ge\ G|D|+\sum_{j=1}^d q_j\mathcal B_j(D).}
\qquad (3)
```
在贴底区间上 (1) 退化为原来的截长平方价格。对任意有空隙的截线，(3) 还多保留了该线的位移。

**证明。** 对 $`d`$ 归纳，$`d=0`$ 显然。写 $`D_t=D\cap[0,t]^d`$，在 $`0\lt t\le1`$ 上用
```math
F(t)=\mathbb E w(1,tU),\qquad
q_j(t)=\mathbb E\, tU_j\partial_j w(1,tU),\qquad
G(t)=F(t)-\sum_jq_j(t).
```
考虑
```math
\mathcal E(t)=\int_{D_t} w(1,y)\,dy-G(t)|D_t|-
\sum_j\frac{q_j(t)}t\,\mathcal B_j(D_t).
```
在任意正的紧区间上它绝对连续。先看固定区域、只微分系数的部分。由 $`F'(t)=\sum_j q_j(t)/t`$，得到
```math
\sum_j\big(q_j'(t)-q_j(t)/t\big)
\big[|D_t|-\mathcal B_j(D_t)/t\big]\ge0 .
```
第二因子由 (1) 非负；第一因子非负是因为 $`\partial_j w(1,tU)`$ 随 $`t`$ 非减，可直接从
$`a_j U_j^{p-1}(a_0t^{-p}+\sum_h a_hU_h^p)^{-\gamma}`$ 看出。

再看 $`y_k=t`$ 面上区域扩大的部分。把该面缩回单位尺度，本步的函数为 $`v(z,u)=w(z,tu)`$，其单位盒参数恰为 $`F(t),G(t),q_j(t)`$，暂略去 $`(t)`$。记底截片为 $`D_0\subset[0,1]^{d-1}`$。自己的第 $`k`$ 向 $`\mathcal B_k`$ 导数至多索取每点 $`2q_k`$；其余 $`\mathcal B_j`$ 按相同定义在截片上结算。需证
```math
\int_{D_0} v(1,1,u)\,du
\ge (G+2q_k)|D_0|+\sum_{j\ne k}q_j\mathcal B_j(D_0).
\qquad (4)
```
这里及下文坐标顺序写成自身、固定的 $`k`$、其余。合并前两个坐标，取 $`v^*(z,u)=v(z,z,u)`$。带星号表示其单位盒参数；有
```math
F^*=F+q_k,\qquad d_j=q_j-q_j^*\ge0,\qquad
G^*=G+2q_k+\sum_{j\ne k}d_j .
\qquad (5)
```
首式对 $`U_k\mapsto U_k v(1,U)`$ 求导积分，第二式由 $`\partial_jv`$ 对 $`U_k`$ 非增，末式由齐次性。对 $`v^*`$ 用低维 (3)，再用 $`\mathcal B_j(D_0)\le|D_0|`$，得到 (4)。故 $`\mathcal E'(t)\ge0`$ 几乎处处。由 $`\mathcal E(0+)=0`$ 积到 1 即得 (3)。

这里分面微分可先对网格并做：每个外层底点在其最大坐标到达时加入，随后用 (1) 的前缀导数。再由有界盒内的测度逼近推广；一阶矩连续，截长平方的积分亦连续，因为截长有统一上界且截长的 $`L^1`$ 差不超过对称差的体积。

## 3. 虚底集上的真实切集

对有界可测 $`D`$ 及有界可测 $`S\subset\mathbb R_+\times D`$，置
```math
P_w(S,D)=\int_D w(0,y)\,dy+\int_S\partial_xw(x,y)\,dx\,dy .
```
不要求 $`D`$ 中每条线在 $`S`$ 里都有点。则
```math
\boxed{\displaystyle
P_w(S,D)\ \ge\ G|S|+\sum_j
\big[q_j\mathcal B_j(D)-\widehat q_j\mathcal T_j(S)\big].}
\qquad (6)
```
例如取 $`D`$ 为真实非空投影，$`M(y)`$ 为最远正端点，仅收这一个端点也足够支付 $`P_w`$，因为 $`\partial_xw\ge0`$。但是在证明 (6) 时直接保留真实切集，不用其下图替代。

**证明。** 仍对 $`d`$ 归纳，$`d=0`$ 时只有体积项。取 $`D_t=D\cap[0,t]^d`$，$`S_t=S\cap[0,t]^{d+1}`$，对 (6) 左减右关于 $`t`$ 求导。即使 $`S_t`$ 暂时未进入某根底线，仍预置这一根的 $`w(0,y)`$ 和投影费。在共同因子 $`t^d`$ 除去后，有以下两类面。

**法向 $`x=t`$。** 令 $`A=\{u:(t,tu)\in S\}`$，$`g(u)=\partial_xw(1,u)`$。本面需要
```math
\int_A(G-g)\le\sum_j\widehat q_j\mathcal K_j(A),
```
其中 $`\mathcal K_j`$ 为在单位面上逐线积分 $`K^1`$。这正是[任意切集的法向核定理 §6](../finite-threshold/finite-shape.md)。在 (2) 中本面增长的上限为 $`x=t`$，因此恰好给出这些价格。

**侧面 $`y_k=t`$。** 缩回单位尺度，记截片为 $`S_0\subset[0,1]\times D_0`$。本方向的 $`\mathcal T_k`$ 不生新项，因为 $`x\lt t`$ 的各层只看 $`y_k\le x`$。第 $`k`$ 向 $`\mathcal B_k`$ 导数至多为 $`2|D_0|`$，其余方向在截片上照常计。令 $`w^*(z,u)=w(z,z,u)`$，$`\theta=a_k/(a_0+a_k)`$。除 (5) 外，还用到
```math
\theta G^*\ge 2q_k+\sum_{j\ne k}d_j,\qquad
(1-\theta)\widehat q_j^*\le\widehat q_j .
\qquad (7)
```
第一式等价于 $`(1-\theta)G^*\le G`$，而左侧是 $`\mathbb E_u\partial_xw(1,1,u)`$，由对 $`U_k`$ 非增成立。第二式直接比较积分定义的分母：
$`a_0+a_k+v\sum_{j\ne k}a_jU_j^p\ge a_0+v\sum_j a_jU_j^p`$。

在任意一根截线 $`I\subset[0,1]`$ 上，按补集写
```math
\begin{aligned}
w(0,1,u)+\int_I\partial_x w(x,1,u)\,dx
&=w(1,1,u)-\int_{[0,1]\setminus I}\partial_x w(x,1,u)\,dx\\
&\ge (1-\theta)\left[w^*(0,u)+\int_I\partial_z w^*(x,u)\,dx\right]
+\theta w^*(1,u).
\end{aligned}
\qquad (8)
```
这是因为 $`x\le1`$ 时 $`\partial_x w(x,1,u)\le (1-\theta)\partial_z w^*(x,u)`$。直接对占据部分使用这个导数比较会把方向弄反；用补集就没有这个问题。

由低维 (6) 处理方括号，另由加强的 (3) 处理 $`w^*(1,u)`$。结合 (7)，侧面收入不低于
```math
G^*|S_0|+\theta G^*(|D_0|-|S_0|)
+\sum_{j\ne k}\big[q_j^*\mathcal B_j(D_0)-\widehat q_j\mathcal T_j(S_0)\big].
```
代入 (5)、(7) 及 $`\mathcal B_j(D_0)\le |D_0|`$，这至少是
```math
G|S_0|+2q_k|D_0|+
\sum_{j\ne k}\big[q_j\mathcal B_j(D_0)-\widehat q_j\mathcal T_j(S_0)\big],
```
正是所需。所有分面导数非负，从零积到覆盖整个区域就证明了 (6)。

分面法在此可直接用 Fubini：对 (2) 的积分先固定 $`x,y_{\widehat j}`$，当 $`t\ge\max(x,\|y_{\widehat j}\|_\infty)`$ 才整项进入，此后内层再不改变。其余项同 (3)。也可先取网格并再作测度逼近；$`|K^t(A)-K^t(B)|\le(\gamma+p-1)|A\triangle B|`$ 与尺度无关。

## 4. 固定另一坐标及独立的第二堵墙

在实际的单位面上令 $`x_k=1`$，切向行的单价记成 $`w(x,x_k,y)`$，$`x`$ 是收费方向，$`y`$ 是其余自由坐标。单位盒的 $`G,q_k,q_j,\widehat q_j`$ 仍由固定自身坐标 $`x=1`$、其余坐标独立均匀读出。对 $`S\subset[0,1]\times D`$，第 3 节的侧面证明未经任何改变就给出
```math
\int_D w(0,1,y)\,dy+\int_S\partial_x w(x,1,y)
\ \ge\ G|S|+2q_k|D|
+\sum_j\big[q_j\mathcal B_j(D)-\widehat q_j\mathcal T_j(S)\big].
\qquad (9)
```
求和只遍历自由的 $`y_j`$。

现取 $`S`$ 为网格并，$`D`$ 为非空底集，$`E`$ 为不是单个初始区间的非空截线的底集。以 $`W`$ 表示所有正端点总费；零端不计。则
```math
\boxed{\displaystyle
W\ge G|S|+2q_k(|D|+|E|)+
\sum_j\big[q_j(\mathcal B_j(D)+\mathcal B_j(E))-\widehat q_j\mathcal T_j(S)\big].}
\qquad (10)
```
事实上，(9) 只要每条线的最远正端点就能付清。每条坏线另有至少一个正左端点，保留其完整价格 $`w(a,1,y)`$。先把这个价格放宽到 $`w(0,1,y)`$，在 (9) 中取空切集和虚底集 $`E`$，就恰好得到 (10) 中的第二份投影与固定坐标费。若要保留更多信息，设截线有 $`N`$ 个正端点，所有正左端的集合为 $`J`$，则其精确收入为
```math
\int_I\partial_x w(x,1,y)\,dx+N w(0,1,y)
+2\sum_{a\in J}[w(a,1,y)-w(0,1,y)].
```
所以 (10) 还可另加最后的非负和，以及超过所用端点数的零高度价格。这里不能把同一个左端点的完整费用和第二份投影重复使用。

以上给出的是输入间的**积分下界**，没有把多变量幂根写成若干二元函数的恒等和。(6)、(9)、(10) 可按系数极限推广到非负系数，只要整行非零：边际用端面均值减去面均值，导数按几乎处处极限与统一上界处理；自身系数趋零时 $`0\le\gamma\sum_j\widehat q_j=a_0^{1/p}-G\to0`$。

## 5. 靠近左端的占据点可以再打折

前面的定理中还可把每个 $`K`$ 换成以下更小的核。写
```math
\omega(v)=\int_0^1\min(v,s)\,\mu(ds),\quad
\mu(ds)=\gamma p(p-1)(1-s)^{p-2}\,ds,\quad
c_s(y)=\min(1,s/(1-y)).
```
端点取左极限。在单位区间上定义
```math
K_*^1(A)=\int_{[0,1]\setminus A}\int_0^1
\min\!\left(s,\int_{A\cap(u,1)}c_s(y)\,dy\right)\mu(ds)\,du,
\qquad K_*^t(A)=tK_*^1(A/t).
\qquad (11)
```
显然 $`K_*^t\le K^t`$。若 $`A`$ 是末端区间，两个核相等：当 $`u\notin A`$，每个 $`y\in A`$ 都有 $`c_s(y)\ge\min(1,s/|A|)`$，故截断后仍为 $`\min(s,|A|)`$。因此上集上的法向估计不变。要把这个改进带到任意切集，只须检查[原有向核 §6](../finite-threshold/finite-shape.md)的逐轴 PAVA 论证。以下在单位尺度，先固定 $`s`$。把集合价格延拓到函数 $`0\le f\le1`$ 的方式仍是对超水平集逐层积分。

**异轴收缩。** 对固定空点 $`u`$，分层后的价格为
```math
\min_{f(u)\le b\le1}
\left[s(b-f(u))+\int_u^1 c_s(y)(f(y)-b)_+\,dy\right].
```
这是因为层集加权长度单调，取切换到小于 $`s`$ 的高度即可。沿另一轴将最优参数也作非减 PAVA，保序保证仍可行，保积分与正部收缩使总价不增。权 $`c_s(y)`$ 和这根正在合并的轴无关。

**本轴收缩，二值输入。** 取任一合并完成的块，记长为 $`l`$、均值为 $`m`$。右边各块按顺序记为 $`[a_i,b_i]`$、长 $`l_i`$、均值 $`p_i`$，置 $`p_0=m`$。后续块可能为空。合并后本块的贡献为
```math
l\sum_{i\ge1}(p_i-p_{i-1})\min(s,1-a_i).
```
若 $`m=1`$ 此式为零。否则置 $`z_i=(p_i-m)/(1-m)`$，则 $`0=z_0\le z_1\le\cdots\le1`$，且 $`z_i\le p_i`$。由 $`c_s`$ 非减，
```math
\begin{aligned}
\sum_{i\ge1}(z_i-z_{i-1})\min(s,1-a_i)
&\le \sum_{i\ge1}(z_i-z_{i-1})\sum_{h\ge i}l_h c_s(a_h)\\
&=\sum_{h\ge1}z_h l_h c_s(a_h)
\le\sum_{h\ge1}p_h l_h c_s(a_h).
\end{aligned}
```
左边也至多为 $`s`$。而本块的每个原空点在原来的后续块上都至少能看到最后一式的加权质量。乘以原空点总长 $`l(1-m)`$，可知合并后不比合并前贵。

**本轴一般输入。** 先对 $`s`$ 按 $`\mu`$ 积分。非减 PAVA 算子记作 $`T`$，则 $`Tf`$ 的层集均为末端区间，故 $`K_*^1(Tf)=K^1(Tf)`$。右端对 $`f`$ 凸：写 $`\phi(y)=\gamma[(p+1)y^p-1]`$，它等于
```math
\int_0^1\phi(y)Tf(y)\,dy
=\phi(1)\int_0^1 f-\int_0^1\phi'(y)\int_0^y Tf(z)\,dz\,dy.
```
其中各点的合并后前缀积分是原前缀折线最大凸下界在该点的值，因而对输入凹。用 Jensen 将 $`f`$ 拆成原二值层的平均，再用刚证的二值收缩即可。于是所有方向上的 $`K_*^1`$ 费用都不随任一轴的非减 PAVA 而增加，法向定理成立，(6)、(9)、(10) 随之保留。一般可测情形的逼近仍用同一 Lipschitz 界。

**一个按占据点计费的上界。** 在 (11) 中舍去外层 $`\min`$ 的封顶，交换积分可得
```math
K_*^t(A)\le \int_A |[0,y]\setminus A|\,
\frac{\omega(1-y/t)}{t-y}\,dy,\qquad
\frac{\omega(1-y/t)}{t-y}
\le\gamma\min\left(\frac pt,\frac1{t-y}\right).
```
对一定位于空点右边的占据点，原核粗估给出的系数是 $`(p-1)/t`$。改进后，当 $`t`$ 远大于 $`y`$，系数趋近于 $`\gamma/t`$ 的量级，而末端区间的总价完全不变。

## 6. 四维：所有经过法向的简单环

本节另走一条更短的路。保留第 4 节第二堵墙的收费，第一堵墙改用[高度分层界 (5)](../finite-threshold/finite-shape.md)；因此**不用**第 5 节的强化核。固定四维单位立方体的一张面 $`x_k=1`$，$`1\lt p\le R_4`$，各方向的单位盒边际流量已平衡。令 $`S`$ 是这张面上的任意网格并，$`V=|S|`$，$`\ell_i`$ 是过点的第 $`i`$ 向真实截长。以下结论是：任意切向多元行都能按其出边分别报价，而**每条经过 $`k`$ 的简单环，这些报价之和都足够支付原盒费用和法向损失**。不经过 $`k`$ 的环须另行结算。

### 6.1 一次性按边分配，不重复收费

先固定切向行 $`i`$，用 $`x`$ 指 $`x_i`$，$`j`$ 遍历另外两个自由坐标。正截线的底集仍是 $`D`$，非初始单区间的底集是 $`E`$。写
```math
f(y)=|\{x:(x,y)\in S\}|,\qquad
M_j(B)=\int_B L_j^B\,dy,
```
其中 $`L_j^B`$ 是 $`B`$ 的第 $`j`$ 向截长；$`M_j(B)`$ 是截长平方的底积分，不含 (1) 的位移项。固定 $`y_{\widehat j}`$，记
```math
L=|D\text{ 在该线上的截集}|,\quad
\beta(x)=|\{y_j\in D\text{ 的该线}:f(y)>x\}|,\quad
h_p(q)=\gamma(1-q)[1-(1-q)^p]/q.
```
置
```math
H_j(f)=\int dy_{\widehat j}\int_0^1\beta(x)h_p(\beta(x)/L)\,dx .
```
空线和零长乘积按零计。$`\beta`$ 是把 $`i`$ 向截线逐条压到底后得到的 $`j`$ 向截长；它未必等于真实截长。

令 $`W_i`$ 为此行所有正端点的总费用，$`G_i`$ 为该行自身导数均值。则
```math
\boxed{\displaystyle
W_i-G_i V\ \ge\
2q_{ik}(|D|+|E|)+\sum_{j\ne i,k}q_{ij} C_{ij},
\qquad C_{ij}=M_j(D)+M_j(E)-H_j(f).}
\qquad (12)
```
这是**同一个**按行估计，给所有出边同时成立，不能再把每个出边当成享有未分配的整行费用。

证明分两笔。第一笔只用每根非空线的最远正端点，它至少付 $`w(f,1,y)`$。用 (5)、(7) 的合并行 $`w^*`$，以及幂平均
```math
w(f,1,y)\ge(1-\theta)w^*(f,y)+\theta w^*(1,y).
```
对 $`w^*(f,y)`$ 用高度分层界，对 $`w^*(1,y)`$ 用 (3) 并舍掉位移，得到
```math
G^*V+\theta G^*(|D|-V)
+\sum_j [q_j^*M_j(D)-(1-\theta)\widehat q_j^* H_j(f)] .
```
由 (5)、(7)、$`M_j(D)\le|D|`$ 和 $`(1-\theta)\widehat q_j^*\le q_{ij}`$，该式至少为
```math
G_iV+2q_{ik}|D|+\sum_j q_{ij}[M_j(D)-H_j(f)].
```
第二笔只用每根坏线的一个正左端点；它与最远正端点不同。把它的价格放宽到 $`w(0,1,y)`$，在 (9) 里取空切集和底集 $`E`$，再舍掉位移，就得到
$`2q_{ik}|E|+\sum_j q_{ij}M_j(E)`$。两笔相加即得 (12)。尤其对指向固定坐标的边，以下只用 $`2q_{ik}|D|`$，第二笔的相应部分可以不花。

### 6.2 下一步的普通价格可以用压到底后的列长估计

写
```math
D_1(l)=2/l-2,\qquad
D_2(l)=
\begin{cases}
2\sqrt{2/l}-3,&0<l\le1/2,\\
1/l-1,&1/2\le l\le1 .
\end{cases}
```
这就是[有限链 §2](../finite-threshold/finite-chain.md) 的 $`\mathscr D_1,\mathscr D_2`$。对方向 $`j`$ 定义普通价格
```math
\Pi_d(j)=\int_S D_d(\ell_j),\qquad d=1,2 .
```
等价地，对各条非空线收 $`\ell_j D_d(\ell_j)`$，空线收零。两种价格的截长函数都凹，$`d=1`$ 在零点的取值比右极限低，不破坏凹性。

固定 $`(i,j)`$ 平面，令真实列长为 $`\beta_0(x)`$。对 $`|A|=s`$，有
```math
\int_A\beta_0(x)\,dx\le\int\min(s,f(y))\,dy=\int_0^s\beta(x)\,dx ,
```
且整段积分相同。因此对凹函数 $`lD_2(l)`$，压底只会降低列价：例如先用上式比较 $`\int(\beta_0-c)_+`$ 与 $`\int(\beta-c)_+`$，再用分段线性凹函数逼近。对 $`D_1`$，另注意真实非空列集长度至少为 $`\mathop{\mathrm{ess\,sup}}f`$。所以两者都满足
```math
\Pi_d(j)\ \ge\ \int dy_{\widehat j}\int_0^1 \beta(x)D_d(\beta(x))\,dx .
\qquad (13)
```
这里只压低下界，下一条边依然使用原来的切集。没有要求不同边的压缩能同时在原图形上实现。

### 6.3 中间一步与最后一步

最后一边 $`i\to k`$ 每单位流扣去本行边际原价 $`V`$ 后，至少支付
```math
2|D|-V=V+\Pi_1(i).
\qquad (14)
```
任意自由边 $`i\to j`$ 都有
```math
C_{ij}-V+\Pi_1(j)\ge\Pi_2(i).
\qquad (15)
```
事实上，若 $`0\lt q\le1`$，则
```math
D_1(Lq)-D_1(L)=2(1/q-1)/L\ge h_p(q).
```
在每张平面上对 $`q=\beta/L`$ 应用此式和 (13)，抵消 (12) 的 $`H_j`$，再舍掉第二堵墙。剩余的 $`L^2+\int f[D_1(L)-1]\,dy`$ 至少为 $`\int fD_2(f)\,dy`$，因为
```math
D_2(f)=\inf_{0<s\le1}[s/f+D_1(s)-1]
```
可以取 $`s=L`$。这就得到 (15)。

### 6.4 第一步：角度损失乘的是尚未占据的长度

每一条可能从法向接到的自由边 $`i\to j`$ 都有
```math
\boxed{\displaystyle C_{ij}-V+\Pi_2(j)\ge\mathcal K_i(S).}
\qquad (16)
```
这里 $`\mathcal K_i`$ 是沿真实 $`i`$ 向逐线收 $`K^1`$ 后的总价。所需的标量不等式见[四维验证](four.md)：
```math
q\,[h_p(q)-D_2(Lq)+D_2(L)]\le c(L)(1-q),\qquad
c(L)=\begin{cases}0,&0<L\le4/5,\\ 7/100,&4/5<L\le1.\end{cases}
\qquad (17)
```
另外仅用 $`p\le R_4\lt13.1`$，所以 $`\gamma+7/100\lt1`$。

在一张非空平面上，坏行占非空行的比例为 $`b`$，故 $`M_j(D)+M_j(E)`$ 在该平面的贡献是 $`L^2(1+b^2)`$。令
```math
\Phi=1-D_2(L),\qquad c=c(L).
```
用 (13)、(17) 并记 $`\int_0^1\beta=\int_D f`$（此处 $`D`$ 只指该平面的行底集），则需由这笔投影费覆盖的总数不超过
```math
\int_D\big[f\Phi+c(1-f)+K^1(I_y)\big]\,dy ,
\qquad (18)
```
其中 $`I_y`$ 是原来的 $`i`$ 向截线。关键是 $`L\int_0^1(1-\beta/L)=\int_D(1-f)`$。因此 (17) 的小常数只向没有占满的部分收费。

若 $`\Phi\le0`$，则 $`L\le1/2`$ 且 $`c=0`$。初始行贡献非正；坏行由 $`K^1(I)\le f h_p(f)`$，至多贡献 $`2L`$。后一点正是矩形门槛：
```math
h_p(f)\le B_3(f)=\inf_{0<s\le1}[2s/f+D_2(s)-1]
\le 2L/f-\Phi .
```
于是 (18) 至多 $`2bL^2\le L^2(1+b^2)`$。

若 $`\Phi\ge0`$，则 $`L\ge1/2`$，$`\Phi=2-1/L\ge c`$。初始行至多贡献 $`\Phi`$；坏行由 $`K^1(I)\le\gamma(1-f)`$，至多贡献 $`\max(\Phi,\gamma+c)\le1`$。于是 (18) 除以 $`L`$ 后不超过
```math
\Phi+b(1-\Phi)\ \le\ L(1+b^2).
```
最后一步用 $`1-\Phi=(1-L)/L\le2(1-L)=2\sqrt{L(L-\Phi)}`$，再配方。由此证得 (16)。

### 6.5 环上相加

对法向 $`k`$ 自己，由[有向核定理](../finite-threshold/finite-shape.md)与 $`\widehat q_{ki}\le q_{ki}`$，每份流 $`k\to i`$ 至多索取 $`V+\mathcal K_i(S)`$。切向行在 (12) 中已经扣去 $`G_i V`$，其余单位盒费用恰为各份出流各 $`V`$。将平衡流按简单环分解，以下都按每份单位流计算：

* $`k\to i\to j\to l\to k`$：按 (16)、(15)、(14) 相加，两笔普通价相消，剩余至少为 $`V+\mathcal K_i(S)`$。
* $`k\to i\to j\to k`$：由 $`D_1\ge D_2`$，(16) 和 (14) 已足够。
* $`k\to i\to k`$：逐条线有 $`K^1(I)\le1-|I|\le2(1-|I|)`$，直接用 (14)。

三个检验用的是同一份 $`(C_{ij},2|D|)`$ 报价，故某条边分入多个不同长度的环时只按各自的实际流量加权。以上没有证明不经过 $`k`$ 的环也由这些报价独立覆盖；那是余下的独立问题。

## 7. 改用带位置的同一报价：最后两步

下面**改用** (10)，与第 6 节的 (12) 二选一，不能把它们按不同出边随意拼接。以 $`\mathcal T_j^*`$ 表示 (2) 中把 $`K`$ 换成 $`K_*`$ 后的积分。每份自由边的统一报价是
```math
\widetilde C_{ij}=\mathcal B_j(D)+\mathcal B_j(E)-\mathcal T_j^*(S).
\qquad (19)
```
这是把 $`\widehat q_j`$ 放大到 $`q_{ij}`$ 后的结果。下文的积分估计均逐张 $`(i,j)`$ 平面进行；在此平面内沿 $`i`$ 取横坐标 $`x`$，沿 $`j`$ 取纵坐标 $`y`$。行是 $`I_y`$，长 $`f=f(y)`$，列是 $`A_x`$，长 $`\beta=|A_x|`$。**此处 $`\beta`$ 是真实列长**。$`D,E`$ 为非空行、坏行的底集，$`L=|D|\gt0`$，$`b=|E|/L`$，$`J`$ 是非空列底集，$`P=|J|`$，$`V`$ 暂指平面内面积。记
```math
h_D(y)=|[0,y]\setminus D|,\qquad
\Delta_D=\int_D h_D(y)\,dy=B(D)-L^2.
```
所有行的平均写 $`\mathbb E_D`$，故 $`\mathbb E_D f=V/L`$。

**位移恒等式。** 对 $`x\in J`$ 写
```math
e(x)=(x+|A_x\cap(x,1]|-L)_+ .
```
因为 $`A_x\subset D`$，
```math
\int_J e(x)\,dx\le\Delta_D+\int_J(x-L)_+\,dx .
\qquad (20)
```
确实，对于 $`x\le L`$，用 $`|D\cap(x,1]|`$ 代替相应的列截长后，所得为 $`|[0,x]\setminus D|`$。对于 $`x\gt L`$，除 $`(x-L)`$ 外多出 $`|D\cap(x,1]|`$。两份余项分别在 $`[0,L]`$ 和 $`[L,1]`$ 积分，和为 $`\int_D y\,dy-L^2/2=\Delta_D`$。

**末步仍用 (14)，中间步有**
```math
\boxed{\displaystyle\widetilde C_{ij}-V+\Pi_1(j)\ge\Pi_2(i).}
\qquad (21)
```
先看平面贡献。由 $`K_*^x\le K^x`$，每条非空列的角度费至多为
```math
\gamma (x-|A_x\cap[0,x]|)
\le \gamma(L-\beta)+\gamma e(x).
```
故 (20) 给出其积分上界 $`\gamma(LP-V)+\gamma\Delta_D+\gamma\int_J(x-L)_+\,dx`$。记
```math
T(f)=L^2+(2-3L)f-LfD_2(f)
=\begin{cases}
(L-\sqrt{2f})^2,&0<f\le1/2,\\
L^2-L+2(1-L)f,&1/2\le f\le1 .
\end{cases}
```
将 $`\Pi_1(j)=2P-2V`$ 代回，舍掉 $`E`$ 的位移及 $`(1-\gamma)\Delta_D`$，(21) 左减右至少为
```math
(2-\gamma L)(P-\mathbb E_D f)+b^2L^2+\mathbb E_D T(f)
-\gamma\int_J(x-L)_+\,dx .
\qquad (22)
```
有 $`T\ge0`$，而且
```math
(f-L)_+^2\le T(f),\qquad (1-L)f\le L^2+T(f).
```
第一式在小 $`f`$ 支用 $`\sqrt{2f}\ge f`$，大 $`f`$ 支在 $`f\ge L`$ 时差为 $`2f-f^2-L\ge0`$。第二式在小 $`f`$ 支由 $`2L^2-2L\sqrt{2f}+f\ge0`$，大 $`f`$ 支的差为 $`2L^2-L+(1-L)f\ge2L^2-3L/2+1/2\gt0`$。

每一行都有 $`I_y\subset J`$（按零测差异理解）。初始行可用
```math
\int_J(x-L)_+\,dx\le (1-L)(P-f)+T(f)/2 ;
```
坏行则可用
```math
\int_J(x-L)_+\,dx\le (1-L)(P-f)+L^2+T(f).
```
在初始行的条件平均前乘 $`1-b^2`$，在坏行的条件平均前乘 $`b^2`$，缺少的一类按零计。相对全体平均，初始行的权重放大为 $`1+b\le2`$，坏行的权重为 $`b\le1`$。$`T`$ 项均不超过可用数，$`P-f\ge0`$ 项用 $`2\gamma(1-L)\le2-\gamma L`$。这正好证明 (22) 非负。

## 8. 带位置报价的第一步：两种几何归约

仍用 (19)。此处要验证的是
```math
\widetilde C_{ij}-V+\Pi_2(j)\ge\mathcal K_i(S),
\qquad (23)
```
右边使用**原**有向核 $`K^1`$，所以也会覆盖较小的 $`K_*^1`$。

### 8.1 大投影：只计算总位移

设 $`r=|A_x\cap[0,x]|`$，则 $`K_*^x(A_x\cap[0,x])\le (x-r)\omega(r/x)`$。函数
```math
(d,r)\longmapsto d\,\omega(r/(d+r))
```
对两个输入都非减，且对 $`d`$ 的斜率至多为 $`\gamma`$：对 $`d`$ 求导得到 $`\omega(v)-v(1-v)\omega'(v)`$，用凹性即可。由 $`x-r\le L-\beta+e(x)`$ 及 $`r\le\beta`$，
```math
K_*^x(A_x\cap[0,x])\le\beta h_p(\beta/L)+\gamma e(x).
```
所以对照 (18) 的推导，用原列长直接套 (17)，再用 (20) 及 $`\int_J(x-L)_+\le (1-L)^2/2`$。相较于 (18)，只多收 $`\gamma(1-L)^2/2`$；另外的 $`\gamma\Delta_D`$ 已由 $`D`$ 中的位移支付。

若 $`L\ge1/\sqrt2`$，仍有 $`\Phi=2-1/L\ge c`$，初始行至多贡献 $`\Phi`$，坏行至多贡献 1。因此只须
```math
L\left[L(1+b^2)-\Phi-b(1-\Phi)\right]\ge\frac{\gamma}2(1-L)^2.
```
左边对 $`b`$ 配方后至少为 $`(1-L)^2[1-1/(4L^2)]`$，满足所需。

若 $`1/2\le L\le1/\sqrt2`$，则 $`c=0`$。坏行相对初始行上界 $`\Phi`$ 的增量至多为
```math
\max_{0\le z\le1} z(\gamma-\Phi-\gamma z^p)
\le (1-\Phi)\frac{\gamma p}{p+1}(p+1)^{-1/p}
\le (1-\Phi)/\sqrt2 .
```
中间式由在 $`\gamma\gt\Phi`$ 时求驻点并用 $`1-\Phi/\gamma\le1-\Phi`$ 得到。最后一式的系数随 $`p`$ 递增；取 $`p=131/10`$ 后平方再取 $`131`$ 次幂，等价于
$`(2\cdot121^2/141^2)^{131}\le(141/10)^{20}`$。因此同一配方给出的余量改为 $`(1-L)^2[1-1/(8L^2)]\ge(1-L)^2/2`$。这就证明了 $`L\ge1/2`$ 时的 (23)。

### 8.2 小投影：把外部空隙分配到各根行

以下 $`0\lt L\lt1/2`$，故 $`\Phi=4-\sqrt{8/L}\lt0`$、$`c=0`$。分开计算 $`K_*^x`$ 的两类空点。在 $`D`$ 内的空点贡献至多 $`\beta h_p(\beta/L)`$。确实，若 $`r/x\le\beta/L`$，空点总长不超过 $`L-\beta`$，用 $`\omega`$ 非减；否则全部空点的总贡献都不超过 $`r h_p(r/x)\le\beta h_p(\beta/L)`$，用 $`h_p`$ 非负非增即可。

在 $`D`$ 外的空点则用第 5 节的占据点上界。对真实行定义
```math
J_y(I)=\int_{I\cap[y,1]}\frac{\omega(1-y/x)}{x-y}\,dx .
```
外部空点的总贡献至多为 $`\int_D h_D(y)J_y(I_y)\,dy`$。用 (17) 处理内部空点，再用 $`h_E\ge h_D`$ 扣除两份位移后，(23) 的一个充分条件是
```math
\int_D\left[f\Phi+K^1(I_y)
+h_D(y)\big(J_y(I_y)-1-\mathbf1_E(y)\big)_+\right]dy
\le L^2(1+b^2).
\qquad (24)
```
这是分足两份位移以后的价格，尚未把 $`h_D(y)`$ 放大到 $`y`$。

**单根行归约。** 定义
```math
H(t)=\int_0^t\frac{\gamma[1-(1+s)^{-p}]}s\,ds .
```
对 $`y\gt0`$，从 $`y`$ 到 $`y(1+t)`$ 积分恰得 $`H(t)`$。由[坏行证书 (3)](bad.md) 的 $`H(t)\le2+t`$，一根初始行的额外费用 $`y(J_y-1)_+`$ 至多 $`f`$：当 $`f\gt y`$ 时取 $`t=f/y-1`$ 即可。因而在 $`L\le8/25`$ 时由 $`-\Phi f\ge f`$ 完全吸收。

对坏行，若 $`J_y\le2`$，仍按矩形门槛支付 $`2L`$。否则将 $`h_D(y)`$ 放大到 $`y`$，只须上界
```math
f\Phi+K^1(I)+y[J_y(I)-2] .
\qquad (25)
```
固定 $`y,f`$，当 $`f\ge1-y`$，取 $`I=[1-f,1]`$ 同时最大化 $`K^1`$ 和 $`J_y`$。当 $`f\le1-y`$，对 (25) 只须检查
```math
I=[y,y+u]\cup[1-v,1],\qquad u+v=f.
\qquad (26)
```
先把 $`y`$ 以前的占据点放到 $`[y,1]`$ 的空位，此时 $`J_y`$ 不减，$`K^1`$ 亦不减。说明后一点并完成归约：写 $`I`$ 按长度从左到右的分位为 $`x(s)=s+d(s)`$，$`0\lt s\lt f`$。于是 $`d`$ 为非减函数，代表之前经过的空隙长。由 Fubini，
```math
K^1(I)=\int_0^f\omega'(f-s)d(s)\,ds .
```
右移提高分位便使它不减。在 $`I\subset[y,1]`$ 时，$`y\le d(s)\le1-f`$。而 $`x\mapsto\omega(1-y/x)/(x-y)`$ 对 $`x\ge y`$ 凸，因为它等于
```math
\gamma p\, y^p\int_0^1[y+z(x-y)]^{-p-1}\,dz.
```
因此要最大化的积分对 $`d`$ 凸。非减的 $`d`$ 是非减二值阶跃函数的平均：对 $`(d-y)/(1-f-y)`$ 做层分解即可（两端重合时无需分解）。这些阶跃正好给出 (26)。即使阶跃的 $`J_y`$ 降到 2 以下，也可由矩形门槛处理。

在 (26) 上只剩
```math
\begin{aligned}
K^1(I)&=y\omega(f)+(1-f-y)\omega(v),\\
J_y(I)&=H(u/y)+H((1-y)/y)-H((1-v-y)/y).
\end{aligned}
\qquad (27)
```
[坏行证书 (2)](bad.md) 正好证明 (25) 在这些端点情形下不超过 $`2L`$。所以在 $`L\le8/25`$ 时，逐坏行至多 $`2L`$、逐初始行至多零，再用 $`2b\le1+b^2`$ 即证 (24)。这份逐行比较只是充分条件，尚不覆盖 $`8/25\lt L\lt1/2`$；处理这个中段时还可保留 $`h_D(y)`$，或把不同类型的行合计结算。

## 9. 接地边：只有一份末端投影的开放链

这是一个独立的应用，回到 (12) 的 $`C_{ij}`$，不使用 (19)。若最后一行只有一份投影 $`|D_l|`$ 可用，不到 (14) 的两份，但链的起点也不需要支付法向损失，则前面仍能接至多两步：
```math
C_{ij}+C_{jl}+|D_l|\ge3V,\qquad
C_{jl}+|D_l|\ge2V.
\qquad (28)
```
此处 $`i,j,l`$ 为不同自由坐标，$`D_l`$ 是沿 $`l`$ 非空线的底集。

把普通价格的两个函数改成
```math
D_1^\circ(s)=1/s-1,\qquad D_2^\circ(s)=2/\sqrt{s}-2,
\qquad\Pi_d^\circ(i)=\int_S D_d^\circ(\ell_i).
```
末端 $`|D_l|-V=\Pi_1^\circ(l)`$。中间一步照 (15)，因为
```math
D_1^\circ(Lq)-D_1^\circ(L)\ge1/q-1\ge h_p(q),\qquad
D_2^\circ(f)=\inf_{0<L\le1}[L/f+D_1^\circ(L)-1].
```
故 $`C_{jl}-V+\Pi_1^\circ(l)\ge\Pi_2^\circ(j)\ge0`$。首步用 (13) 同样的压底比较，因为 $`sD_2^\circ(s)`$ 凹。只须检验 $`q=\beta/L`$ 时
```math
q[3-2/\sqrt{Lq}+h_p(q)]\le L.
```
确实 $`L+2\sqrt{q/L}\ge3q^{1/3}`$，而
```math
q h_p(q)\le3(q^{1/3}-q).
```
最后一式在 $`q\le1/16`$ 时用 $`h_p(q)\le p-1\le12.1`$；在 $`1/16\le q\le1/8`$ 时左边至多 $`\gamma\lt1`$，而右边递增，起点大于 $`1`$；在 $`q\ge1/8`$ 时用 $`q h_p(q)\le1-q`$ 及 $`3x-2x^3\ge1\ (1/2\le x=q^{1/3}\le1)`$。这证明了首步 $`C_{ij}-V+\Pi_2^\circ(j)\ge0`$，故 (28) 成立。

在 (12) 的推导里，若不把 $`d_j=q_{ij}-q_j^*`$ 乘的 $`|D|`$ 降成 $`M_j(D)`$，则这部分就是这样的接地费：只在该行非空时收一单位，不依赖下一坐标。不能把任意的 $`M_j(D)`$ 反过来提高成一份 $`|D|`$。
