# 八峰可以一起移动：找到真正的局部极大点

[加托研究入口](README.md) · [数学考古首页](../README.md)

[真根证书](stationary_peak.py) · [根区间](stationary_peak.txt) · [整个位置盒](stationary_neighborhood.py) · [位置盒核验](stationary_neighborhood.txt) · [上轮固定八点](insertion.md)

把八根测量桩按上轮的小数摆好，允许把中间六根桩各挪一点，再把读数全部重选。原来那组数其实还能让七点复检再多漏约 $`2.33\cdot10^{-25}`$，但这不是这里最有用的数字。更值得关注的是：**附近真有一个峰顶，内点不论往哪边移动，都有二次下跌；两端只要往里移，就有一次下跌。** 所有这些判断均已允许随位置重新优化质量，并非把旧权重锁死。

以下称“峰”是指误差见证的支撑位置，不是说原始函数的导数要在这些位置消失。

## 1　结果与使用范围

沿用[固定单位模型与分组公式](worst-gap.md)：区间 $`[1,2]`$，权 $`e^{-2|\omega|}\,d\omega`$，半带宽和范数预算为 1，响应 $`v_x(\omega)=\exp(e^{-\mathrm i\omega x})-1`$。对八个互异递增的位置 $`x=(x_1,\dots,x_8)`$，记 $`\delta(x)`$ 为在它们上面任选实读数，比较全部八处和最难七处重新拟合后的最小一致误差，差值的最大值。等价地，对所有符号 $`s_i`$ 与概率质量 $`p_i`$ 最大化

```math
 C_7(p)-\|Up\|,\qquad Uz=\sum_i z_i s_i v_{x_i}.
```

$`C_7`$ 是把非负质量拆成若干组，每组至多七处，各组像长度相加的最小值。

取有理中心 $`\bar x`$ 如下，内点的精确定义是[程序](stationary_peak.py)中 CENTRE 的前六个整数除以 $`10^{100}`$，表中仅列近似值。

| 桩号 | 位置近似 | 桩号 | 位置近似 |
|---|---:|---|---:|
| 1 | 1 | 5 | 1.573820897059088653 |
| 2 | 1.090999700145653149 | 6 | 1.746967381235198155 |
| 3 | 1.255134455344082318 | 7 | 1.913422418180016809 |
| 4 | 1.408468626778618201 | 8 | 2 |

**位置局部极值定理。** 在八维盒 $`\mathcal B=\{x\in[1,2]^8:\|x-\bar x\|_\infty\le10^{-11}\}`$ 内，存在唯一使 $`\delta`$ 取最大的 $`x^*`$，其两端是 1、2，$`\|x^*-\bar x\|_\infty\le10^{-75}`$，并有

```math
 \boxed{0.000794618114628420093190850513153599987764184
 \ \le\ \delta_*=\delta(x^*)\ \le\
 0.000794618114628420093190850513153599987764185.}
```

在整个盒内，定义

```math
 E(x)=(x_1-1)+(2-x_8)+\sum_{i=2}^7(x_i-x_i^*)^2 .
```

则

```math
 \boxed{\log\delta_*-\log\delta(x)\ge3E(x),\qquad
 \delta_*-\delta(x)\ge0.00237 E(x).}\tag{1}
```

此盒包括上轮舍入到 $`10^{-12}`$ 的八个位置。真根对那些位置的最大改变量小于 $`4\cdot10^{-12}`$。每个盒内位置组的最坏带符号概率见证唯一，整体反号除外；固定首项为正后，最坏符号交替，最优质量 $`p(x)`$、最优分组的三份质量及最优方向都是光滑分支。由[帽子延拓](worst-gap.md)，$`\delta_*`$ 的下端也是整段 $`\Delta_7`$ 的下界。**没有把这段极小邻域说成全段，也没有在本定理中增加位置数。**

## 2　把所有质量的优化压成一个隐式根

下面给出由[单删公式](one-deletion.md)和[上轮接触证书](insertion.md)接出的步骤。取 $`s_i=(-1)^{i-1}`$，$`u_i=s_i v_{x_i}`$，$`H=U^*U`$，$`Q=H^{-1}`$，$`d_i=\sqrt{Q_{ii}}`$，$`w=Q\mathbf1`$，$`C=\mathbf1^\top w`$。只在这里用 $`Q`$ 表示矩阵；程序中的同名 Q 是有理数类型。定 $`J=\{1,4,8\}`$，对标量 $`t`$ 解

```math
 a_J=Q_{JJ}^{-1}(d_J+t w_J),\quad a_{J^c}=0,\qquad
 \lambda=Q(a-t\mathbf1),\quad L=\sum_i\lambda_i,\quad
 R=\sqrt{L^2-C},\quad b=\lambda^\top(a-t\mathbf1)-1.
```

接触条件 $`\lambda_j=d_j`$ 对 $`j\in J`$ 恒成立。设

```math
 T(x,t)=tR-b,\qquad \zeta=(L+R)^{-1}.
```

在 $`T=0`$ 时构造

```math
 \delta=\zeta/\sqrt b,\qquad
 p=(\lambda-\zeta w)/R,\qquad g=U(\lambda-\zeta w)/\sqrt b,\qquad
 \beta=(a-t\mathbf1)/\sqrt b.
```

验证 $`t,b,R>0`$，$`a_J>0`$，$`\lambda_i>d_i`$ 对 $`i\notin J`$ 成立，$`p_i>0.07`$。$`g`$ 是 $`Up`$ 的单位方向，$`\beta=U^*g+\delta\mathbf1`$。按[接触组恒等式](insertion.md)，

```math
 q^j=\lambda-Qe_j/d_j,\quad p^j=\frac{\zeta a_jd_j}{tR}q^j,\qquad
 p=\sum_{j\in J}p^j,\qquad\|Uq^j\|=\beta^\top q^j=\sqrt b .
```

验证 $`q_i^j>0`$ 对 $`i\ne j`$；三份各缺一处。$`\beta`$ 只在这三个面接触：因为对任意缺第 $`i`$ 项的组，支撑泛函的代表 $`U\lambda/\sqrt b`$ 投到该面后的长度平方为 $`(1+b-\lambda_i^2/d_i^2)/b`$，只有 $`i\in J`$ 才等于 1。于是该组达到 $`\delta`$，合并同一支撑的组后唯一。

还要排除别的质量、别的符号更坏。对交替号用[双向量包络](dual-bound.md)，令

```math
 D=\sum_i d_i,\quad
 \alpha=a^\top d,\quad \gamma=a^\top w/C,\quad
 V=a^\top Qa-C\gamma^2,\quad G=\sqrt{D^2-C}.
```

对任何竞争的 $`\lambda'_i\ge d_i`$，若 $`\sum_i\lambda'_i=l`$，则 $`\lambda'^\top H\lambda'-1`$ 至少为

```math
 P(l)=l^2/C-1+(\alpha-\gamma l)_+^2/V .
```

要压过当前候选，这个下界必须小于 $`K(l)=1/[\delta(l+\sqrt{l^2-C})]^2`$。程序验证 $`V,G,\gamma>0`$，$`\alpha>\gamma L`$，且

```math
 2(1/C+\gamma^2/V)-K(D)\left(4/G^2+2D/G^3\right)>0.0000536.
```

这给出 $`P-K`$ 在 $`[D,\alpha/\gamma]`$ 的二阶导下界。由 $`T=0`$，$`P(L)=K(L)=b,\ P'(L)=K'(L)=-2t`$，所以等号只在 $`L`$。之后 $`P`$ 增、$`K`$ 减，仍无别的等号。按双向量不等式取等条件和单删公式，最优 $`\lambda`$ 与质量均唯一。对不交替的符号，原交替号下逐项验证 $`2Q_{i,i+1}>d_i d_{i+1}`$；换号后至少一对相邻的标准化逆相关低于 $`-1/2`$。由单删上界及程序核验的 $`3D^2\delta^2>1`$，其最坏值小于 $`\delta`$。

这些严格比较连续地保证：只要这里的根能光滑延续，所得 $`\delta`$ 就是全部读数的真实最坏值，不只是某个局部试算值。程序的 envelope 与本节逐项对应。

## 3　同时解六个位置方程和一个接触方程

设 $`X_{ij}=\langle u'_i,u_j\rangle`$，此处 $`u'_i=s_i v'_{x_i}`$。在 $`T=0`$ 上，对 $`\log\delta`$ 求导得

```math
 d\log\delta=\mathrm{tr}(M\,dH),\qquad
 M=\frac{-\lambda\lambda^\top+Q\mathrm{diag}(a_i/d_i)Q}{2b}
      -\frac{\zeta}{2R}ww^\top .
```

确实，$`dQ=-Q(dH)Q`$，$`dC=-w^\top(dH)w`$，且

```math
 db=\lambda^\top(dH)\lambda+2a^\top d\lambda-2t\,dL,\qquad
 d\log(L+R)=dL/R-\zeta\,dC/(2R).
```

$`tR=b`$ 使含 $`dL`$ 的两项抵消，$`a^\top d\lambda=\sum_{j\in J}a_j\,d(d_j)`$，给出上式。记

```math
 G_i(x,t)=2\sum_k X_{ik}M_{ik}.
```

这里 $`G_i`$ 在根曲面外也按此式定义，只有在根曲面上才称为 $`\log\delta(x)`$ 的导数。固定 $`x_1=1,x_8=2`$，以 $`z=(x_2,\ldots,x_7,t)`$ 为未知量，联合求解

```math
 f(z)=(G_2,\ldots,G_7,T)=0 .
```

[真根程序](stationary_peak.py)给出有理试点 $`z_0=`$ CENTRE$`/10^{100}`$，在半径 $`r=10^{-75}`$ 的闭立方体内计算 $`f`$ 的区间 Jacobian。取固定有理矩阵 $`B`$ 为中心 Jacobian 中点的逆经逐项舍入后的值。直接验证

```math
 \|Bf(z_0)\|_\infty<r/100,\qquad
 \sup_{\|z-z_0\|_\infty\le r}\|I-Bf'(z)\|_\infty<1/100 .
```

因此 $`z\mapsto z-Bf(z)`$ 把闭盒严格映入自身并收缩，有唯一不动点。第二式也保证 $`B`$ 可逆，所以不动点就是真根。试点来自上轮数据的小步牛顿迭代，但不用迭代结果代替存在证明。

在根盒中 $`\partial_t T>500`$，所以接触方程定义局部光滑分支 $`t=t(x)`$。只需一阶自动微分即可求真正的内点 Hessian：

```math
 \mathcal H_{ik}=\partial_{x_k}G_i-\partial_tG_i
            \frac{\partial_{x_k}T}{\partial_tT},\qquad 2\le i,k\le7 .\tag{2}
```

第二项不能略去。程序验证 $`-\mathcal H`$ 每一行的对角元减去其余绝对值之和大于 $`6.991711`$，且 $`G_1<-3,\ G_8>3`$。该 Hessian 在根曲面上对称，故内点严格负定，端点只能沿下坡方向移动。到这里已经证明严格位置局部极大。根区间本身很窄；要把原来那组坐标也纳入同一个邻域，需要下一节。

## 4　在更宽的盒子上避免把逆矩阵误差放大

[邻域程序](stationary_neighborhood.py)在八位置盒 $`\mathcal B`$ 及 $`|t-(z_0)_7|\le10^{-11}`$ 上验证同一分支。直接把各核值先扩成独立区间再逐层求逆，容易被舍掉的相关性淹没。改用随位置移动的导数坐标

```math
 K=XQ,\qquad Y_{ij}=\langle u'_i,u'_j\rangle,\qquad
 Z_{ij}=\langle u''_i,u_j\rangle.
```

这节的 $`K`$ 是矩阵，不再是第 2 节的标量函数。把 $`Q`$ 与 $`K`$ 一起微分：

```math
 \partial_j Q_{ik}=-Q_{ij} K_{jk}-K_{ji} Q_{jk},
```

```math
 \boxed{\partial_j K_{ik}
  =\mathbf1_{i=j}(ZQ)_{ik}+(Y-KX^\top)_{ij}Q_{jk}-K_{ij}K_{jk}.}\tag{3}
```

第一式来自逆矩阵微分，第二式还用到 $`\partial_j X_{ik}=\mathbf1_{i=j}Z_{ik}+\mathbf1_{k=j}Y_{ik}`$。$`K_{ik}`$ 是 $`u'_i`$ 同第 $`k`$ 个对偶向量的内积，$`Y-KX^\top`$ 是把各导数向量在当前八列空间以外的部分取 Gram。这就给出自然尺度：若 $`\max_i d_i\le160`$，则

```math
 |Q_{ik}|\le160^2,\quad |K_{ik}|<172,\quad
 |(ZQ)_{ik}|\le512,\quad |(Y-KX^\top)_{ij}|<1.15,
```

这里只用 $`\|v'\|\le1.07,\ \|v''\|\le3.2`$，由程序开头复核。

令 $`h=10^{-11}`$。中心已验 $`\max d_i<156`$，$`|K_{ik}|<23`$。沿任一线段，在 $`d_i`$ 首次触到 160 之前，第一式使对角至多增加 $`8h\cdot2\cdot160^2\cdot172`$，不足以到达 $`160^2`$。因此全盒有上述界；第二式还给

```math
 |K_{ik}|\le23+8h(512+29440+172^2)<24 .
```

据此把 $`Q`$ 扩成中心值加减 $`8h\cdot2\cdot160^2\cdot24`$，把 $`K`$ 先扩为加减 $`8h(512+2\cdot172^2)`$，再代回 (3) 按每个元素的具体导数界收紧一次。用这些区间与导数，改写

```math
 G_i=
 \frac{-\lambda_i[K(a-t\mathbf1)]_i+
             \sum_{j\in J}Q_{ij}K_{ij}a_j/d_j}{b}
 -w_i(K\mathbf1)_i\zeta/R .
```

其余步骤用两次七方向的一阶自动微分覆盖八个位置与 $`t`$，重合的导数只取一份。对 $`d,w,a,\lambda,p,g`$ 的系数、$`\beta,L,C,b,R,t,\zeta,\delta`$ 再用中心值与各自导数上界按均值定理收紧。每个表达式在收紧前已验证开根、除法与矩阵逆可行，不依赖先假设接触条件成立。

全盒内 $`\sum_{j=1}^8|\partial_jT|<10`$，$`\partial_tT>500`$。程序并验 $`\lvert T(\bar x,(z_0)_7)\rvert+h\sum\sup|\partial_jT|<h\inf\partial_tT`$，故对每一组位置，区间两端的 $`T`$ 都异号，且恰有一根。由第 2 节，逐项严格不等式也全盒通过，故所选根确实代表重新优化的值。

式 (2) 在较大盒内的负 Hessian 对角裕量仍大于 $`6.899038`$，两端仍满足 $`G_1<-3,\ G_8>3`$。把任意位置组的端点先推回 1、2，用两端偏导的符号和大小积分；再用内点一阶导为零和内点二次型上界 $`-6I`$，得到 (1) 第一式。全盒还验得 $`\delta(x)>0.00079`$，由 $`e^t-1\ge t`$ 得第二式。

**接触结构稳定。** 全盒内，合并后 $`p^j`$ 的正项均大于 $`0.0033`$。对[保心重排式 (3)](centroid_splitting.md)，每个内点用行份额 $`p_i^j/p_i`$ 和斜率 $`\langle u'_i,Uq^j\rangle/\sqrt b`$ 代入，所得重排增益均大于 $`0.0055`$。这两项也是单独验证的严格界，不是从图上观察到的。它们便于把移动中心后重新求得的接触组应用到拆点问题；(1) 自身只讨论八个不同位置。

## 5　核、区间误差与复算

对 $`\alpha+\beta=k\le3`$，混合导数的各加数为

```math
 \mathrm{Re}\frac{2k!(\mathrm i n)^\alpha(-\mathrm i m)^\beta}
 {n!m![2-\mathrm i(nx-my)]^{k+1}} .
```

逐项绝对值上界为 $`k!n^\alpha m^\beta/(2^k n!m!)`$。利用前四阶阶乘矩 $`\mathrm e-1,\mathrm e,2\mathrm e,5\mathrm e`$，可知到三阶的各偏导模都小于 34；故中心的零至二阶量在坐标半径 $`r`$ 内各自加减 $`68r`$ 即可。两端变量相同的对角元，也按两个变量都动来处理。带符号 Gram 的整体符号另乘 $`s_i s_j`$。

程序核算 $`k\le2`$，截到 $`n,m\le78`$。以 $`u=nx-my`$，内核 $`4/(4+u^2)`$ 及其一、二阶导数先按 $`10^{100}`$ 倍逐项向下取整，再乘整数链式系数（绝对值至多 $`78^2`$）。遇到 $`n!m!>10^{100}78^2`$ 的加数可用零近似。由 $`\sum n^2/n!<6`$ 和 $`\sum_{n>78}n^2/n!<4/77!`$，每项表元总误差至多

```math
 78^4/10^{100}+48/77! .
```

混合导数式中的幂级数局部一致绝对收敛，只需要实轴上的光滑性。

区间的整数端点均以 $`10^{100}`$ 为倍率。倒数、除法及开方要求正下界，乘积和根号向外舍入。求逆先取有理中点矩阵的精确逆，若其最大行绝对和为 $`a`$，原矩阵误差的行和范数上界为 $`e`$，验证 $`ae<1`$ 后给每个逆矩阵元补 $`a^2e/(1-ae)`$；导数按逆矩阵微分。中心求逆、余量与所有有限不等式不依赖浮点计算。

在本目录用 Python 3.10+、标准库运行。第二条内含第一条的真根核验，只省略重复输出。

~~~powershell
python -I -B -OO -X utf8 ./stationary_peak.py
python -I -B -OO -X utf8 ./stationary_neighborhood.py
~~~

[真根输出](stationary_peak.txt) · [邻域输出](stationary_neighborhood.txt)。调用真根脚本的 certify() 可取得 $`x,p,\delta,\beta`$、方向 $`g`$ 在带符号列上的系数以及各 $`p^j`$ 的区间等。面编号在代码中从 0 起。另以 90 阶核、142 位精度从自由五列反解并作方向差分，重现目标值、端点导数和负 Hessian 裕量；宽盒另以 86 阶核及逐分量收紧法复核。独立数值差分不承担存在证明。

本文是对固定加托模型的本线推演，不归给原作者或整理者。要判断这一峰是否全局最高，仍需研究盒外的位置和更长的证据。
