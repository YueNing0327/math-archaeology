# 只知道首猜率时，最坏的系统是什么样？

[有限名次定理](Rank.md) · [有限标号的单阈值](Threshold.md) · [整数倒数上的五层定理](Knot.md) · [肉眼看不见的第三层](Thin.md) · [总论](README.md)

仍让 $`C`$ 为记录，$`X`$ 为名单内的输出。预测者看到 $`C`$ 后可以猜一个标号，其最优成功概率记为 $`s`$。若还知道前若干猜的成功率，第 5 节说明曲线上的一个真拐弯就能锁定大规模时的有限最优层。如果不事先限制标号数，哪些条件分布最难省下输出熵？

**答案只需要两个相邻的整数。** 令

```math
 m=\lfloor 1/s\rfloor,\qquad
 a=m((m+1)s-1),\qquad
 g_s(u)=a m u^{m-1}+(1-a)(m+1)u^m,
 \quad 0<u<1 .
```

对 $`0<s\le1`$，有

```math
 \boxed{\quad
 \inf (H(X)-M)=\inf(H(X)-H^*)=\int_0^1 g_s(u)\log g_s(u)\,du .
 \quad} \tag{1}
```

两个下确界都取遍首猜率恰为 $`s`$ 的有限模型。可以用同一族模型逼近：以概率 $`a`$ 给每条记录 $`m`$ 个等可能的标号，其余记录给 $`m+1`$ 个，标号整体对称。除 $`s=1`$ 外，单个有限模型不能真正达到 (1)。

当 $`s=1/m`$，右边恰是 $`\log m-1+1/m`$。当失误率 $`\varepsilon=1-s`$ 很小时，$`g_s=1+2\varepsilon(2u-1)`$，故右边为

```math
 \tfrac23\varepsilon^2+O(\varepsilon^4).
```

这给出靠近确定输出时最佳的一阶常数：若 $`\delta=H(X)-M`$ 趋于零，则 $`\varepsilon\le(\sqrt{3/2}+o(1))\sqrt\delta`$。这里说的是**逐条选最可能输出**的失误率，而[上一辑](../12/Race.md)另有只看总体频率、保证输出熵不增加的规则；两套规则不可互换。

## 1. 添一个未用标号，名次怎样流动？

沿用[名次篇](Rank.md)的概率层权 $`\alpha=(\alpha_k)`$，记

```math
 b^{(n)}_j=\sum_k\alpha_k\frac{\binom{n-j}{k-1}}{\binom nk},
 \quad D_n(\alpha)=\log n-H(b^{(n)}),\quad
 g_\alpha(u)=\sum_k k\alpha_k u^{k-1},\quad
 D_\infty(\alpha)=\int_0^1 g_\alpha\log g_\alpha .
```

先固定一份有限支撑的 $`\alpha`$，$`n`$ 至少是其中最大的层。$`D_n`$ 是固定整条猜中率曲线时两个熵差的准确最小值。

在原次序的 $`n+1`$ 个空隙中均匀插入一个标号，它不属于原来的候选集。最早名次为 $`j`$ 的事件，以 $`j/(n+1)`$ 的概率往后移一步。这个随机变换将 $`b^{(n)}`$ 变成 $`b^{(n+1)}`$，也将 $`n`$ 点均匀律变成 $`n+1`$ 点均匀律。令 $`f_j=n b^{(n)}_j`$，$`\phi(x)=x\log x`$，则

```math
 \begin{aligned}
 D_n-D_{n+1}
 &=\frac1{n+1}\sum_{j=2}^{n}
   \left[p_j\phi(f_j)+(1-p_j)\phi(f_{j-1})
      -\phi\!\left(p_j f_j+(1-p_j) f_{j-1}\right)\right],\\
 p_j&=\frac{n-j+1}{n}.
 \end{aligned} \tag{2}
```

每项都非负。除 $`\alpha_1=1`$ 外，$`f_1>f_2`$，下降严格。单纯向已有模型添一个不用的名字当然不会改变其真实的费用；下降的是**仅凭名次曲线保证得了的锐界**。

写 $`(x)_{\underline r}=x(x-1)\cdots(x-r+1)`$，空积为一。置 $`l=n-j`$，则

```math
 f_j=\sum_k k\alpha_k\frac{(l)_{\underline{k-1}}}{(n-1)_{\underline{k-1}}}.
```

故 $`f_j-g_\alpha(l/n)`$ 一致趋零，连续函数 $`\phi`$ 的黎曼和给出 $`D_n\downarrow D_\infty`$。这也证明给定整条曲线时不限制字母表的锐界。

## 2. 固定首猜率，为什么最坏的只有相邻两层？

由层权恒等式，约束恰是 $`\sum\alpha_k/k=s`$。令 $`\alpha^*`$ 在 $`m,m+1`$ 上的概率为 $`a,1-a`$，于是 $`g_{\alpha^*}=g_s`$。定义

```math
 \ell(t)=\log g_s(e^{-t})
       =-(m-1)t+\log[am+(1-a)(m+1)e^{-t}],
 \qquad \Phi(r)=\int_0^\infty e^{-t}\ell(rt)\,dt .
```

这两个函数均凸。当 $`0<a<1`$ 时严格凸，且 $`\Phi`$ 在 $`[0,1]`$ 连续。取过 $`\Phi`$ 在 $`1/(m+1),1/m`$ 两点的割线 $`L`$。一切整数倒数都在两点之间的**开区间之外**，故 $`\Phi(1/k)\ge L(1/k)`$。

由于 $`\int_0^1 ku^{k-1}\log g_s(u)\,du=\Phi(1/k)`$，得到精确差式

```math
 \boxed{\quad D_\infty(\alpha)-D_\infty(\alpha^*)
 =D(g_\alpha\Vert g_s)
  +\sum_k\alpha_k\big[\Phi(1/k)-L(1/k)\big].\quad} \tag{3}
```

右端两项都是非负的。即使 $`a=1`$ 时割线项全部为零，第一项为零仍强迫两多项式相同，因而层权唯一。这证明了 (1)。为了从 (1) 的小误差展开推出 $`\delta\to0`$ 时必有 $`\varepsilon\to0`$，也可直接观察：$`\int u g_\alpha(u)\,du-1/2=\sum_k\alpha_k(k-1)/(2(k+1))\ge (1-s)/4`$，而总变差控制这个均值差。

## 3. 逼近这个界的系统，自身一定像什么？

设 $`s<1`$ 固定，允许记录和标号一直变化。以下任一熵差 $`\delta=H(X)-H^*`$ 或 $`H(X)-M`$ 趋于 (1) 的右端，则必有：

- 层权在绝对和意义下趋于 $`\alpha^*`$，并且原条件分布平均而言，越来越接近在各自某个 $`m`$ 元或 $`m+1`$ 元支撑上的均匀律。两种大小出现的质量分别趋于 $`a,1-a`$。
- 总体输出不能留有任何固定的大原子，即 $`\sum_i p_i^2\to0`$。

这不是说标签的所有组合都必须在每个有限阶段等权。这里刻画的是逼近时两种必要结构。

**证明。** 由 (3)，$`g_\alpha`$ 趋于 $`g_s`$（按积分绝对差）。在任一子列上再取子列，使所有层权逐坐标收敛。对 $`0<u<1`$，$`ku^{k-1}\to0`$，故相应的幂级数逐点趋于用极限系数写出的级数。它必等于 $`g_s`$，系数唯一。极限系数的和是 1，故没有权重丢失，得到绝对和收敛。

[名次篇式 (5)](Rank.md)的第一笔非负余项趋于零，故
$`\sum_c w_c\lambda_{c,m}\lambda_{c,m+1}\to0`$。其他各层的平均总质量也趋于零。逐条选这两层中权重较大的那一层，舍弃质量的平均值趋于零（较小者不超过两者几何平均，随后用 Cauchy 不等式）。这就证明了第一点。

仍看名次篇的倾斜律 $`\widehat R`$。由于 $`D(P\Vert\widehat R)\to0`$，取次序边际，有 $`\mathbb E_\Pi|Z_\Pi-1|\to0`$。将 $`Z_\Pi=n\sum_i p_i b_{\operatorname{rank}_\Pi(i)}`$ 中的 $`b`$ 换成 $`\alpha^*`$ 对应的 $`b^*`$，平均绝对改变量至多 $`\|b-b^*\|_1\le\|\alpha-\alpha^*\|_1`$。换后随机量一致有界，故方差也趋零。标号数必趋于无穷（固定 $`n`$ 用紧性和 (2) 的严格性）。而

```math
 n\|b^*-u_n\|_2^2\longrightarrow\int_0^1(g_s-1)^2>0 .
```

用名次篇的置换方差恒等式即得第二点。这里特意先换成 $`b^*`$，以免极轻的大层破坏二次矩的一致界。

## 4. 有限标号的第一笔修正

令

```math
 \mathcal J(g)=\int_0^1 u(1-u)\frac{g'(u)^2}{g(u)}\,du .
```

固定层权 $`\alpha`$ 时，

```math
 D_n(\alpha)=D_\infty(\alpha)+\frac{\mathcal J(g_\alpha)}{2n}+o(1/n).
```

更重要的是，若只固定 $`s`$，允许每个 $`n`$ 都重新优化，

```math
 \boxed{\quad
 \min_{\sum\alpha_k/k=s}D_n(\alpha)
   =D_\infty(\alpha^*)+\frac{\mathcal J(g_s)}{2n}+o_s(1/n).\quad} \tag{4}
```

例如 $`s=1/m`$ 时，$`\mathcal J(g_s)=m-1`$。式 (4) 不是说 $`\alpha^*`$ 有限时一定最优；[单阈值篇](Threshold.md)说明它经常不是。

**先算一步。** 在 (2) 的第 $`j`$ 项写 $`u=(n-j)/n`$。任意闭内区间上，$`f_j\to g_\alpha(u)`$，$`n(f_{j-1}-f_j)\to g_\alpha'(u)`$ 一致成立。由 $`\phi''(x)=1/x`$，方括号乘 $`n^2`$ 后趋于

```math
 \tfrac12 u(1-u)g_\alpha'(u)^2/g_\alpha(u).
```

必须检查 $`g_\alpha`$ 在零点可能消失。对非负的 $`x,y`$，均值 $`z=px+(1-p)y>0`$ 时，相应的 Jensen 余量至多 $`p(1-p)(x-y)^2/z`$，直接用 $`\log t\le t-1`$ 即得；$`z=0`$ 时余量为零。

设最小活跃层为 $`d+1`$。若 $`d=0`$，$`f_j`$ 有正下界，差为 $`O(1/n)`$。若 $`d\ge1`$，只需在 $`v=(n-j+1)/n\le1/2`$ 处检查。在 $`f_{j-1}>0`$ 时，其最低阶项给出 $`f_{j-1}\gg_\alpha v^d`$，差分公式给出 $`|f_{j-1}-f_j|\ll_\alpha v^{d-1}/n`$。这里用到对固定 $`d`$、整数 $`l\ge d`$，$`(l)_{\underline d}/l^d`$ 有正下界。又 $`p_j=v`$，所以放大 $`n^2`$ 后的余量为 $`O_\alpha(v^{d-1})`$。这给出一致有界性，连同内区间极限可知

```math
 n^2(D_n-D_{n+1})\longrightarrow \tfrac12\mathcal J(g_\alpha).
```

从 $`n`$ 求和至无穷便得固定层权的公式。

**再允许层权变动。** 取每个 $`n`$ 的最优 $`\alpha^{(n)}`$。用 $`\alpha^*`$ 作竞争者已得上界，由 (3) 及 §3 可知 $`\alpha^{(n)}\to\alpha^*`$。把它补零用于每个 $`N\ge n`$ 的 (2)。上述内区间的两条一致极限仍然成立，并且对 $`N\ge n`$ 一致：对任一 $`0<\epsilon<1/2`$，在 $`u\in[\epsilon,1-\epsilon]`$，下降幂比及其乘 $`N`$ 的一步差分，连同层前的系数 $`k`$ 一起，由 $`C_\epsilon k^2(1-\epsilon/2)^{k-2}`$ 控制。这由下降幂逐因子比较及差分恒等式直接得到。故先保留有限层、再放开时，尾部不影响极限。

丢掉内区间外全部非负 Jensen 余量，对 $`N\ge n`$ 求和，得到

```math
 \liminf_{n\to\infty}n[D_n(\alpha^{(n)})-D_\infty(\alpha^{(n)})]
 \ge \frac12\int_\epsilon^{1-\epsilon}
       u(1-u)\frac{g_s'(u)^2}{g_s(u)}\,du .
```

由 (3) 及 $`\epsilon\downarrow0`$ 得所求下界。这一步没有假设最优层数一致有界。

## 5. 只知道曲线的前半截：一个真拐弯能消掉薄层

给出任意固定长度 $`h`$ 的可行前缀 $`Q_1,\ldots,Q_h`$，其余名次不设限制。这里「可行」是指它来自某个有限系统；$`h`$ 不随 $`n`$ 改变。由[名次换算](Rank.md)可知

```math
 \alpha_i=i(2Q_i-Q_{i-1}-Q_{i+1})\quad(i<h),\qquad
 A=1-\sum_{i<h}\alpha_i,\qquad B=Q_h-Q_{h-1}.
```

剩下的未知量**恰好**只受

```math
 \sum_{k\ge h}\alpha_k=A,\qquad
 \sum_{k\ge h}\alpha_k/k=B
```

两条限制。因为 $`Q_j-Q_{j-1}=\sum_{k\ge j}\alpha_k/k`$，它们与已知层合在一起能还原全部前缀。

若 $`A=0`$，整条曲线已经确定。否则 $`B>0`$，令 $`m=\lfloor A/B\rfloor\ge h`$。保留已知层，把未知部分全部放到 $`m,m+1`$，权分别为

```math
 a=m((m+1)B-A),\qquad A-a .
```

记所得层律为 $`\widehat\alpha`$。则：

- 不限制标号数时，两个最小熵差的下确界均为 $`D_\infty(\widehat\alpha)`$，唯一最优层律就是 $`\widehat\alpha`$。
- **若在第 $`h`$ 猜以前有过真拐弯**，即某个 $`i<h`$ 有 $`2Q_i>Q_{i-1}+Q_{i+1}`$，那么对于每个充分大的有限 $`n`$，两个最小熵差都已经**准确等于** $`D_n(\widehat\alpha)`$，不需要随 $`n`$ 微调层权。这个条件对整数倒数 $`B/A`$ 也管用。

第一句完全沿用 (3)：让 $`\ell(t)=\log g_{\widehat\alpha}(e^{-t})`$，它是若干指数函数正组合的对数，仍凸。已知层的贡献自动相消；只在未知层上减去过 $`1/m,1/(m+1)`$ 的割线即可。

第二句多了一点。真拐弯使某个 $`i<h`$ 已固定为正，故 $`\widehat\alpha`$ 至少有两个不同的活跃层。于是 $`\ell`$ 和 $`\Phi`$ 都严格凸。在闭集

```math
 \{0\}\cup\{1/k:k\ge h,\ k\notin\{m,m+1\}\}
```

上，$`\Phi`$ 与上述割线之差有**严格正的最小值**。要把这点余量带回有限问题，必须证明连很大的未知层也跑不掉。

记 $`d+1<h`$ 为最小正权层，令 $`f_j=n b_j^{(n)}(\widehat\alpha)`$。在 $`1\le j\le n-d`$ 上，

```math
 c\left(\frac{n-j+1}{n}\right)^d\le f_j\le C,\qquad
 \sup_{h\le k\le n}
 \left|\mathbb E_{J\sim B^{(n)}_k}\log f_J-\Phi(1/k)\right|\to0 .
 \tag{5}
```

下界由最低层的下降幂直接给出，$`B_k^{(n)}`$ 只用到这个正支撑。说明一致收敛：若沿一列 $`k`$ 固定，$`(n-J)/n`$ 弱收敛到密度 $`k u^{k-1}`$ 的律，内区间上 $`f_j`$ 一致收敛于 $`g_{\widehat\alpha}((n-j)/n)`$。对任意 $`k`$，$`n-J+1`$ 是 $`k`$ 个不放回位置的最大值，故

```math
 \Pr\left(\log\frac n{n-J+1}>t\right)\le e^{-kt}
 \quad(t\ge0).
```

这既控制对数尾，也说明在 $`k\to\infty`$ 的子列上两边同趋于 $`\log g_{\widehat\alpha}(1)`$。任意子列总能再取这两类子列之一，得到 (5)。

在 $`1/k`$ 处用左边的期望作新高度，用 $`m,m+1`$ 的新高度重作割线。由 (5)，在整个 $`[0,1]`$ 上割线也一致收敛，故其余每个未知层都至少高出一份与 $`n`$ 无关的正余量 $`\eta`$。像 (3) 那样在有限名次律上展开相对熵，得

```math
 D_n(\alpha)-D_n(\widehat\alpha)
 \ge D(b^{(n)}(\alpha)\Vert b^{(n)}(\widehat\alpha))
    +\eta\sum_{k\ge h,\ k\notin\{m,m+1\}}\alpha_k .
```

没有在零点取导：末尾未用的格子对**每一份**候选都为零。若最右边没有多余层，两条约束又唯一确定余下两权。配合名次篇的同时锐例即得结论。

只有首猜率时，正支撑未必固定；[极薄第三层](Thin.md)正是从这个缺口里出现的。多看一小段曲线的作用，有时不只是把估计做准一点，而是使有限问题和极限问题从此选中完全相同的层。
