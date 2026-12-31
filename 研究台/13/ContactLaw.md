# 单侧平移的接触律：预算会断开，也能不猜支撑直接递推

[问题与唯一最优混合](Unused.md) · [不平移时的显式曲线](Normal.md) · [一般正态公式](Gaussian.md)

在空白与两个指定位的例子里，加入一个单次分数解不用的标号，相当于允许正态核向右平移。上篇证明，最优平移随预算单调增加。能否从最小预算开始，沿一条连续的接触曲线一直走到无穷？

**不总能。** 记价格参数为 $`\lambda=\tau(\log 2)/2>0`$。以下证明：

- 零平移的预算恰好占据一段非退化闭区间 $`[A,B]`$。预算边际有密度，并非只知道没有原子。
- 当 $`\lambda`$ 充分小时，**紧接 $`B`$ 之后必有一段空隙**。当 $`\lambda\ge2`$ 时，整个支撑则是 $`[A,\infty)`$。这里的 $`2`$ 是充分条件，不声称它是相变点。
- 在连续的正平移段上，给定左侧历史后，一条积分微分方程唯一决定后续轨迹。它不能直接跨越空隙。
- 对每个 $`\lambda>0`$，不必预判支撑形状。由同一个显式初值反复作一次积分更新，得到唯一最优混合的弱极限。经过 $`j`$ 步，费用误差至多为 $`(2\log(j+1)+C_\lambda)/(j+1)`$，常数在 §5 给出。每步都不再解优化问题。

## 1. 把接触点变成条件分布

以 $`\varphi,\Phi`$ 表示标准正态密度和分布函数。记

```math
 k_{t,b}(x)=\mathbf1_{\{x\le b\}}
       e^{tx-t^2/2-\lambda(b-x)},\qquad
 g_\mu(x)=\int k_{t,b}(x)\,\mu(dt,db),
```

其中平移 $`t\ge0`$，预算 $`b\in\mathbb R`$，$`\mu`$ 是二者的概率律。写

```math
 J(\mu)=-\int\varphi(x)\log g_\mu(x)\,dx,\qquad
 \mathcal U(\lambda)=\min_\mu J(\mu).
```

以下 $`\mu_*`$ 是[上篇 §2](Unused.md)的唯一最优混合，$`\rho`$ 是它的预算边际，$`g=g_{\mu_*}`$。记

```math
 K(t,b)=\int k_{t,b}(x)\frac{\varphi(x)}{g(x)}\,dx\le1 .
```

上篇给出以下事实：$`g`$ 连续且处处为正，$`\rho`$ 无原子，支撑 $`\mathcal B`$ 有下界且向上无界。在支撑上有唯一的平移 $`t=t(b)`$，随 $`b`$ 不减，在正平移部分严格增加。零平移有正质量，平移向上无界。支撑上的每一点都接触，即

```math
 K(t,b)=1,\qquad g(b)=\varphi(b-t)/\lambda,\qquad
 0\le t\le b_+ . \tag{1}
```

每个预算至多一个接触平移，故 $`t`$ 在 $`\mathcal B`$ 上连续：在有限预算附近它有界，而子列极限仍接触。

在接触点上定义密度

```math
 p_{t,b}(x)=k_{t,b}(x)\varphi(x)/g(x).
```

由 (1)，它的积分已经是一。先抽 $`(t,b)\sim\mu_*`$，再按此密度取 $`X`$，则 $`X`$ 的边际正是标准正态。记条件均值和方差为 $`m_{t,b},v_{t,b}`$。关于平移求导得

```math
 t=(m_{t,b})_+,\qquad
 \Pr_{t,b}(b-X\ge u)=e^{-\lambda u}K(t,b-u)\le e^{-\lambda u}
 \quad(u\ge0). \tag{2}
```

第一式在 $`t=0`$ 时用右导数不大于零。第二式是截断核的直接相除。特别地，$`t>0`$ 时 $`0<b-t\le1/\lambda`$；即便 $`t=0`$，也有 $`b\le1/\lambda`$。

### 零平移段没有内部缺口

设 $`A`$ 是支撑的最低预算，$`B`$ 是其中零平移的最高预算。由无原子性和单调性，$`A<B<\infty`$。若两者之间有空隙，取其两端 $`b_1<b_2`$。在空隙中

```math
 e^{-\lambda x}g(x)=\int_{b\ge b_2} e^{tx-t^2/2-\lambda b}\,\mu_*(dt,db)
```

是对数凸函数。因此 $`\varphi/g`$ 在其上严格对数凹，两端由 (1) 都等于 $`\lambda`$，中间必严格大于 $`\lambda`$。于是

```math
 K(0,b_2)=e^{-\lambda(b_2-b_1)}K(0,b_1)
 +\int_{b_1}^{b_2} e^{-\lambda(b_2-x)}\frac{\varphi(x)}{g(x)}\,dx>1,
```

矛盾。所以 $`[A,B]`$ 整段接触，且 $`g(x)=\varphi(x)/\lambda`$。

## 2. 局部生长方程与预算密度

对 $`x`$ 在任一紧区间上，$`g(x+h)-g(x)\le C h`$（$`h>0`$ 充分小）。事实上，向右移动会删去一部分核，剩余核的导数由 $`(\lambda+t)e^{tx-t^2/2}`$ 控制，局部关于 $`t\ge0`$ 一致有界。$`\log g`$ 也有这样的单侧上界。对两个正平移支撑点 $`b_1<b_2`$，写 $`y_i=b_i-t(b_i)>0`$，则

```math
 \log g(b_2)-\log g(b_1)
 =\tfrac12(y_1+y_2)\big[t(b_2)-t(b_1)-(b_2-b_1)\big]. \tag{3}
```

在任一紧区间内，正平移点的 $`y_i`$ 一致远离零。否则取极限，正平移点的条件均值为 $`t`$，于是极限点的条件均值将等于截点 $`b`$，与 $`X<b`$ 几乎处处矛盾。这里及以下，接触点上的矩随参数连续，因为 $`g`$ 在左尾至少为 $`c e^{C x}`$，在紧区间有正下界。

故 $`t`$ 在正平移支撑上局部 Lipschitz。若这些点从右侧聚到 $`B`$，同一论证给出 $`B>0`$，估计延伸到 $`B`$。在零平移段上 $`g`$ 本来就光滑；空隙内则可直接对核积分，导数在紧区间一致有界。将两端空隙与中间的支撑点分开比较，知 $`g`$ 在整条实轴上局部 Lipschitz。

记

```math
 \bar t(x)=\frac{\int t\,k_{t,b}(x)\,\mu_*(dt,db)}{g(x)} .
```

对每一枚核求分布导数，除去普通导数 $`(\lambda+t)k_{t,b}`$，在截点还要减去质量 $`e^{tb-t^2/2}`$ 的点质量。按混合求和并用 (1)，得

```math
 dg=(\lambda+\bar t)g\,dx-\frac{\lambda g}{\varphi}\,d\rho .
```

这证明了 $`\rho`$ 的绝对连续性及公式

```math
 \boxed{\quad \frac{d\rho}{dx}=
 \frac{\varphi(x)}{\lambda}
       [\lambda+\bar t(x)-(\log g)'(x)] .\quad} \tag{4}
```

**生长方程。** 在正平移支撑点，$`K_t=0`$，下标表示偏导。此时 $`K_{tt}=v_{t,b}-1`$，$`K_{tb}=\lambda(b-t)`$。沿支撑取趋于该点的其他支撑点，它们存在是因为 $`\rho`$ 无原子。对 $`K_t`$ 作一阶展开，利用刚证的 Lipschitz 界及 $`K_{tb}>0`$ 可知 $`K_{tt}\ne0`$；由极大性必有 $`v_{t,b}<1`$。所以沿支撑的差商有极限，在任何连续的正平移段上有

```math
 \boxed{\quad t'(b)=
 \frac{\lambda(b-t(b))}
 {1-\displaystyle\int_{-\infty}^b
      (x-t(b))^2 e^{-\lambda(b-x)}
             \frac{\varphi(x-t(b))}{g(x)}\,dx},
 \qquad g(b)=\frac{\varphi(b-t(b))}{\lambda} .\quad} \tag{5}
```

若正平移支撑从右聚到 $`B`$，由连续性也有 $`K_t(0,B)=0`$，同一差商推导在 $`B`$ 仍成立。

给定起点平移和左侧的 $`g`$，(5) 在分母保持正的连续段上至多有一个解。确实，在任一足够短的闭区间上，分母有正下界；旧历史的积分对当前 $`t`$ 局部 Lipschitz，新历史中的 $`g`$ 由 (5) 第二式给出，且远离零。故两条解的导数差至多为过去平移差上确界的常数倍，积分并用 Grönwall 不等式即得唯一性。要注意，**只给起点的两个坐标，不等于给了左侧历史**；并且只有在支撑段上才能用 (5)，在空隙里继续套它会强行加入不该出现的接触。

## 3. 小价格时，第一段之后必定断开

以下用反证，设沿 $`\lambda\downarrow0`$ 的一列价格，正平移支撑都从右聚到 $`B`$。先定位最低预算 $`A`$。

在 $`x\le A`$ 上，$`e^{-\lambda x}g(x)`$ 不减，因为所有预算尚在积分中。由 $`K(0,A)=1`$ 得

```math
 1\ge\Phi(A)/g(A),\qquad g(A)=\varphi(A)/\lambda .
```

又 $`g(A)\le e^{A^2/2}`$，故 $`|A|\to\infty`$。可能趋向负无穷吗？由[上篇 §3](Unused.md)，$`\mathcal U(\lambda)\to0`$。$`\varphi g`$ 总质量至多一，故由相对熵趋零知 $`\int|g-1|\varphi\to0`$（可把所缺质量补到一个额外点）。于是对充分小的 $`\lambda`$，在 $`[-1,0]`$ 中有一点 $`x`$ 满足 $`g(x)\ge1/2`$。在该点来自 $`t>2`$ 的贡献至多为 $`e^{-2}`$。故

```math
 \int_{b\ge-1,\ t\le2} e^{-t^2/2-\lambda b}\,d\mu_*
 \ge\tfrac12-e^{-2}.
```

这给所有 $`x\le-1`$ 上的一致下界 $`g(x)\ge c e^{3x}`$。若 $`A\to-\infty`$，便有 $`K(0,A)\le\int_{-\infty}^A\varphi/g\to0`$，矛盾。因此 $`A\to+\infty`$。

令 $`p=p_{0,B}`$。由于假设在 $`B`$ 处连续转入正平移，$`p`$ 均值为零，方差至多为一。写 $`\Delta=B-A`$，由 (2) 有 $`\lambda B\le1`$。在 $`x<A`$ 时 $`p'/p=-x-\bar t(x)`$，在 $`A<x<B`$ 时 $`p(x)=\lambda e^{-\lambda(B-x)}`$。对 $`p'`$ 与 $`xp'`$ 分部积分，用 $`p(B-)=\lambda`$ 和零均值得到

```math
 \begin{aligned}
 c_B:=1-\operatorname{Var}_{p}X
 &=\lambda\Delta-\int_{-\infty}^A(A-x)\bar t(x)p(x)\,dx\\
 &\hspace{15mm}-\int_A^B(x-A)(x+\lambda)p(x)\,dx .
 \end{aligned} \tag{6}
```

也可直接对 $`(x-A)p'`$ 积分得到这同一个式子。因 $`A>0`$ 且 $`p\ge\lambda/e`$ 于 $`[A,B]`$，

```math
 0<c_B\le\lambda\Delta-\frac{\lambda A}{2e}\Delta^2,
 \qquad \Delta\le 2e/A .
```

于是 $`g(B)=g(A)e^{-A\Delta-\Delta^2/2}`$ 一致远离零。又 $`\bar t(B)=O(B)`$：在其分子里，$`t\le2B+1`$ 的部分至多为 $`(2B+1)g(B)`$，剩余部分的被积函数至多为 $`t e^{-t/2}`$。

现在比较从右边支撑点逼近时的斜率。沿 (5) 的差商推导，

```math
 \lim_{\substack{h\downarrow0\\B+h\in\mathcal B}}
 \frac{t(B+h)}h=\frac{\lambda B}{c_B}\ \ge\ \frac B\Delta .
```

右端随 $`\lambda\downarrow0`$ 趋于无穷。另一方面，把 $`g(B+h)`$ 中已删掉的核也算回去，只会增大其值，所以

```math
 \log g(B+h)-\log g(B)
 \le(\lambda+\bar t(B))h+o(h).
```

由 (3)，同一个斜率至多为 $`1+(\lambda+\bar t(B))/B=O(1)`$。矛盾。这里先在每个给定价格上取差商极限，再沿价格序列比较，未要求对两种小量作一致 Taylor 展开。故所有充分小的正价格在 $`B`$ 之后都有真正的预算空隙。

## 4. 大价格时，任何空隙都不可能

设 $`\lambda\ge2`$。若有空隙，取两端支撑点 $`b_1<b_2`$，记平移为 $`t_i`$，$`y_i=b_i-t_i`$，$`\Delta=b_2-b_1,\ \delta=t_2-t_1`$。由 §1 知 $`t_2>0,\ \delta>0`$。在空隙中不删任何核，因而

```math
 \lambda\Delta\le\log g(b_2)-\log g(b_1)
   =\tfrac12(y_1^2-y_2^2). \tag{7}
```

**先排除从负预算直接跨到正平移。** 若 $`b_1\le0`$，则 $`t_1=0,\ b_2>0`$，(7) 迫使 $`b_1<-2\lambda`$。所有零平移预算都不超过 $`b_1`$。记 $`X_-=\max(-X,0)`$。零平移部分对 $`\mathbb E X_-^2`$ 的贡献至多为

```math
 \mathbb E[X^2\mathbf1_{\{X\le-2\lambda\}}]\le\frac{3}{8\lambda^2},
```

因为 $`X`$ 的边际是标准正态，其负半轴四阶矩为 $`3/2`$。

在任一正平移接触点，置 $`Y=b-X,\ u=\lambda\mathbb E_{t,b}Y`$。有 $`b\ge\mathbb E_{t,b}Y`$，且 (2) 给 $`\Pr(\lambda Y>v)\le e^{-v}`$。一方面用 Cauchy 不等式和三阶矩，另一方面用 $`(\lambda Y-u)_+`$ 的尾积分，得

```math
 \lambda^2\mathbb E_{t,b}X_-^2
 \le \min\{\sqrt{6u},\,2e^{-u}\}\le\tfrac32 .
```

末步在 $`u\le1/3`$ 时用第一项，否则用 $`e^u\ge1+u`$。于是 $`\mathbb E X_-^2\le15/(8\lambda^2)<1/2`$，矛盾。

**再看两个正预算之间。** 这时 $`0<y_i\le1/\lambda`$。由 (7)

```math
 \delta\ge(1+\lambda^2)\Delta,\qquad
 \Delta\le\lambda^{-3},\qquad
 \delta\le(1+\lambda^{-2})/\lambda . \tag{8}
```

第一式用 $`y_1-y_2=\delta-\Delta`$；再用 $`\delta\le\Delta+1/\lambda`$ 得后两式。

设两端条件均值为 $`m_1=t_1-d,\ m_2=t_2`$，$`d\ge0`$。从第二个后验中只保留 $`X\le b_1`$ 的部分，其概率记作 $`r`$，归一后的均值为 $`\widetilde m`$。这份分布正好是第一个后验按 $`e^{\delta X}`$ 倾斜的结果。倾斜参数从零增至 $`\delta`$ 时，均值的导数是方差。因为向右倾斜只会使 $`b_1-X`$ 的二阶矩更小，由 (2) 得

```math
 m_1\le\widetilde m\le m_1+2\delta/\lambda^2 .
```

另一方面，直接相除和 Jensen 给出

```math
 r=e^{-\lambda\Delta-\delta t_1-\delta^2/2}
         \mathbb E_{t_1,b_1}e^{\delta X}
 \ge e^{-\lambda\Delta-\delta d-\delta^2/2}.
```

故

```math
 (1-2/\lambda^2)\delta+d
 \le t_2-\widetilde m
 \le (1-r)(b_2-\widetilde m)
 \le(\lambda\Delta+\delta d+\delta^2/2)(\Delta+1/\lambda).
```

由 (8)，右侧 $`d`$ 的系数至多为 $`(1+\lambda^{-2})^2/\lambda^2<1`$。消去 $`d`$，再除以 $`\delta`$、乘 $`\lambda^2`$ 并用 (8)，得到

```math
 \lambda^2-2\le 1+\tfrac12(1+\lambda^{-2})^2<2 .
```

左边至少为二，矛盾。两类空隙均被排除，支撑必为整个 $`[A,\infty)`$。

## 5. 不需要知道断点的确定递推

局部方程必须知道一段历史。下面改用全局积分递推，初值不依赖任何未知最优量。记 $`\mathcal D(\lambda)`$ 为[无平移曲线](Normal.md)中 $`v=\lambda`$ 的显式价格，令

```math
 \begin{aligned}
 \mu_0(dt,db)&=\tfrac12 e^{-t-|b|}\mathbf1_{\{t\ge0\}}\,dt\,db,\\
 g_j&=g_{\mu_j},\qquad
 \mu_{j+1}(dt,db)=
 \left[\int k_{t,b}(x)\frac{\varphi(x)}{g_j(x)}\,dx\right]\mu_j(dt,db).
 \end{aligned} \tag{9}
```

每一步自动归一，保留满支撑。它只用当前密度求积分再相乘。写 $`J_j=J(\mu_j)`$，则

```math
 \boxed{\quad
 0\le J_j-\mathcal U(\lambda)
 \le\frac{2\log(j+1)+C_\lambda}{j+1},\qquad
 C_\lambda=7+\lambda+\frac{\mathcal D(\lambda)+1}{\lambda}.
 \quad} \tag{10}
```

而且 $`\mu_j`$ 弱收敛于 $`\mu_*`$，$`g_j`$ 在紧区间上一致趋于 $`g`$。所以不但能得到最优值，还能恢复支撑上的平移：给定正预算支撑点 $`b`$，由 (1)

```math
 t(b)=b-\sqrt{2\log\frac{1}{\lambda\sqrt{2\pi}\,g(b)}} .
```

负预算和零预算只能用零平移。有限步的混合仍有满支撑，不能把有限步的非零密度误当作极限支撑。

### 为什么递推收敛

令 $`\mathsf K_{t,b}(dx)=k_{t,b}(x)\varphi(x)\,dx`$，它是总量不超过一的测度。给任意第一边际为 $`\varphi(x)dx`$、参数边际为 $`\nu`$ 的联合律 $`P`$，写

```math
 C(P)=D(P\Vert\nu\,\mathsf K).
```

这里 $`\nu\,\mathsf K`$ 指先按 $`\nu`$ 取参数再乘上述核，$`D`$ 为对数密度比关于第一份测度的积分。将 $`\mu_j\,\mathsf K`$ 除以 $`g_j(x)`$ 得联合概率律 $`P_j`$，其参数边际正是 $`\mu_{j+1}`$。积分合法：满支撑使 $`g_j`$ 在紧区间有正下界、左尾至少为 $`c_j e^{C_j x}`$，故 (9) 的乘数有限且严格正。初值费用也有限，直接取 $`0\le t\le1`$ 和 $`x_+\le b\le x_++1`$ 即给出 $`g_0(x)\ge c e^{-C(1+|x|)}`$。

对密度比分解两次，有

```math
 \begin{aligned}
 J_j&=C(P_j)+D(\mu_{j+1}\Vert\mu_j)
       \ \ge\ J_{j+1},\\
 C(P)+D(\nu\Vert\mu_j)
 &=J_j+D(P\Vert P_j)
 \ \ge\ J_j+D(\nu\Vert\mu_{j+1}).
 \end{aligned} \tag{11}
```

第一行用 $`C(P_j)`$ 投影到 $`x`$，第二行投影到参数。这里只在左边有限时使用分解；从 $`J_0<\infty`$ 开始，第一行逐步保证下个费用有限，第二行则从 $`D(\nu\Vert\mu_0)<\infty`$ 开始传递。求和与单调性给

```math
 J_j\le C(P)+\frac{D(\nu\Vert\mu_0)}{j+1}.
 \tag{12}
```

**不能直接把最优参数律代入 (12)。** 它集中在曲线上，对二维初值奇异。取本篇 §1 的最优联合律 $`P_*`$。由 (2) 和条件 Jensen，

```math
 \mathbb E_* t^2\le\mathbb E X_+^2=\tfrac12,\qquad
 C(P_*)=\mathcal U(\lambda)
 =I_*(X;t,b)+\lambda\mathbb E_*(b-X)-\tfrac12\mathbb E_*t^2 .
```

末式用 $`\mathbb E_*(tX)=\mathbb E_*t^2`$；因 $`b-X\ge0`$，且 $`tX`$ 可积，两项非负费用都有限。于是
$`\mathbb E_* |b|\le1+(\mathcal D(\lambda)+1/4)/\lambda`$。

给最优参数 $`t,b`$ 分别加上独立的 $`[0,h]`$ 均匀扰动，$`0<h\le1`$，记录 $`X`$ 不动。记新联合律和参数律为 $`P^h,\nu^h`$。预算只向上移动，原来允许的 $`X\le b`$ 全部仍合法。保留新旧两份参数先作相对熵比较，再扔掉旧参数，得

```math
 C(P^h)\le\mathcal U(\lambda)
     +\tfrac h2(\lambda+\mathbb E_*t)+h^2/6 .
```

具体地，在参考测度中先按同一扰动规则生成新旧参数，再对新参数用 $`\mathsf K`$。若增量为 $`v,w`$，旧核与新核的对数比在原支撑上为 $`\lambda w+v(t-X)+v^2/2`$，平均即得上式。

$`\nu^h`$ 对面积的密度至多为 $`h^{-2}`$，故

```math
 D(\nu^h\Vert\mu_0)
 \le2\log(1/h)+\log2+\mathbb E_*[t+|b|]+2h .
```

取 $`h=1/(j+1)`$ 代入 (12)，用 $`\mathbb E_*t\le1`$，得到 (10)。

### 从费用收敛到混合律收敛

在参数空间的紧化上任取收敛子列。对任一紧支撑连续函数，积分 $`\int f\,d\mathsf K_{t,b}`$ 随有限参数连续，任一参数逃向无穷时趋零。因此在有限部分得到一份总量至多一的参数律 $`\mu'`$ 所对应的核混合。对 $`x`$ 轴也作紧化，相对熵下半连续性给出 $`J(\mu')\le\liminf J_j=\mathcal U(\lambda)`$。若参数质量只剩 $`r<1`$，则 $`r=0`$ 时费用无穷；$`r>0`$ 时除以 $`r`$ 可将费用再降低 $`-\log r`$，同样矛盾。故没有质量逃走，由[最优混合唯一性](Unused.md)知 $`\mu_j\Rightarrow\mu_*`$。

**还可以直接控制曲线误差。** 由 $`K(t,b)\le1`$，按 $`\mu_j`$ 平均可得 $`\int\varphi\,g_j/g\le1`$。用 $`-\log u\ge 2(1-\sqrt u)`$ 即有

```math
 \int\varphi\left(\sqrt{g_j/g}-1\right)^2\le J_j-\mathcal U(\lambda).
```

在任一固定紧区间及其左右各一单位的邻域上，$`g_j,g\le e^{x^2/2}`$，而 $`\varphi`$ 有正下界。故 $`g_j-g`$ 在该邻域的平方积分至多是右端乘固定常数。由 §2 开头的估计，$`g_j`$ 向右增长的速率有与 $`j`$ 无关的上界，而 $`g`$ 局部 Lipschitz。若 $`g_j-g`$ 在某点为 $`d>0`$，则在该点左边一段与 $`d`$ 成正比的区间上仍至少为 $`d/2`$。若该点为 $`-d<0`$，改看右边即可。因而

```math
 \sup_{|x|\le R}|g_j(x)-g(x)|
 \le C_{\lambda,R}\big[J_j-\mathcal U(\lambda)\big]^{1/3}.
```

这也给出了远离预算零点的紧区间上、已知支撑点的平移逼近速度：由 §2，那里 $`b-t(b)`$ 一致为正，故反解平移的平方根在相应范围内是 Lipschitz 的。这里说的是正预算；非正预算的平移本来就为零。
