# 真图何时脱离名单上界：唯一分界与脱离尺度

[图染色主文](README.md) · [阈值换算](Bridge.md) · [小信息量端](Small.md) · [名单定理](../Harmonic.md)

**只有一个分界。** 随着图熵从大到小，真图的最坏染色熵一旦严格低于名单上界，便不会再回到上界。刚刚脱离时有两个不同的尺度：如果照搬名单问题的最坏分数分布，一次阈值调整就能省下与参数偏离量同阶的熵；真图却可以调整自己的分布，使损失比任何固定幂都小。

以下用自然对数。记 $`c=\log2`$，$`E_j=H_{j-1}`$ 为第 $`j-1`$ 个调和数。沿用[图染色主文](README.md)的记号，写成未归一化形式

```math
 q_j=e^{-\lambda E_j},\quad Z=\sum_{j\ge1}q_j,\quad
 F_\lambda=\frac1Z\sum_{j\ge1}q_j E_j,\quad
 b_j(t)=Z P_{\mu_\lambda}^{t}(j),\qquad
 D(\lambda,t)=\sum_{j\ge1}(q_j\log q_j-b_j(t)\log b_j(t)).
```

$`t\in[0,1/2]`$ 是**只在第一次试色**用的阈值；$`D/Z`$ 是改用这次试色以后的熵减去原熵。故负值才有利于给定的图降低染色熵。名单上界记为 $`C`$，真图上确界记为 $`\Gamma`$。

## 一、结论

**分界定理。** 存在唯一的 $`\lambda_*\in(1+c/2,2)`$，使得对所有 $`\lambda>1`$，

```math
 \boxed{\quad \Gamma(F_\lambda)=C(F_\lambda)
              \iff \lambda\le\lambda_*.\quad} \tag{1}
```

因 $`F_\lambda`$ 严格递减，这也就是对 $`F>0`$，取等当且仅当 $`F\ge F_*=F_{\lambda_*}`$。横坐标零点单列，两个量都为零。

不必预先猜是哪一个阈值先起作用。置 $`a=1+c/2`$，分界可由单个显式极限确定：

```math
 \boxed{\displaystyle
 \lambda_* = a+\lim_{R\to\infty}\int_a^2
 \exp\!\left(-R\int_0^{1/2}[-D(\lambda,t)]_+\,dt\right)d\lambda .
 } \tag{2}
```

还有一个不含正部的表述：在 $`a<\lambda<2`$ 上，

```math
 \lim_{R\to\infty}\frac1R
 \log\int_0^{1/2}\exp\!\left(-R D(\lambda,t)/t^2\right)\,dt=0
 \tag{3}
```

有且仅有一个解，正是 $`\lambda_*`$。除恒等的 $`t=0`$ 外，分界时的接触点

```math
 \mathcal T=\{0<t\le1/2:D(\lambda_*,t)=0\}
```

非空且有限，每一点都满足 $`D_t=0,\ D_\lambda<0`$。本文证明的是**参数分界唯一**，不预设接触阈值也必须唯一。

**刚脱离的代价。** 令 $`k`$ 为 $`\mathcal T`$ 中 $`D(\lambda_*,\cdot)`$ 的最大消失阶数，因而 $`2\le k<\infty`$。写 $`\varepsilon=\lambda-\lambda_*>0`$，

```math
 G(\varepsilon)=C(F_\lambda)-\Gamma(F_\lambda).
```

存在常数 $`A,B>0`$，充分小的 $`\varepsilon`$ 满足

```math
 \boxed{\quad
  e^{-A\varepsilon^{-1/k}}
       \ \le\ G(\varepsilon)\ \le\
  e^{-B\varepsilon^{-1/k}} .
 \quad} \tag{4}
```

尤其

```math
 \lim_{\varepsilon\downarrow0}
 \frac{\log\log(1/G(\varepsilon))}{\log(1/\varepsilon)}=\frac1k .
```

换成 $`F_*-F`$ 作偏离量，结论不变，因为 $`F'_{\lambda_*}`$ 是非零的负方差。第七节先给出略弱的下界，第九节再去掉指数中多出的对数。结果也可以写得完全不涉及未知的消失阶。令

```math
 V(\lambda)=\int_0^{1/2}[-D(\lambda,t)]_+\,dt.
```

同一个积分既定位分界，也度量离开分界后的代价：

```math
 \boxed{\qquad
 \log\frac1{G(\varepsilon)}
 \asymp \frac{\varepsilon}{V(\lambda_*+\varepsilon)}
 \asymp \varepsilon^{-1/k}.
 \qquad}
```

## 二、一次切割的账本

设 $`f=f_\lambda`$ 是主文中正随机变量 $`S`$ 的密度，$`p=1-e^{-S}`$。记

```math
 x=-\log(1-t),\qquad y=-\log t,\qquad
 A=\int_0^x f(s)\,ds,\qquad B=\int_y^\infty \frac{f(s)}{e^s-1}\,ds .
```

本节至第五节的 $`A,B`$ 指两端移动的质量，不是 (4) 的常数。$`t>0`$ 时 $`0<x\le c\le y`$。记 $`\delta_j=b_j-q_j`$。在低端，一次切割把原本第一次就成功的那份质量挪到以后，条件于 $`p`$ 的后续等待律是 $`g_p(j)=p(1-p)^{j-1}`$。在高端方向相反。由 $`Z\,d\mu_\lambda=f(s)\,ds/p`$，有

```math
 \delta_1=B-A,\qquad
 \delta_{j+1}=\int_0^x g_{1-e^{-s}}(j) f(s)\,ds
         -\int_y^\infty g_{1-e^{-s}}(j)\frac{f(s)}{e^s-1}\,ds .
 \tag{5}
```

特别地，后续坐标全部正增量之和至多为 $`A`$，全部负增量的绝对值之和至多为 $`B`$；$`b_2,b_3,\ldots`$ 递减，$`b_{j+1}\le q_j`$。

以下先限定 $`a\le\lambda\le2`$。由主文的密度微分不等式及互补比较，

```math
 \frac{t}{1-t}<\frac{f(y)}{f(x)}\le\frac{1-t}{t}\quad(0<t<1/2).
 \tag{6}
```

左边用 $`f(s)e^s s^{1-\lambda}`$ 不减且 $`\lambda>1`$。这说明主文第 4 节的单阈值充要条件适用。特别地，对 $`j\ge2`$，切割后任意 $`j`$ 色的总质量都不大于原来前 $`j`$ 色的总质量。故

```math
  B-A\le q_2-b_2,\qquad
  B\le A,\ t>0\ \Longrightarrow\ D(\lambda,t)>0.
 \tag{7}
```

第二式的严格性来自 $`b_2<q_2`$：若第一项也不增，重新排序的向量仍被原向量优序支配，且不是它的置换。

为核实此断言并控制后续损失，直接对 (5) 求 $`t`$ 导数：

```math
 \partial_t\delta_{j+1}
  =t(1-t)^{j-2} f(x)-t^{j-1} f(y),\qquad j\ge1.
```

所以 $`b_2`$ 严格减小，$`b_j\ge q_j`$ 对 $`j\ge4`$ 成立。还有

```math
 -\partial_t\delta_3\le t(1-t)(-\partial_t\delta_2)
                     \le (-\partial_t\delta_2)/4 .
```

第一步化简即 $`t f(y)\le(1-t) f(x)`$。由于 $`q_3/q_2=e^{-\lambda/2}>1/4`$，所有 $`j\ge2`$ 满足 $`b_j/q_j\ge b_2/q_2`$。

记 $`\tau=\log(q_2/b_2)`$。有 $`0<\tau<\log3`$。事实上 $`b_2(t)\ge b_2(1/2)=\int_0^c f`$。由 $`f(s)e^{s/2}s^{1-\lambda}`$ 不增及 $`\lambda\le2`$，

```math
 \int_0^c f(s)\,ds\ge c f(c)/2,\qquad
 \int_c^\infty e^{-s}f(s)\,ds
 \le \tfrac12 f(c)\left(\tfrac23+\tfrac4{9c}\right).
```

而 $`q_2=\int_0^\infty e^{-s}f(s)\,ds`$，由 $`c>2/3`$ 得 $`q_2/b_2<3`$。

## 三、密度随乘子移动的速度

本节证明所需的两条定量不等式。记

```math
 d(s)=\partial_\lambda\log f_\lambda(s).
```

在 $`a\le\lambda\le2`$ 上，

```math
 \boxed{\qquad d'(s)\ge \frac1{2\sinh(s/2)},\qquad
            -d(c)\le \frac15+\frac35\lambda.\qquad} \tag{8}
```

这里撇号是 $`s`$ 导数。第一条不只给出似然比的单调性，还控制两端相对于中点的移动幅度。

### 3.1 正则性与对数凹性

将主文的拉普拉斯指数核拆成

```math
 \frac1{e^s-1}=\frac{e^{-s}}s+e^{-s}h(s),\qquad
 h(s)=\frac1{1-e^{-s}}-\frac1s .
```

$`h`$ 在零点可去，正半轴上为正且有界。第一项给出率 1、形状 $`\lambda`$ 的 Gamma 变量（对拉普拉斯变量求导即得）；第二项给出与它独立的复合泊松和，强度测度为 $`\lambda e^{-s}h(s)\,ds`$。故 $`f>0`$。为明确以下微分的合法性，写 $`b=\int_0^\infty e^{-s}h(s)ds`$，其卷积展开是

```math
 f_\lambda(s)=
 \frac{e^{-b\lambda-s}s^{\lambda-1}}{\Gamma_{\rm E}(\lambda)}
 \sum_{j\ge0}\frac{(\lambda s)^j}{j!}
 \int_{\substack{u_i\ge0\\ \sum u_i<1}}
 (1-\textstyle\sum u_i)^{\lambda-1}\prod_{i=1}^j h(su_i)\,du .
```

$`\Gamma_{\rm E}`$ 是欧拉 Gamma 函数，零维积分取 1。积分在每个正实点附近都有复解析延拓，级数局部一致收敛：取 $`\operatorname{Re}\lambda>1`$ 的紧邻域，$`h`$ 在所用紧段附近有界，积分以常数的 $`j`$ 次幂除以 $`j!`$ 控制。故 $`s>0,\lambda>1`$ 上实解析，零端是 $`s^{\lambda-1}`$ 乘非零解析因子。对 $`\lambda`$ 求导在 $`L^1`$ 中也成立：Gamma 密度的导数只多一个对数和常数，泊松和可按总变差范数逐项求导。以下 $`s`$ 导数与 $`\lambda`$ 导数不混用。

记 $`k_0(s)=s/(e^s-1)`$、$`r=f'/f`$。从主文卷积式 $`sf=\lambda(f*k_0)`$ 得

```math
 r(s)=\frac{\lambda-1}{s}+
   \mathbb E_s[(\log k_0)'(v)],\qquad
 d\Pr_s(v)=\frac{f(s-v)k_0(v)}{(f*k_0)(s)}\,dv,\quad0<v<s .
```

后一项的导数为 $`\operatorname{Cov}_s((\log k_0)'(v),r(s-v))`$，因为 $`f(0)=0`$ 且 $`f'`$ 在零端可积。$`(\log k_0)'`$ 递减，这是由
$`(\log k_0)''=-1/v^2+1/(4\sinh^2(v/2))<0`$ 得到。零端展开给 $`r'(s)<0`$ 在充分小的正区间成立；若有第一个 $`r'=0`$ 的点，那里 $`r(s-v)`$ 对 $`v`$ 递增，协方差非正，仍有 $`r'(s)\le-(\lambda-1)/s^2<0`$，矛盾。故全部正半轴有

```math
 r'(s)\le-(\lambda-1)/s^2.
 \tag{9}
```

### 3.2 乘子导数

对拉普拉斯变换求乘子导数可得

```math
 \partial_\lambda f(s)=
 \int_0^\infty \frac{f(s-v)-f(s)}{e^v-1}\,dv ,
 \tag{10}
```

其中负半轴上 $`f=0`$。确实，由主文的 $`r`$ 上下界和零端展开，$`f'`$ 可积，平移差的 $`L^1`$ 范数至多为 $`v\|f'\|_1`$；故可交换积分，取拉普拉斯变换后与导数完全相同。正半轴上的连续性使等式逐点成立。除以 $`f(s)`$ 再求 $`s`$ 导数，得到

```math
 d'(s)=\int_0^s\frac{f(s-v)}{f(s)}
            \frac{r(s-v)-r(s)}{e^v-1}\,dv .
```

在 $`v=0`$ 用导数差抵消，在 $`v=s`$ 用 $`f(0)=0`$ 和 $`f'`$ 局部可积。由 (9)，括号至少为 $`(\lambda-1)v/[s(s-v)]`$；由主文的比较，密度比至少为 $`(1-v/s)^{\lambda-1} e^{v/2}`$。再用 $`v/[2\sinh(v/2)]`$ 递减，积分即得 (8) 第一式。

取 $`s=c`$，用同一个密度比下界和 $`\int_c^\infty (e^v-1)^{-1}dv=c`$，得到

```math
 -d(c)\le-\log c+
 \int_0^1\frac{1-(1-u)^{\lambda-1}}u\,du+
 \frac{c^2}{24\lambda(\lambda+1)} .
```

这里把 $`1/v`$ 加进再减去，使用
$`\int_0^c[(e^v-1)^{-1}-1/v]dv=-c-\log c`$，以及
$`v/[2\sinh(v/2)]\ge1-v^2/24`$（将 $`\sinh x/x`$ 的幂级数与 $`1/(1-x^2/6)`$ 比较）。$`c>56/81`$ 由 $`\log2=2\,\operatorname{arctanh}(1/3)`$ 的前两项得到，故 $`-\log c<3/8`$，连同最后一项小于 $`2/5`$。中间积分关于 $`\lambda`$ 凹，值在 2 处为 1，导数在 2 处是 $`\sum_{j\ge2}j^{-2}>3/5`$（留前两项，再用积分下界）。取 2 处切线便得 (8) 第二式。

## 四、每个阈值只能向一个方向穿过等号

固定 $`0<t\le1/2`$。以下点号表示 $`\lambda`$ 导数，$`d_0=d(c)`$。从 (5)、(8) 可知

```math
 \partial_\lambda\big(\delta_1/f_\lambda(c)\big)>0.
 \tag{11}
```

因为低端取的是比 $`d_0`$ 小的对数导数，高端取的是比 $`d_0`$ 大的对数导数。我们将证明，在 $`\delta_1\ge0`$ 的范围内还有

```math
 \boxed{\qquad
 \partial_\lambda\frac{D(\lambda,t)}{\lambda f_\lambda(c)}<0 .
 \qquad} \tag{12}
```

设 $`u_j=b_j/q_j`$，写 $`K(u)=u\log u-u+1,\ R(u)=u-1-\log u`$。用 $`\sum b_j=\sum q_j`$，直接求导整理得

```math
 \begin{aligned}
 \dot D-(d_0+1/\lambda)D
    &=-W+\sum_j q_j\left[\frac{K(u_j)}\lambda+
                       (-d_0-E_j)R(u_j)\right],\\
 W&=\sum_j(\dot\delta_j-d_0\delta_j)\log b_j .
 \end{aligned} \tag{13}
```

例如 $`D=\lambda\sum_j E_j\delta_j-\sum_j q_j K(u_j)`$，而
$`-\sum_j\delta_j\log b_j=D-\sum_j q_j R(u_j)`$。在固定 $`t>0`$ 的邻域，$`b_{j+1}`$ 与 $`q_j`$ 的差及其任意固定阶导数均随 $`j`$ 指数衰减：在 (5) 中 $`s\le x`$ 部分已恰为 $`q_j`$ 的相应部分，其余积分带 $`e^{-(j-1)x}`$；端点求导至多多出多项式因子。结合 $`q_j\asymp j^{-\lambda}`$ 即可逐项求导。

### 4.1 移动的收益

从 (5) 看，$`W`$ 的两部分都是正的：低端每份质量带权 $`d_0-d(s)`$，高端带权 $`d(s)-d_0`$，再各乘
$`\sum_{j\ge1}g_{1-e^{-s}}(j)\log(b_1/b_{j+1})`$。最后这项至少为
$`\log(b_1/b_2)\ge\lambda+\tau`$。低端 $`s`$ 的条件密度正比于 $`f(s)`$；因 $`f(s)/s^{\lambda-1}`$ 递减，低端的 $`\mathbb E\log(c/s)\ge1/\lambda`$，可与 $`(0,x)`$ 上正比于 $`s^{\lambda-1}`$ 的密度比较。(8) 给 $`d'(s)\ge \sqrt2\,c/s`$ 于 $`0<s\le c`$。故低端贡献至少为 $`\sqrt2\,c A`$。

高端的密度正比于 $`f(s)/(e^s-1)`$，其对数导数不小于

```math
 -2+\frac{\lambda-1-k_0(s)}s\ge-5/2\qquad(s\ge c).
```

故即便条件于 $`s\ge y`$，仍有 $`\Pr(s\ge c+v)\ge e^{-5v/2}`$：把尾积分向右移 $`v`$ 即得。于是高端的平均对数导数增量至少为

```math
 \int_0^\infty \frac{e^{-5v/2}}{2\sinh((c+v)/2)}\,dv
 =\frac1{\sqrt2}\sum_{j\ge0}\frac{2^{-j}}{j+3}
 \ge\frac{\sqrt2}4>\frac13 ,
```

最后对权重 $`2^{-j-1}`$ 用 Jensen。总之

```math
 W\ge \sqrt2\,c A+\frac{\lambda+\tau}{3}B .
 \tag{14}
```

### 4.2 曲率余项不足以抵消收益

在 (13) 中分三类项。以下 $`\lambda\ge4/3`$，$`0<\tau<\log3`$。

* 第一项 $`0\le\delta_1\le\min(B,q_2)`$。用 $`\log(1+v)\le v`$ 积分得 $`K(1+v),R(1+v)\le v^2/2`$。由 (8) 与 $`1/\lambda+1/5+3\lambda/5\le2`$，这一项至多 $`\delta_1^2\le(2/7)B`$。用到了 $`e^{-4/3}<2/7`$。
* 其余正增量只可能在 $`j\ge3`$，此时 $`-d_0-E_j<0`$。由 $`u_j\le q_{j-1}/q_j`$，每项至多 $`\delta_j\log(u_j)/\lambda\le\delta_j/2`$，合计至多 $`A/2`$。
* 负增量均在 $`j\ge2`$。对 $`u<1`$，$`K(u)\le R(u)`$ 且 $`K(u)+R(u)=(1-u)|\log u|`$。又 $`-d_0-E_j\le 3\lambda/5-4/5<1/\lambda`$，所以每项至多
  ```math
   \frac{1/\lambda+3\lambda/5-4/5}{2}\,|\delta_j|\,\tau
   \le \frac9{20}|\delta_j|\tau .
  ```
  最后一步来自凸函数的两端值。这一类合计不超过 $`9\tau B/20`$。

合并 (14)，低端因 $`\sqrt2\,c>1/2`$ 有严格余量；高端也有严格余量，因为

```math
 \frac{\lambda+\tau}3-\frac27-\frac9{20}\tau
 \ \ge\ \frac49-\frac27-\frac7{60}\cdot\frac65>0 .
```

这证明 (12)。

## 五、从单向穿越到唯一分界

若 $`D\le0`$，由 (7) 必有 $`\delta_1>0`$。此后增大 $`\lambda`$，由 (11) 它一直为正，由 (12) 知 $`D`$ 只能严格为负，不可能穿回。这里先看 $`[a,2]`$，外侧直接接主文。主文第 4 节证明了当 $`1<\lambda\le2`$ 时，所有 $`D(\lambda,t)\ge0`$ 恰好等价于图上确界等于名单上界。

需要排除首次穿越从 $`t=0`$ 偷渡。在每个紧乘子区间 $`[a,b]\subset[a,2)`$ 上，$`p\downarrow0`$ 时一致有

```math
 f(-\log p)/f(-\log(1-p))\longrightarrow0 .
```

确实，零端密度一致下界为常数乘 $`p^{b-1}`$。由主文的拉普拉斯指数可知 $`S`$ 有任意小于 1 阶的正指数矩，在这个乘子区间一致有界。用 $`f'/f\ge-1`$ 在 $`[y,y+1]`$ 积分，就有 $`f(y)\ll e^{-\eta y}`$，可取 $`b-1<\eta<1`$。所以充分小的 $`t`$ 有 $`B\le A/2`$，且 $`A\gg t^b`$。此时 $`D\gg A`$：把原向量第一项的 $`A-B`$ 挪到第二项，所得向量仍递减且优序支配 $`b_j`$（用 (7) 前的两项以上前缀界），而这次移动的熵增至少是正的常数乘 $`A-B`$。故 $`D/t^2\to+\infty`$ 一致成立。

在 $`\lambda=a`$ 处，由主文 (4) 的密度比较和 (5) 有 $`B\le A`$，故 (7) 对每个 $`t>0`$ 给出 $`D>0`$；在 $`\lambda=2`$ 处有固定 $`t>0`$ 使 $`D<0`$，见主文第 5 节。小阈值的一致性及其余区间的紧性使首次接触位于严格内部的 $`\lambda_*`$。单向性给出 (1)。式 (2) 由有界收敛得到。式 (3) 的极限是 $`-\min_{0<t\le1/2}D(\lambda,t)/t^2`$，上界用最小值，下界取最小点附近任一小区间即得。

固定 $`\lambda`$，$`D`$ 对 $`t>0`$ 实解析，且可以越过 $`1/2`$ 作局部解析延拓：由 (5) 从正端点变动积分上限或下限即可，对 $`b_{j+1}-q_j`$ 在小复邻域仍有一致指数衰减，所以对数级数局部正常收敛。因近零处严格正，接触点只有有限个。$`b_j`$ 的 $`t`$ 导数在 $`1/2`$ 处也全为零。因此接触点处 $`D_t=0`$，有限消失阶至少为二；由 (12) 有 $`D_\lambda<0`$。


## 六、为什么一次切割的线性损失，不是真图的损失

记 $`P_\nu`$ 为分数分布 $`\nu`$ 的普通首次命中律，$`P_\nu^t`$ 为第一轮切割的命中律。以下只在 $`\lambda_*`$ 附近工作，所有乘子位于 $`(a,2)`$ 内某固定紧区间。

有两条主文结论会反复使用：

1. 若 $`\nu`$ 是某图的最优覆盖概率分布，$`F_G=F_\lambda`$，则
   ```math
    C(F_\lambda)-M_G\ge D_{\rm KL}(P_\nu\|q/Z),\qquad
    M_G\le H(P_\nu^t).
    \tag{15}
   ```
2. 若 $`\nu`$ 的密度 $`w`$ 对 $`0<p<1/2`$ 满足 $`(1-p)w(p)\ge p w(1-p)`$，则
   ```math
    \Gamma\left(\int \ell\,d\nu\right)\ge
                   \inf_{0\le t\le1/2}H(P_\nu^t),\qquad \ell(p)=-\log p .
    \tag{16}
   ```
   这是[图染色主文第 3、4 节](README.md)的成对比较和[图的有限回收](Bridge.md)。该比较只依赖这个密度不等式，并不要求 $`\nu`$ 是 Gibbs 混合。

在任一接触点 $`t_i\in\mathcal T`$，令 $`k_i`$ 为 $`D(\lambda_*,t)`$ 的消失阶，$`k=\max k_i`$。有

```math
 D(\lambda_*,t)\asymp |t-t_i|^{k_i}
```

在它的充分小邻域内成立（末点只看左侧）。所有 $`D_\lambda(\lambda_*,t_i)<0`$。因此当 $`\lambda=\lambda_*+\varepsilon`$ 时，若还用原分布 $`\mu_\lambda`$，最有利的单次切割能降低的熵为

```math
 -\min_t D(\lambda,t)/Z(\lambda)
 =\frac{\max_{t_i\in\mathcal T}(-D_\lambda(\lambda_*,t_i))}{Z(\lambda_*)}
             \varepsilon+o(\varepsilon).
 \tag{17}
```

这是因为小阈值端一致非负，最小点必趋向接触集，其余处可用一致的一阶展开。

**不用先找接触点，也能用分界公式读出 $`k`$。** 记 $`a_i=-D_\lambda(\lambda_*,t_i)>0`$，并以 $`b_i>0`$ 表示该处展开中 $`|t-t_i|^{k_i}`$ 的系数。令 $`r_i`$ 为该点有几侧在阈值区间内，内点取 2，右端点取 1。在每个接触点附近，负值只能出现在 $`|t-t_i|=O(\varepsilon^{1/k_i})`$。以 $`|t-t_i|=\varepsilon^{1/k_i}v`$ 换元，$`[-D]_+/\varepsilon`$ 在有界段上一致趋于 $`(a_i-b_iv^{k_i})_+`$。故

```math
 V(\lambda_*+\varepsilon)\sim L_*\varepsilon^{1+1/k},\qquad
 L_*=\sum_{k_i=k}r_i\,\frac{k}{k+1}\,a_i(a_i/b_i)^{1/k}.
```

特别地，记 (2) 中未取极限的整个右侧为 $`\lambda_R`$，$`\xi=k/(k+1)`$，则

```math
 \lambda_R-\lambda_*\sim \Gamma_{\rm E}(1+\xi)(R L_*)^{-\xi}.
```

这里在分界附近作 $`\varepsilon=(RL_*)^{-\xi}z`$ 的换元，上式的渐近等价给出可积控制 $`e^{-z^{1/\xi}/2}`$；其余右侧紧区间上 $`V`$ 有正下界。于是 (2) 的极限给出参数，趋近幂次又给出了所需的消失阶。

下面估计允许更换分布后的损失。思路是：原命中律只看幂矩，阈值却看区间内的质量。可改变一段很窄的区间质量而几乎不动幂矩，但窄区间仍有一个由消失阶决定的最低宽度。

## 七、损失的初步下界：先容许指数里多一个对数

取消失阶为 $`k`$ 的接触点 $`t_*`$，$`\sigma=\varepsilon^{1/k}`$。固定足够小的常数 $`b>0`$，写

```math
 t_0=t_*-2b\sigma,\qquad I=[t_0-b\sigma,t_0+b\sigma].
```

由接触阶和严格横切，在 $`I`$ 上有 $`D(\lambda,t)/Z\le-c_1\varepsilon`$，$`c_1>0`$ 与 $`\varepsilon`$ 无关。整个区间在 $`(0,1/2)`$ 内，且离 0 一致有正距离。

### 7.1 以一次切割的分布给颜色定价

按颜色律 $`b_j(t)/Z`$ 把第 $`j`$ 色定价为 $`-\log(b_j(t)/Z)`$。在分数概率 $`p`$ 下，首次试色成功率为 $`s_t(p)`$，以后按 $`g_p`$ 等待。记

```math
 a_1(t)=-\log b_1(t),\quad
 r_j(t)=-\log\frac{b_{j+1}(t)}{q_j},\quad
 V_t(p)=\sum_{j\ge1}g_p(j)r_j(t)-a_1(t).
```

因 $`\sum_j g_p(j)E_j=\ell(p)`$，平均价格减去 $`\log Z+\lambda\ell(p)`$ 恰为

```math
 R_t(p)=a_1(t)+V_t(p)-s_t(p)[V_t(p)+\lambda\ell(p)] .
 \tag{18}
```

所以对任意图的最优分数概率分布 $`\nu`$，若图熵为 $`F_\lambda`$，就有

```math
 M_G-C(F_\lambda)\le\int R_t\,d\nu,\qquad
 \int R_t\,d\mu_\lambda=D(\lambda,t)/Z .
 \tag{19}
```

第一式用熵不超过参考律的交叉熵，第二式因为此时参考律就是实际混合律。关键好处是 (18) 中的对数奇性在 $`p`$ 接近零时被 $`s_t(p)=0`$ 完全关掉了。

### 7.2 把这一段阈值的平均价格换成多项式

我们证明：存在 $`I`$ 上概率密度 $`\omega`$，使 $`\int_I\omega(t)R_t(p)\,dt`$ 在全部 $`0<p\le1`$ 上与某个关于 $`1-p`$ 的多项式相差 $`O(\varepsilon^2)`$。其次数为 $`O(N)`$，系数绝对值之和为 $`\exp(O(N))`$，其中

```math
 N=\left\lceil K\sigma^{-1}\log(1/\varepsilon)\right\rceil
```

且 $`K`$ 是足够大的固定常数。

取 Chebyshev 多项式 $`T_N(\cos v)=\cos Nv`$，用

```math
 T_N\!\left(1+b^2\sigma^2-(t-t_0)^2\right)^2
```

在 $`I`$ 上的积分作分母，把这份多项式归一化，得到 $`\omega`$。在 $`[0,1]\setminus I`$ 上未归一化的值至多为 1；在 $`I`$ 的中间一半内，内层变量至少为 $`1+3b^2\sigma^2/4`$，由 $`T_N(\cosh v)=\cosh Nv`$，分母至少是 $`c_2\sigma e^{c_3 N\sigma}`$。可令区间外的归一化值一致为 $`O(\varepsilon^4)`$。递推 $`T_{j+1}=2xT_j-T_{j-1}`$ 也说明展开后的系数绝对值之和至多 $`\exp(O(N))`$。

在 (18) 中把 $`V_t(p)`$ 的级数截到 $`J=\lceil K'\log(1/\varepsilon)\rceil`$，并把 $`a_1(t)`$、各 $`r_j(t)`$ 换成在 $`t_0`$ 处的 $`2k`$ 阶 Taylor 多项式。由 (13) 后的指数衰减，对足够大的固定 $`K'`$，总误差在 $`I`$ 上一致为 $`O(\varepsilon^2)`$。把 $`\ell(p)`$ 换成 $`\sum_{j=1}^J(1-p)^j/j`$ 也有同一误差，因为仅在 $`p`$ 一致远离 0 处需要它。所得各项除了 $`s_t(p)`$，都是次数 $`O(J+1)`$ 的二元多项式，系数绝对值和为 $`O(1+\log J)`$（以 $`t,1-p`$ 作变量，$`k`$ 固定）。

最后用

```math
 s_t(p)=p-p\mathbf1_{\{p\le t\}}+(1-p)\mathbf1_{\{1-p\le t\}}
 \qquad(0<t<1/2).
```

遇到第一项指示时，将 $`I\cap[p,1]`$ 上的积分延展成 $`[p,1]`$ 上的多项式积分；另一个指示同样延展到 $`[1-p,1]`$。误差至多为 $`O(\varepsilon^4(1+\log J))`$，因为 $`\omega`$ 在区间外足够小。代入积分上下限仍给次数 $`O(N)`$ 的多项式，把 $`p`$ 写成 $`1-(1-p)`$ 至多带来指数级系数。断言得证。

### 7.3 用普通命中的尾概率读出幂矩

设 $`g=C(F_\lambda)-M_G`$。对 (15) 中的相对熵按事件“超过第 $`j`$ 色”合并，由二元相对熵的二阶导数至少为 4，得

```math
 \left|\int(1-p)^j\,d(\nu-\mu_\lambda)(p)\right|\le\sqrt{g/2}.
```

将 (19) 按 $`\omega`$ 平均，并代入刚得到的多项式，

```math
 -g\le -c_1\varepsilon+O(\varepsilon^2)+e^{O(N)}\sqrt g .
```

所以每张图都满足 $`g\ge e^{-O(N)}`$。对图取上确界，便得 $`G(\varepsilon)\ge\exp[-O(\varepsilon^{-1/k}\log(1/\varepsilon))]`$。

## 八、为何真图能把线性损失压得比任何幂都小

本节在各个接触点附近移动概率质量。每一处改动都精确保留很多低次幂矩，又能向正确方向推高切割后的熵。

### 8.1 一段具有消失矩的密度波

在任一中心 $`t_i`$ 两侧取固定半径 $`r_i>0`$ 的小区间，彼此分离、远离 0 和 1，不到 $`1/2`$ 的中心所对应的区间也严格低于 $`1/2`$。若中心为 $`1/2`$，则区间关于它对称。取正偶数 $`m\ge4`$，在区间上定义

```math
 \psi_{i,m}(p)=(-1)^{m/2}\frac{m}{r_i}
       \sin\!\left(m\arccos\frac{p-t_i}{r_i}\right),
```

其余处置零，$`U_{i,m}(t)=\int_0^t\psi_{i,m}(p)\,dp`$。以下常数可依赖固定区间。

* $`\psi`$ 的 $`0`$ 到 $`m-2`$ 次幂矩全为零。令 $`p=t_i+r_i\cos v`$，用 $`\sin(mv)\sin v`$ 是两个相邻余弦频率之差的一半即可。
* $`\|U\|_\infty\le2`$ 且 $`U(t_i)=m^2/(m^2-1)>1`$，并有 $`\|\int_0^{\,\cdot}U\|_\infty=O(1/m)`$。前两式直接对上述余弦积分，最后一式再乘一次 $`\sin v`$ 积分即可。特别地，距中心不超过 $`r_i/(2m)`$ 时 $`U\ge1/2`$。
* 若中心为 $`1/2`$，$`\psi`$ 关于中心反对称，$`U(1-t)=U(t)`$；更一般地，每个中心都有 $`|\psi(p)|\le C m^2|p-t_i|`$，在中心附近对正弦求导，外段用振幅界即可。

### 8.2 形成可用的分布

令 $`m_i`$ 为不超过 $`\eta\,\varepsilon^{-1/k_i}`$ 的最大偶数，$`\eta>0`$ 稍后固定，记 $`m_*=\min_i m_i\asymp\varepsilon^{-1/k}`$。以下省略波函数的频率下标。取

```math
 \nu=\mu_{\lambda'}+L\varepsilon\sum_i\psi_i(p)\,dp ,
 \tag{20}
```

$`L`$ 是固定正数。这里略微移动 $`\lambda'`$ 使 $`\int\ell\,d\nu=F_\lambda`$。确实，各波总量为零，$`\ell`$ 在其支撑上可用 $`\sum_{j=1}^{m_i-2}(1-p)^j/j`$ 逼近，误差指数小。因而所需的平均值修正为 $`O(e^{-c_4m_*})`$，而 $`F_\lambda'`$ 的绝对值局部有正下界，故 $`\lambda'-\lambda=O(e^{-c_4m_*})`$（容许减小 $`c_4>0`$）。

各波的密度改动一致为 $`O(L\varepsilon m_i)=o(1)`$，所以仍是正概率分布。还要保住 (16) 的条件。在不含 $`1/2`$ 的支撑及其镜像，原不等式有统一严格余量，直接由主文的互补比较式 (4) 得到。若中心恰为 $`1/2`$，原先 $`(1-p)w(p)-pw(1-p)`$ 在低侧的余量至少是正常数乘 $`1/2-p`$，因为主文比较式中指数系数严格小于 1。改动至多为常数乘 $`L\varepsilon m_i^2(1/2-p)`$。因 $`k_i\ge2`$，取 $`\eta`$ 充分小即可。近零和近 1 的密度没有改动，故在足够小的阈值上，仍由低侧密度较大保证切割不降熵。

普通首次命中的概率增量在 $`j\le m_*-2`$ 时恰为零（相对于 $`\mu_{\lambda'}`$）；其余增量被 $`O(e^{-c_5j})`$ 控制，因为波函数支撑离零有正距离。$`q_j/Z`$ 在这一乘子范围不小于常数乘 $`j^{-2}`$。所以用 $`\log x\le x-1`$ 给出卡方上界，得到

```math
 D_{\rm KL}(P_\nu\|g^{\lambda'})\le O(e^{-c_6m_*}).
```

而 $`H(P_\nu)=\lambda'F_\lambda+\log Z(\lambda')-D_{\rm KL}(P_\nu\|g^{\lambda'})`$，故

```math
 H(P_\nu)\ge C(F_\lambda)-O(e^{-c_6m_*}).
 \tag{21}
```

### 8.3 每次可能有利的切割都被推回

只须在 $`t`$ 有固定正下界的紧区间内工作。记 $`L_p`$ 为序列 $`(-1,g_p(1),g_p(2),\ldots)`$。对 (20) 中的改动，一次切割律的变化为

```math
 P_\nu^t-P_{\mu_{\lambda'}}^t
 =L\varepsilon\,t\sum_i
   [\,U_i(t)L_t+U_i(1-t)L_{1-t}\,]+\mathcal E .
 \tag{22}
```

第 $`j`$ 坐标的误差至多 $`O(L\varepsilon e^{-c_7 j}/m_*)`$。理由是普通试色改变量已指数小；低端的切割额外带来
$`\int_0^t p L_p\psi_i(p)\,dp`$，高端额外带来
$`-\int_{1-t}^1(1-p)L_p\psi_i(p)\,dp`$。各分部积分一次给出 (22) 两个端点项，再一次用 $`U_i`$ 的原函数界估计余项。积分只需在固定支撑上做，在那里 $`p L_p`$ 和 $`(1-p)L_p`$ 及两阶导数的每个坐标均有指数衰减。

设

```math
 B_{\lambda'}(p,t)=
 \sum_{j\ge1}g_p(j)\log
       \frac{P_{\mu_{\lambda'}}^t(1)}{P_{\mu_{\lambda'}}^t(j+1)} .
```

在 $`p=t`$ 或 $`1-t`$ 时这在所用紧区间上一致有界。每个接触点上 $`\delta_1>0`$，故第一色概率严格大于第二色及所有后续概率，$`B_{\lambda'}(p,t)`$ 在各个接触点的固定小邻域内一致严格为正。切割后的基准律也逐项不小于常数乘 $`j^{-2}`$，由 (5) 或第二节的比值下界即可。故可对熵作一致 Taylor 展开，二次误差为 $`O(L^2\varepsilon^2)`$。于是

```math
 \begin{aligned}
 H(P_\nu^t)-H(P_\nu)
   ={}&D(\lambda',t)/Z(\lambda')\\
     &+L\varepsilon\,t\sum_i
       [U_i(t) B_{\lambda'}(t,t)
       +U_i(1-t) B_{\lambda'}(1-t,t)]+o(\varepsilon).
 \end{aligned} \tag{23}
```

固定常数的次序如下。先选 $`L`$ 足够大。在 $`|t-t_i|\le r_i/(2m_i)`$ 内，$`U_i(t)\ge1/2`$，若有镜像项也同号。第二行足以盖住第一行可能出现的 $`-O(\varepsilon)`$。在该段之外但仍在同一接触点的固定小邻域内，第一行至少为

```math
 c_8 |t-t_i|^{k_i}-O(\varepsilon)
 \ \ge\ c_8\big(r_i/(2\eta)\big)^{k_i}\varepsilon-O(\varepsilon).
```

再取 $`\eta`$ 足够小，这就盖住第二行可能损失的 $`O(L\varepsilon)`$，也满足第 8.2 节的密度要求。远离接触集且不靠近零处本来具有固定正余量。合起来得到所有 $`H(P_\nu^t)\ge H(P_\nu)`$。

由 (16) 和 (21) 得 $`\Gamma(F_\lambda)\ge C(F_\lambda)-O(e^{-c_6m_*})`$，即 (4) 的右侧。整个推导没有沿乘子扫描，也没有把一次切割的线性损失误作最优图的损失。


## 九、去掉左侧指数中多出的对数

本节把第七节的初步下界加强到 (4) 左侧，即

```math
 \boxed{\quad
   e^{-A'\varepsilon^{-1/k}}
   \le G(\varepsilon)\le e^{-B'\varepsilon^{-1/k}}
 \quad} \tag{24}
```

其中 $`A',B'>0`$。前面选在负区间内部的窄核，是为了在 $`1/2`$ 附近也能远离反射接缝。这里直接处理接缝。为免混淆，下文记 $`h=1/2`$，$`m`$ 为一个趋于无穷的奇数。固定整数 $`d>2k+10`$。

### 9.1 只须控制平均价格

取一个阶数恰为 $`k`$ 的接触点 $`t_*`$。在它的固定小邻域内，严格横切给出

```math
 D(\lambda,t)/Z\le -c_9\varepsilon+C_9|t-t_*|^k
 \qquad(c_9,C_9>0). \tag{25}
```

设能在此邻域用一个阈值概率密度，使距离的 $`k`$ 次矩为 $`O(m^{-k})`$，并给各阈值一套颜色价格，使：

* 在 $`\mu_\lambda`$ 下，平均交叉熵比按阈值平均的实际熵多 $`O(m^{-k})`$；
* 平均价格减去 $`\log Z+\lambda\ell(p)`$ 后，作为 $`p`$ 的函数，一致逼近到 $`O(m^{-k})`$ 误差的多项式只需 $`O(m)`$ 次，且按 $`1-p`$ 展开的系数绝对值和为 $`e^{O(m)}`$。

这里价格均指某个概率律的负对数，没有要求按价格生成颜色。由 (25)，取 $`m`$ 为不小于 $`K\varepsilon^{-1/k}`$ 的最小奇数，固定 $`K`$ 足够大，即可沿用第 7.3 节：平均交叉熵低于 $`C(F_\lambda)`$ 至少 $`c_9\varepsilon/2`$，而图上若损失只有 $`g`$，幂矩带来的差异至多 $`e^{O(m)}\sqrt g`$。这就给出 (24)。

本节将使用非负多项式

```math
 J_m(u)=\left(\frac{\sin(m\arcsin u)}{mu}\right)^{2d},\quad |u|\le1 .
```

零处按 1 读。分子是差一个符号的奇 Chebyshev 多项式，故这的确是偶多项式，次数 $`O(m)`$，系数绝对值和 $`e^{O(m)}`$。有 $`J_m(u)\ll(1+m|u|)^{-2d}`$，且 $`|u|`$ 小于充分小的常数乘 $`m^{-1}`$ 时有统一正下界。

**若 $`t_*<h`$**，只要在第 7.2 节把核改为 $`J_m(t-t_*)`$，在固定小邻域归一化，价格仍用实际律。分母与 $`m^{-1}`$ 同阶，距中心的 $`j`$ 次矩为 $`O(m^{-j})`$，$`0\le j\le2k+1`$；区间外在 $`[0,1]`$ 上的密度为 $`O(m^{1-2d})`$。将价格中的正则部分在 $`t_*`$ 展到 $`2k`$ 阶，此时用**平均** Taylor 余项 $`O(m^{-2k-1})`$，不是区间最大余项。两处无穷级数截到 $`m`$ 项。两指示函数的积分上限照旧延到 1，区间外误差至多 $`O(m^{1-2d}(1+\log m))`$。第 9.1 节的两项条件都满足。

### 9.2 若接触发生在 $`1/2`$，其阶数不超过五

设 $`t_*=h`$，暂固定 $`\lambda=\lambda_*`$。令 $`u=h-t`$，将整个序列写成

```math
 b(h-u)=b(h)+V_2 u^2+V_3u^3+V_4u^4+V_5u^5+O(u^6).
```

由 (5) 的端点导数，$`(h+u)\frac{d}{du} b_j(h-u)`$ 是奇函数：分子在 $`t`$ 与 $`1-t`$ 交换时反号。因而

```math
 V_3=-\frac{2}{3h}V_2,\qquad V_5=-\frac{4}{5h}V_4 .
```

且 $`V_2\ne0`$，因为 $`b_2''(h)=4(f(c)+f'(c))>0`$。这里用的是 $`f'/f\ge(\lambda-1)/c-1`$ 在 $`c`$ 处的值。各变动项按坐标指数衰减。

用 $`\mathcal L`$ 表示 $`-\sum b_j\log b_j`$ 在 $`b(h)`$ 处的一阶项，以 $`\|v\|_*^2=\sum v_j^2/b_j(h)`$ 记负 Hessian 的二次型。若二阶项消失，$`\mathcal L(V_2)=0`$，三阶项也随之消失。若再有四阶项消失，则 $`\mathcal L(V_4)=\|V_2\|_*^2/2`$。此时五阶项为

```math
 \mathcal L(V_5)-\langle V_2,V_3\rangle_*
   =\frac4{15h}\|V_2\|_*^2>0 .
```

因此端点消失阶只可能是 2、4 或 5。下面只要把价格误差压到三阶，交叉熵误差就能压到六阶，足够覆盖三种情形。

### 9.3 在接缝两边使用同一个多项式

在 $`[0,h]`$ 上令

```math
 K_m(u)=\frac{\int_u^h v J_m(v)\,dv}{\int_0^h v^2 J_m(v)\,dv}.
```

这是递减的偶多项式在右半段的限制，积分 1，$`K_m(h)=0`$。分母与 $`m^{-3}`$ 同阶。有

```math
 K_m(u)\ll m(1+mu)^{2-2d},
 \qquad K_m(u)\asymp m(1+mu)^{2-2d}
 \ \text{在充分小的固定邻域内}. \tag{26}
```

上界直接积分。对下界，写 $`r=u+1/m`$，在 $`[r,3r]\subset[0,h]`$ 上积分即可。在这一段相位 $`m\arcsin v`$ 的导数与 $`m`$ 同阶，相位跨度至少 2，$`\sin^{2d}`$ 在长度至少 2 的任一区间上平均值有统一正下界。后者由周期性及紧性得出。

对 $`j=0,2`$ 写

```math
 A_j=\int_0^h v^jK_m(v)\,dv,\qquad
 Q_j(u)=h\int_0^u v^jK_m(v)\,dv-u A_j,\qquad
 w_j(u)=\frac d{du}\left(\frac{Q_j(u)}{h-u}\right).
```

$`Q_j`$ 都是奇多项式，并在 $`h`$ 为零，故 $`w_j`$ 也是多项式，且

```math
 \int_0^h w_j=A_j,\qquad
 w_j(u)=\frac h{(h-u)^2}\int_u^h [u^j K_m(u)-v^j K_m(v)]\,dv.
 \tag{27}
```

特别地 $`w_0`$ 是正概率密度。这套设计有一个精确的作用：

```math
 \boxed{\quad
 \int_0^h (1-s_{h-u}(p))\, w_j(u)\,du
       =(1-p)A_j+Q_j(h-p),\qquad j=0,2 .
 \quad} \tag{28}
```

低侧切割增加 $`p\int_0^{h-p}w_j=Q_j(h-p)`$，高侧切割减少 $`(1-p)\int_0^{p-h}w_j=Q_j(p-h)`$，由奇性恰好接成同一个多项式。这避免在中心留下绝对值尖角。

取足够小的固定 $`u_0>0`$。在 $`0\le u\le u_0`$ 上有

```math
 w_0(u)\asymp K_m(u),\qquad
 \frac{w_2(u)}{w_0(u)}=u^2+O((u+1/m)^3).
 \tag{29}
```

事实上，由 (26)，$`\int_u^h K_m(v)dv\ll (u+1/m)K_m(u)`$，故 (27) 对 $`j=0`$ 的积分至少为固定正常数乘 $`K_m(u)`$。而对 $`j=2`$ 减去 $`u^2`$ 倍 $`j=0`$ 的积分后，绝对值至多
$`\int_u^h v^2K_m(v)dv\ll(u+1/m)^3 K_m(u)`$。在 $`[u_0,h]`$ 上 $`K_m,K_m'`$ 都是 $`O(m^{3-2d})`$，由 (27) 用一次中值定理，$`w_0,w_2`$ 也有此界。所用多项式的系数绝对值和仍为 $`e^{O(m)}`$，因为只做了积分、求导、除去一个固定的一次因子及多项式量级的归一化。

### 9.4 价格只需修正到二阶

取 $`t=h-u`$，在 $`[0,u_0]`$ 用 $`w_0`$ 限制后归一化作 $`u`$ 的密度，其 $`j`$ 次矩对 $`0\le j\le6`$ 为 $`O(m^{-j})`$。把价格减去第一色的价格，以它为零点。实际最优相对价格为

```math
 d_j(u)=\log \frac{b_1(h-u)}{b_{j+1}(h-u)}
       =\lambda E_j+C_j+D_j u^2+O(u^3)\qquad (j\ge1).
```

因各 $`b_j`$ 的一阶项为零，且 $`b_{j+1}-q_j`$ 及所需导数按 $`j`$ 指数衰减，余项对 $`j`$ 一致；$`C_j,D_j`$ 各为一个常数加指数衰减项。改用相对价格

```math
 \widetilde d_j(u)=\lambda E_j+C_j+D_j w_2(u)/w_0(u).
```

由 (29)，最大价格差为 $`O((u+1/m)^3)`$。将相对价格还原为概率价格，即把 $`1,e^{-\widetilde d_1},e^{-\widetilde d_2},\ldots`$ 按和归一后取负对数。与实际律相比，交叉熵只增加 $`O((u+1/m)^6)`$：若整列相对价之差为 $`v`$，则增加量为 $`\log\mathbb E e^{-v}+\mathbb E v=O(\|v\|_\infty^2)`$，期望用实际律。因此平均只增加 $`O(m^{-6})`$。

最后核对多项式逼近。给定 $`p`$，新平均价格除去归一化常数和 $`\lambda\ell(p)`$ 后，恰为

```math
 (1-s_t(p))\left[\sum_{j\ge1}g_p(j) C_j
     +\frac{w_2(u)}{w_0(u)}\sum_{j\ge1}g_p(j)D_j\right]
 -\lambda s_t(p)\ell(p).
```

各级数的常数部分直接保留，指数尾截到 $`m`$；对数也按第 7.2 节截到 $`m`$，在 $`s_t(p)\ne0`$ 处误差指数小。先乘 $`w_0`$ 再把积分延到 $`[0,h]`$，被积式只含 $`w_0,w_2`$ 而没有商，删去或补回的尾误差为 $`O(m^{3-2d}(1+\log m))`$。由 (28)，平均式正是次数 $`O(m)`$、系数绝对值和 $`e^{O(m)}`$ 的多项式加上上述误差。归一化常数与 $`p`$ 无关，且一致有界，不影响比较。

于是第 9.1 节的两项条件在接触恰好发生于 $`1/2`$ 时也成立。这就证明了 (24)。证明这一式不需要预设接触点个数和消失阶。[接触篇](Contact.md)再由曲率排除全部内点，证明唯一接触为 $`1/2`$，且 $`k=2`$。
