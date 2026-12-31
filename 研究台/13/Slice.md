# 两次极限能交换吗？半个对数之后的准确常数

[价格与规模](Scale.md) · [临界核](Gaussian.md) · [两个方差](Projection.md) · [总论](README.md)

在 $`\theta_N\sqrt N`$ 趋于正的有限值时，已有固定维的正态公式。如果让它继续长大，同时 $`\theta_N`$ 还是趋于零，能否直接把临界公式中的参数送往无穷？

答案是能，但只把中心极限定理套两次并不能保证这一点。现在起作用的记录已经挤在越来越薄的一片区域里。下面给出一条把两次极限接起来的局部换算。

## 1. 薄片定理

以下全部使用[正态核篇](Gaussian.md)的记号。原系统固定有限，$`V>0`$，$`\gamma=\mathcal N(0,\Sigma)`$ 位于记录坐标和为零的空间 $`E`$。给定 $`q\in\mathcal P`$、$`h\in\mathcal K`$ 和 $`b\in\mathbb R`$，令

```math
 v_q=\ell^\top S_q\ell,\qquad
 r=b-\ell(h),\qquad a_q=S_q\ell/v_q,\qquad
 C_q=S_q-v_q a_q a_q^\top .
```

以 $`\varphi_v`$ 表示方差 $`v`$ 的一维中心正态密度。定义

```math
 \boxed{\quad
 K^\infty_{q,h,b}=\varphi_{v_q}(r)\,
                     \mathcal N(h+a_qr,C_q).
 \quad} \tag{1}
```

这是 $`\mathcal N(h,S_q)`$ 沿 $`\ell(u)=b`$ 的一张切片，保留了该处的**密度**。它的质量可以大于一。相对熵使用对数密度比积分的口径，不另加质量修正。

记

```math
 \mathcal B=\inf_\mu D\left(\gamma\ \middle\Vert\
                 \int K^\infty_{q,h,b}\,d\mu\right),
```

参数律 $`\mu`$ 与正态核篇相同。若 $`\theta_N\to0`$、$`t=\theta_N\sqrt N\to\infty`$，则

```math
 \boxed{\quad
 P_N(\theta_N)-NF-\log t\ \longrightarrow\ \mathcal B
   =\lim_{\tau\to\infty}[\mathcal G(\tau)-\log\tau] .
 \quad} \tag{2}
```

不要求 $`t`$ 以任何特定速率增长。后文还会看到

```math
 \tfrac12\log(2\pi V)\ \le\ \mathcal B\
    \le\ \tfrac12\log(2\pi eV).
```

所以在给定 $`V`$ 后，常数剩下的活动范围只有半个自然信息单位。它可以为负，因为已经扣除了 $`\log t`$。本篇不把 $`\theta_N\to0`$ 删去；固定正单价时，离散间隔和真实分配的限制可能留下额外费用。

## 2. 缩小到格点之上、标准差之下

写 $`\varepsilon=1-\theta_N,\ \beta=1/\varepsilon,\ k_N=(\beta-1)\sqrt N=t/\varepsilon`$。对一个正概率输出串 $`y`$，仍用 $`Q_y=\bigotimes_i T_{y_i}`$、$`U_N`$、$`q(y)`$、$`h_y`$。$`Q_y`$ 下 $`U_N`$ 的均值为 $`h_y`$。给定任意 $`b_y`$，考虑

```math
 L_{N,y}(du)=
 t\, e^{-k_N(b_y-\ell(u))}\mathbf1_{\{\ell(u)\le b_y\}}
                        (Q_y)_{U_N}(du).
```

**薄片引理。** 以下各断言均限于在 $`Q_y`$ 下 $`L=\sum_i\ell_{C_i}`$ 的方差至少为 $`NV/2`$ 的输出串。这些测度的总质量一致有界。若沿一列输出串有 $`q(y)\to q\in\mathcal P`$、$`h_y\to h`$、$`b_y\to b`$，则在紧支撑连续函数上趋于 (1)。若 $`h_y`$ 或 $`b_y`$ 逃向无穷，则对每个这样的测试函数，积分趋于零。

总质量估计来自[重复篇式 (6)](Product.md)：按 $`L`$ 的单位区间求和得到
$`O(t/[\sqrt N(1-e^{-(\beta-1)})])=O(1)`$。$`b_y`$ 逃向无穷时结论也直接成立。下面证明另两件事，需要关心的是带权局部极限而非一般弱收敛。

取子列使 $`q(y)`$ 收敛。由方差下界，有一类标号 $`x`$ 占正极限比例，且 $`T_x`$ 在两个价格不同的记录 $`c_1,c_2`$ 上有正质量。令 $`d=e_{c_1}-e_{c_2}`$，交换编号使 $`\Delta=\ell(d)>0`$。在所有这种标号的位置，先告知是否属于这对记录，并给出所有不在此对中的值。其他标号位置也完全给出。剩下 $`K`$ 个位置只需独立投同一枚硬币，正面概率记作 $`p\in(0,1)`$。有

```math
 U_N=U_N^0+\frac{D-Kp}{\sqrt N}d,\qquad D\mid\text{已给资料}\sim\mathrm{Bin}(K,p).
```

这里 $`U_N^0`$ 是用条件均值替换硬币的结果。$`K/N`$ 趋于常数 $`\kappa>0`$，落到 $`\kappa/2`$ 以下的概率指数小。$`U_N^0-h_y`$ 二阶矩有界，且在有限参数情形由有界独立和的中心极限定理趋于协方差 $`S_q-\kappa p(1-p)dd^\top`$ 的中心正态。

固定一列资料，满足 $`K/N\to\kappa,\ U_N^0\to u_0`$。在有界的 $`v=(D-Kp)/\sqrt N`$ 区间，二项点质量乘 $`\sqrt N`$ 一致趋近 $`\varphi_{\kappa p(1-p)}(v)`$；这是把阶乘 Stirling 公式代入二项质量、在 $`D=Kp+O(\sqrt N)`$ 作二阶展开的直接结果。将 $`v`$ 取到不超过 $`(b_y-\ell(U_N^0))/\Delta`$ 的最后一个格点，再向左按指数权求和。末格的额外因子夹在 $`e^{-k_N\Delta/\sqrt N}`$ 和 1 之间，趋于 1。总权因子满足

```math
 \frac{t}{\sqrt N(1-e^{-k_N\Delta/\sqrt N})}\longrightarrow \frac1\Delta ,
```

离末格固定正距离以外的贡献趋零。因此对于测试函数 $`f`$，条件下的极限为

```math
 \Delta^{-1} f(u_0+d v_*)\varphi_{\kappa p(1-p)}(v_*),
 \qquad v_*=(b-\ell(u_0))/\Delta .
```

按 $`U_N^0`$ 的极限律再积分，就是在独立正态分解里固定 $`\ell(u)=b`$，所得恰为 (1) 对 $`f`$ 的积分。

以上换极限所需的有界性来自 $`K\ge \kappa N/2`$ 时二项最大点质量为 $`O(1/\sqrt N)`$，其余情况用粗界 $`t`$。若 $`h_y`$ 逃向无穷，$`U_N^0`$ 也依概率逃远。此时测试函数的紧支撑只能在 $`|v|`$ 很大处命中，而二项点质量乘 $`\sqrt N`$ 在此一致趋小。后者可将硬币分成两半，一半偏差必至少为总偏差绝对值的一半；用这一半的二阶矩尾界乘另一半的最大点质量，再把两半的角色互换即可。这样也证明了逃逸结论。

## 3. 下界：中心要多移一个 $`\log t`$

取[变分公式](Soft.md)的整批最优先验 $`p_y`$。只对 $`p_y>0`$ 写

```math
 b_y=\frac{-\log(t p_y)-NF}{\sqrt N},
 \qquad W_y=t p_y e^{L},\qquad
 R=\sum_{y\sim\mathbf c}W_y^\beta .
```

行费用减 $`L+\log t`$ **恰为** $`-\varepsilon\log R`$。这里不能先把 $`\varepsilon`$ 视为 1 再移项，因为 $`\theta_N\log t`$ 未必趋零。

令 $`R_-`$ 是只用 $`W_y\le1`$ 的部分。用[重复篇 §3](Product.md)的对偶函数 $`g`$，在事件
$`E_N=\{\sum_i g(C_i)\ge7NV/8\}`$ 上工作。原律的补事件概率指数小。若 $`Q_y`$ 下 $`L`$ 的方差小于 $`NV/2`$，仍由该篇证明有

```math
 e^{-A_y}Q_y(E_N)\le e^{-cN},\qquad A_y=-\sum_i\log z_{y_i}.
```

事实上若 $`A_y`$ 不大，$`Q_y`$ 下的对偶均值本身就很小。这一步不依赖 $`y`$ 出现的概率。

固定 $`0<\eta<1`$。超出 $`W_y=1`$ 的那一侧可以在**对数里**去掉：

```math
 \log R\le\log(R_-+\eta)
    +\sum_{y\sim\mathbf c,\ W_y>1}\log(1+W_y^\beta/\eta).
```

由[正态核篇式 (2)](Gaussian.md)，最后一项在 $`E_N`$ 上的期望等于

```math
 t\sum_y p_y e^{-A_y}
 \mathbb E_{Q_y}
    \left[\mathbf1_{E_N,\ W_y>1}
             \frac{\log(1+W_y^\beta/\eta)}{W_y}\right].
```

低方差部分指数小；其余部分按 $`\log W_y`$ 的单位区间用反集中界，被积项在 $`[j,j+1)`$ 内至多 $`C_\eta(1+j)e^{-j}`$，故总期望 $`O_\eta(t/\sqrt N)=o(1)`$。对 $`R_-`$ 本身，给原记录律乘 $`\mathbf1_{E_N}R_-`$ 再看 $`U_N`$，正是各个薄片 $`L_{N,y}`$ 在 $`E_N`$ 对应区域的限制，权为 $`p_y e^{-A_y}`$。其中低方差部分仍至多 $`t e^{-cN}`$，其他项可以去掉限制以获得上界。

现在重复[正态核篇的紧化](Gaussian.md)。删去 $`A_y>N^{1/4}`$ 的高方差字对测度极限无影响，余下字的有限参数极限必属于 $`\mathcal P\times\mathcal K\times\mathbb R`$。由薄片引理，有限部分的弱极限是一份 (1) 的混合，允许参数总质量不足一。补足任意合法质量。$`E_N`$ 外的负贡献至多 $`(\log t+O(N))\Pr(E_N^c)=o(1)`$，所以对给定 $`U_N`$ 的记录用 Jensen 和相对熵下半连续性，沿同一子列得到

```math
 \liminf[P_N(\theta_N)-NF-\log t]
 \ge D\left(\gamma\ \middle\Vert\ \int K^\infty\,d\mu+\eta\gamma\right).
```

这里子列由薄片混合本身选定，不依赖 $`\eta`$。令 $`\eta\downarrow0`$ 得到 $`\mathcal B`$ 下界。此处没有把设计为最优先验的 $`p_y`$ 误认为某个乘积分布。

## 4. 对奇异切片作平滑：精确的质量因子

固定 $`0<\delta<1`$，记 $`\alpha=\sqrt{1-\delta^2}`$。将每个切片上的点变为
$`\alpha u+\delta Z`$，其中 $`Z\sim\gamma`$ 独立，再把切片总质量乘 $`\alpha`$。记结果为 $`\nu_{q,h,b}^{\delta}`$。这是满维正态乘常数，均值 $`\alpha(h+a_qr)`$、协方差 $`\alpha^2 C_q+\delta^2\Sigma`$，总质量 $`\alpha\varphi_{v_q}(r)`$。对任意混合，变换保持 $`\gamma`$ 不变，所以关于这份新混合的相对熵至多比原来多 $`-\log\alpha`$。

**新混合仍能用原来的数据生成。** 取

```math
 H\sim\mathcal N(\alpha h,\delta^2 B_q),\qquad
 Z_1\sim\mathcal N(0,S_q)
```

独立。用 $`\rho`$ 表示均值 $`r/\alpha`$、方差 $`\delta^2 v_q/\alpha^2`$ 的实正态密度。则有精确恒等式

```math
 \nu_{q,h,b}^{\delta}(du)
    =\mathbb E\big[\mathbf1_{\{H+Z_1\in du\}}\,\rho(\ell(Z_1))\big].\tag{7}
```

事实上 $`Z_1=a_q X+Z_0`$，其中 $`X=\ell(Z_1)`$ 与 $`Z_0`$ 独立，方差分别是 $`v_q`$ 和 $`C_q`$。一维恒等式

```math
 \varphi_{v_q}(x)\rho(x)
 =\alpha\varphi_{v_q}(r)\,\varphi_{\delta^2 v_q}(x-\alpha r)
```

立刻给出相同的质量、均值和协方差。$`H`$ 落在 $`\mathcal K`$，所以 (7) 也是预算点 $`\ell(H)+x`$ 按密度 $`\rho(x)`$ 选取时的切片混合。

## 5. 把平滑切片送回有限名单

先用有限个平滑切片，混合概率为 $`\pi_i`$。只写一项，省略参数下标。由[正态核篇 §5](Gaussian.md)，以中心 $`\alpha h`$、尺度 $`\delta`$ 取得一份输出串律 $`p_N^0`$。对任意固定的紧集，以下密度近似在 $`u=U_N`$ 与 $`x`$ 上一致：

```math
 e^L\sum_{y\sim\mathbf c}p_N^0(y)\rho(x-\ell(h_y))
       =A(x,u)+o(1),
```

其中 $`A(x,u)`$ 是
$`\mathbb E[\mathbf1_{\{H+Z_1\in du\}}\rho(x-\ell(H))]`$
相对于 $`\gamma(du)`$ 的密度。理由是该篇式 (5) 的分子只多了一个有界连续因子，参数 $`x`$ 沿任意收敛列时同样适用条件中心极限定理。分母的重权归一不变。由 (7)，在 $`x=\ell(u)`$ 时恰好得到所求平滑切片的密度。

**随机设计。** 先固定想控制的输入紧球，取 $`R_0`$ 使球上 $`|\ell(u)|<R_0-1`$。在每组参数内，用下列有限强度在输出串 $`y`$ 和实标记 $`x\in[-R_0,R_0]`$ 上取独立泊松点：

```math
 \pi_i\,t\,e^{NF+\sqrt N x}\,p_N^0(y)\rho(x-\ell(h_y))\,dx .
```

每个点投给对应的 $`y`$ 权 $`e^{-NF-\sqrt N x}/t`$。这一步的含义只是先取一个均值等于总强度的泊松个数，再按强度归一化的分布独立选点。各组一起投出的权的总量期望至多为 1，重复标号合并。仍然只为证明存在性。

固定记录，只算合法且 $`x\ge\ell(u)`$ 的点。将点权乘 $`te^L`$ 后取 $`\beta`$ 次幂并相加，所得是合并后、归一化前 $`R`$ 的下界。该组的期望为

```math
 \pi_i t\int_{\ell(u)}^{R_0}
       e^{-k_N(x-\ell(u))}[A(x,u)+o(1)]\,dx
 \ \longrightarrow\ \pi_i A(\ell(u),u).
```

方差也由同一积分给出，只需将 $`k_N`$ 换成 $`(2\beta-1)\sqrt N`$，故为 $`O(t/\sqrt N)=o(1)`$。这两个公式由先条件于泊松个数再取均值和方差得到。于是 $`R`$ 的下界逐记录依概率趋于平滑混合密度，误差概率在紧球内一致趋零。

在紧球外或失手时使用[分箱兜底](Scale.md)：这次箱宽选 $`1/\theta_N`$，箱号 $`j`$ 的概率取为正比于
$`(1+|j|/t)^{-2}`$，只给非空箱分配。归一化和至多 $`C t`$，而 $`\mathbb E|j|/t`$ 有界。已扣掉 $`\log t`$ 后，任一概率为 $`u_0`$ 的失手或例外事件按该篇式 (2) 只需多付

```math
 u_0[C+2\log(1+C/u_0)]
```

的平均费用，条件是兜底先验的设计独立于记录与事件。只加入该先验的 $`\eta`$ 倍，再多付 $`u_0\log(1/\eta)`$；全部权归一化的平均费用至多 $`\log(1+\eta)`$。可见即使 $`t`$ 增长很慢，也没有遗漏一个 $`\theta_N\log t`$ 项。

因此可以按[正态核篇式 (6)](Gaussian.md)取极限。更明确地说，先对任意有限混合用递增紧球和兜底费，得 $`\limsup`$ 不超过其相对熵。固定 $`\delta`$ 时，各平滑切片是协方差介于 $`\delta^2\Sigma`$ 和 $`\Sigma`$ 之间的正态乘以有界常数；其 Lebesgue 密度一致有界。任意混合在紧球上可由有限混合一致逼近（先把大部分参数限制在紧集，再用连续性）。为控制球外对数，可先混入任意小的固定比例的一枚平滑切片。它给出相对于 $`\gamma`$ 的对数密度下界 $`-C(1+\|u\|^2)`$，上界也由 Lebesgue 密度界得到，故积分收敛。去掉所掺比例，最后令 $`\delta\downarrow0`$，由 §4 的 $`-\log\alpha`$ 误差得到 $`\mathcal B`$ 上界。这就证明 (2) 的第一条极限。

给任意 $`\tau_i\to\infty`$，由[临界正态公式](Gaussian.md)，可取 $`N_i`$ 充分大，使 $`\theta_{N_i}=\tau_i/\sqrt{N_i}\to0`$，且对应余费与 $`\mathcal G(\tau_i)`$ 相差至多 $`1/i`$。刚证完的联合极限适用于这一列，故 (2) 的后一条极限也成立。

## 6. 半个自然信息单位，两端谁能取到？

用[两个方差篇](Projection.md)的 $`d`$，再令

```math
 L_0=\mathcal K\cap(-\mathcal K).
```

这是允许双向改变记录均值的线性空间。则

```math
 \boxed{\begin{aligned}
 \tfrac12\log(2\pi V)&\le\mathcal B\le\tfrac12\log(2\pi e V),\\
 \text{左等号}&\ \Longleftrightarrow\ \Sigma\ell\in L_0,\\
 \text{右等号}&\ \Longleftrightarrow\ d=V .
 \end{aligned}} \tag{8}
```

这两个条件检查的是不同对象。前者只看**哪些平移可以双向实现**；后者要求相应方向上的波动留在每份条件律的内部。

**左端。** 每枚切片的质量都不超过 $`(2\pi V)^{-1/2}`$。相对熵至少是总质量的负对数。若 $`\Sigma\ell\in L_0`$，取达到 $`V`$ 的 $`q`$，则 $`S_q\ell=\Sigma\ell-B_q\ell`$ 也在 $`L_0`$。令

```math
 h\sim\mathcal N(0,B_q+V a_q a_q^\top),\qquad b=\ell(h).
```

此时混合恰为 $`\gamma/\sqrt{2\pi V}`$，所以左端可取到。

反过来，切片混合的下确界能达到。证明同[两个方差篇](Projection.md)的紧化：核质量一致有界，有限参数时弱连续。$`|r|\to\infty`$ 则质量趋零；若 $`r`$ 有界而参数逃逸，均值逃远，协方差有界。因此有限部分仍是合法混合，欠缺质量可补。

若左端取等，极小混合几乎处处须有 $`v_q=V,r=0`$，归一化后为 $`\gamma`$。此时 $`h`$ 平均为零，且有有限二阶矩（条件均值二阶矩不超过整体二阶矩）。因 $`h`$ 在闭凸锥 $`\mathcal K`$ 中，它只能落在 $`L_0`$：以该多面锥的各个非负线性不等式取期望，必须逐个为零。协方差分解给

```math
 \mathbb E[hh^\top]=\mathbb E[B_q+V a_q a_q^\top].
```

向 $`L_0`$ 的正交补投影后取迹，得 $`a_q\in L_0`$ 几乎处处。所以 $`\Sigma\ell=S_q\ell+B_q\ell\in L_0`$。

**右端。** 仍取 $`v_q=V`$。令 $`H\sim\mathcal N(0,B_q),\ Z\sim\mathcal N(0,S_q)`$ 独立，$`U=H+Z`$。让 $`h=H`$，并独立取 $`r\sim\mathcal N(0,V)`$，$`b=\ell(h)+r`$。所得混合相对 $`\gamma`$ 的密度为 $`\mathbb E[\varphi_V(\ell(Z))\mid U]`$。对负对数用 Jensen，费用至多 $`\tfrac12\log(2\pi e V)`$。若 $`d=V`$，[两个方差篇](Projection.md)与[标量大参数极限](Normal.md)结合 (2) 给出反向等号。

若右端取等，刚才的 Jensen 必取等。由条件正态，$`\ell(Z)`$ 必等于某个 $`w`$ 中心化的线性读数 $`a'(U)`$，而 $`a'(H)=0`$，$`(\ell-a')(Z)=0`$。极小密度因此是 $`\varphi_V(a'(u))`$。

对于任意 $`h\in\mathcal K`$，取同一 $`q`$ 和 $`b=\ell(h)`$。先将这枚切片按 §4 平滑，再沿向极小混合中掺入它的方向求导。记平滑切片密度与极小密度之比为 $`z`$。由最优性，$`\int\log(1+s(z-1))/s\,d\gamma\le0`$；当 $`0<s\le1/2`$，差商下界为 $`-2`$。由 Fatou，平滑切片对 $`1/\varphi_V(a'(u))`$ 的积分至多为一。令平滑趋零，用 Fatou，仍有同一上界。然而在原切片上 $`a'(u)=a'(h)`$，所以

```math
 \varphi_V(0)/\varphi_V(a'(h))\le1 .
```

只能有 $`a'(h)=0`$。于是 $`a'`$ 被全部紧标号平均为零，而 $`\ell-a'`$ 在 $`q`$ 用到的每个标号上分别恒定。按[两个方差篇式 (2)](Projection.md)的证明，$`a'`$ 正是那里的正交投影，故 $`d=V`$。

这里看出三种约束的区别：独立重复的最低信息决定线性项；整批随机性收费把名次集中在一张薄片；最后半个自然信息单位的差别，才由单次数据中可移动的方向决定。
