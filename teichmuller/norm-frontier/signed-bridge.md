# 三维带符号判据：从面上的矩形到任意有限周长集

为什么只检查往原点靠的矩形有时会差一步？沿一条正坐标射线，集合如果从坐标面开始，只付一个起点价；如果中途才进入，它还会多出一道边界。把这项算回去，面上每个离底截线可以按**进入处的两倍费用**计价。这比只用有效投影得到的条件弱，而且在三维给出充要判据。

以下主证明不构造可测向量场，因此不需要假定锥缝或坐标面上的法向迹存在。

## 1. 归一化和判据

设三个位置权 $`w_i`$ 都是允许各坐标单独变号的范数，不要求三者相同。记

```math
P_w(E)=\sum_{i=1}^3\int_{\mathbb R^3} w_i\,d|D_i\mathbf1_E|,
\qquad M(x)=\max_i |x_i|.
```

若候选中心盒的半边为 $`s_1,s_2,s_3`$，先令 $`D=\mathrm{diag}(s_1,s_2,s_3)`$，把 $`E`$ 换为 $`D^{-1}E`$，并把第 $`i`$ 行换为 $`w_i(Dx)/s_i`$。换元前后单位体积费用一致。以下省略变换符号，目标盒为 $`[-1,1]^3`$，其单位费用记为

```math
C=\sum_i\int_{(0,1)^2}w_i(x)\big|_{x_i=1}\,dx_{-i}.
```

每次选定一个最大坐标 $`k`$，其余坐标记为 $`i,j`$。取正象限单位面 $`x_k=1,\ x_i=s,\ x_j=t`$，定义在 $`Q=(0,1)^2`$ 上的量

```math
W_i(s,t)=w_i(x),\quad W_j(s,t)=w_j(x),\qquad
H(s,t)=C-\sum_{\ell=1}^3\partial_\ell w_\ell(x).
```

最后一个求和中的导数均是**三维**坐标导数，尤其 $`\partial_k w_k`$ 不是面内导数。范数几乎处处可微，因不可微集沿射线不变，它在该面上也是零测。$`H\ge0`$，因为 $`\partial_\ell w_\ell\le w_\ell(e_\ell)`$，并且 $`C\ge\sum_\ell w_\ell(e_\ell)`$。后者使用无条件范数在正象限逐坐标非减的事实。

记 $`b_i(t)=W_i(0,t)`$，$`b_j(s)=W_j(s,0)`$。对矩形 $`R=(a,A)\times(b,B)\subset Q`$，允许 $`0\le a\lt A\le1`$、$`0\le b\lt B\le1`$。定义入口价

```math
L_i(a,t)=
\begin{cases}
b_i(t),&a=0,\\
2W_i(a,t),&a>0,
\end{cases}
\qquad
L_j(s,b)=
\begin{cases}
b_j(s),&b=0,\\
2W_j(s,b),&b>0.
\end{cases}
```

**判据。** 对所有有限体积、有限周长集都有 $`P_w(E)\ge C|E|`$，当且仅当三个面上每个这样的矩形都满足

```math
\boxed{\displaystyle
\int_R H\,ds\,dt
\ \le\ \int_b^B L_i(a,t)\,dt+\int_a^A L_j(s,b)\,ds,}
\qquad (1)
```

立方体及其伸缩取等，反变换后即给原候选盒的最优性。这把任意集合问题归结为三张面上各四个实参数的连续检查，并不是说只需检验有限个离散点。为证充分性，可把离底价降低到 $`2b_i(t),2b_j(s)`$；降低后的条件仍充分，但本文不主张它必要。

取整面时，若候选盒对三个半边的变化均驻定，则 (1) 是等式。实际上，对正象限盒的 $`k`$ 半边求导，驻定给出

```math
C=\int_Q\partial_k w_k+\int_0^1W_i(1,t)\,dt+\int_0^1W_j(s,1)\,ds.
```

再沿 $`s,t`$ 积分另外两个导数即得。整个充分性证明并不另需这个等式。

### 必要性：把不合格的矩形向外抬高

固定第 $`k`$ 面上的 $`R`$。从单位盒开始，把面上这块矩形向外抬高 $`\delta\gt0`$，并把新加的长方柱在三个坐标上作全部反射。准确地说，令

```math
E_\delta=[-1,1]^3\ \cup\;
\{1<|x_k|<1+\delta,\ a<|x_i|\lt A,\ b<|x_j|\lt B\}.
```

边界取舍按零测集忽略，若 $`a=0`$ 或 $`b=0`$，相邻的反射块在该坐标面处连成一体，**没有**零坐标处的侧壁。增加体积是 $`8\delta|R|`$。第 $`k`$ 面上的旧底被新顶代替，按 $`8\delta`$ 除后的费用增量趋于 $`\int_R\partial_k w_k`$，由几乎处处可微和 Lipschitz 界保证。第 $`i`$ 方向新增的侧壁费用按同样比例除后趋于

```math
\int_b^B \big[W_i(A,t)+\mathbf1_{\{a>0\}}W_i(a,t)\big]\,dt
=\int_R\partial_i w_i+\int_b^B L_i(a,t)\,dt .
```

即使 $`A=1`$，原壁向外延长的薄条也要计入；第 $`j`$ 方向同理。汇总三项，

```math
\lim_{\delta\downarrow0}
\frac{P_w(E_\delta)-C|E_\delta|}{8\delta}
=\int_b^B L_i(a,t)\,dt+\int_a^A L_j(s,b)\,ds-\int_R H.
```

故全局最优必有 (1)。反之若任一矩形违反 (1)，所有充分小的这种台阶都会严格胜过候选盒。这个竞争体一般非凸，因而**必要性针对允许所有有限周长集的原问题**。若需等体积比较，只须共同伸缩，单位体积费用不变。

## 2. 面上为什么只需检验矩形？

对任意非负 $`C^1(\overline Q)`$ 函数 $`\phi`$，我们要证

```math
\begin{aligned}
\int_Q H\phi
&\le \int_0^1 b_i(t)\phi(0,t)\,dt+
\int_0^1 b_j(s)\phi(s,0)\,ds\\
&\quad +2\int_Q\left[ W_i(\partial_s\phi)_+
+W_j(\partial_t\phi)_+\right]\,ds\,dt .
\end{aligned}
\qquad (2)
```

其中 $`z_+=\max(z,0)`$。只收费正向进入的变化，不收退出的变化。

先考虑把 $`Q`$ 等分为方格，$`S`$ 是其中一些格子的并。对每个格边相连的分支单独估计；仅在角点接触算作不同分支。用最小轴平行外包矩形 $`R`$ 包住该分支。由于格边连通，分支在两个轴上的投影，除端点外都与 $`R`$ 的投影一致。

固定一条不经过格边的水平截线，若它穿过 $`R`$，则一定穿过该分支。沿 $`s`$ 增大的方向，若分支在 $`s=0`$ 处已有内侧迹，便付 $`b_i(t)`$；否则首次进入点 $`s_0\ge a`$ 付 $`2W_i(s_0,t)`$。因 $`W_i`$ 对 $`s`$ 非减，两种情形的代价都至少为 $`L_i(a,t)`$。其余进入点代价非负。竖直截线同理。故该分支的全部入口价不小于外包矩形的右端价，而 $`H\ge0`$ 保证分支所需的积分不超过 $`\int_R H`$。应用 (1) 即可。不同分支的外包矩形即使重叠也不影响求和，因为加的是各分支的实际入口价，不是矩形并集的代价。

现取非负阶梯函数，各格常值。对所有超水平集使用上述格子估计并按高度积分。底部得到底迹项；内部竖格边得到 $`2W_i`$ 乘从左到右格值之差的正部，再沿边积分。内部横格边同理。顶面和右端不收费。

最后在每格取 $`\phi`$ 的中心值，网格趋细。底部迹和左端积分收敛；相邻格值之差除以网格宽度，分别一致逼近边上的 $`\partial_s\phi,\partial_t\phi`$，因为梯度一致连续。正部映射是 1-Lipschitz，所以内部边和收敛到 (2) 中的两个面积积分。这样不需要对任意可测集合的连通分支作选择。

反过来，在 (2) 中分别以两个一维光滑截断的乘积逼近矩形指标，靠底时从底部开始取 1，离底时在入口窄带中单调升到 1，出口只下降。由权重连续，得到恰好 (1)。因此使用 $`2W`$ 原价的 (1) 与面上的 (2) 等价。

## 3. 直接推到三维，无需场的边界迹

给定非负光滑紧支撑函数 $`u`$。先在正象限 $`\mathcal O`$ 内，应用 $`|a|=-a+2a_+`$，逐坐标分部积分：

```math
\begin{aligned}
\sum_\ell\int_{\mathcal O} w_\ell |\partial_\ell u|
={}&\int_{\mathcal O} u\sum_\ell\partial_\ell w_\ell
+\sum_\ell\int_{\{x_\ell=0,\ x_{-\ell}>0\}} w_\ell u\,dx_{-\ell}\\
&+2\sum_\ell\int_{\mathcal O} w_\ell(\partial_\ell u)_+ .
\end{aligned}
\qquad (3)
```

只在完成分部积分**之后**，按唯一最大坐标 $`x_k=m\gt0`$ 分锥。令 $`x_i=ms,\ x_j=mt`$，体积元为 $`m^2\,dm\,ds\,dt`$，且 $`\phi_m(s,t)=u(x)`$。几乎处处有 $`w_i(x)=mW_i(s,t)`$，$`\partial_i u=m^{-1}\partial_s\phi_m`$，各 $`\partial_\ell w_\ell`$ 零次齐次。于是把 (2) 乘以 $`m^2`$ 再对 $`m`$ 积分，左边就是该锥上的 $`\int (C-\sum_\ell\partial_\ell w_\ell)u`$，右边的正部积分对应非最大坐标 $`i,j`$。

面底 $`s=0`$ 的项是 $`m^2 b_i(t)\phi_m(0,t)\,dt\,dm`$，正好对应坐标面 $`x_i=0,\ x_j\lt x_k`$ 上的 $`w_i u\,dx_j\,dx_k`$，因为面积元为 $`m\,dt\,dm`$。另一底同理。三个锥加起来，每个坐标面恰好计一次；锥壁上没有分部积分，所以无额外接缝项。舍去 (3) 里每锥最大坐标的非负正部项，便得

```math
\sum_\ell\int_{\mathcal O}w_\ell|\partial_\ell u|\ \ge\ C\int_{\mathcal O}u.
```

把 $`u`$ 分别按符号反射到正象限，利用各权重单独变号不变，求和即得全空间结论。

## 4. 有限周长，包括无界集合

若 $`P_w(E)=+\infty`$ 则不必证明。否则取 $`0\le\eta_R\le1`$ 光滑，在半径 $`R`$ 内为 1、$`2R`$ 外为零，$`|\nabla\eta_R|\le c/R`$。先令 $`f_R=\eta_R\mathbf1_E`$，再与支撑于半径 $`\delta`$ 内的非负光滑单位质量核卷积，得到非负光滑紧支撑函数。若 $`L_i`$ 是 $`w_i`$ 的欧氏 Lipschitz 常数，由卷积的变差界和 Fubini，

```math
C\int f_R\le\sum_i\int w_i|\partial_i(\rho_\delta*f_R)|
\le \sum_i\int (w_i+L_i\delta)\,d|D_i f_R|.
```

先令 $`\delta\downarrow0`$。BV 乘积法则给 $`|D_i f_R|\le\eta_R|D_i\mathbf1_E|+\mathbf1_E|\partial_i\eta_R|\,dx`$。后项乘 $`w_i`$ 后的积分不超过常数倍的 $`|E\setminus B_R|`$，因 $`w_i(x)\le L_i |x|_2`$。再令 $`R\to\infty`$，结论成立。

## 5. 预留一份最大范数，得到稳定性

若存在 $`\epsilon\gt0`$，使 $`w_i\ge\epsilon M`$ 对所有行成立，把每一行改为 $`w'_i=w_i-\epsilon M`$。这不必是范数，但有本证明所需的全部其他性质：它非负、Lipschitz、一次齐次、逐坐标反射不变，且在各单位面上，非最大坐标方向的权仍非减。新的量为

```math
C'=C-3\epsilon,\qquad H'=H-2\epsilon,\qquad
W'_i=W_i-\epsilon,\qquad b'_i=b_i-\epsilon .
```

这是因为几乎处处 $`\sum_i\partial_i M=1`$ 于正象限。若 $`H'\ge0`$ 且新的矩形不等式 (1) 也成立，以上原封不动的论证给出

```math
\Delta_w(E):=P_w(E)-C|E|
\ge\epsilon\,[P_M(E)-3|E|].
```

其中 $`P_M`$ 是三行全取 $`M`$ 的费用。由 [立方体稳定性估计](../research-next/cube-stability.md)，令 $`Q_R`$ 为归一坐标中等体积的居中立方体、$`\alpha=|E\triangle Q_R|/|E|`$，可得

```math
\boxed{\frac{\Delta_w(E)}{|E|}
\ge \frac{\epsilon}{6(1+\alpha/2)^{1/3}}\alpha^2 .}
```

于是满足这种预留条件时，等号只有居中立方体（相差零测集不计）。归一化前相应地换回候选盒，体积比例 $`\alpha`$ 不变。若没有找到正的预留份额，仅凭 (1) 不作这种唯一性推断。

## 6. 为什么叫“带符号”？

可选的等价解释如下。若整面总量相等，则 (2) 可对一般实值光滑函数使用，因为加常数两侧同增。考虑所有 $`0\le Y_i\le 2W_i,\ 0\le Y_j\le2W_j`$ 的可测函数，组成弱星紧凸集。对每个测试函数 $`\phi`$，将其映到 $`\int_Q(Y_i\partial_s\phi+Y_j\partial_t\phi)`$。任意有限组测试下像集紧且凸，式 (2) 正是所需线性泛函不超过该像集在所有方向上的支持函数。有限维分离与紧集的有限交性质给出一对同时满足所有测试的 $`Y_i,Y_j`$：

```math
\int_Q(Y_i\partial_s\phi+Y_j\partial_t\phi)
=\int_QH\phi-\int b_i\,\phi(0,t)\,dt-\int b_j\,\phi(s,0)\,ds .
```

这是散度为 $`-H`$、底部给定通量、外侧零通量的弱表述，未假设逐点边界值。校准分量 $`W_i-Y_i`$ 的范围是 $`[-W_i,W_i]`$ 而不是 $`[0,W_i]`$，正是允许两倍入口价的原因。若权重在面内改为 $`W_i-\epsilon`$，再加回最大范数的场 $`\epsilon x`$，在单位面上得到 $`\epsilon(1-s)\le Y_i^{\mathrm{total}}\le2W_i-\epsilon(1+s)`$，另一方向同理。
