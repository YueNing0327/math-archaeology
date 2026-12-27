# 从面上的 Hall 条件到整个空间的最优盒

这是一条**充分条件**。它不预设竞争集合凸、对称、星形或逐坐标下闭。真正需要另证的是面上的全部可测集不等式，不能只检查矩形或若干网格点。

## 1. 问题、归一化与总量

设 $`n\ge2`$，每个 $`w_i`$ 都是 $`\mathbb R^n`$ 上对任一坐标单独变号不变的范数。对有限体积、有限周长集 $`E`$ 定义

```math
P(E)=\sum_{i=1}^n\int w_i(x)\,d|D_i\mathbf1_E|(x).
```

在约化边界上，这就是对 $`\sum_i w_i(x)|\nu_i|`$ 积分。无穷成本的情形允许在内。

若待验证的居中盒半边为 $`s=(s_1,\ldots,s_n)\gt0`$，令 $`D=\mathrm{diag}(s)`$，用 $`x=Dz`$ 换元。每个方向的变差测度带因子 $`\det D/s_i`$，体积带因子 $`\det D`$；因此新权重必须取

```math
\widehat w_i(z)=\frac{w_i(Dz)}{s_i}.
```

下文把新权重仍记作 $`w_i`$，所验盒为 $`[-1,1]^n`$。其单位成本为

```math
C=\sum_i\int_{[0,1]^{n-1}} w_i(x)\big|_{x_i=1}\,dx_{-i}.
```

对每个 $`k`$，看正象限的面 $`Q_k=\{x_k=1,\ 0\lt x_j\lt1\ (j\ne k)\}`$，赋予其他 $`n-1`$ 个坐标的 Lebesgue 测度。以 $`\pi_j`$ 表示从此面删掉第 $`j`$ 坐标，$`j\ne k`$。底空间 $`Q_{kj}=(0,1)^{n-2}`$；零维时为质量一的单点。令

```math
H(x)=C-\sum_i \partial_i w_i(x),\qquad
b_j(\pi_j x)=w_j(x_1,\ldots,x_{j-1},0,x_{j+1},\ldots,x_n).
```

每一面的 $`H,b_j`$ 都单独定义，省去下标 $`k`$。范数在全空间 Lipschitz，且一次齐次，故不可微集沿射线不变；若它在某一面上有正测度，张成的锥段就有正体积，与几乎处处可微矛盾。$`H,b_j`$ 均有界，$`b_j\ge w_j(e_k)\gt0`$。由坐标反射对称及凸性，$`w_i`$ 在正象限对各坐标非减；又 $`\partial_i w_i\le w_i(e_i)`$、$`C\ge\sum_iw_i(e_i)`$，所以 $`H\ge0`$。

对可测 $`S\subset Q_k`$，记 $`\pi_j^+ S`$ 为第 $`j`$ 坐标截线具有正长度的底点集合，只按几乎处处意义使用，不取逐点投影。假设每个面均满足

```math
\int_S H \ \le\ \sum_{j\ne k}\int_{\pi_j^+S}b_j
\quad\text{对所有可测 }S\subset Q_k,
\qquad
\int_{Q_k}H=\sum_{j\ne k}\int_{Q_{kj}}b_j.
\qquad (1)
```

**结论：** 对所有上述集合 $`E`$，有 $`P(E)\ge C|E|`$，并在单位盒及其共同伸缩上取等。归一化前取等盒为相应的中心盒。严格条件下的唯一性见第 5 节。

**总量为何自然成立？** 若已知单位盒是所有中心盒中的驻点，对正象限盒仅改变第 $`k`$ 个半边。把单位成本的分子、分母均除以 $`2^n`$，在半边为 1 处求导得到

```math
C=\int_{Q_k}\partial_k w_k+\sum_{j\ne k}\int_{Q_{kj}} w_j|_{x_k=x_j=1}.
```

第一项来自第 $`k`$ 面的移动，其余项是其他面增加的薄条；面上几乎处处可微及 Lipschitz 界允许取导。再沿第 $`j`$ 个坐标使用一维微积分基本定理，即得 (1) 的总量等式。这个计算不证明 (1) 的其余不等式。

## 2. 连续分配引理

固定一面。条件 (1) 等价于存在有界可测函数 $`h_j`$，$`j\ne k`$，使

```math
h_j\ge0,\qquad \sum_{j\ne k}h_j=H,\qquad
\int_0^1 h_j(x_{-j},v)\,dv=b_j(x_{-j}) .
\qquad (2)
```

此处 $`x_k=1`$，$`(x_{-j},v)`$ 表示将 $`v`$ 插回第 $`j`$ 槽；等式按几乎处处理解。必要性直接由对 $`S`$ 积分及 Fubini 得出。

反向用凸分离。所有满足前两项的 $`(h_j)`$ 构成 $`\prod L^\infty(Q_k)`$ 中的非空、凸、弱星紧集：各分量在 $`[0,\|H\|_\infty]`$ 内，约束可用 $`L^1`$ 测试，应用 Banach–Alaoglu 定理。取各自纤维积分的映射在弱星拓扑下连续，因为其预伴随就是把 $`\varphi_j\in L^1(Q_{kj})`$ 拉回为 $`\varphi_j\circ\pi_j`$。故所有可实现的纤维积分向量是弱星紧凸集。

若目标 $`b`$ 不在其中，严格分离可取一组实 $`L^1`$ 函数 $`\varphi_j`$ 使

```math
\sum_j\int b_j\varphi_j
<
\inf_{h_j\ge0,\ \sum h_j=H}\sum_j\int h_j(\varphi_j\circ\pi_j)
=\int H\min_j(\varphi_j\circ\pi_j).
\qquad (3)
```

最后一步只需逐点把全部质量分给最小分量，同值时选编号最小者。对有界非负 $`\varphi_j`$，右边的超水平集为

```math
S_t=\bigcap_j\pi_j^{-1}\{\varphi_j>t\}.
```

其每个有效投影都包含在相应的 $`\{\varphi_j\gt t\}`$ 中。将 (1) 用于 $`S_t`$，再对 $`t\ge0`$ 积分，即得 (3) 的反向不等式。一般有界实测试可共同加常数变为非负，总量相等保证两边增量相同。最后逐分量截断到 $`[-N,N]`$，利用最小值之差至多为各分量之差绝对值的和以及 $`H,b_j`$ 有界，传到全部 $`L^1`$ 测试。矛盾证明 (2)。

这个论证还说明：实际证 (1) 时，检查形如 $`\bigcap_j\pi_j^{-1}A_j`$ 的集合就够了。一般 $`S`$ 除去零测集后包含于取 $`A_j=\pi_j^+S`$ 的交集内，且交集的有效投影不扩大。

## 3. 把分配接成全空间的场

每个面选择一组 (2) 的 Borel 代表。先在 $`x_i\ge0`$ 且 $`x_k=\max_i x_i=M\gt0`$ 的锥内，记 $`y=x/M\in\overline Q_k`$。定义

```math
X_k(x)=w_k(x),\qquad
X_j(x)=w_j(x)-M\int_{y_j}^1h_j(y_{-j},v)\,dv\quad(j\ne k).
\qquad (4)
```

对于满足 (2) 的底点，积分非负、至多为 $`b_j(y_{-j})`$，而 $`w_j(y)\ge b_j(y_{-j})`$。因此 $`0\le X_j\le w_j`$；在 $`x_j=0`$ 时 $`X_j=0`$，在 $`x_j=M`$ 时 $`X_j=w_j`$。延拓时令 $`X_j(x)=\mathrm{sgn}(x_j)X_j(|x|)`$，这里 $`|x|`$ 表示逐坐标绝对值。在无关的零测集上可任取满足点值界的代表；下文通量使用沿自身坐标连续的截线代表。

关键不是假装整个 $`X`$ 光滑，而是逐个证明 $`X_i`$ 沿自身坐标的绝对连续性。固定其余坐标，除去零测的底点，其他绝对坐标有唯一正最大值 $`M`$，在第 $`k`$ 个槽。面上的坏底点经 $`x_{-i}\leftrightarrow(M,y_{-\{i,k\}})`$ 变换仍为零测，Jacobian 为 $`M^{n-2}`$。在 $`|x_i|\lt M`$ 的截线上，(4) 的积分仅改变下限，且在零处两侧同值。在 $`|x_i|\gt M`$ 时，分量是 $`\mathrm{sgn}(x_i)w_i(x)`$；在 $`\pm M`$ 处积分恰为零，两段匹配。因此几乎每条这样的截线都有全线 Lipschitz 代表，斜率界可取 $`w_i(e_i)+\max_k\|H_k\|_\infty`$。别的分量沿这条线有无跳跃不影响分布导数 $`\partial_iX_i`$。

回到任意开锥，在正象限内几乎处处有

```math
\partial_kX_k=\partial_k w_k,\qquad
\partial_jX_j=\partial_j w_j+h_j(y)\quad(j\ne k).
```

范数的一阶导数零次齐次，变号后自身坐标的两次符号相消，故散度几乎处处是 $`C`$。由上述沿线绝对连续性和 Fubini 逐项分部积分，对每个光滑紧支撑测试函数也有 $`\int X\cdot\nabla\psi=-C\int\psi`$。这排除了排序切换处的隐藏奇异散度。

## 4. 不要求边界光滑

取非负紧支撑光滑单位质量核 $`\rho_\varepsilon`$，支撑在半径 $`\varepsilon`$ 内。令 $`X^\varepsilon=X*\rho_\varepsilon`$。则 $`\mathrm{div}X^\varepsilon=C`$，并有

```math
|X_i^\varepsilon(x)|\le w_i(x)+L_i\varepsilon
```

其中 $`L_i`$ 为 $`w_i`$ 关于欧氏距离的 Lipschitz 常数。令 $`0\le\eta_R\le1`$ 在半径 $`R`$ 内为 1、$`2R`$ 外为零、$`|\nabla\eta_R|\le c/R`$。在 BV 分部积分中使用 $`\eta_R X^\varepsilon`$，得

```math
C\int_E\eta_R\le\sum_i\int\eta_R(w_i+L_i\varepsilon)\,d|D_i\mathbf1_E|
+\left|\int_E X^\varepsilon\cdot\nabla\eta_R\right|.
```

因 $`|X^\varepsilon(x)|=O(|x|_2+\varepsilon)`$，末项在固定 $`\varepsilon`$、$`R\to\infty`$ 时趋于零。若 $`P(E)`$ 有限，先令 $`R\to\infty`$，再令 $`\varepsilon\downarrow0`$，即获结论；无限时无须证明。这条路线完全不把任意的 $`L^\infty`$ 代表直接代入奇异测度。

## 5. 何时能证明只有盒子取等？

下列两个条件任一个足够，第二个更弱。它们不是额外强加给不等式本身的前提。

**可量化的保留份额。** 在每面找到 $`\epsilon\gt0`$，使

```math
H'=H-\epsilon\sum_{j\ne k} b_j\circ\pi_j\ge0,\qquad
b'_j=(1-\epsilon)b_j\ge0
```

仍满足 (1)。此时给 $`H',b'`$ 作分配后，把预留的 $`\epsilon b_j`$ 加回各分量。由 (4)，全空间几乎处处有

```math
|X_i(x)|\le w_i(x)-c(\|x\|_\infty-|x_i|),\quad
c=\min_{k,\ i\ne k}\epsilon_k w_i(e_k)>0 .
```

右边是 Lipschitz 函数，直接复用第 4 节即得带余量的下界

```math
P(E)-C|E|\ge c\sum_i\int(\|x\|_\infty-|x_i|)\,d|D_i\mathbf1_E|.
```

**只要求每条纤维末段有质量。** 在每个面，对每个 $`j\ne k`$、几乎每个底点，要求 (2) 的分配满足

```math
\int_t^1 h_j(y_{-j},v)\,dv>0 \quad(0\lt t<1).
```

只查有理 $`t`$ 即可。则对几乎每条第 $`i`$ 坐标截线，沿线连续的代表满足 $`|X_i|\lt w_i`$ 于 $`|x_i|\lt M`$ **所有**点。为把严格性传给奇异边界，使用 BV 的标准一维切片定理：$`D_i\mathbf1_E`$ 与 $`|D_i\mathbf1_E|`$ 分别按横向 Lebesgue 测度分解为截线特征函数的导数与其总变差。在几乎每条截线上用沿线 Lipschitz 代表和第 4 节截断作一维分部积分，积分后令 $`R\to\infty`$。由 $`P(E)\lt\infty`$ 可取极限，得到

```math
C|E|=-\sum_i\int X_i\,dD_i\mathbf1_E
\le\sum_i\int|X_i|\,d|D_i\mathbf1_E|\le P(E).
```

这里截线代表对相应的方向变差测度是唯一的，因为它在几乎每条截线上连续且由其 Lebesgue 类决定。

**等号的几何。** 任一条件下，取等要求 $`|D_i\mathbf1_E|`$ 集中在 $`|x_i|=\|x\|_\infty`$。在这样的截线端点，$`X_i=\mathrm{sgn}(x_i) w_i`$；由同一切片分部积分，外法向第 $`i`$ 分量只能与 $`x_i`$ 同号或为零。故在有唯一最大绝对坐标 $`\sigma x_i\gt0`$ 的开锥里，横向分布导数全为零，沿 $`t=\sigma x_i`$ 的导数为非正测度。锥内每个横截面都是连通的开盒，按切片或用锥内开长方体局部检验可知，特征函数几乎处处只依赖 $`t`$，且是非增函数。于是集合在那里等于 $`t\lt a_{i,\sigma}`$ 的截锥，允许某些半径为零，有限体积排除无限半径。

若相邻两锥半径不同，它们的公共面在两个半径之间出现一片跳面，法向与 $`\sigma e_i-\tau e_j`$ 平行。这两个非零法向分量必有一个与对应坐标反号，与等号要求矛盾。$`n\ge2`$ 时各锥的邻接图连通，故所有半径相同。对正体积集，唯一取等形状是中心在原点的轴平行正立方体，按零测差异识别。反变换即为所验最优盒。
