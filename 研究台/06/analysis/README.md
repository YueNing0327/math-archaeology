# 把缺模排成整表：无理偏移不再有线性项

[第五辑](../../05/analysis/README.md)用逆序配对把缺模数压到 $`n/2+O(n^{2/3})`$，但一对只命中一个时就无从计数。本篇不用等另一端命中：**让同一缺模在所有代数共轭下排队，数它在每条谱上排第几。** 无理参数只要有一个缺模就至少有两条谱。当最大共轭足够大，两条谱的排位组成严格凹的格链，多行多列还给出一个乘积限制。

## 1. 结论和适用范围

沿用第五辑第 1 节的解析前提：非零整函数 $`F`$ 满足 $`\int_{\mathbb C}|F(z)|^2e^{-\pi|z|^2}dA(z)<\infty`$，且 $`|F(z)|e^{-\pi|z|^2/2}`$ 有无穷多个全局最大点。峰集是圆，面积 $`n\in\mathbb Z_{>0}`$。另假设圆心 $`a\ne0`$，令 $`t=\pi|a|^2`$。下文所说的无理偏移指 $`t`$ 无理，不是说圆心的某个坐标无理。也可跳过这个背景，直接取任意 $`t>0`$ 和正整数 $`n`$。定义

```math
 C_n(X;t)=\sum_{j=0}^n \binom nj (-t)^{n-j}(X)_j,\qquad
 (X)_j=X(X-1)\cdots (X-j+1),\quad (X)_0=1.
```

缺模数 $`s`$ 等于 $`C_n(X;t)`$ 的不同正整数根数；在整函数语言里，就是 $`F`$ 的全部泰勒系数中恰为零的个数。原台：[EdgePublic，385–392 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/EdgePublic/GeoGaussianPeakSets.lean#L385-L392) 给峰集分类；[PaperProblems，1003–1013、1428–1438 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/PaperProblems/PoissonCharlierIntegralZeros.lean#L1003-L1013) 给三对角矩阵和全整根问题。两者之间的转换、偏心条件与低阶锐例见第五辑。以下是新增的纸笔推导，不作世界首创或 Lean 验证声明。

**无理参数统一界。** 对所有充分大的 $`n`$，同时对每个无理 $`t>0`$ 成立

```math
 \boxed{\quad s\le B_n:=1+\tfrac32(2n)^{2/3}.\quad}
```

即此分支 $`s/n`$ 一致趋于零。这里第 6 节的渐近证明借用经典短区间素数定理，不声称显式起点。若改用[素数平方判别](Elementary.md)及[立方体短证](Cube.md)，这条统一界不需要短区间定理。进一步的[平方权筛法](Sieve.md)在最大共轭不超过固定幂次时给出平方根界。第 6 节给出不依赖该定理的逐个 $`n`$ 验证办法；例如 $`n=10^8`$ 时，**所有无理偏移至多缺 512117 模**。这个整数是上界，不是取到的例子。

**更一般的有限结论。** 记 $`T_0=2^{46}n^8`$。取不同正参数 $`U_1>\cdots>U_d`$，$`T=U_1\ge T_0`$，其同阶多项式有 $`s`$ 个指定的不同公共**实**根。这里没有整根、代数数或共轭假设。则

- $`d\ge2`$ 时 $`s\le B_n`$；$`s\ge2`$ 时 $`d\le B_n`$。
- 当 $`d,s\ge1`$ 时，
  ```math
  \boxed{\quad\left\lfloor\frac{d-1}2\right\rfloor
              \left\lfloor\frac{s-1}2\right\rfloor\le n-1.\quad}
  ```
  特别地 $`d,s\ge2`$ 时 $`ds=O(n)`$，不能同时逼近 $`n^{2/3}`$ 量级。

若 $`t`$ 无理且 $`s>0`$，其极小多项式各根均为正实数，且共享所有整根。故在最大共轭足够大时，$`d`$ 可以直接读成参数代数次数。没有缺模则不必假设 $`t`$ 代数。**有理参数的单谱不由本篇的 $`B_n`$ 界覆盖。**

## 2. 先把公共实根排成一个整数矩阵

用指标 $`0,\ldots,n-1`$ 记 $`D=\operatorname{diag}(0,\ldots,n-1)`$。令 $`H`$ 的上下次对角元为 $`H_{i,i-1}=H_{i-1,i}=\sqrt i`$，其余为零。由三项递推 $`C_{r+1}=(X-U-r)C_r-rU C_{r-1}`$，$`C_n(X;U)`$ 的根就是

```math
 J(U)=U I+\sqrt U H+D
```

的升序特征值，记作 $`\lambda_\ell(U)`$，$`1\le\ell\le n`$。三对角的次对角元非零，逐行递推说明特征向量由首坐标确定，故谱单。$`H`$ 同理，记其升序根为 $`\xi_\ell`$。从行和界和 $`0\le D\le(n-1)I`$ 得

```math
 |\xi_\ell|\le 2\sqrt n,\qquad
 \lambda_\ell(U)=U+\sqrt U\,\xi_\ell+e_\ell(U),\quad 0\le e_\ell(U)\le n-1. \tag{1}
```

以下 $`s\ge1`$；$`s=0`$ 的计数结论显然。把公共根按 $`k_1<\cdots<k_s`$ 排好，定义 $`I_{ij}`$ 为 $`k_j`$ 在 $`J(U_i)`$ 中的排位。由同一根在 $`T`$ 与 $`U_i`$ 中的两次 (1)，

```math
 T-U_i\le2\sqrt n(\sqrt T+\sqrt{U_i})+n\le5\sqrt{nT},
 \qquad \sqrt T-\sqrt{U_i}\le5\sqrt n .
```

所以对所取参数 $`V>U`$，$`J(V)-J(U)=(\sqrt V-\sqrt U)((\sqrt V+\sqrt U)I+H)`$ 正定。故 $`I_{ij}`$ 的每行、每列都严格递增。尤其 $`s\ge1`$ 即有 $`d\le n`$。写

```math
 x_i=(T-U_i)/\sqrt T,\qquad y_j=(k_j-T)/\sqrt T,\qquad z_{ij}=x_i+y_j.
```

由 (1) 和上式，$`z_{ij}=\sqrt{U_i/T}\,\xi_{I_{ij}}+e_{I_{ij}}(U_i)/\sqrt T`$，故

```math
 |\xi_{I_{ij}}-z_{ij}|\le\delta:=11n/\sqrt T. \tag{2}
```

关键是整个索引表共用这同一个误差界，且 $`z_{ij}`$ **恰为行坐标加列坐标**。

## 3. 把 Hermite 根变成等距整数的相位

$`H`$ 的特征多项式 $`P_n`$ 满足 $`P_{r+1}=X P_r-r P_{r-1}`$，$`P_0=1,\ P_1=X`$，故 $`P_r'=rP_{r-1}`$。于是 $`w=e^{-X^2/4}P_n`$ 满足

```math
 w''+q(X)w=0,\qquad q(X)=n+\tfrac12-X^2/4.
```

相邻根距大于 $`1/\sqrt n`$：根间距为 $`h`$ 时分部积分得 $`\int w'^2\le(n+1/2)\int w^2`$，而从左端积分再用 Cauchy 不等式得 $`\int w^2\le(h^2/2)\int w'^2`$。据此和 (2)，相邻 $`x`$ 之差、相邻 $`y`$ 之差都至少为 $`1/\sqrt n-2\delta>3/(4\sqrt n)`$。

**相位引理。** 存在严格递增的实相位 $`\phi`$，使 $`\phi(\xi_\ell)=\ell`$，且在 $`|X|\le2\sqrt n+1/\sqrt n`$ 内有

```math
 \frac1{512}\le\phi'(X)\le\sqrt n,\qquad
 (\log\phi')''(X)\le-\frac1{96n},\qquad
 \phi''(X)=-X m(X)\phi'(X),\quad m(X)\ge\frac1{96n}. \tag{3}
```

**证明。** 取正积分

```math
 A(X)=\int_0^1 a(u)e^{uX^2/2}\,du,\qquad
 a(u)=\frac{(1-u)^n}{\sqrt u\,(1+u)^{n+1}}.
```

它使三阶方程 $`A'''+4qA'+2q'A=0`$ 成立。确实，代入左边，除去公共因子 $`X`$ 后，被积式为

```math
 [3u^2+(4n+2)u-1+X^2(u^3-u)]a(u)e^{uX^2/2}
 =2\frac{d}{du}\left[(u^3-u)a(u)e^{uX^2/2}\right].
```

两端边界为零，$`X=0`$ 由连续性补齐。积分号下求导合法，因为在任意有界 $`X`$ 区间上，各阶导数都可用 $`a(u)`$ 的常数倍控制。故

```math
 Q=qA^2+\tfrac12 AA''-\tfrac14(A')^2
   =A(0)^2\big(n+\tfrac12+\tfrac12 A''(0)/A(0)\big)>0
```

是常数。令 $`\phi'=\sqrt Q/(\pi A)`$。直接二次求导可验 $`\sqrt A\sin(\pi\phi),\sqrt A\cos(\pi\phi)`$ 是原二阶方程的两组线性无关解，其 Wronskian 的绝对值为 $`\sqrt Q`$。所以调整一个加法常数即可使 $`w`$ 的相继零点满足 $`\phi(\xi_\ell)=\ell`$。

用 $`a(u)e^{uX^2/2}`$ 归一化为概率密度，取 $`m(X)`$ 为 $`u`$ 的期望，则

```math
 (\log A)'=Xm(X),\qquad
 (\log A)''=m(X)+X^2\operatorname{Var}_X(u),\qquad
 m(X)\ge m(0).
```

最后一步因对 $`X^2/2`$ 求导得方差。对 $`u\le1/(4n)`$，由 $`((1-u)/(1+u))^n\ge(1-2u)^n\ge1-2nu\ge1/2`$，有 $`a(u)\ge1/(4\sqrt u)`$；另一方面 $`\log((1-u)/(1+u))\le-2u`$，故

```math
 \frac1{4\sqrt n}\le A(0)\le\sqrt{\pi/(2n)}<\frac2{\sqrt n},
 \quad
 \int_0^1 u a(u)\,du\ge\frac1{48n^{3/2}}.
```

这给出 $`m(0)\ge1/(96n)`$。指定区间上 $`A(0)\le A(X)\le2e^{5/2}`$，结合 $`\sqrt Q/A(0)\in[\sqrt n,\sqrt{n+1}]`$ 即得 (3)。证毕。

## 4. 两条谱的共同点：严格凹格链

先取任意两行，沿列看排位对 $`(a_j,b_j)`$，对应的 $`z`$ 值相差固定的 $`\Delta>3/(4\sqrt n)`$。也可以取任意两列，沿行看，完全相同。下文只需至少两个排位对；单点情形显然。由 (2)，

```math
 \big|\xi_{b_j}-(\xi_{a_j}+\Delta)\big|\le2\delta.
```

令 $`G(v)=\phi(\phi^{-1}(v)+\Delta)`$。在最小至最大 $`a_j`$ 之间，$`X=\phi^{-1}(v)`$ 以及 $`X+\Delta`$ 都在 (3) 区间内：端点成立，中间由单调性成立。于是

```math
 |b_j-G(a_j)|\le 2\sqrt n\,\delta,
```

```math
 G''(v)=\frac{\phi'(X+\Delta)}{\phi'(X)^2}
 \left[(\log\phi')'(X+\Delta)-(\log\phi')'(X)\right]
 \le-\frac1{65536 n^{5/2}} .
```

因为 $`\Delta>3/(4\sqrt n)`$，最后常数正好来自 $`3/(4\cdot512\cdot96)`$。任取连续三点，两个横向间隔至少为 1，故真曲线上前后割线斜率下降至少 $`1/(65536 n^{5/2})`$（把对应的二次函数加回去即为凹函数）。替换为整数纵坐标后，斜率差误差至多

```math
 8\sqrt n\,\delta\le\frac{88}{2^{23} n^{5/2}}<\frac1{65536 n^{5/2}}.
```

所以整数点依旧严格凹。相邻增量是互不相同的正整数向量，总 $`\ell^1`$ 长度至多 $`2n-2`$。若点数为 $`M`$，对任意正整数 $`L`$，长度不超过 $`L`$ 的正整数向量只有 $`L(L-1)/2`$ 个，故

```math
 M\le 1+\frac{L(L-1)}2+\left\lfloor\frac{2n-2}{L+1}\right\rfloor
 \le B_n\quad\left(L=\lfloor(2n)^{1/3}\rfloor\right). \tag{4}
```

取两行得到 $`s`$ 的界，取两列则得到 $`d`$ 的界。这里用的是经典凸格链计数；前面的定量相位界确保了取整误差不会破坏它。

## 5. 多条谱：每个小方格至少贡献一个整数

取行列中位下标 $`(i_0,j_0)=(\lceil d/2\rceil,\lceil s/2\rceil)`$。若 $`z_{i_0j_0}\ge0`$，就取其右下方含边界的子表，反之取左上方。整个子表的 $`z`$ 同号，至少有 $`\lfloor(d-1)/2\rfloor\lfloor(s-1)/2\rfloor`$ 个单位下标小方格。

在任一小方格内，先把排位用 $`\phi(z_{ij})`$ 代替。每个角误差至多 $`\sqrt n\,\delta`$。设实际两边坐标差为 $`h,l>3/(4\sqrt n)`$，$`z`$ 为左上角坐标和。四角混合差为

```math
 \phi(z+h+l)-\phi(z+h)-\phi(z+l)+\phi(z)
 =\int_0^h\int_0^l \phi''(z+u+v)\,dv\,du .
```

由 (3) 其符号在整个子表上一致，绝对值至少

```math
 \frac{hl(h+l)}{2\cdot512\cdot96n}
 \ge\frac{27}{64\cdot512\cdot96\, n^{5/2}}
 >4\sqrt n\,\delta .
```

这里用到：在非负半轴，$`z+u+v\ge u+v`$；非正半轴则反向从另一角量起。因此原排位的混合差同号且为非零整数。全部相加只剩子表四角，即首尾两行横向增量之差，绝对值至多 $`n-1`$。第 1 节的乘积界得证。

## 6. 如何拿到大共轭

把第五辑第 4 节的估值论证改成可变窗口。设 $`s>0`$，则任意一个整根 $`k`$ 使 $`C_n(k;t)=0`$，这是首项为 $`(-t)^n`$ 的整数方程。因此 $`t`$ 是代数整数。记首一极小多项式为 $`f(Y)`$，次数为 $`d`$。所有共轭都正实：令 $`r=\min(k,n),\alpha=|n-k|`$，则

```math
 C_n(k;Y)=(-Y)^{n-r}r! L_r^\alpha(Y).
```

这里 $`L_r^\alpha=Y^{-\alpha}e^Y(d/dY)^r(e^{-Y}Y^{r+\alpha})/r!`$。分部积分 $`r`$ 次得它对正权 $`Y^\alpha e^{-Y}`$ 与低次多项式正交，乘入所有变号点的一次因子即知它有 $`r`$ 个正实根。$`t\ne0`$ 故其所有共轭均正。又 $`d\le n`$，各共轭对应的 $`C_n(X;U_i)`$ 在下降阶乘基中是 Vandermonde 型的独立向量，都被 $`s`$ 个公共整根的因子积 $`g(X)`$ 整除，故 $`d\le n-s+1`$。

**有限窗口准则。** 取整数 $`0\le h<n/2`$。若 $`s>2h+1`$，则最大共轭 $`T`$ 满足

```math
 \boxed{\qquad \log T\ge\frac{s-2h-1}{n}\sum_{n-h<p\le n}\log p,\qquad p\ \text{为素数}.\qquad} \tag{5}
```

证明：固定窗口内的 $`p`$。模 $`p`$ 有

```math
 C_n(X;Y)\equiv (X^p-X-Y^p)\,C_{n-p}(X;Y).
```

这是直接展开下降阶乘并用 $`(1+z)^p=1+z^p`$ 得到的。对 $`\bar f`$ 在模 $`p`$ 代数闭包中的任一根 $`\tau`$，有 $`\bar g\mid C_n(X;\tau)`$，因为首一除法 $`C_n(X;Y)\bmod g(X)`$ 的每个系数都被 $`f(Y)`$ 整除。若 $`\tau\ne0`$，上式首因子在素域上无根，故 $`s\le n-p`$，矛盾。于是 $`\bar f=Y^d`$。

写 $`f=\sum f_iY^i`$，令 $`\rho=\min_{i<d}v_p(f_i)/(d-i)>0`$，$`v_p(0)=+\infty`$。目标是 $`\rho\ge(s-2h-1)/n`$；若 $`\rho\ge1`$ 已证。设 $`\rho<1`$，其最简分母 $`b\le d\le n-s+1<p`$，故 $`p\rho`$ 非整数。

给单项 $`cY^j`$ 赋权 $`v_p(c)+j\rho`$。乘积最低权项的最左下标和最右下标分别相加，因两端各有唯一的最低权贡献，不能抵消。$`f`$ 的最高次项和达到 $`\rho`$ 的项都是最低权项，故每个非零倍式也至少有两项同为最低权。又 $`\bar g\mid (X)_n`$。把 $`0,\ldots,n-1`$ 叫作标签，其中 $`2(n-p)`$ 个落入双标签剩余类。按重数计，整根中至多这么多个可落入双标签类，其余至少 $`s-2h`$ 个在单标签类，余数 $`m\in[n-p,p-1]`$ 互异。

对每个这样的根 $`k`$，展开 $`C_n(k;Y)`$，按下降阶乘下标 $`j`$ 分段，各段最低权为

| 下标段 | 最低权 |
|---|---|
| $`0\le j\le n-p`$ | $`p\rho`$ |
| $`n-p<j\le m`$ | $`1+(n-m)\rho`$；空段忽略 |
| $`m<j\le n`$ | $`v_p(k-m)`$；$`k=m`$ 时忽略 |

因为 $`\binom nj`$ 的估值只在 $`n-p<j<p`$ 是 1，其余为 0；而 $`(k)_j`$ 越过 $`m`$ 才遇到唯一一个含 $`p`$ 的因子。每个非零段的最低权唯一。第一、三段不能相等，第一、二段相等只允许一个 $`m`$。故至少 $`s-2h-1`$ 个互异的 $`m`$ 必须使第二、三段同权，即 $`b\mid n-m`$。所以 $`\lfloor n/b\rfloor\ge s-2h-1`$，得到所需的 $`\rho`$ 下界。再由 $`v_p(f_0)\ge d\rho`$ 及 $`T^d\ge|f_0|`$ 得 (5)。

**渐近应用。** 取 $`h=\lfloor n^{5/8}\rfloor`$。经典的 [Huxley 短区间素数定理，见 Matomäki 在 MIT 的讲义](https://math.mit.edu/~drew/MITNT/KaisaMatomakiSlides.pdf#page=11) 给出：对固定 $`\varepsilon>0`$，区间起点为 $`x`$、长度 $`H\ge x^{7/12+\varepsilon}`$ 且 $`H=o(x)`$ 时，区间内素数个数渐近于 $`H/\log x`$。取 $`x=n-h,\ H=h,\ \varepsilon=1/48`$，故 (5) 里的和为 $`(1+o(1))n^{5/8}`$。若 $`s>2 n^{2/3}`$，(5) 右边至少为 $`(2-o(1))n^{7/24}`$，最终超过 $`\log T_0`$。若 $`t`$ 无理，此时至少有两个不同共轭，故可用第 4 节。若 $`s\le2 n^{2/3}`$，本来就满足 $`B_n`$。两支合并即得首条结论。

**逐个阶数的例子，不借渐近定理。** 在 $`n=10^8,h=10^5`$ 时，末段恰有 5454 个素数，每个大于 $`2^{26}`$。若 $`s\ge430000`$，则

```math
 (430000-200001)\cdot5454\cdot26=32614778196>262n .
```

由 (5) 有 $`T>2^{262}>T_0`$。在 (4) 取 $`L=584`$ 得 $`s\le512117`$；若 $`s<430000`$ 则更小。用 [check.py](check.py) 可重做这次纯整数核算，并检验文中的常数比较。这个有限检查不代替任何渐近证明。

**边界。** 两条谱的论证实际上只要求两个不同正参数和一个足够大的最大参数；无法凭空给整数 $`t`$ 添一个共轭。本文既未证明 $`2/3`$ 指数最优，也未把「取不到很多整根」当作「每阶至多缺常数个模」。
