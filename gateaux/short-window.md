# 相邻几阶导数，能否同时抵消？

[加托研究入口](README.md) · [数学考古首页](../README.md) · [查新对照](../prior-art/gateaux.md#ga01)

**反过来问。** 本文固定振幅和频率，允许独立改变相位。若改为自行设计一个函数，能不能让每一对相邻阶都够用？见[实值正弦级数的反例](adjacent-counterexample.md)与[两阶替代构造](adjacent.md)。

[回到主文](dilations.md) · 本文是从加托 [§§45–46，印刷 pp.94–96](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=26) 出发的独立推演。原文没有以下插值论证。所有对数均为自然对数。

直观上，第 $`K`$ 阶导数给频率 $`\lambda n`$ 乘上 $`(\lambda n)^K`$。若只算这一阶，各项完全可能因相位不同而互相抵消。若允许多看 $`d`$ 阶，就能给每项再乘一个次数至多 $`d`$ 的多项式，指定一项保留、若干项消失。难点在于：多项式会放大漏掉的项，必须把这些放大一起算进去。

## 一、要检验的命题

设 $`\Lambda`$ 是无穷递增正整数列，邻项之比至少为某个固定 $`q>1`$。对任意实相位阵列 $`\theta=(\theta_{\lambda,n})`$，设

```math
U_\theta(x)=\sum_{\lambda\in\Lambda}\sum_{n\ge1}
\frac{e^{-\lambda}}{n!}\cos(\lambda n x+\theta_{\lambda,n}),\qquad
M_r=\sum_{n\ge1}\frac{n^r}{n!}.
```

每个固定阶数的实导数都绝对一致收敛。写

```math
A_r(x,\theta)=\left(\frac{|U_\theta^{(r)}(x)|}{r! M_r}\right)^{1/r},\qquad r\ge1 .
```

**命题 C 的加强版。** 当 $`K\in\Lambda`$ 趋于无穷，取正整数 $`b`$ 使
$`b\log b\le K<(b+1)\log(b+1)`$，令 $`H=\lceil48 b/\log b\rceil`$，则

```math
\boxed{\displaystyle
\max_{K\le r\le K+4H+1}A_r(x,\theta)\longrightarrow1
\quad\text{一致于所有实 }x\text{ 和所有 }\theta.}
```

即使让不同频率对 $`(\lambda,n)`$ 独立选相位，也不能同时压低这一窗里的全部导数。窗宽为 $`O(K/\log^2 K)`$；常数 48 只是证明方便，不声称最佳。取 $`\lambda=j!`$、$`\theta_{\lambda,n}=\lambda b_n`$ 就是主文的情形。由 $`M_r^{1/r}\sim r/(e\log r)`$，结论给出每个点的精确增长上极限和零泰勒半径。

**全局上界。** 对整数 $`\ell\ge1`$，在 $`[\ell,\ell+1]`$ 上有 $`t^r e^{-t}\ge \ell^r e^{-\ell-1}`$，故

```math
\sum_{\lambda\in\Lambda}\lambda^r e^{-\lambda}\le e\int_1^\infty t^r e^{-t}dt\le e\,r!,\qquad A_r\le e^{1/r}.
```

下面证明匹配的下界。先给一个可直接用于有限参数的宽窗，再缩短窗口。两种做法共用第二节。

## 二、把问题化成一项与余项的比较

取正整数 $`a\sim K/\log K`$，令 $`D=-i\,d/dx`$。设 $`P(y)=\sum_{\ell=0}^d p_\ell y^\ell`$，其中
$`P(1)=1,\ d=o(K)`$，且系数绝对和 $`B=\sum|p_\ell|=\exp(o(K))`$。考虑

```math
V=\left(\frac D{Ka}\right)^K P\!\left(\frac D{Ka}\right)U_\theta.
```

把每个余弦拆成正负频率。目标项是 $`(\lambda,n,\text{符号})=(K,a,+)`$，处理后模为 $`T=e^{-K}/(2a!)`$。对符号 $`\sigma=\pm1`$，其他项相对于 $`T`$ 的模是

```math
e^{K-\lambda}\frac{a!}{n!}
\left(\frac{\lambda n}{Ka}\right)^K
\left|P\!\left(\frac{\sigma\lambda n}{Ka}\right)\right|.
\tag{1}
```

记所有这些模之和为 $`E`$。**不同指标可能产生同一个频率；这里按指标而非不同频率求和，故不需要唯一分解。** 若 $`E<1`$，则 $`|V|\ge(1-E)T`$，所以至少有一阶 $`K\le r\le K+d`$ 满足

```math
\frac{|U_\theta^{(r)}(x)|}{(Ka)^r}\ge\frac{(1-E)T}{B}.
\tag{2}
```

### 换回导数的自然尺度

窗内各阶一致满足

```math
1\le\frac{a! M_r}{a^r}\le
a!\exp(a)\left(\frac r{e a\log a}\right)^r=\exp(o(K)),\qquad
\frac{r!}{K^r}=\exp(-K+o(K)).
\tag{3}
```

第一式下界取 $`n=a`$，上界对 $`n^r e^{-tn}`$ 取最大值并令 $`t=\log a`$。置 $`u=a\log a\sim K`$，上界的对数为 $`u-r+r\log(r/u)+O(\log a)=o(K)`$。第二式只需 $`\log(r!)=r\log r-r+O(\log r)`$。因此只要能证 $`E=o(1)`$，(2) 和 (3) 就给出 $`\max A_r\ge\exp(-o(1))`$，没有相位依赖。

### 统一处理其他 $`\lambda`$ 的所有项

由 $`|P(y)|\le B(1+|y|^d)`$，把 (1) 中 $`\lambda\ne K`$ 的项求和，所得不超过

```math
2B\sum_{r\in\{K,K+d\}}
\frac{a! M_r}{a^r}\,
\sum_{\lambda\ne K} e^{K-\lambda}(\lambda/K)^r.
\tag{4}
```

最后一和指数小。对于 $`\lambda\le K/q`$，每项不超过 $`\exp[-K(\log q-1+1/q)]`$，项数至多 $`K`$。对于 $`\lambda\ge qK`$，以所有相应整数作上界，首项不超过 $`\exp[K(1-q)+r\log q]`$；相邻整数之比至多 $`\exp[-1+r/(qK)]`$，最终一致小于 1。两处指数的线性系数都严格为负。由 (3)，(4) 趋于零。余下只需处理 $`\lambda=K`$ 的项。

## 三、宽窗：直接消掉整段低频

取 $`a=\lfloor K/\log K\rfloor`$，固定整数 $`c\ge2`$，令 $`L=ca`$，

```math
P(y)=\prod_{\substack{-L\le h\le L\\h\ne a}}\frac{ay-h}{a-h}.
```

次数 $`2L`$，系数绝对和至多
$`(a+L)^{2L}/[(L+a)!(L-a)!]=\exp(O_c(a))`$。在 $`\lambda=K`$ 内，$`n\le L`$ 的正负频率除目标项外全被消掉。对 $`n>L`$，$`|P(\pm n/a)|\le B(n/a)^{2L}`$。令 $`v_n=(n/a)^{K+2L}/n!`$。当 $`n\ge L`$ 时，

```math
\frac{v_{n+1}}{v_n}\le \frac{e^{(K+2L)/L}}{L+1}=o(1),\qquad
a!v_L\le c^{K+2L}a^{-(c-1)a}
=\exp[-(c-1-\log c)K+o(K)].
```

所以其余项的相对模之和至多 $`2B a!\sum_{n>L}v_n=o(1)`$。连同 (4)，这先给出了宽 $`2L=O(K/\log K)`$ 的版本。**渐近可行不代表小参数就可用。** 第五节给出实际反例和修正。

## 四、短窗：只消掉峰值附近的项

现在改取 $`a=b`$，$`H`$ 如第一节。充分大时 $`H\le b/2`$。仅在 $`\pm l/b`$（$`b-H\le l\le b+H`$）这些节点上保留 $`+1`$，即

```math
P(y)=
\prod_{\substack{b-H\le l\le b+H\\l\ne b}}\frac{by-l}{b-l}
\prod_{l=b-H}^{b+H}\frac{by+l}{b+l}.
\tag{5}
```

次数 $`d=4H+1`$。分母乘积的模至少是 $`(H!)^2 b^{2H+1}`$，故

```math
B\le\frac{(3b)^{4H+1}}{(H!)^2 b^{2H+1}}
=\exp\big(O(H\log(b/H))\big)=\exp(o(K)).
```

对 $`\lambda=K`$ 且 $`t=|n-b|>H`$ 的项，分开比较两个因子组。除去 $`+b`$ 的节点，其余非配对节点只有 $`-b`$，故
$`|P(-n/b)|=|P(n/b)|\,t/(n+b)`$。于是

```math
|P(\pm n/b)|\le(2et/H)^{2H}(3+t/b)^{2H+1}\le e^{8t}.
\tag{6}
```

第一组用 $`|n-l|\le2t`$ 与 $`H!\ge(H/e)^H`$；第二组逐项估计。末步可用 $`\log(2ev)/v\le\log(2e)`$（$`v=t/H\ge1`$）、$`\log(3+t/b)\le\log3+t/(3b)`$ 与 $`2H+1\le2t`$。

另一方面，对 $`n`$ 在 $`b`$ 两侧都成立 $`\log(n!/b!)\ge(n-b)\log b`$。写 $`z=(n-b)/b`$，利用
$`z-\log(1+z)\ge z^2/[2(1+|z|)]`$（对 $`z>-1`$ 由积分即得）及 $`0\le K-b\log b\le\log b+2`$，得到

```math
\log\left[\frac{b!}{n!}(n/b)^K\right]
\le -\frac{K t^2}{2b(b+t)}+t\le-15t .
\tag{7}
```

最后一步因为 $`K t/[2b(b+t)]\ge(\log b)H/(3b)\ge16`$。将 (6) 和 (7) 相乘，正负两种频率、$`b`$ 左右两侧合计，漏项相对模之和至多 $`4\sum_{t>H}e^{-7t}=o(1)`$。再用 (4) 收掉异块，代回 (2)–(3)，短窗命题得证。

这里不要求恰好第 $`K`$ 阶大。例如零相位余弦和在零点的所有奇阶导数都消失。也没有声称这一组特殊核覆盖任意具有自然边界的核。

## 五、有限参数证书：哪里会真的失手

本节只取 $`\lambda=j!`$ 的频率列，用第三节的全区间插值，**不**把它当作第四节短窗的有限数值验证。定义 $`E`$ 如 (1) 后，$`\log E<0`$ 即保证目标项压过其余项的绝对值总和。

| $`K`$ | $`a`$ | $`L`$ | 对 $`\log E`$ 的严格界 | 能得出的结论 |
|---:|---:|---:|---:|---|
| 5 040 | 591 | 1 182 | $`\ge799`$ | 漏掉的第一项本身就太大；该绝对值估计不能用 |
| 5 040 | 591 | 1 773 | $`\le-438`$ | 只改插值范围就可认证 |
| 40 320 | 3 802 | 11 406 | $`\le-8649`$ | 同样可认证 |
| 3 628 800 | 240 247 | 480 494 | $`\le-9518`$ | 大参数下 $`L=2a`$ 也已可用 |

**检查公式。** 令 $`N=L+1`$，$`Q_0=(L+a)!(L-a)!`$。在 $`\lambda=K`$ 内，$`n>L`$ 的正频率相对模恰为

```math
v_n^+=\frac{a!(n/a)^K(n+L)!}{n!(n-L-1)!(n-a)Q_0}.
```

负频率把 $`n-a`$ 换成 $`n+a`$，故更小。第一项已给出下界。相邻比 $`\le2e^{K/N}/(n-L)`$，故同块全部余项至多 $`2v_N^+\exp(2e^{K/N})`$。程序以更大的二的整数幂代替内层 $`2e^{K/N}`$。对 (4)，低频只需 $`\lambda\le K/j`$，高频从 $`(j+1)K`$ 开始用几何尾；矩估计取正整数 $`t\le\log a`$，用 $`\exp(t)\le a`$。

[验证脚本](verify_filter.py)只用整数与有理数：对数先按二的幂缩放，再用 $`2\sum_{k=1,3,\ldots,31}z^k/k`$，$`0\le z\le1/3`$ 时余项小于 $`10^{-16}`$；对 $`\log(n!)`$ 用 $`\log`$ 的积分上下界。见[实际输出](verify_filter.txt)。失败行指 $`E`$ 大，**不**等于带相位求和后一定大，也不推翻渐近命题。

## 六、另一个核：严格沿用 p.95 的可和简单分式

上面的余弦是新选的核。若希望更贴近刊本 p.95 所举的两条边界上的稠密简单分式，也有下列独立例子。它不使用插值，结论稍弱。

对 $`\Theta=\mathbb Q\cap[0,1)`$，按任意枚举赋正权 $`w_\theta`$ 使其和有限，例如依次取 $`2^{-j}`$。记 $`\{u\}`$ 为小数部分，令

```math
c_u=\frac{w_{\{u\}}}{(1+|u|)^2},\qquad
\psi(z)=\sum_{u\in\mathbb Q}\frac{c_u}{1+(z-u)^2}.
```

按单位区间分组可知 $`\sum c_u<\infty`$。每项可拆成位于 $`u\pm i`$ 的两个简单分式，系数绝对可和；在任一闭子带上一致有界。对实 $`t`$、$`|y|<1`$，每项在 $`t+iy`$ 处的实部为正；若 $`t`$ 有理，$`u=t`$ 一项就给出 $`c_t/(1-y^2)`$，所以两条线都是自然边界。

对有理 $`t`$，置 $`D_k(t)=(-1)^k\psi^{(2k)}(t)/(2k)!`$。逐个简单分式求导给出

```math
|D_k(t)-c_t|\le\sum_{u\ne t}c_u(1+(t-u)^2)^{-k-1/2}.
```

乘以 $`(1+|t|)^2`$，用 $`(1+|t|)/(1+|u|)\le1+|t-u|`$，并写 $`t-u=\{t\}-\theta-l`$，右边至多

```math
\sum_{\theta\in\Theta} w_\theta
\sum_{\substack{l\in\mathbb Z\\d=\{t\}-\theta-l\ne0}}
(1+|d|)^2(1+d^2)^{-k-1/2}.
```

对 $`k\ge2`$ 内和尾部有一致的 $`O(|l|^{-3})`$ 控制；固定 $`\{t\}`$ 时逐项趋零。对于固定有理 $`x`$，$`\{nx\}`$ 只取有限多个值，其对应权重最小值为正。因此充分大的 $`k`$ 对**所有** $`n`$ 都有 $`D_k(nx)\ge c_{nx}/2`$。

令 $`W(x)=\sum_{n\ge1}\psi(nx)/n!`$。每个固定有理 $`x`$、任意固定 $`n`$，当 $`k`$ 充分大时，

```math
(-1)^k W^{(2k)}(x)/(2k)!\ge n^{2k}c_{nx}/(2n!).
```

先取 $`2k`$ 次根再令 $`k\to\infty`$，下界趋于 $`n`$；而 $`n`$ 任意。故每个有理点泰勒半径为零。若任何实点存在解析邻域，邻域内的有理点就会有正半径，矛盾。**这证明处处没有解析邻域，不是证明每个无理点的形式泰勒半径也为零。** 后一种更强的逐点结论在第一至四节的余弦例子中已经证明。
