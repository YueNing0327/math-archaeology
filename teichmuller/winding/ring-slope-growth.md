# 逐项的深度下界：把“充分高阶”定量化

[固定深度的传播证明](ring-depth-growth.md) · [模素数的非零证书](ring-depth-prime.md) · [符号变量和有序词](ring-edge-jets.md)

[前一份证明](ring-depth-growth.md)固定深度上限再让展开阶趋于无穷。本页让深度上限也增长，给出**每一项**的定量结果，不只是在前若干项里挑纪录。

设 $`K_d`$ 是用全部深度不超过 $`d`$、任意权重的收敛多重 ζ 在代数数上生成的域，$`K_0=\overline{\mathbb Q}`$。记
```math
 \Delta(Y)=\min\{d\ge0:Y\text{ 在 }K_d\text{ 上代数}\}.
```
对原来固定 Airy 输入的四列分别有
```math
 \boxed{\displaystyle
 \liminf_{n\to\infty}
 \frac{\Delta(A_n)\log\log n}{\log n}\ \ge\ \frac14,
 \qquad A_n=C_n,\ s_n,\ a_n,\ b_n .} \qquad (1)
```
这里 $`b_n`$ 不含整列公因子。先在动机层证明，转到实数仍采用[动机稿 §1](ring-edge-motivic.md)列明的外部结果。不取这些输入时只保留动机结论。下界不声称最优，尤其**没有**证明逐项线性增长。

## 1. 系数随检测深度增长多快？

取 $`m\ge1,\ w=3m+5,\ p=2m+5`$，要求 $`p`$ 为素数。沿用[素数稿](ring-depth-prime.md)的
```math
 D=\varepsilon(\mathrm{ad}_{\partial_3})^m\partial_5,\qquad
 \lambda_w=[X_{w-1}]F_w,\qquad \gamma_w=G_{w,w-2}.
```
$`D`$ 是降权 $`w`$ 的导子再取权重零。若 $`D(Y)\ne0`$，则 $`\Delta(Y)\ge m+1`$，理由见[传播证明 §6](ring-depth-growth.md)。以下所有 $`O`$ 中的常数都与 $`w`$ 和展开阶无关。

**非零主系数的下界。** 由[素数稿 (2)、(7)、(8)](ring-depth-prime.md)，
```math
 |\lambda_w|\ge \frac1{2w},\qquad |\gamma_w|\ge\frac12 . \qquad (2)
```
事实上每个切割次序只有一刀权 5，故有理读数的分母至多为 2。(7) 第一行的阶乘比是多项式系数，第二行乘 $`w`$ 后也是；(8) 中的阶乘比同样是整数。故 $`2w\lambda_w`$ 与 $`2\gamma_w`$ 是整数，非零性由模 $`p`$ 证书给出。

**全体系数的上界。** 用 $`\|P\|_1`$ 表示变量多项式全部系数绝对值之和。则
```math
 \|F_w\|_1+\sum_{u=0}^{w-2}\|G_{w,u}\|_1
 \le \exp(O(w))\,w^{4w/3}. \qquad (3)
```

先不切割，单看权重 $`w`$ 的一条有序词。设它对应 $`t`$ 个严格递增的求和编号，指数为 $`k_1,\ldots,k_t`$，$`\sum k_i=w`$。把每个编号的倒数临时换成独立变量 $`\xi_i`$。用
```math
 f(q)=1+\sum_{r=1}^{w} X_r q^r,\qquad q=0,\qquad P=-X_1
```
起步。这里 $`P`$ 记原来的 $`p_j=P_j-j`$，变量次数已由 $`X_r`$ 自带。每一步作
```math
 b=\frac{\xi_i f(q)}{1+\xi_i P},\qquad
 (q,P)\longmapsto
 \left(q+b,\ P-b\int_0^1 v f''(q+vb)\,dv\right).
```
在最后一步更新前，取两种源之一：
```math
 b\int_0^1\frac{dv}{f(q+vb)}-\xi_t,\qquad
 \frac{b^2}{(1-qy)^2(1-(q+b)y)^2}.
```
分别抽取 $`\xi_1^{k_1}\cdots\xi_t^{k_t}`$ 项，第二种再取 $`y^u`$。所得恰为待切割词的符号系数：所有未选编号的常数项是恒等更新，而同编号上相乘的指数由同一个 $`\xi_i`$ 自动相加。这里直接按选中的位置作代入，因此无需另外估算交错乘积的重数。由[齐次性](ring-edge-jets.md)，这两种源所需的变量次数分别为 $`w-1,w-2-u`$；截去 $`r\gt w`$ 不影响结果。

在复多圆盘 $`|X_r|,|y|\le1,\ |\xi_i|\le1/(128t)`$ 上，上述有限步都是有界的全纯运算。具体地，$`|q|\le1/8`$ 时 $`|f-1|\le1/7,\ |f''|\le3`$。只要 $`|P|\le2`$，每步有 $`|b|\le4|\xi_i|`$，故所有步长之和至多 $`1/32`$，$`P`$ 的增量绝对值之和至多 $`3/64`$，归纳即得所有线段均留在该圆盘内，且两源绝对值均不超过 1。由多变量 Cauchy 估计，每个指定单项式的系数至多 $`(128t)^w\le(128w)^w`$。

有序词数至多 $`2^w`$，每个变量次数对应的单项式数至多 $`2^w`$（整数分拆不多于有序组成），故切割前总界为 $`\exp(O(w))w^w`$。切割时，每刀可选位置不超过 $`w`$，权 3、5 的小表绝对值不超过 2、6，展开交换子的系数绝对值之和为 $`2^m`$。于是每个词的读数至多 $`6\cdot4^m w^{m+1}`$。由 $`m+1=(w-2)/3`$ 得 (3)。

## 2. 一次控制整个卷积，保留最大因子的阶乘

令 $`z=e^2`$，仍记
```math
 S_i=\sum_{j\ge0}h_j B_i(j,1/2)z^j,\quad
 B_i(j,s)=\frac{(3j+s)_i}{i!},\quad
 X_i=S_0^{i-1}S_i.
```
$`h_0=1`$，且 $`h_j/(j^2h_{j-1})`$ 递增，下限为 $`5/8`$。于是对 $`\sum j_i=L`$ 有
```math
 \frac{\prod_i h_{j_i}}{h_L}
 \le\binom{L}{j_1,\ldots,j_q}^{-2}. \qquad (4)
```
这是[增长稿 (2)](ring-depth-growth.md)的二项式界逐次合并，常数始终为 1。

以下考察 $`q\ge1`$ 个因子的乘积 $`B(z)`$，第 $`i`$ 个因子的第 $`j`$ 项绝对值由
```math
 K h_j (j+1)^{\delta_i}B_{r_i}(j,s_i)
```
控制，$`K`$ 为绝对常数，$`s_i\in\{1/2,1\}`$，$`\delta_i\ge0`$，$`\sum\delta_i\le\delta`$，$`0\le r_i\le R\le w+1`$。设 $`l\ge w`$，$`0\le L\le l`$。有统一界
```math
 \left|[z^L]B(z)\right|
 \le C^{q+\sum r_i} h_L(l+1)^\delta
             \frac{(5l)^R}{R!} \qquad (5)
```
其中 $`C`$ 只依赖 $`K`$。如果将此式逐因子套用带有 $`w`$ 依赖的粗卷积常数，会失去这里的增长率。

证明时在每一组下标中选一个最大的 $`j_a`$。从这一项开始逐个并入其余下标，每次已有总和至少为待并入的 $`j_i`$，所以对应的二项式至少为 $`2^{j_i}`$。故 (4) 的右端至多 $`\prod_{i\ne a}4^{-j_i}`$。对这些非最大项，用正系数级数在 $`x=1/8`$ 的值估计，
```math
 B_{r_i}(j_i,s_i)=[x^{r_i}](1-x)^{-3j_i-s_i}
 \le 8^{r_i}(8/7)^{3j_i+1}
 \le 2\cdot 8^{r_i}\,2^{j_i}.
```
于是每个非最大下标都能用 $`\sum_{j\ge0}2^{-j}=2`$ 求和，最大下标由总和确定。对最大项改用
```math
 B_{r_a}(j_a,s_a)\le(5l)^{r_a}/r_a!\le(5l)^R/R!,
```
因为 $`r_a\le w+1`$。再对至多 $`q`$ 种最大项位置求和，得到 (5)。关键在于阶乘 $`R!`$ 得以保留。

**随展开阶增长的换元因子。** 设 $`q+\sum r_i=O(w)`$。按[增长稿 §5](ring-depth-growth.md)写 $`\phi_0=1+zU`$，其中
```math
 0\le[z^j]U\le\frac{h_{j+1}}{2j+1}
 \le9(j+1)h_j .
```
于是 $`U`$ 也符合上面的因子条件，取 $`r_i=s_i=1`$。若 $`R\ge1,\ |\theta|\le4l`$，则
```math
 \left|[z^l]B(z)\phi_0^\theta\right|
 \le \exp(O(w))\,h_l(l+1)^\delta\frac{(5l)^R}{R!}. \qquad (6)
```
确实，二项展开第 $`a`$ 项用 $`L=l-a`$，多出 $`a`$ 个 $`U`$，(5) 的常数只多出 $`C^{2a}`$。另一方面
```math
 \left|\binom{\theta}{a}\right|\le (5l)^a/a!,\qquad
 \frac{h_{l-a}}{h_l}\le (8/5)^a
          \left(\frac{(l-a)!}{l!}\right)^2\le(C_1/l^2)^a .
```
最后一步用末尾 $`a`$ 个正整数的几何平均不小于 $`(l!)^{1/l}\ge l/\exp(1)`$。求和只多出 $`\exp(C_2/l)`$，从而得 (6)。若先将 $`B`$ 的各项乘以绝对值不超过 1 的数，再乘 $`\phi_0^\theta`$，证明不变。

## 3. 四列的统一门槛

记 $`E_w=w^{4w/3}\exp(O(w))`$，每次出现时允许调大绝对常数。下面证明存在统一的 $`C_3\gt0`$，使
```math
 l\ge w^{4w/3}\exp(C_3 w)
 \ \Longrightarrow\
 D C_{w-1+2l}=D s_{w-1+2l}\ne0,\quad
 D a_{w+2l}\ne0,\quad D b_{w+2l}\ne0. \qquad (7)
```

**首点与位置。** 在 $`[z^l]F_w(X)`$ 中单独保留 $`\lambda_w X_{w-1}`$。该单项式本身是同号的，由 (2) 及 $`S_0(0)=1`$，绝对值至少为
```math
 \frac{1}{2w}\,h_l\frac{(3l)^{w-1}}{(w-1)!}.
```
其余每个变量的下标至多 $`w-2`$。每个单项式展开成 $`S_i`$ 因子后，因子数与下标总和都不超过 $`w`$。由 (3)、(5)，其余项绝对值之和至多
```math
 E_w\, h_l \frac{(5l)^{w-2}}{(w-2)!}.
```
两式相除得相对误差至多 $`E_w/l`$，固定底数的指数和多项式因子均已吸收到 $`\exp(O(w))`$ 中。

**临界两列。** 取 $`k=w+2l`$、$`\sigma=2/3`$。沿用[增长稿 (6)–(8)](ring-depth-growth.md)，除去非零的 $`C\sigma^k`$ 后，读数为
```math
 \begin{aligned}
 &[z^l]\,\frac{w+\alpha+2z\partial_z}{k+\alpha}
      \left(\sum_{u=0}^{w-2}L_{u+4}S_0^{u+2}G_{w,u}(X)\right)
      \cdot\phi_0^{k+\alpha}\\
 &\qquad-\sigma^{-1}[z^l]\,
       \big((\alpha+2z\partial_z)L_2\big) F_w(X)\phi_0^{k+\alpha-1}.
 \end{aligned} \qquad (8)
```
第一行微分只作用于括号。两列的 $`(C,\alpha,\delta)`$ 分别为 $`(-2,1,0)`$ 和 $`(1,4/3,1/3)`$，对应
```math
 [z^j]L_b=\tfrac12 h_j B_{b-1}(j,1/2)
 \quad\text{或}\quad
 V_j B_{b-1}(j,1),\qquad
 V_j\asymp h_j(j+1)^{1/3} .
```
最后的双边估计只关于 $`j`$，与 $`b,w`$ 无关，见[增长稿 §4](ring-depth-growth.md)。

第一行单独保留 $`u=w-2`$ 全项，其中 $`G_{w,w-2}=\gamma_w`$。该项直到第 $`l`$ 阶均同号：$`S_0,L_{w+2},U`$ 系数非负，二项式 $`\binom{k+\alpha}{a}`$ 对 $`0\le a\le l`$ 为正，微分系数也为正。特别地，仅取 $`L_{w+2}`$ 的第 $`l`$ 项、其余取常数项，微分系数恰为 1。由 (2)，这给出绝对值下界
```math
 c\,h_l(l+1)^\delta\frac{(3l)^{w+1}}{(w+1)!}
```
其中 $`c\gt0`$ 是绝对常数。

其余 $`u`$ 满足 $`u+3\le w`$，第一行微分系数至第 $`l`$ 项均不超过 1。第二行中 $`(\alpha+2z\partial_z)L_2`$ 的系数可由 $`K h_j(j+1)^\delta B_2(j,1)`$ 控制；$`F_w`$ 中各下标至多 $`w-1`$。故两行的全部剩余项都可以取 $`R=w`$，两处换元指数均小于 $`4l`$，每个单项式中因子数和下标总和均为 $`O(w)`$。用 (3)、(6) 得余项界
```math
 E_w\,h_l(l+1)^\delta\frac{(5l)^w}{w!}.
```
相对误差同样至多 $`E_w/l`$。取 $`C_3`$ 足够大即可使两类误差同时小于 1，证明 (7)。

## 4. 两种奇偶同时追上展开阶

由 $`w=3m+5`$，(7) 的门槛取对数为
```math
 \tfrac43 w\log w+C_3 w=4m\log m+O(m).
```
任取 $`0\lt c\lt c'\lt1/4`$，记 $`L_n=\log n/\log\log n`$。对每个充分大的 $`n`$，区间
```math
 [\,2cL_n+5,\ 2c'L_n+5\,]
```
中各有一个模 4 余 1 和余 3 的素数。这一步用[固定模数的等差数列素数定理](https://kskedlaya.org/ant/chapter-5.html)，对两个端点分别取渐近后相减；仅用两类素数各有无穷多个还不够。

因此可在 $`[cL_n,c'L_n]`$ 里取得两种奇偶的 $`m=(p-5)/2`$。对每一列按需要选一个，使 $`n=w-1+2l`$ 或 $`n=w+2l`$。此时 $`l\sim n/2`$，而门槛的对数至多 $`(4c'+o(1))\log n`$，故满足 (7)。得 $`\Delta(A_n)\ge m+1\gt cL_n`$，让 $`c`$ 趋近 $`1/4`$ 得 (1)。

该证明的损失来自按所有有序词和切割路径的绝对值计数。它既不利用不同词之间的抵消，也没有给出开始达到此下界的最小 $`n`$。
