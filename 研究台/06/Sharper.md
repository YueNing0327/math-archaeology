# 附录：整根数上界的第二项

[回到整根证明](IntegerRoots.md)

沿用正文记号，所有对数取自然底。这里的第二项系数与另一篇的临界常数无关。对正有理参数，一致有

```math
\limsup_{n\to\infty}
\left(\frac{\sup_{t\in\mathbb Q_{>0}}s(n,t)}{\pi(n)}-1\right)\log\log n
\ \le\ C_{\rm root},\qquad
C_{\rm root}=\sum_{j=2}^\infty\frac{1}{j}\log\frac{j}{j-1}
=\sum_{k=1}^\infty\frac{\log k}{k(k+1)}<\frac45 .
```

两种写法由 $`1/j=\sum_{k\ge j}1/(k(k+1))`$ 及非负项换序得到。这是上界中的常数，未断言它最优。正文的初等估计足以控制余项；本附录还用经典素数定理 $`\pi(x)\sim x/\log x`$ 识别常数。关键是**同时计数所有素数的余数向量**，不再相乘各自的取值范围。

## 1. 用一次求导控制同一素数的全部指数

只考虑 $`s\ge\pi(n)`$，由正文第 1 节，$`t`$ 为正整数，$`\log t\gg n/\log n`$，各根 $`k`$ 满足 $`t/2\le k\le2t`$ 与 $`|\log(k/t)|\ll\sqrt{n/t}`$。仍取例外集合 $`\mathcal E=\{p:p\le\sqrt n\text{ 或 }p\mid n-1\}`$，字母 $`p`$ 只取素数。

对 $`p\mid t`$ 写 $`e=v_p(t)`$、$`a_p=v_p((n-1)!)`$、$`h_p=\lfloor\log_p(n-1)\rfloor`$。若 $`p\notin\mathcal E`$ 或 $`e\ge h_p+2`$，则

```math
 C'_n(0;t)=(-1)^{n-1}\sum_{j=1}^n\binom nj t^{n-j}(j-1)!,
 \qquad v_p(C'_n(0;t))=a_p.
```

确实，$`j=n-r`$ 项与 $`j=n`$ 项的指数差为
$`r e-v_p(r!)+v_p(n)-v_p(n-r)`$。对常规素数，$`r=1`$ 时由 $`p\nmid n-1`$ 得正；$`2\le r<n`$ 时至少为 $`r-\lfloor r/p\rfloor-1>0`$（$`n`$ 充分大）。高幂情形用 $`v_p(r!)\le r-1`$、$`v_p(n-r)\le h_p`$ 也得正。故最小项唯一。

令 $`S_p=\sum_{k\in\mathcal K}v_p(k)`$、$`H_p=\max_{k\in\mathcal K}v_p(k)`$。分解 $`C_n=G\prod_{k\in\mathcal K}(X-k)`$，其中 $`G\in\mathbb Z[X]`$。在零点有 $`v_p(G(0))=ne-S_p`$。求导落在 $`G`$ 上时，项的指数至少为 $`S_p`$；落在一次因子上时，至少为 $`ne-H_p`$。所以

```math
 S_p\le ne,\qquad \min(S_p,ne-H_p)\le a_p.
```

若 $`S_p\le a_p`$，不作标记。否则 $`H_p\ge ne-a_p>ne/2`$，标记达到 $`H_p`$ 的唯一一个根。严格不等式来自常规情形 $`a_p<\sqrt n`$，或高幂情形 $`a_p\le n-1`$ 且 $`e\ge2`$。把标记指数 $`H_p`$ 换成同余于它的 $`H_p-ne`$。这样，**每个素数对应的整行指数，其正部总和、负部绝对值总和各不超过 $`a_p`$**。这里仅指以上两类素数；$`p\nmid t`$ 时整行本就为零。特别是 $`p\ge n`$ 时常规行一律化为零。

去掉被高幂例外素数标记的根，至多 $`|\mathcal E|`$ 个。余下未被任何常规素数标记的根，其乘积对数最多为

```math
 \sum_p a_p\log p+2n|\mathcal E|\log n
 =\log((n-1)!)+O(n^{3/2}\log n).
```

第二项覆盖所有低幂例外素数，因为 $`e\le h_p+1`$。每根的对数至少为 $`\log(t/2)`$，故共舍弃 $`O(\sqrt n(\log n)^2)=o(\pi(n)/\log\log n)`$ 个根。以下每个好根均有一个常规标记。

## 2. 稍加长乘积仍是单射

取 $`m\le2\pi(n)`$ 个好根 $`k_i`$，用正文第 4 节的记录，但改用 $`L=\lfloor(\log n)/4\rfloor`$。若两个权向量记录相同，差为 $`d_i`$，则

```math
 \sum_i d_i=0,\qquad R=\prod_i k_i^{d_i}=(A/B)^n,\qquad (A,B)=1.
```

因 $`\sum_i\max(-d_i,0)\le mL/2`$，有
$`B\le(2t)^{mL/(2n)}\le t^{1/4+o(1)}`$。另一方面 $`|\log R|\ll mL\sqrt{n/t}=t^{-1/2+o(1)}`$。若 $`A/B\ne1`$，则 $`1/B\le|A/B-1|\le2|\log R|`$，矛盾。因此 $`R=1`$。若 $`d_i\ne0`$，取标记 $`k_i`$ 的常规素数；该项原指数乘权差的绝对值至少 $`n-\sqrt n`$，所有其他项合计至多 $`La_p\le L\sqrt n`$，也不可能。故记录仍单射。

## 3. 用子式数格点

令 $`\mathcal P=\{p<n:p\notin\mathcal E\}`$，$`r=|\mathcal P|=\pi(n)+O(\sqrt n)`$。把第 1 节换过代表元的常规指数限于所选的 $`m`$ 根，组成 $`r\times m`$ 整矩阵 $`M`$。每行的两个单侧总量仍各不超过 $`q_p=a_p=\lfloor(n-1)/p\rfloor\ge1`$。

**子式界。** 选行集 $`I`$、列集 $`J`$，$`|I|=|J|=k`$，则

```math
 |\det M_{I,J}|\le \prod_{p\in I} q_p.
```

把一行中的正负单位尽量配对，多余的单位和虚坐标 $`0`$ 配对。取 $`e_0=0`$，其余 $`e_i`$ 为坐标向量，每行就是至多 $`q_p`$ 个 $`e_i-e_j`$ 的和。按行多线性展开，每项行列式只可能为 $`0,\pm1`$：限列后若有零行则为零，有单个非零元的行则沿它展开并归纳，否则每行恰有一正一负，全一向量在核中。这个论证也允许空子式，其值为 1。

**格点界。** 不取模的 $`Mz`$ 都是整数点，取模只可能减少像数。给每个不同整数点加半开单位立方体，所得集合两两不交，都包含在 $`M[0,L]^m+[0,1]^r`$ 中。因此常规余数向量的种数至多

```math
\begin{aligned}
 \operatorname{vol}_r(M[0,L]^m+[0,1]^r)
 &=\sum_{k=0}^{\min(r,m)}L^k
    \sum_{|I|=|J|=k}|\det M_{I,J}|\\
 &\le\left(\prod_{p\in\mathcal P}q_p\right)
     \sum_k\binom rk\binom mk L^k .
\end{aligned}
```

第一行的体积公式可直接证明。有限条线段 $`[0,v]`$ 之和的体积是任选 $`r`$ 条生成向量的行列式绝对值之和：给紧凸集加一条非零线段，沿平行方向切片，体积增量为线段长乘垂直投影的 $`(r-1)`$ 维体积。对投影后的线段和归纳，投影行列式乘线段长就是含该新向量的行列式绝对值；一维即线段长度相加，零向量可略。这里的生成向量是 $`M`$ 的列乘 $`L`$，再添 $`r`$ 个坐标向量；沿选中的坐标向量展开即得上式。

## 4. 提取第二项

取 $`b=\log L`$。由 $`\binom mk\le (1+1/b)^m b^{m-k}`$，

```math
 \sum_k\binom rk\binom mk L^k
 \le L^r b^{m-r}(1+1/b)^m(1+b/L)^r.
```

计入总权和例外素数的至多 $`(mL+1)n^{|\mathcal E|}`$ 种记录，使用单射并取对数，得

```math
 (m-r)\log(L/b)
 \le \sum_{p\in\mathcal P}\log q_p + o(\pi(n)).
```

这里 $`m\le2\pi(n)`$，两项二项式修正的对数及 $`O(\sqrt n\log n)`$ 均为 $`o(\pi(n))`$；不需要预先假定 $`m-r`$ 很小。

将右边的和补至全部 $`p<n`$，增量至多 $`|\mathcal E|\log n`$。按商的层数展开，

```math
 \sum_{p<n}\log\left\lfloor\frac{n-1}{p}\right\rfloor
 =\sum_{j=2}^{n-1}\log\frac j{j-1}\ \pi((n-1)/j)
 =(C_{\rm root}+o(1))\pi(n).
```

最后一步：除以 $`\pi(n)`$，每个固定 $`j`$ 的素数计数比趋于 $`1/j`$。当 $`j\le\sqrt n`$ 时计数比为 $`O(1/j)`$，乘上对数后有可求和的上界 $`O(1/j^2)`$；当 $`j>\sqrt n`$ 时，用 $`\pi(x)\le x`$，整个尾部为 $`O(\log n/\sqrt n)`$。

由于 $`\log(L/b)\sim\log\log n`$，好根若达 $`2\pi(n)`$ 个，取这么多已矛盾。因此可取全部好根，再加回第 1 节的余项，得到开头的结论。

**常数的有理上界。** 对 $`2\le j\le6`$，令 $`v=1/(2j-1)`$，对数级数的几何尾界给出

```math
 \log\frac j{j-1}\ \le\
 2\left(v+\frac{v^3}{3}+\frac{v^5}{5(1-v^2)}\right).
```

代入后，五个对数依次严格小于 $`694/1000`$、$`406/1000`$、$`288/1000`$、$`224/1000`$、$`183/1000`$。第 7 项起用 $`\log(j/(j-1))\le1/(j-1)`$，尾和至多 $`1/6`$。所以

```math
 C_{\rm root} < \frac{694}{2000}+\frac{406}{3000}+\frac{288}{4000}
       +\frac{224}{5000}+\frac{183}{6000}+\frac16
       =\frac{7963}{10000}<\frac45 .
```
