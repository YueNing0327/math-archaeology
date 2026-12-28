# 两种矩相乘后，相邻两项能差多少？

[端点延拓 §2](jet_extension.md) · [端点判据 §5](endpoint_jets.md)

只知 $`m_k^{1/k}\to1`$，不能保证相邻比趋于 1，例如奇数项取 1、偶数项取 2。这里的两个矩还满足相反方向的两种不等式：原矩对数凸，除以阶乘后对数凹。因此可以同时控制相邻比和相邻比的变化。本篇是本线推演。

记

```math
 M_k=\sum_{n\ge1}\frac{n^k}{n!},\qquad
 b_k=\int_0^\infty u^k e^{-e^u}\,du,\qquad m_k=\frac{M_k b_k}{k!}
 \quad(k\ge0).
```

此处 $`m_k`$ 是上述乘积，不是延拓文 §3 另造的积分矩。用前向差分 $`\Delta f_k=f_{k+1}-f_k`$。

**结论。** 对每个 $`k\ge0`$，

```math
 \boxed{\quad |\Delta^2\log m_k|\le\log\frac{k+2}{k+1}\le\frac1{k+1},
 \qquad \frac{m_{k+1}}{m_k}\longrightarrow1 .\quad}                     \tag{1}
```

只要 (1)，读前两节即可。第 3 节另给出 $`m_k\sim1/k`$ 和从 $`k=1`$ 起的单调性。

## 1　两种矩共用的曲率界

下面证明，对 $`B=M`$ 和 $`B=b`$ 都有

```math
 0\le\Delta^2\log B_k\le\Delta^2\log(k!)=\log\frac{k+2}{k+1}.           \tag{2}
```

左边是正矩的 Cauchy 不等式 $`B_{k+1}^2\le B_kB_{k+2}`$。右边等于说 $`B_k/k!`$ 对数凹。

**连续矩。** 更一般地取 $`B_k=\int_0^\infty u^k e^{-\phi(u)}du`$，其中 $`\phi`$ 在 $`[0,\infty)`$ 连续可微、凸且各矩有限。分部积分得

```math
 \int_0^\infty u^{k+1}\phi'(u)e^{-\phi(u)}du=(k+1)B_k.
```

无穷端边界项为零，因为凸性与可积性保证 $`\phi`$ 最终至少线性增长。用密度正比于 $`u^{k+1}e^{-\phi(u)}`$ 的概率，$`u`$ 与 $`\phi'(u)`$ 同增，协方差非负（把两个独立样本的差相乘取期望）。故

```math
 k+2\ \ge\ \frac{B_{k+2}}{B_{k+1}}\frac{(k+1)B_k}{B_{k+1}},
```

即 (2)。这里取 $`\phi(u)=e^u`$。

**离散矩。** 先把零点补回：$`\widetilde M_0=e`$，其余 $`\widetilde M_k=M_k`$。令

```math
 A(u)=\exp(e^u)=\sum_{k\ge0}a_k u^k,\qquad a_k=\widetilde M_k/k!.
```

由 $`A'=e^u A`$，有

```math
 (k+1)a_{k+1}=\sum_{j=0}^k c_j a_{k-j},\qquad c_j=1/j!.             \tag{3}
```

这里用一个递推引理：只要 $`a_0,c_j>0`$，且 $`d_j=c_{j+1}/c_j`$ 非增、$`d_0\le c_0`$，(3) 就给出 $`a_k`$ 对数凹。事实上，置

```math
 r_i=a_i/a_{i-1},\qquad
 P_k(j)=\frac{c_j a_{k-j}}{(k+1)a_{k+1}}\quad(0\le j\le k),\qquad
 L_k=\sum_j P_k(j)d_j.
```

这些 $`P_k`$ 都是概率。分离 (3) 的首项得

```math
 r_1=c_0,\qquad r_{k+2}=\frac{c_0+(k+1)L_k}{k+2}.
```

故 $`r_2\le r_1`$。若 $`r_1,\ldots,r_{k+1}`$ 非增，则在 $`0\le j<k`$ 上，$`P_k(j)/P_{k-1}(j)`$ 正比于 $`r_{k-j}`$，随 $`j`$ 非减。用这项比值重新加权，非增的 $`d_j`$ 的平均不会增大（反向单调的协方差非正）；再加末项 $`j=k`$ 也不会增大。因此 $`L_k\le L_{k-1}\le c_0`$，从而 $`r_{k+2}\le r_{k+1}`$，归纳完成。

在这里 $`d_j=1/(j+1)`$ 符合条件。最后将 $`\widetilde M_0`$ 换回 $`M_0=e-1`$，只会降低第零个二阶对数差分，不影响右界。

## 2　从根极限到相邻比

两次 (2) 相加再减 $`\Delta^2\log(k!)`$，即得 (1) 的第一式。由[端点延拓 §§1–2](jet_extension.md)，

```math
 M_k^{1/k}\sim k/(e\log k),\qquad b_k^{1/k}\sim\log k,
```

故 $`f_k=\log m_k=o(k)`$。任取固定 $`\epsilon>0`$，令 $`h=\lfloor\epsilon k\rfloor`$。由第一式，

```math
 \left|\Delta f_k-\frac{f_{k+h}-f_k}{h}\right|
 \le\sum_{i=k}^{k+h-1}\log\frac{i+2}{i+1}
 =\log\frac{k+h+1}{k+1}.
```

割线斜率趋零，令 $`\epsilon\downarrow0`$ 即有 $`\Delta f_k\to0`$。

**仅求相邻比时，任意两列有限、严格为正的非负轴矩都适用。** 若两列的乘积除以 $`k!`$ 所得 $`m_k`$ 满足 $`m_k^{1/k}\to L\in(0,\infty)`$，令 $`f_k=\log m_k-k\log L`$。这时只有正矩的对数凸性也够：$`\Delta^2f_i\ge-\log((i+2)/(i+1))`$，于是对 $`0<\epsilon<1`$ 和同样的 $`h`$，

```math
 \frac{f_k-f_{k-h}}{h}-\log\frac{k+1}{k-h+1}
 \le\Delta f_k\le
 \frac{f_{k+h}-f_k}{h}+\log\frac{k+h+1}{k+1}.
```

两条割线斜率都趋零，故 $`m_{k+1}/m_k\to L`$。这里没有把一般正矩的曲率上界也当作已知。

## 3　这对矩还可定出大小

这一节利用额外的配合：$`b_k`$ 的密度恰好是 $`1/A(u)`$。本节以下均取 $`k\ge1`$。仍用补回零点后的 $`a_k`$；此时 $`m_k=a_k b_k`$。令

```math
 N=k+1,\quad U=\frac{a_k}{a_{k+1}},\quad V=\frac{b_{k+1}}{b_k},
 \qquad we^w=N,\quad w>0.
```

对补过零点的矩取 (2)，将相邻比的界逐项相乘，得到

```math
 U^i\prod_{h=1}^i(1-h/N)\le\frac{a_{k-i}}{a_k}\le U^i
       \quad(0\le i\le k),\qquad
 V^j\le\frac{b_{k+j}}{b_k}\le V^j\prod_{h=0}^{j-1}(1+h/N)
       \quad(j\ge0).                                                   \tag{4}
```

分别代入 (3) 及 $`N b_k=\int u^{k+1} e^u/A(u)\,du=\sum_{j\ge0}b_{k+1+j}/j!`$，用二项式求和得

```math
 U(1+U/N)^{N-1}\le N\le U e^U,\qquad
 V e^V\le N\le V(1-V/N)^{-N-1}.
```

最后一个上界合法，因为先有 $`V\le w<N`$。所以 $`V\le w\le U`$，$`m_{k+1}/m_k=V/U\le1`$。又 $`U\le N`$，故 $`\log(1+U/N)\ge U/(2N)`$，左边的第一式先给 $`U=O(\log N)`$。对各式取对数，展开 $`\log(1\pm x)`$，并用 $`x+\log x`$ 导数至少为 1，得

```math
 U=w+O(w^2/N),\qquad V=w+O(w^2/N).
```

这里 $`w\sim\log N`$，所以 $`0\le 1-m_{k+1}/m_k=O((\log k)/k)`$。

**绝对大小。** $`P(u)=\sum_{\ell=0}^k a_\ell u^\ell/A(u)`$ 从 $`P(0)=1`$ 到 $`P(+\infty)=0`$。由 (3)，$`-P'`$ 的分子中低于 $`k`$ 次的项全部抵消，故

```math
 -P'(u)=\frac1{A(u)}
 \sum_{i=0}^k a_{k-i}u^{k-i}\sum_{j\ge i}\frac{u^j}{j!}.
```

全是非负项，积分得

```math
 \frac1{m_k}=\sum_{j\ge0}\frac1{j!}
  \sum_{i=0}^{\min(j,k)}\frac{a_{k-i}}{a_k}\frac{b_{k+j-i}}{b_k}.
```

用 (4) 与 $`V\le U`$，下界只取 $`j\le k`$，每项乘积至少为 $`V^j\prod_{h=1}^j(1-h/N)`$；上界每项至多为 $`U^j\prod_{h=1}^j(1+h/N)`$。由于 $`k\ge1`$ 时 $`U<N`$，再作一次二项式求和，得

```math
 (1+V)(1+V/N)^{N-2}\ \le\ \frac1{m_k}
 \le\ (1+U)(1-U/N)^{-N-2}.
```

两端都等于 $`(1+w)e^w[1+O(w^2/N)]`$，因此

```math
 \boxed{\quad m_k=\frac{w}{(1+w)(k+1)}
       \left[1+O\left(\frac{w^2}{k+1}\right)\right]\sim\frac1k .\quad}
```

特别地，$`m_{k+j}/m_k\to1`$ 对 $`|j|=o(k)`$ 一致成立，毋须把一步的误差累加 $`|j|`$ 次。
