# 一份统一误差能买到多少降价：所有远处片段的同一把尺

[右极限公式](right_limits.md) · [孤立翻号的具体计算](sparse_flips.md)

给一条有界实串 $`s`$。每一项可以改动约 $`\epsilon`$，怎样判断能否把双侧代价降到 $`D`$？一段不允许的频率不能在远处任意一个极限片段上留下超过预算的信号。这一必要条件也是充分的。

## 1　定理：允许渐近误差

沿用[右极限文](right_limits.md)记号，$`J(c)`$ 取导数 $`k!M_k c_k`$。对 $`0\le D\le2`$ 令

```math
 E_D=\{\theta:2/(1+|\sin\theta|)\le D\},\qquad
 \mathcal Y_D=\{v\in\ell^\infty(\mathbb Z,\mathbb R):
                \operatorname{supp}S_v\subset E_D\}.
```

$`E_D`$ 是允许保留的频率。若 $`D<1`$，它为空；若 $`D=2`$，它是整个圆周。记 $`\mathcal R(s)`$ 为 $`s`$ 的全部右极限，设

```math
 B_D(s)=\sup_{u\in\mathcal R(s)}
 \sup_{\substack{\phi\in C_c^\infty(\mathbb T\setminus E_D)\\\phi\ne0}}
 \frac{|\sum_{j\in\mathbb Z}u_j\widehat\phi(-j)|}
      {\sum_{j\in\mathbb Z}|\widehat\phi(j)|}.
```

测试函数允许复值。没有测试时取 0。则对 $`\epsilon\ge0`$，

```math
 \boxed{\quad
 \exists c:\ \limsup_{k\to\infty}|c_k-s_k|\le\epsilon,\ J(c)\le D
 \quad\Longleftrightarrow\quad B_D(s)\le\epsilon.
 \quad}                                                           \tag{1}
```

对每个允许的 $`\phi`$，首个上确界也可改用原串中 $`\sum_j s_{n+j}\widehat\phi(-j)`$ 的绝对值上极限：在逼近上极限的子列再取右极限即可（负下标补零）。

## 2　从检验到各个双向串

对固定 $`u`$，内侧上确界就是 $`\min_{v\in\mathcal Y_D}\|u-v\|_\infty`$。一边直接用配对；另一边，在 $`\ell^1`$ 的子空间 $`(\widehat\phi(-j))_j`$ 上按 $`u`$ 配对得到有界泛函，用 Hahn–Banach 等范数延拓到 $`\ell^1`$，对各个坐标单位向量取值就得到有界串 $`e`$，使 $`u-e`$ 在被禁的开弧上为零（指其分布）。可用 $`\operatorname{Re}e`$ 代替 $`e`$，因为禁区关于取反对称，测试类在 $`\phi(\theta)\mapsto\overline{\phi(-\theta)}`$ 下封闭。即得最小值。

若存在 (1) 所需的 $`c`$，沿 $`s`$ 任一右极限子列再取 $`c`$ 的右极限 $`v`$，由[右极限文 §2](right_limits.md)必 $`v\in\mathcal Y_D`$。逐个坐标有 $`|u_j-v_j|\le\epsilon`$，即得必要性。

## 3　怎样把不同的改法拼起来

反过来假定 $`B_D(s)\le\epsilon`$。对每个整数 $`m\ge1`$，存在 $`N_m`$，使对每个 $`n\ge N_m`$ 都能选 $`v\in\mathcal Y_D`$ 满足

```math
 \|v\|_\infty\le\|s\|_\infty+\epsilon,\qquad
 \max_{|j|\le 2m}|s_{n+j}-v_j|\le\epsilon+1/m .
```

否则沿做不到的一列 $`n`$ 取右极限，第 2 节给出的一个 $`v`$ 已能管住这个固定有限窗，矛盾。可令 $`N_m`$ 严增且 $`N_m\ge 2m`$。

从 $`n_1=N_1,m_1=1`$ 起，令 $`n_{i+1}=n_i+m_i`$；若 $`n_{i+1}\ge N_{m_i+1}`$ 就令 $`m_{i+1}=m_i+1`$，否则保持不变。于是 $`m_i\to\infty`$。在各结点取上面的串 $`v^i`$，并将它平移到实际下标，写 $`w^i_k=v^i_{k-n_i}`$。在 $`n_i\le k\le n_{i+1}`$ 置

```math
 t=(k-n_i)/m_i,\qquad b_k=(1-t)w^i_k+t w^{i+1}_k.
```

前缀任取。两端各自的窗都盖住这段，故 $`\limsup|b_k-s_k|\le\epsilon`$。

$`b`$ 的每个右极限都在 $`\mathcal Y_D`$。事实上，将上面的系数视作随 $`k`$ 变化的三角形权重。在平移中心把权重冻结，得到一个属于 $`\mathcal Y_D`$ 的双向串（平移与线性组合不改变“支撑包含于 $`E_D`$”）。任一固定长度的窗上，冻结带来的误差都趋于零：最多跨一处结点，权重的斜率分别不超过相邻 $`1/m_i`$。这些冻结串有公共模界，逐位极限仍属于 $`\mathcal Y_D`$，因为每个测试的 Fourier 系数绝对可和。因此 $`K(b)\subset E_D`$。最后对 $`b`$ 用[右极限文的达到性构造](right_limits.md)，取 $`c_k-b_k\to0`$ 且 $`J(c)\le D`$，得到 (1)。

## 4　怎样理解等号

对固定 $`\epsilon`$，(1) 的最低 $`D`$ 能够取到。若 $`D_i\downarrow D`$，每枚支于 $`\mathbb T\setminus E_D`$ 的测试窗因紧支集，最终也是 $`D_i`$ 的合法测试，故 $`B_{D_i}\le\epsilon`$ 蕴含 $`B_D\le\epsilon`$。

若**每一个**下标都要求 $`|c_k-s_k|\le\epsilon`$，则 $`B_D>\epsilon`$ 一定不行，$`B_D<\epsilon`$ 一定行（先留严格余量，再改有限个前项）。不能不加证明把上面 $`\limsup`$ 判据的等号直接套到逐项硬界。例如 $`s_k=\epsilon+1/(k+1)`$，有 $`B_0=\epsilon`$，但逐项硬界强迫 $`c_k\ge1/(k+1)`$，由[同号判据](endpoint_jets.md)实际有 $`J(c)=2`$。孤立翻号在严格逐项条件下另有[精确的下确界公式](sparse_flips.md)。
