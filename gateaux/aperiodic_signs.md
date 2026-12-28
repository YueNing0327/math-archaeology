# 不进入循环的正负号，为什么一定要付满两倍？

给每一阶的导数大小 $`k!M_k d^k`$，$`d>0`$，只选正号或负号。若平时全为正，但在 $`1,2,4,8,\ldots`$ 阶翻转，翻转的比例趋于零，却仍然属于本篇的情形。若从某一项起固定循环，则应另用周期公式。

本篇先给一个可单独使用的加权幂级数判据，再接回[导数列的双侧延拓代价](endpoint_jets.md)。证明不把含权级数误当成整数系数级数。

## 1　加权有限字母引理

设 $`m_k>0`$，$`p_k=\log m_k`$，有

```math
 p_{k+1}-p_k\longrightarrow0,\qquad
 |p_{k+2}-2p_{k+1}+p_k|\le C_0/(k+1).                              \tag{1}
```

$`\sigma_k`$ 取值于任一固定的有限复数集。若

```math
 A(z)=\sum_{k\ge0}\sigma_k m_k z^k
```

能从单位圆盘内部跨过某一非空开弧全纯延拓，则 $`(\sigma_k)`$ 从某一项起周期。这里没有断言周期必能延拓。若不最终周期，非零项无穷多；因 $`p_k=o(k)`$，半径恰为 1，单位圆为自然边界。

**思路。** 把系数表平移到第 $`n`$ 格，先除掉局部斜率，再加一个宽约 $`\sqrt n`$ 的高斯窗。若原函数能跨过一小段弧，那么在更小的弧上，无论截在哪一格，这张加窗表的 Fourier 和都指数小。这样任一双向极限中，左半段就唯一决定右半段。有限字母把这种唯一性变成“只看有限个过去符号就能报出下一位”。

## 2　把弧上的延拓搬到任意一段系数上

令 $`d_n=p_{n+1}-p_n`$。存在固定 $`C_1`$，对 $`j\ge-n`$，

```math
 |p_{n+j}-p_n-d_n j|\le C_1(j^2+|j|)/n,\qquad n\ge2.                \tag{2}
```

当 $`|j|\le n/2`$，将 (1) 沿差分求和两次；其余用 $`|d_k|`$ 全局有界及 $`|j|\le 2j^2/n`$。取 $`C>2C_1+1`$，定义

```math
 S_n(\theta)=\sum_{j\ge-n}\sigma_{n+j}
 \exp(p_{n+j}-p_n-d_nj-Cj^2/n)e^{ij\theta}.
```

权重模至多 $`e^{-j^2/n}`$，对每个固定 $`j`$ 趋于 1。

取 $`K_n(z)=\sum_{j\in\mathbb Z}e^{-Cj^2/n}e^{ijz}`$。周期化高斯并逐个积分其 Fourier 系数，先在实轴再由整函数恒等得到

```math
 K_n(z)=\sqrt{\pi n/C}\sum_{k\in\mathbb Z}
           \exp[-n(z-2\pi k)^2/(4C)].
```

因而 $`|K_n(z)|\le C_2\sqrt n\exp\{n[(\operatorname{Im}z)^2-\operatorname{dist}(\operatorname{Re}z,2\pi\mathbb Z)^2]/(4C)\}`$。在 $`\operatorname{Im}v=\eta>0`$ 沿水平线从左至右积分一个周期，逐项取常数项得

```math
 S_n(\theta)=\frac1{2\pi m_n}\int
 A(e^{iv})e^{-inv}K_n(\theta-v+i d_n)\,dv .                         \tag{3}
```

此处 $`+i d_n`$ 正好给 $`e^{-d_nj}`$。

若 $`A`$ 能跨弧延拓，选一小闭弧 $`J`$ 严格在该开弧内，再选正长度闭子弧 $`J_0\Subset\operatorname{int}J`$。对 $`\theta\in J_0`$，将 (3) 对应于 $`J`$ 的一段推到 $`\operatorname{Im}v=-\eta`$，在两端用竖段接回；取 $`\eta`$ 足够小。整条路径上 $`A(e^{iv})`$ 有共同常数界。写 $`h=\operatorname{Im}v`$，忽略 $`\sqrt n`$ 和 $`e^{o(n)}`$，被积函数的对数除以 $`n`$ 至多为

```math
 h+\frac{(d_n-h)^2-\operatorname{dist}(\theta-\operatorname{Re}v,2\pi\mathbb Z)^2}{4C}.
```

在外推段 $`h=-\eta`$，这至多 $`-\eta+\eta^2/C`$（充分大 $`n`$）。在另三段，距离有正下界 $`\delta`$，故至多 $`\eta+(4\eta^2-\delta^2)/(4C)`$。先固定弧和 $`\delta`$，再取 $`\eta`$ 小而固定，两处都严格为负。因此某个 $`c>0`$ 使

```math
 \sup_{\theta\in J_0}|S_n(\theta)|\le e^{-cn}
```

对所有充分大 $`n`$ 成立。

## 3　过去决定未来

任取 $`n_i\to\infty`$ 使 $`\sigma_{n_i+j}\to u_j`$ 对每个 $`j\in\mathbb Z`$ 成立。对任意圆周光滑函数 $`\psi`$，因其 Fourier 系数绝对可和，(2) 后的权重界给

```math
 \frac1{2\pi}\int S_{n_i}(\theta)\psi(\theta)d\theta
 \longrightarrow \sum_{j\in\mathbb Z}u_j\widehat\psi(-j).
```

右侧定义一个分布，上一节表明它在 $`\operatorname{int}J_0`$ 为零。

若两个这样的双向极限在所有 $`j<0`$ 一致，取差 $`v_j`$，对应分布 $`V`$ 也在这段弧为零。对 $`|z|\ne1`$，考虑配对

```math
 \left\langle V,\frac1{1-z e^{-i\theta}}\right\rangle .
```

在圆内等于 $`\sum_{j\ge0}v_jz^j`$，在圆外等于 $`-\sum_{j<0}v_jz^j=0`$。因 $`V`$ 在弧内为零，可以在弧的任一小段附近将核乘一个光滑截断，截去该小段而在 $`\operatorname{supp}V`$ 附近仍等于原核；同一个配对就给出跨弧全纯延拓。由恒等定理，圆内也恒为零。故右半段完全相同。

若不存在 $`L,N`$ 使 $`n\ge N`$ 时前 $`L`$ 位唯一决定 $`\sigma_n`$，则对每个 $`L`$ 都能取两个位置 $`n,m\ge L`$，前 $`L`$ 位分别相同，这一位却不同。让 $`L\to\infty`$，因字母有限，取对角子列，使两套平移都逐位收敛且第 0 位仍不同。这违反刚证的唯一性。故这样的 $`L,N`$ 存在。长度 $`L`$ 的状态只有有限种，转移确定，最终必定循环。引理证毕。

## 4　回到加托阶乘矩

令 $`M_k=\sum_{n\ge1}n^k/n!`$，$`b_k=\int_0^\infty e^{-e^u}u^k\,du`$，取

```math
 m_k=M_k b_k/k!,\qquad a_k=\sigma_k d^k k!M_k .
```

这里 $`\sigma_k`$ 是实的有限字母，$`d>0`$。这组 $`m_k`$ 满足 (1)，见[矩估计](moment_ratios.md)。记 $`J(a)`$ 为所有具有这组零点导数的双侧光滑函数的最低局部率（下确界）。沿用[上一轮的端点变换](jet_extension.md)：

```math
 \mathcal B_a(w)=\sum_{k\ge0}\frac{a_k b_k}{(k!)^2}w^k=A(dw).
```

若某个双侧实现的局部率小于 $`D`$，该函数就可延拓到

```math
 \Omega_D=\{w:\ |w|+|\operatorname{Im}w|<2/D\}.                       \tag{4}
```

理由是上一轮 §2 的 Fourier–Bessel 积分；去掉 $`(-1)^k`$ 只将 $`w`$ 换成 $`-w`$，而 $`\max_\pm|\operatorname{Re}\sqrt{\pm i w}|^2=(|w|+|\operatorname{Im}w|)/2`$。该证明的积分部分不要求导数同号。

如果字母串不最终周期而 $`J(a)<2d`$，取 $`J(a)<D<2d`$。则 (4) 包含 $`1/d`$ 附近的开圆盘；第 1 节却禁止从圆内穿过这一点。结合[两倍延拓上界](jet_extension.md)，得

```math
 \boxed{\quad J(a)=2d.\quad}
```

这里的端点数据确有双侧延拓达到 $`2d`$，不只是接近。反过来，最终周期也可能付满两倍，例如全正。故结论是**省下任意固定比例就强迫最终周期**，不是“付满两倍就一定不周期”。

引理本身不依赖阶乘矩；例如把 $`m_k`$ 换成 $`(k+1)^q`$、$`\exp(\sqrt{k+1})`$ 或这两者之积，(1) 仍成立。把有限字母改成任意有界复序列时，“左半段决定右半段”的推理仍成立，但不能推出最终周期：$`e^{ik\alpha}`$（$`\alpha/(2\pi)`$ 无理）、$`m_k=1`$ 的生成函数只是一个有理式。

## 5　对这对矩有更短的走法

若采用[相邻比 §3](moment_ratios.md)的加强式 $`m_k\sim1/k`$，第 2 节的高斯窗可以省去。直接把 $`A`$ 的边值当作 Fourier 系数为 $`\sigma_k m_k`$（负指标补零）的圆周分布。在可延拓的弧上，这就是光滑函数 $`A(e^{i\theta})`$：取径向极限，用测试函数 Fourier 系数的绝对可和性即可。把边值乘 $`e^{-in\theta}/m_n`$，它在弧内的分布极限为零，因为 $`1/m_n=O(n)`$，对紧支于弧内的光滑测试函数分部积分两次即够。

另一方面，移位后第 $`j`$ 个系数为 $`\sigma_{n+j}m_{n+j}/m_n`$，$`j<-n`$ 补零。由 $`m_k\asymp1/(k+1)`$，

```math
 m_{n+j}/m_n\le C\frac{n+1}{n+j+1}\le C(1+|j|),\qquad j\ge-n.
```

对每个固定 $`j`$ 该比趋于 1。测试函数 Fourier 系数快速衰减，故可逐项取极限，仍得到第 3 节的双向分布及其唯一性。这条短证少用一个窗口，但对一般的 (1) 不适用。
