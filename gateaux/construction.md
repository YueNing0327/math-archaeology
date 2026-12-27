# 怎样算出校正核？哪些曲线不能指定？

[加托研究入口](README.md) · [数学考古首页](../README.md)

[第二轮主文](cancellation.md) · [区间校正的对偶证明](interval.md)

下面给出一列收敛到**同一个核**的公式和一个不能指定的光滑例子。最后一节把足够条件和必要条件放到同一导数尺度上。全是本线推演。

记

```math
(Tf)(x)=\sum_{n\ge1}\frac{f(nx)}{n!},\quad
M_r=\sum_{n\ge1}\frac{n^r}{n!},\qquad
I=[u,v]\subset(0,\infty),\quad u<v .
```

## 1. 矩阵从哪里来

用概率密度 $`p(t)=2e^{-4|t|}`$。对 $`v_0\in L^2(p(t)dt)`$ 令

```math
F_{v_0}(z)=\int_{\mathbb R} e^{itz} v_0(t)p(t)\,dt,\qquad
\|F_{v_0}\|_{\mathcal H}=\|v_0\|_{L^2(p)} .
```

傅里叶变换的唯一性保证记号无歧义。由柯西–施瓦茨不等式，

```math
|F_{v_0}(z)|\le \frac{2\|v_0\|_{L^2(p)}}{\sqrt{4-(\operatorname{Im}z)^2}},
\qquad |\operatorname{Im}z|<2.
```

紧子带内也可在积分下求导。这里不要求整个开带上的统一有界性，尤其不把 $`\mathcal H`$ 当成 $`H^\infty(S_2)`$。

实点 $`w`$ 处取值的表示函数对应 $`v_0(t)=e^{-itw}`$，所以

```math
K(z,w)=\int e^{it(z-w)}p(t)dt=\frac{16}{16+(z-w)^2}.
```

内积取对第一元线性。于是 $`F\mapsto TF(x)`$ 的表示函数和它们的内积为

```math
k_x(z)=\sum_{n\ge1}\frac{K(z,nx)}{n!},\qquad
G(x,y)=\sum_{m,n\ge1}\frac{16}{[16+(mx-ny)^2]\,m!n!}.
\tag{1}
```

尤其 $`|TF(x)|\le(e-1)\|F\|_{\mathcal H}`$。对任意有限个不同正点 $`x_i`$，矩阵 $`G(x_i,x_j)`$ 严格正定。否则 $`\sum c_i TF(x_i)=0`$ 对所有 $`F\in\mathcal H`$ 成立且有非零系数。取 $`F(z)=e^{-h z^2}`$，$`h>0`$；其高斯频谱保证 $`F\in\mathcal H`$。令 $`x_*`$ 为非零系数中最小的点，乘以 $`e^{h x_*^2}`$ 后令 $`h\to\infty`$，只有 $`x_*`$ 的 $`n=1`$ 项留下，矛盾。换极限可用 $`\sum1/n!`$ 支配。

## 2. 一条足够用的对偶估计

采用傅里叶约定 $`\widehat f(t)=\int e^{-ity}f(y)\,dy`$。令 $`\mu`$ 为 $`I`$ 上任意有限个点质量的复线性组合，

```math
M_\mu(\zeta)=\int x^\zeta\,d\mu(x),\qquad
B_{\mathcal H}(\mu)=\sup_{\|F\|_{\mathcal H}\le1}\left|\int TF\,d\mu\right|.
```

对任意 $`1/2<\beta<2/3`$，有

```math
\sup_t |M_\mu(it)| e^{-|t|^\beta}\le C_{I,\beta} B_{\mathcal H}(\mu).
\tag{2}
```

这与[区间校正证明](interval.md)是同一个对偶论证，但更换了测试空间。具体只需重新核对两种测试函数，不能直接把一个空间的下界套给另一个空间：

1. 低频紧性用 $`e^{-hz^2}`$，每个固定 $`h>0`$ 都在 $`\mathcal H`$。低频部分的支配收敛用的是对数坐标中局部化的高斯估计，而非对 Hilbert 范数在 $`h`$ 上积分。
2. 高频试探函数是 $`F(z)=J_0(z/a)`$，其中 $`\widehat J_0(\xi)=\widehat H(\xi)\eta(\xi/T_0)`$，$`\eta`$ 紧支，$`T_0`$ 是最大频率的绝对值；$`a\sim s/\log s`$ 是伸缩倍数的峰值位置。直接换元得到

```math
\|F\|_{\mathcal H}^2=
\frac{a}{2(2\pi)^2}\int |\widehat J_0(\xi)|^2e^{4|\xi|/a}d\xi.
```

因 $`\|\widehat H\|_\infty\le\|H\|_1\le e^{Cs}`$，范数至多 $`C\sqrt{aT_0}\exp(Cs+C_\eta T_0/a)`$。取 $`s=\sqrt{T_0}`$ 有 $`s+T_0/a=o(T_0^\beta)`$，成本能被下界吸收。其余乘积下界与截断误差只用实际测试函数值，并不改变。

若目标 $`h`$ 在 $`I`$ 上满足 $`h(x)=H_0(\log x)`$，且 $`\int|\widehat H_0(t)|e^{|t|^\beta}dt<\infty`$，由反演和 (2) 有

```math
\left|\int h\,d\mu\right|\le C_h B_{\mathcal H}(\mu).
\tag{3}
```

这里取在区间上逐点相等的连续代表。特别地，若 $`h`$ 在 $`I`$ 邻域有导数界 $`C^{r+1}(r!)^\sigma`$，$`1\le\sigma<2`$，取 $`1/2<\beta<\min(1/\sigma,2/3)`$，在对数坐标用 $`4/3`$ 阶紧支截断即可。第 5 节另给一条不必预选 $`\sigma`$ 的证明。

## 3. 明确的构造和收敛证明

取一列嵌套有限网格 $`X_j`$，并集在 $`I`$ 稠密，例如逐次二等分。每一步只需求解

```math
G_j\alpha^{(j)}=h|_{X_j},\qquad
F_j(z)=\sum_{x_i\in X_j}\alpha^{(j)}_i\, k_{x_i}(z).
\tag{4}
```

这里只需求解由 (1) 定义的正定矩阵，不要求已知无限维解。$`TF_j=h`$ 在该网格精确成立。对于实数据，所有系数都为实数。

**关键是范数不会随网格无限增长。** 对 $`\mu=\sum_i\overline{\alpha^{(j)}_i}\delta_{x_i}`$ 用 (3)，得到

```math
\|F_j\|_{\mathcal H}^2
=(\alpha^{(j)})^*G_j\alpha^{(j)}
=\int h\,d\mu
\le C_h\|F_j\|_{\mathcal H}.
```

对 $`l>j`$，$`F_l-F_j`$ 与所有旧 $`k_{x_i}`$ 正交，故

```math
\|F_l-F_j\|_{\mathcal H}^2=\|F_l\|_{\mathcal H}^2-\|F_j\|_{\mathcal H}^2 .
```

右边是有界单调序列两项的差，趋于零。于是**全序列**在 $`\mathcal H`$ 中收敛到 $`F`$，且在每条更窄闭带上一致收敛。$`TF`$ 与 $`h`$ 在稠密集相同，二者连续，所以在整个 $`I`$ 上相同。任何另一解与 $`F`$ 的差正交于所有网格表示函数，故 $`F`$ 还是唯一的最小范数解。

这给出了可逐步计算的公式，不是有限步闭式。网格加密时矩阵可能高度病态；上述等式不提供统一的有限步尾误差，更不能把小残差等同于存在性证明。

## 4. 放回加托的原条件

令 $`\varphi_*(z)=\sum_{j\ge1}e^{-j!}\cos(j!z)`$，$`\varphi_0(z)=e^{-z^2}\varphi_*(z)`$。前者的两条自然边界由[第一轮第 4 节](dilations.md)的稠密有理角发散给出；高斯无零点，保持自然边界。给定想在 $`I`$ 上看到的 $`h_{\rm want}`$，把 (4) 右侧取为

```math
h=h_{\rm want}-T\varphi_0,\qquad
\varphi=\varphi_0+F .
```

由于 $`F`$ 在更宽的带内全纯，任何穿过边界的局部延拓都将给出 $`\varphi_0`$ 的延拓，故两条自然边界仍在。且 $`T\varphi=h_{\rm want}`$ 在 $`I`$ 上逐点成立。

这里 $`T\varphi_0`$ 确实属于上面的目标类：在稍大的正紧区间 $`J`$ 上，对 $`nx`$ 取半径 $`1/2`$ 的柯西圆，$`|e^{-z^2}|\le C e^{-cn^2}`$。所以

```math
\|(T\varphi_0)^{(r)}\|_J\le C 2^r r!\sum_{n\ge1}\frac{n^r e^{-cn^2}}{n!}
\le C_1^{r+1}(r!)^{3/2}.
```

最后一步最大化 $`t^r e^{-ct^2}`$，并用 $`r!\ge(r/e)^r`$。这也是为什么区间要与零点保持正距离。

## 5. 临界尺度：与必要条件只差固定常数

定义

```math
D_J(h)=\limsup_{r\to\infty}
\left(\frac{\|h^{(r)}\|_J}{r!M_r}\right)^{1/r}.
```

**必要条件。** 对加托的带宽 1 条件，实轴各点用半径 $`\rho<1`$ 的柯西圆，给出 $`\|(T\varphi)^{(r)}\|_\mathbb R\le C_\rho \rho^{-r}r!M_r`$，故 $`D_I(T\varphi)\le1`$。

**足够条件。** 固定 $`I`$ 以及内部包含 $`I`$ 的正紧区间 $`J`$。存在 $`c_{I,J}>0`$，若 $`h_{\rm want}`$ 在 $`J`$ 邻域光滑且 $`D_J(h_{\rm want})<c_{I,J}`$，则上面的构造适用。并未证明最优常数为 1。证明分两步。

### 5.1 把 (2) 的指数降到正确量级

令 $`\Omega(t)=\sqrt{t\log(e+t)}`$（$`t\ge0`$）。存在足够大的固定 $`A`$ 使

```math
\sup_t |M_\mu(it)|e^{-A\Omega(|t|)}\le C_{I,A}B_{\mathcal H}(\mu).
\tag{5}
```

列出对偶证明中所有受权重影响的地方：

- $`\Omega(t)/t`$ 在正轴递减，故 $`\Omega`$ 次可加，调制 $`t`$ 的加权傅里叶范数至多乘 $`e^{A\Omega(|t|)}`$。紧支截断取固定傅里叶衰减 $`e^{-c|\xi|^{3/4}}`$，可吸收任意固定 $`A`$。低频高斯的同一支配界仍然适用。
- 在最大点 $`|t|=T_0`$ 令 $`s=\Omega(T_0)`$，$`a\sim s/\log s`$，于是 $`T_0/a\sim s/2`$。在 $`|\zeta-it|\le C s`$ 上，局部化 $`e^{\zeta y}`$ 后，除去 $`e^{it y}`$ 的调制，解析因子由固定复邻域的柯西估计给出 $`e^{C_I s}`$ 的代价。截断的加权范数只贡献固定 $`C_{A,I}`$；也可分开虚移，额外代价 $`e^{A\Omega(Cs)}=e^{o_A(s)}`$。所以乘积下界为 $`L_A e^{A\Omega(T_0)-C_0s}`$，其中 $`L_A`$ 是 (5) 左端，$`C_0`$ 与 $`A`$ 无关。充分大频率的门槛可以依赖 $`A`$。
- 先定 $`C_0`$ 再选空间窗 $`\chi`$。$`\chi(u e^y)`$ 在 $`y`$ 坐标只是平移，两边界阶跃的导数界可统一。截去过小、过大伸缩倍数时，带 $`A`$ 的乘法常数至多是固定因子与 $`e^{o_A(s)}`$；空间窗两端仍可固定到使指数损失超过 $`C_0+2`$。再定低通频宽。非驻相与卷积尾估计中的 $`e^{C_A\Omega(t)}`$ 均被 $`e^{-ct^{3/4}}`$ 吸收，这些尾中的频率尺度至少为 $`T_0`$ 的固定正倍数。
- 带限试探的 Hilbert 范数至多 $`e^{C_*s}`$，其中 $`C_*`$ 只依赖已选的窗、频宽和区间。最后才固定 $`A>C_0+C_*+2`$，再让 $`T_0`$ 增大。此时对偶比的高频下界趋于无穷；低频仍用逐个固定高斯与支配收敛。常数选择没有循环。

### 5.2 从导数界到 (5) 所需的傅里叶衰减

由 $`M_r^{1/r}\sim r/(e\log r)`$ 可知 $`D_J(T\varphi_0)=0`$。故只需讨论 $`h=h_{\rm want}-T\varphi_0`$。若 $`D_J(h)<b`$，有 $`\|h^{(r)}\|_J\le C b^r r!M_r`$。设 $`V=\max J`$，在 $`x=e^y\in J`$ 上，对 $`r\ge1`$，

```math
\frac{|\partial_y^r h(e^y)|}{r!M_r}
\le C\sum_{j=1}^r {r-1\choose j-1}(bV)^j\frac{M_j}{M_r}.
```

这是展开 $`h(xe^t)`$ 到 $`r`$ 阶的链式法则：$`(e^t-1)^j`$ 的 $`t^r`$ 系数是对正整数组合的倒阶乘积之和，至多为组合数。令 $`bV<1`$；$`j<r/2`$ 的部分取 $`r`$ 次根趋零，因为 $`M_{\lfloor r/2\rfloor}/M_r`$ 超指数小；其余部分取根的上极限至多 $`2\sqrt{bV}`$。

乘上支于 $`\log J`$ 内、在 $`\log I`$ 上为 1 的紧支 Gevrey 截断（阶数严格小于 2）。该截断自己的归一化导数取根趋零；乘积法则中用 $`M_j M_{r-j}\le M_0 M_r`$ 即知不会增加上述根上界。此不等式可把权 $`1/n!`$ 归一化后，对两个同增幂函数的协方差非负性直接展开验证。

故对任意足够小的 $`\varepsilon>0`$，先取 $`b`$ 充分小就能使截断后的 $`H_0`$ 满足

```math
\|H_0^{(r)}\|_\infty\le C_\varepsilon
\left(\frac{\varepsilon r^2}{\log(e+r)}\right)^r,\qquad r\ge1 .
```

对傅里叶变换分部积分 $`r`$ 次，取 $`r=\lfloor L\Omega(|t|)\rfloor`$。对固定 $`L`$ 和充分大 $`|t|`$，括号除以 $`|t|`$ 后至多 $`3\varepsilon L^2`$。先取 $`L>A+2`$，再取 $`3\varepsilon L^2<e^{-1}`$，即得 $`\int |\widehat H_0(t)|e^{A\Omega(|t|)}dt<\infty`$。用 (5) 反演，得到 (3)。这证明了足够条件，也说明所有局部 Gevrey 阶数严格小于 2 的目标都可指定。

**不能删去增长条件。** 在 $`I`$ 内选 $`x_0`$，取

```math
h_{\rm bad}(x)=\int_0^\infty e^{-t}\cos(t^2(x-x_0))dt .
```

任意 $`r`$ 阶导数模至多 $`(2r)!\le4^r(r!)^2`$，且每个偶数阶在 $`x_0`$ 处取到 $`(2r)!`$。由 $`M_r^{1/r}\sim r/(e\log r)`$ 可得 $`D_I(h_{\rm bad})=\infty`$。所以并非每个 Gevrey 2 目标都能实现。这个例子给的是一条明确禁线，不是完整的像空间刻画。
