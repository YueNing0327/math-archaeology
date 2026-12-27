# 同样的导数增长率，一条能叠出来，一条不能

[加托研究入口](README.md) · [数学考古首页](../README.md) · [区间门槛总述](threshold.md)

把同一条曲线按阶乘加权伸缩：

```math
(T\varphi)(x)=\sum_{n\ge1}\frac{\varphi(nx)}{n!},\qquad
M_k=\sum_{n\ge1}\frac{n^k}{n!},\qquad
D_J(h)=\limsup_{k\to\infty}
  \left(\frac{\sup_{x\in J}|h^{(k)}(x)|}{k!M_k}\right)^{1/k}.
```

第二轮[区间校正](interval.md)和[导数尺度](construction.md)已经说明：若 $`\varphi`$ 在横带 $`|\operatorname{Im}z|<1`$ 上全纯且每条较窄闭子带上有界，则 $`D_J(T\varphi)\le1`$。如果事先给定的 $`h`$ 在稍大正区间上的 $`D`$ 足够小，也能找到符合加托两条自然边界要求的 $`\varphi`$ 精确实现它。

**这两个条件之间确实有空隙。** 例如在 $`[1/4,4]`$ 上，可以找到两条实光滑曲线，二者的 $`D`$ 都恰为 $`2/3`$。一条能实现，另一条连去掉自然边界要求也不能实现。这是单零点给出的初步障碍；[窗口输运](transport.md)进一步给出锐界。两者都是本线推演。

## 1　先给结论

固定 $`I=[e^\ell,e^r]`$，$`\ell<r`$。令

```math
m(y)=\sqrt2 e^{-y/2},\qquad
C(y)=\frac{r-y}{r-\ell}m(\ell)+\frac{y-\ell}{r-\ell}m(r).
```

$`C`$ 是连接 $`m`$ 在两端高度的直线。记

```math
d_*(I)=\min_{\ell\le y\le r}\left(\frac{m(y)}{C(y)}\right)^2<1.
```

**命题。** 任给 $`d_*(I)<d\le1`$，有实值光滑函数 $`h_-,h_+`$，在 $`I`$ 及每个含 $`I`$ 的更大正紧区间上的 $`D`$ 都等于 $`d`$，但：

- $`h_-`$ 的支集可取在 $`I`$ 的内部。不存在任一上述带内全纯且较窄闭子带上有界的 $`\varphi`$ 使 $`T\varphi=h_-`$ 于 $`I`$。
- $`h_+=T\varphi`$，且可使 $`\varphi`$ 在上下两条线都有自然边界。

因此 $`d_*(I)`$ 是“低于它就保证所有目标都可实现”这类门槛的**上界**。本证明并不把它宣布成充分条件，也未处理恰等于它的不可达构造。

## 2　为什么区间的两头会限制中间

设

```math
P(\zeta)=\sum_{n\ge1} n^\zeta/n!,\quad
s=s(T_0)=\sqrt{T_0\log T_0},\qquad b=T_0/s.
```

这里 $`T`$ 始终指算子，$`T_0`$ 是趋于无穷的正频率，所有正数幂用实对数定义。[乘子零点引理](zeros.md)给出：每个 $`a>0`$ 都有一列零点

```math
P(\sigma+iT_0)=0,\qquad T_0\to\infty,\qquad \sigma/s\to a .
```

取实光滑窗 $`\chi`$，支于 $`[\ell,r]`$，在 $`[\ell',r']`$ 恒为 1，其中 $`\ell<\ell'<r'<r`$。设导数有 Gevrey $`p=4/3`$ 阶界，即 $`\|\chi^{(j)}\|_\infty\le A^{j+1}(j!)^p`$；这种窗及以下分片可由[上轮第 2 节](interval.md)的阶跃函数平移、缩放及相减得到。记

```math
E=[\ell,\ell']\cup[r',r],\qquad
J_\zeta(g)=\int_\mathbb R\chi(y)e^{-\zeta y}g(e^y)\,dy.
```

对于所有可实现的 $`g=T\varphi`$，沿上述零点必有

```math
\boxed{\limsup\frac{\log|J_\zeta(g)|}{s}
 \le\max_{y\in E}\{-ay-m(y)\}.}\tag{1}
```

取 $`\log 0=-\infty`$。重要之处是右侧只看两个过渡区，而非整段。可以在两个过渡区之间安排一个振荡信号，让它通过通常的导数检验，却过不了 (1)。

### 2.1　把不同倍数的相位放到同一坐标

对每项令 $`v=y+\log(n/b)`$，则

```math
J_\zeta(T\varphi)=\int e^{-\zeta v}\varphi(be^v)\,B(v)\,dv,\qquad
B(v)=\sum_{n\ge1}\frac{(n/b)^\zeta}{n!}\chi(v-\log(n/b)).
\tag{2}
```

原积分在紧集上，实轴核有界，换序绝对收敛。定义

```math
q(u)=a\log u-u/2,\quad u>0,\qquad Q(v)=\max_{y\in E}q(e^{v-y}).
```

在任意固定紧 $`v`$ 区间上一致地，对所有 $`j\ge0`$，

```math
|B^{(j)}(v)|\le A_1^{j+1}(j!)^p\,\exp\big(s Q(v)+o(s)\big),
\tag{3}
```

其中 $`o(s)`$ 可取与 $`j`$ 无关。

确实，$`u=n/b`$ 在正紧区间内时，因 $`b\log b/s\to1/2`$，有

```math
s^{-1}\log\left|(n/b)^\zeta/n!\right|=q(u)+o(1)
```

一致成立，且这段至多 $`O(b)`$ 项。$`u`$ 很小时用 $`\sum_{n/b<\epsilon}(n/b)^\sigma/n!\le(e-1)\epsilon^\sigma`$；$`u>U`$ 时相邻比至多 $`e^{\sigma/(Ub)}/(Ub)=o(1)`$（固定 $`U>2a`$），第一项的对数除以 $`s`$ 趋于 $`q(U)`$。故取 $`\epsilon`$ 足够小、$`U`$ 足够大，两尾均可压到 $`\min Q-1`$ 以下的指数率。

对 $`j\ge1`$，窗的导数只在 $`E`$ 有贡献。对 $`j=0`$，利用 $`b^{-\zeta}P(\zeta)=0`$，在固定的 $`v`$ 处从每个窗值中减掉同一常数 $`\chi(v-\log(2a))`$。差若不为零，则 $`v-\log u`$ 与 $`v-\log(2a)`$ 之间必有某个 $`y\in E`$。因为 $`q`$ 朝唯一峰值 $`2a`$ 单调增大，所以

```math
q(u)\le q(e^{v-y})\le Q(v).
```

这一步才真正用到零点；并没有把变动的常数当作与 $`v`$ 无关去求导。

### 2.2　用带宽换取精确的指数代价

先对式 (2) 在紧 $`v`$ 区间内作固定 Gevrey 分片。设一片支于 $`[c_1,c_2]`$，固定 $`0<\epsilon<1`$，取

```math
\delta=(1-\epsilon)e^{-c_2}/b,\qquad N=\lfloor T_0\delta\rfloor.
```

当 $`T_0`$ 足够大时，以每个实 $`v`$ 为中心、半径 $`\delta`$ 的圆上，$`be^z`$ 的虚部模至多 $`be^{c_2+\delta}\delta\le1-\epsilon/2`$。故 $`A(v)=e^{-\sigma v}\varphi(be^v)`$ 的第 $`k`$ 阶导数由柯西估计控制：

```math
\sup|A^{(k)}|\le C_\epsilon e^{-\sigma c_1+o(s)} k!\delta^{-k}.
```

把该片的分片函数乘入 $`B`$ 后，(3) 仍成立，只需更改固定常数。对 $`e^{-iT_0v}`$ 分部积分 $`N`$ 次，Leibniz 公式给出本片积分模的上界

```math
C\exp\!\left(s\sup_{[c_1,c_2]}Q-\sigma c_1+o(s)\right)
\frac{N!}{(T_0\delta)^N}
\sum_{j=0}^{N}(C\delta)^j(j!)^{p-1}.
```

因为 $`N\asymp s`$、$`\delta N^{p-1}=O(s^{p-2}\log T_0)=o(1)`$，末和有界。中间的阶乘比为 $`\exp[-(1-\epsilon)e^{-c_2}s+o(s)]`$。先让频率趋于无穷，再取片宽趋零、$`\epsilon\downarrow0`$，所得上指数率不超过

```math
\sup_{v\in\mathbb R}\{Q(v)-a v-e^{-v}\}.
\tag{4}
```

**无界两尾。** 在分片前可另取两道 Gevrey 阶跃把 $`v\le -V`$ 和 $`v\ge V`$ 分出，过渡放在更外侧，例如左尾在 $`v\le -V-1`$ 为 1、在 $`v\ge -V`$ 为 0。由 (2) 回到 $`y`$ 变量，尾窗变为平移，导数界不随 $`n`$ 变。

- 右尾必有 $`n\ge b e^{V-r}`$。用实轴核有界、$`\exp(-\sigma y)\le e^{-\sigma\ell}`$ 及阶乘尾，上指数率至多 $`-a\ell-e^{V-r}/2`$。
- 左尾必有 $`n\le b e^{-V-\ell}`$。先给定任意大常数 $`D_0`$，再取 $`V`$ 足够大使 $`D_0 e^{r-V-\ell}<1/2`$。在 $`y`$ 坐标给 $`e^{-\sigma y}\varphi(ne^y)`$ 取半径 $`\delta=D_0/b`$ 的柯西圆，此时 $`|\operatorname{Im}(ne^z)|<3/4`$ 对所有相关 $`n`$ 一致成立。将 $`\chi`$ 与平移的尾窗相乘，重复上面的分部积分，$`N=\lfloor D_0s\rfloor`$，再用 $`\sum 1/n!=e-1`$。上指数率至多 $`-a\ell-D_0`$。

故固定足够大的 $`D_0,V`$ 就能使两尾低于 (4)。最后在 (4) 中代入 $`u=e^{v-y}`$，得到

```math
\sup_{y\in E,\ u>0}\{-ay-u/2-e^{-y}/u\}
=\max_{y\in E}(-ay-\sqrt2 e^{-y/2}).
```

这就证明了 (1)。

## 3　刻意造一个违反端点限制的目标

取

```math
a=\frac{m(\ell)-m(r)}{r-\ell}>0,\qquad
C(y)=m(\ell)-a(y-\ell).
```

对给定内点 $`y_0`$，取常数 $`0<c<C(y_0)`$。两端的 $`-ay-m(y)`$ 都恰等于 $`-a y_0-C(y_0)`$。故可以把两边过渡区取得足够窄，使

```math
\max_{y\in E}(-ay-m(y))<-ay_0-c .\tag{5}
```

在第 2 节的零点中抽取 $`T_j\ge2 T_{j-1}`$ 的子列，写 $`\zeta_j=\sigma_j+iT_j`$、$`s_j=s(T_j)`$，可假设 $`T_j>e`$。取小 $`\delta_0>0`$，使 $`[y_0,y_0+\delta_0]`$ 在 $`\chi=1`$ 的区间内部。令 $`\psi`$ 为支于此段、在其内部严格为正的 $`4/3`$ 阶 Gevrey 窗；例如把 $`e^{-1/t^3}`$（$`t>0`$，其余为 0）分别代入 $`y-y_0`$、$`y_0+\delta_0-y`$ 后相乘。定义

```math
h_-(e^y)=\psi(y)\sum_{j\ge1}e^{-c s_j}\cos(T_j y).
\tag{6}
```

在非正半轴补零。每个固定阶的导数一致绝对收敛，支集位于 $`I`$ 内部。

**正好对准的那一项。** 在 $`J_{\zeta_j}`$ 中，正频率 $`T_j`$ 的项为

```math
\tfrac12 e^{-c s_j}\int\psi(y)e^{-\sigma_j y}dy
=\exp[(-c-a y_0)s_j+o(s_j)] .
```

这里的指数率由支集左端决定：上界直接取 $`y\ge y_0`$；下界可在任意靠近 $`y_0`$ 的内部小段取正积分后再令距离趋零。

**其余项。** 所有其他频差的模都至少是 $`T_j/2`$，包括负频率。$`\psi(y)e^{-\sigma_j y}`$ 的 $`k`$ 阶导数界是 $`e^{O(s_j)}A^{k+1}(k!)^{4/3}`$，这是对指数因子在固定复邻域上用柯西估计的结果。分部积分 $`\lfloor\epsilon T_j^{3/4}\rfloor`$ 次，$`\epsilon>0`$ 充分小，所有这些积分的模一致不超过 $`\exp[O(s_j)-c_1 T_j^{3/4}]`$。系数绝对可和，所以无法抵消对准的那一项。

故 $`\log|J_{\zeta_j}(h_-)|/s_j\to -c-a y_0`$，由 (5) 与 (1) 矛盾。由此证明 **(6) 在整个区间上不可实现**。它在支集外本来就恒零，不要把结论误读成在每个更小区间上都不可实现。

## 4　精算目标的导数增长率

对任意包含 $`I`$ 的正紧区间 $`J`$，有

```math
\boxed{D_J(h_-)=\frac{2e^{-y_0}}{c^2}=\left(\frac{m(y_0)}c\right)^2.}\tag{7}
```

### 4.1　对数坐标中的精确常数

对以 $`y`$ 为自变量的函数，仍用同样的 $`D`$ 定义，导数取关于 $`y`$ 的。记 $`H(y)=h_-(e^y)`$。对 $`H`$ 的支集内部任意非退化紧区间 $`K`$，

```math
D_K(H)=2/c^2,\qquad D_{\mathbb R}(H)\le2/c^2.
```

先看上界。利用

```math
(k! M_k)^{1/k}\sim\frac{k^2}{e^2\log k},\qquad
\left(\sup_{t\ge e} t^k e^{-\lambda\sqrt{t\log t}}\right)^{1/k}
\sim\frac{2k^2}{e^2\lambda^2\log k}\quad(\lambda>0).
```

第一式由阶乘估计与 $`M_k^{1/k}\sim k/(e\log k)`$ 得到；后者也可只取 $`n=\lfloor k/\log k\rfloor`$ 给下界，再将 $`n^k e^{-n\log \lfloor k/\log k\rfloor}`$ 最大化给上界。第二式的极大点满足 $`2k=\lambda\sqrt{t\log t}(1+1/\log t)`$，故 $`t\sim 2k^2/(\lambda^2\log k)`$。在 (6) 取 $`\lambda<c`$，把可和因子 $`e^{-(c-\lambda)s_j}`$ 留出来，最后令 $`\lambda\uparrow c`$ 即得余弦和的上界。

与固定 Gevrey 阶小于 2 的窗相乘不增加 $`D`$。事实上窗的 $`D`$ 是 0，且 $`M_j M_{k-j}\le M_0 M_k`$（以归一化的权 $`1/n!`$ 取两个同增函数的协方差）。对导数乘积公式除以 $`k!M_k`$，归一化后只多一个固定因子与卷积和；卷积的 $`k`$ 次根上极限至多为两者的较大值。

下界反设 $`D_K(H)<B<2/c^2`$。取支于 $`K`$ 内部、非负且非零的 $`4/3`$ 阶窗 $`\eta`$。如第 3 节对准频率，但没有 $`e^{-\sigma_j y}`$，得

```math
\left|\int \eta(y)H(y)e^{-iT_j y}\,dy\right|
\sim \tfrac12 e^{-c s_j}\int\eta(y)\psi(y)\,dy .
```

另一方面 $`\|(\eta H)^{(k)}\|_\infty\le C B^k k! M_k`$。分部积分 $`k=\lfloor s_j/\sqrt{2B}\rfloor`$ 次，前述阶乘估计给出上界

```math
C' B^k k!M_k T_j^{-k}
=\exp[(-\sqrt{2/B}+o(1))s_j],
```

与 $`B<2/c^2`$ 矛盾。这证明了对数坐标的精确常数。

### 4.2　从 $`y`$ 换回 $`x`$

下面的链式估计保留常数，不额外损失一个固定倍数。任意固定 $`B>0`$ 满足

```math
\limsup_{k\to\infty}
\left(\sum_{j=1}^k \binom{k-1}{j-1} B^j M_j/M_k\right)^{1/k}\le B .
\tag{8}
```

确实，固定 $`0<\epsilon<1/2`$，$`j<(1-\epsilon)k`$ 的部分由 $`M_{\lfloor(1-\epsilon)k\rfloor}/M_k`$ 超指数衰减。其余部分 $`M_j/M_k\le1`$，二项系数至多 $`(e/\epsilon)^{\epsilon k}`$，且 $`B^j\le\max(B,B^{1-\epsilon})^k`$。令 $`\epsilon\downarrow0`$ 即得 (8)。

在 $`x\ge e^{y_0}`$ 考虑 $`h_-(x)=H(\log x)`$，用到 $`[\log(x+t)-\log x]^j`$ 中 $`t^k`$ 的系数模不超过 $`x^{-k}\binom{k-1}{j-1}`$，因为正整数组合中的每一因子除以相应的正整数。代入有限阶链式公式，取 $`B>D_{\mathbb R}(H)`$ 应用 (8)，即得 $`D_J(h_-)\le e^{-y_0}D_{\mathbb R}(H)`$。左侧支集外函数和导数均为零。

反向对 $`H(y)=h_-(e^y)`$，$`[e^{y+t}-e^y]^j`$ 中 $`t^k`$ 的系数模至多 $`e^{jy}\binom{k-1}{j-1}`$。同理得 $`D_K(H)\le e^{\max K}D_J(h_-)`$。令内部小区间 $`K`$ 向 $`y_0`$ 靠近即可得到反向不等式，完成 (7)。

## 5　优化、算例及同尺度的可达曲线

写 $`L=(r-\ell)/2`$，$`q_0=(1-e^{-L})/L`$，$`z=(y-\ell)/2`$，则

```math
\frac{m(y)}{C(y)}=\frac{e^{-z}}{1-q_0 z},\qquad
z_*=\frac1{q_0}-1,\qquad
d_*(I)=q_0^{-2}\exp(2-2/q_0).
```

对比值取对数求导即得唯一极小点 $`z_*`$，由 $`e^L>1+L`$ 知 $`0<z_*<L`$。取 $`y_0=\ell+2z_*`$，再令 $`c=m(y_0)/\sqrt d`$；条件 $`d>d_*(I)`$ 正是 $`c<C(y_0)`$。上面的证明包含 $`d=1`$，并不要求严格小于 1。

**可手算的例子。** 取 $`I=[1/4,4]`$，$`\ell=-\log4`$，$`r=\log4`$，则 $`a=3\sqrt2/(4\log4)`$，优化得 $`d_*\approx0.62615815`$。无需优化也可取 $`y_0=0`$，$`c=\sqrt3`$，这时

```math
C(0)=5\sqrt2/4>\sqrt3,\qquad D_J(h_-)=2/3.
```

左右过渡区各取长 $`1/100`$，窗 $`\psi`$ 支于 $`[0,1/4]`$。因为 $`|-a+m(y)/2|\le\sqrt2`$，端点配对上界至多 $`-5\sqrt2/4+\sqrt2/100\approx-1.753625`$，而目标的指数率是 $`-\sqrt3\approx -1.732051`$，两者有严格间隔。这里的小数只是解释常数，符号不等式已经足够。

**对照：同一个 $`D`$ 也能实现。** 对 $`0<d\le1`$，取

```math
\psi_d(z)=\sum_{j\ge1}e^{-j!/d}\cos(j!z).
```

在每个非退化实闭区间 $`J`$ 上都有 $`D_J(T\psi_d)=d`$。上界用半宽 $`1/d`$ 的横带及柯西估计。下界在 $`J`$ 内取有理角 $`x=2\pi p/q`$。当 $`j\ge q`$ 时，$`\cos(j!nx)=1`$ 对所有 $`n`$ 成立。取最接近 $`j!/d`$ 的偶整数 $`k`$；第 $`j`$ 项给 $`(-1)^{k/2}(T\psi_d)^{(k)}(x)/M_k`$ 贡献 $`e^{-j!/d}(j!)^k`$，其余 $`j'\ge q`$ 项同号，而 $`j'<q`$ 的总贡献模至多 $`C_q^k`$。除以 $`k!`$ 再取 $`k`$ 次根给出下界 $`d`$。

对 $`d=1`$，$`\psi_1`$ 自己在上下两条线上都有自然边界（沿稠密有理角趋近时实部发散）。对 $`d<1`$，取[区间校正引理给出的核](interval.md) $`\varphi_{\rm flat}=\varphi_0+F`$，其伸缩和在 $`I`$ 上恒为零且两条自然边界都在。可用 $`\varphi=\psi_d+\varphi_{\rm flat}`$ 实现 $`T\psi_d`$ 在 $`I`$ 上的目标；$`\psi_d`$ 在更宽带内全纯，不能消掉 $`\varphi_{\rm flat}`$ 的自然边界。这里 $`h_+`$ 定义为目标曲线 $`T\psi_d`$，要求的相等只在 $`I`$ 上，不是要求同一个实现核同时在所有更大区间上保持输出。

**尺度效应。** $`L\to\infty`$ 时 $`d_*(I)\sim e^2 L^2 e^{-2L}\to0`$。因此不存在与正区间长宽比无关的统一正阈值，能仅凭 $`D`$ 小于该阈值就保证所有目标都可达。反之，当区间缩短时 $`d_*\to1`$，本障碍并不能否定短区间上的更锐充分条件。
