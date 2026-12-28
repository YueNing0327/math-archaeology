# 积分路贴到边界时，怎样保住每一阶的精度

[一般周期锁判据](periodic_locks.md) · [半边 Poisson 模](one_sided_modes.md) · [双弧判据](parabolic_lens.md)

**结论。** 在[周期锁文 §1](periodic_locks.md)中，若每个自由余类都满足 $`\epsilon_k\to0`$、$`\epsilon_k^{1/k}\to1`$，则最小通过值 $`D_*`$ 不只是下确界，**有一条实际改动列和一条实际函数达到它**。允许各自由位给定任意不同的次指数误差，无须单调。以下沿用该文的 $`s,\Lambda,\zeta,\nu,u_{\nu,j},C_D,F`$ 记号，固定 $`D=D_*`$。$`D=2`$ 直接取原串即可，故设 $`D<2`$。

问题在于：不能把原文的积分路直接推到直线 $`\operatorname{Re}z=1`$。在 1 附近，校正一份对数奇性可能使高阶相对改动根本不趋零。我们的做法是先把对数主项留在已经可做的部分里，只分配剩下的微小量。再把这个余量拆成两份，让各自的积分路从不同方向经过 1。

## 1　两份余量的解析域

将所有锁位的辅助容差暂取为 $`1/(k+1)`$，有限个零值也暂换成正数，得全体下标上根极限为 1 且趋零的正列；这只是用来选窗，不改变最终锁位。取[半模文 §1](one_sided_modes.md)的

```math
 M_k=\widetilde M_k+S_{+,k}+S_{-,k},
 \qquad |S_{\pm,k}|=o(\epsilon_k M_k).
```

零阶按该文平分，**不取单侧发散和**。在零点附近写

```math
 B(z)=\widetilde B(z)+B_+(z)+B_-(z),\qquad
 B_\tau(z)=\sum_{k\ge0}\frac{b_k S_{\tau,k}}{k!}z^k,\quad
 \widetilde B(z)=\sum_{k\ge0}\frac{b_k\widetilde M_k}{k!}z^k .
```

$`B`$ 同周期锁文。由[次指数文 §§3–4](subexponential_tolerance.md)的构造和双弧必要性，$`\sum_\lambda a_\lambda\widetilde B(\lambda z)`$ 已在 $`\Omega_D`$ 内全纯。因而只须分别处理两个符号 $`\tau=\pm1`$。

**关键区域。** $`B_\tau`$ 全纯于

```math
 U_\tau=\{z=x+iy:x<1\}\ \cup\ \{x-\tau y<1\}.                        \tag{1}
```

在 $`x=1,\ \tau y<0`$ 上还从内部连续到边界。$`\widetilde B`$ 在 $`x=1,\ y\ne0`$ 周围全纯。

证明：取 $`0<\beta\le\pi/4`$，$`\xi=e^{i\tau\beta}`$，$`P_\tau`$ 如[半模文式 (4)(5)](one_sided_modes.md)。在 $`x-\tau y\tan\beta<1`$ 上，

```math
 B_\tau(z)-B_\tau(0)=
 \xi\int_0^\infty\frac{P_\tau(\xi u)}{\Gamma(1+\xi u)}
 \int_0^\infty e^{-e^v}\big(e^{\xi uzv}-1\big)\,dv\,du .               \tag{2}
```

在紧集上选 $`0<h<\cos\beta`$ 大于 $`\max\operatorname{Re}(\xi z)`$。内括号的模至多 $`Cuv e^{huv}`$。利用 $`huv-e^v/2\le hu\log u+O(u+1)`$ 和 $`|P_\tau(\xi u)|\le1/(\beta u)`$，零点可积，无穷远由 $`-(\cos\beta-h)u\log u+O(u)`$ 控制。可逐阶在零点验系数，故各自给出同一解析延拓；这些半平面两两交集凸且含零，并为 (1)。

$`\widetilde B`$ 用同样的式子，去掉减 1 并将 $`P_\tau`$ 换为[次指数文式 (2)](subexponential_tolerance.md)的 $`P`$，可取正反两种转角。该文式 (3) 的 $`o(u\log u)`$ 不改变收敛。因此当 $`x=1,\tau y<0`$ 时，$`\widetilde B`$ 与 $`B_{-\tau}`$ 都已穿过该点，$`B`$ 则由[高斯移路 §1](gaussian_contour.md)中的 Gamma 级数连续到该段，作差即给 $`B_\tau`$ 的连续边值。没有假定它在 1 有解析延拓。

## 2　给每份余量分别画折线

固定 $`\nu`$ 和 $`\tau`$。在 $`p=\nu z`$ 坐标下，垂足是 $`p=1`$。取两条射线

```math
 p=1-i\tau t,\qquad p=1+(h+i\tau)t,\qquad t\ge0,\qquad 0<h<1.          \tag{3}
```

分别走到 $`|p|=4`$，用经过 $`-4`$ 的圆弧收尾，使 0 在内部，取正向，记回 $`z`$ 坐标为 $`\Gamma`$。内部在 $`\nu^{-1}U_\tau`$ 中，除垂足外有连续边值。整条折线都在 $`|p|\ge1`$。在其上总能用全部自由类按[周期锁文式 (3)](periodic_locks.md)消去**开集** $`C_D(z)`$ 上的 $`u_{\nu,j}`$：若 $`\operatorname{Re}p>1`$，把 $`z`$ 除以 $`\operatorname{Re}p`$ 缩回原直线，可见行只会增加，允许的列不变。外圆则没有可见行。

**最重要的是能在拐点两侧用同一组校正。** 设 $`z_0=1/\nu`$。在第二条射线，把 $`h`$ 取得充分接近 1，使在 $`z_0`$ 处恰好位于双弧边界的行，走出后都不可见。确实，记 $`\zeta^j/\nu=e^{i\phi}`$，其在拐点的边界条件是 $`1+|\sin\phi|=2/D`$，故 $`\sin\phi\ne0`$。沿第二条射线，

```math
 \left.\frac d{dt}\right|_{0+}
  \left(|p|+|\operatorname{Im}(e^{i\phi}p)|\right)
 \ge h(1+|\sin\phi|)-|\cos\phi|>0
```

可对全部临界行同时成立。于是第二条射线近端的可见行都在 $`C_D(z_0)`$ 内。第一条射线近端则保留全部 $`C_D(z_0)`$，并可能增加几行。可见集只切换有限次（圆弧和直线分别与两段抛物线求交）。在第一段上充分靠近垂足处选的校正，能同时处理两条近端和拐点。

把这两段合称为 $`N`$，用同一个校正向量；其余远段 $`F`$ 各按可见表取常值。对每段的闭包，此操作都消掉了在该段任何一点可见的行，因为可见性是开条件。将远段按可见集再细分时，仍分别记作 $`F_i`$。所有远段有 $`|z|\ge1+\eta`$，某个 $`\eta>0`$。

## 3　近段不直接取边界积分

对每个远段记

```math
 T_i(z)=\frac1{2\pi i}\int_{F_i}\frac{B_\tau(\nu w)}{w-z}\,dw .
```

对近段则在零点附近定义

```math
 T_N(z)=B_\tau(\nu z)-\sum_i T_i(z).
```

如此 $`T_N`$ 的第 $`k`$ 个系数为

```math
 \nu^k b_k S_{\tau,k}/k!+O((1+\eta)^{-k})
     =o(\epsilon_k\mu_k),\qquad \mu_k=M_k b_k/k!\sim1/k.               \tag{4}
```

这一步必须合并两侧近段后再取系数，不能分别取模相加。

还须证明：只要 $`N`$ 避开某个旋转后的开双弧域 $`O=\zeta^{-j}\Omega_D`$，$`T_N`$ 在 $`O`$ 上有全纯延拓。把拐点附近半径 $`\delta`$ 的小段挖去，沿 $`|p-1|=\delta`$ 经过 $`1-\delta`$ 的内圆弧接通。除接头外，圆弧在 $`U_\tau`$ 内。对挖去拐点的闭路，边界值连续，Cauchy 公式适用（沿重合于边界的直段可先从内侧逼近）。因此对零点附近的 $`z`$，$`T_N`$ 就是该路上**替代近段**的 Cauchy 积分。

在 $`O`$ 内取任意稍小的同心相似闭域 $`r\overline O`$，$`0<r<1`$。它到原近段 $`N`$ 的距离严格正。取 $`\delta`$ 足够小，替代近段也避开此闭域，所得积分即给 $`T_N`$ 在其上的延拓。各个 $`r`$ 由恒等定理相合。这样无须估计 1 处的边界积分，亦无须交换 $`\delta\to0`$ 和系数极限。

## 4　重新合成

对每个 $`\nu,\tau`$ 用以上分解，所有片段的函数之和恰好还原 $`B_\tau(\nu z)`$。每片 $`T`$ 配有一组仅用自由类的数 $`d_r`$，使

```math
 \left(u_{\nu,j}+\sum_r\zeta^{jr}d_r\right)T(z)
```

可延拓到 $`\zeta^{-j}\Omega_D`$：若该域遇到片段，其系数必为零；若避开，远段由积分、近段由第 3 节。定义 $`H_r`$ 为各片 $`d_rT`$ 的总和，$`G_j`$ 为上述表达式的总和再加已可做的 $`\sum_\lambda a_\lambda\widetilde B(\lambda\zeta^j z)`$。于是

```math
 G_j(z)=A_s(\zeta^jz)+\sum_r\zeta^{jr}H_r(z)
```

作为零点处的函数元素成立，且 $`G_j`$ 在 $`\zeta^{-j}\Omega_D`$ 全纯。

像[周期锁文 §3](periodic_locks.md)那样对 $`G_j(\zeta^{-j}z)`$ 作平均。只有自由类系数发生变化。对归一化系数而言，(4) 及远段的指数小量给出 $`o(\epsilon_k)`$，故允许的逐项硬界最终全部满足。有限前缀取消改动，再视需要取实系数，不影响延拓。最后由[双弧判据](parabolic_lens.md)得到 $`J\le D_*`$，下界早已由消去证明，故临界值真的取到。

**界限。** 这里所有自由类都必须有根极限 1。若不同自由类分属不同指数档，径向缩回直线可能丢失可用的列，且远段的一笔指数小量未必足够；此处不把取等结论移过去。
