# 周期性锁住某些阶：把无限串问题变成一圈线性方程

[任意导数的双弧等价](parabolic_lens.md) · [四正四负的简式](parity_locks.md) · [精度与直线](subexponential_tolerance.md)

每隔若干阶，有些导数完全不能动，有些只允许末位微调。能不能把总延拓代价降到给定值？把目标的变换转几次，锁住的阶就给出几条不变的线性关系。这里证明，在判定**下确界**时，没有藏在这些线性关系之外的障碍。自由位允许任意给定的次指数误差时，临界值本身也能取到，见[临界补证](boundary_matching.md)。

## 1　输入与结果

用 $`M_k=\sum_{n\ge1}n^k/n!`$，以 $`J(c)`$ 简记导数 $`k!M_kc_k`$ 的双侧延拓代价。原串是非零有限相位和

```math
 s_k=\sum_{\lambda\in\Lambda}a_\lambda\lambda^k,\qquad
 |\lambda|=1,\quad a_\lambda\ne0 .
```

先合并相同 $`\lambda`$。可有有限个例外，改变有限项相当于给实现函数加多项式。取整数 $`m\ge1`$，按 $`k\bmod m`$ 给规则：

- 锁定余类：$`c_k=s_k`$。约定 $`R_r=\infty`$。
- 自由余类：$`|c_k-s_k|\le\epsilon_k`$，其中 $`\epsilon_k\ge0`$，沿本类 $`\epsilon_k\to0`$、$`\epsilon_k^{1/k}\to\rho_r\in[0,1]`$，置 $`R_r=1/\rho_r`$，可为无穷。

实串可要求 $`c`$ 实。如果是正负号串，可要求一个符号也不改；实际上任意有限前缀都可改回原值。

记 $`\zeta=e^{2\pi i/m}`$，$`\mathcal L=\{\lambda\zeta^j:\lambda\in\Lambda,\ 0\le j<m\}`$。对每个 $`\nu\in\mathcal L`$ 建一列

```math
 u_{\nu,j}=a_{\nu\zeta^{-j}},\qquad 0\le j<m,
```

下标不在 $`\Lambda`$ 的系数取零。定义

```math
 L_0=\max_{\lambda\in\Lambda}\frac{2}{1+|\operatorname{Im}\lambda|},
 \qquad \Omega_D=\{z:|z|+|\operatorname{Im}z|<2/D\}.
```

取 $`D\ge L_0`$，在每条直线 $`\operatorname{Re}(\nu z)=1`$ 上检查

```math
 C_D(z)=\{j:\zeta^jz\in\Omega_D\},\quad
 F(z)=\{r:R_r\le |z|\},\quad
 \boxed{\quad (u_{\nu,j})_{j\in C_D(z)}
 \ \in\ \operatorname{span}_{\mathbb C}
 \{(\zeta^{jr})_{j\in C_D(z)}:r\in F(z)\}.\quad}                      \tag{1}
```

空行自然满足，空列的张成空间为零。**行用开集，列在半径相等时也计入。** 对固定 $`D`$，只需有限次检查：每条直线与有限个旋转双弧和有限个圆相交，分段后集合不变；分界点也可直接查。

**定理。** 可行 $`J(c)`$ 的下确界是通过 (1) 的最小 $`D\ge L_0`$。给任何比此数大的 $`D`$，都可找到相应改动使 $`J(c)\le D`$；在这些构造中甚至可以比给定误差多省一个固定的指数因子。这里先不把极限说成取到。

## 2　必要性：哪一段弧能看见哪几列

简记 $`\mu_k=M_k b_k/k!\sim1/k`$，$`b_k`$ 用[双弧文](parabolic_lens.md)的定义。对串 $`c`$ 写 $`A_c(z)=\sum_k\mu_k c_k z^k`$，$`B=A_{\mathbf1}`$。依双弧定理式 (1)，$`J(c)\le D`$ 当且仅当 $`A_c`$ 全纯延拓到 $`\Omega_D`$。由[竖线自然边界](gaussian_contour.md)，$`B`$ 在 $`\operatorname{Re}z<1`$ 全纯，整条边界都穿不过去。任一允许的改动趋零，故必有 $`D\ge L_0`$，见[有限模文 §5](finite_modes.md)。

在零点附近逐项分组：

```math
 A_c(\zeta^j z)=
 \sum_{\nu\in\mathcal L}u_{\nu,j} B(\nu z)
 +\sum_{r}\zeta^{jr}E_r(z),\qquad
 E_r(z)=\sum_{k\equiv r\bmod m}\mu_k(c_k-s_k)z^k .                     \tag{2}
```

$`E_r`$ 在 $`|z|<R_r`$ 全纯，锁定项恒零。若 (1) 在 $`z_0`$ 处对 $`\nu`$ 失败，以所列行的一个线性组合消去 $`F(z_0)`$ 的全部列，但留下非零的 $`B(\nu z)`$ 系数。由 (2)，剩下一批 $`B`$ 的线性组合就在包含 0 与 $`z_0`$ 的开凸区域

```math
 \bigcap_{j\in C_D(z_0)}\zeta^{-j}\Omega_D
 \ \cap\ \bigcap_{r\notin F(z_0)}\{|z|<R_r\}
```

中有全纯延拓。此区域还包含越过第 $`\nu`$ 条直线的点。略改越界点，使从原点到该点的线段首次撞到仍有非零系数的直线时，只撞到一条。由恒等定理，减去其他项即可穿过单条自然边界，矛盾。

通过条件在 $`D`$ 上单调，且取下端：若 $`D_n\downarrow D`$ 都通过，对每个固定的 $`z`$，有限多个开集条件使 $`C_{D_n}(z)`$ 最终就是 $`C_D(z)`$。$`D=2`$ 总通过，因为每条线上 $`|z|\ge1`$。故最小通过值 $`D_*`$ 存在。

## 3　充分性：给每段积分路分配一组校正

固定 $`D>D_*`$。对每个 $`\nu`$，先在直线 $`\operatorname{Re}(\nu z)=1`$ 上，证明 (1) 改用更严格的组合仍成立：

```math
 \overline C(z)=\{j:\zeta^jz\in\overline{\Omega_D}\},\qquad
 F^-(z)=\{r:R_r<|z|\}.
```

若 $`|z|>1`$，沿直线向垂足 $`\bar\nu`$ 走任意小的一步。因 $`D>D_*`$，原来的闭集行仍属新点的 $`C_{D_*}`$；列中半径恰等的那些已消失，故结论由 (1) 得到。若 $`z=\bar\nu`$，凡 $`u_{\nu,j}\ne0`$，则 $`\lambda=\nu\zeta^{-j}\in\Lambda`$，$`\zeta^j z=\bar\lambda`$，由 $`D>L_0`$ 它不在闭域内。于是取零校正就够。

在每个点选一组数 $`d_r`$，只用 $`F^-(z)`$ 中的余类，并使

```math
 u_{\nu,j}+\sum_r \zeta^{jr}d_r=0\quad (j\in\overline C(z)).          \tag{3}
```

同一组数在一个开邻域内仍可用，因为一点附近闭集行只可能减少，严格允许的列仍允许。取大圆 $`|z|=4`$（全部双弧域都在半径 2 内），在圆上用零校正。由紧性，将直线向左半平面微移到 $`\operatorname{Re}(\nu z)=1-\delta`$，$`\delta>0`$ 充分小。它和圆所围的左侧区域包含 0，正向边界记为 $`\Gamma_\nu`$。边界可分成有限段，每个闭段上有同一组数满足 (3)，且每个非零 $`d_r`$ 都在整段满足 $`|z|>R_r`$。不同段的端点取值不影响积分。

对每个余类作 Cauchy 积分

```math
 H_r(z)=\sum_{\nu\in\mathcal L}\frac1{2\pi i}
          \int_{\Gamma_\nu} d_{\nu,r}(w)\frac{B(\nu w)}{w-z}\,dw .
```

若 $`R_r=\infty`$ 则 $`H_r=0`$。否则因有限分段且严格分离，它在一个半径大于 $`R_r`$ 的圆盘内全纯。再令

```math
 G_j(z)=\sum_{\nu\in\mathcal L}\frac1{2\pi i}
 \int_{\Gamma_\nu}\left(u_{\nu,j}+\sum_r\zeta^{jr}d_{\nu,r}(w)\right)
                     \frac{B(\nu w)}{w-z}\,dw .
```

每一段只要括号不为零，便与 $`\zeta^{-j}\overline{\Omega_D}`$ 不相交，故 $`G_j`$ 在 $`\zeta^{-j}\Omega_D`$ 全纯。零点附近用 Cauchy 公式得到

```math
 G_j(z)=A_s(\zeta^j z)+\sum_r\zeta^{jr}H_r(z).
```

**怎样保证只改该改的阶？** 以上选择未要求对称性。现在取

```math
 G(z)=\frac1m\sum_{j=0}^{m-1}G_j(\zeta^{-j}z).
```

它在 $`\Omega_D`$ 全纯，且 $`[z^k]\,(G-A_s)=[z^k]H_{k\bmod m}`$，因 $`\sum_j\zeta^{j(r-k)}/m`$ 恰在同余时为 1。除以 $`\mu_k`$ 恢复归一化系数，锁位没有动，其他余类的误差根上极限在 $`H_r\ne0`$ 时严格小于 $`\rho_r`$，故最终一定符合逐项容差。有限个超限项改回去，实串取实系数（用 $`(G(z)+\overline{G(\bar z)})/2`$，双弧域对称），即得所需 $`c`$。由[双弧等价](parabolic_lens.md)得到结论。

## 4　实用简化

若所有自由位允许次指数误差，即 $`\rho_r=1`$，则在所有待查直线上，$`F(z)`$ 总是全部自由类。若另有相同指数率 $`0<\rho<1`$，只在 $`|z|<1/\rho`$ 时没有任何自由列。因此在后一种情形，下确界就是以下两者的最大值：

1. 将自由位精度放宽到次指数时，按掩码得到的下确界；
2. 去掉全部锁位、每一阶只保留相同指数率时的[原公式](exponential_tolerance.md)。

这里用到：在 $`|z|<1/\rho`$ 内要求可见分量全零，等价于每一条实有相位的直线都不可被 $`\Omega_D\cap\{|z|<1/\rho\}`$ 碰到。轮换掩码时，注意同时轮换目标相位的系数；不对一般目标声称只用自由位个数便足够。

该文给的是一般掩码和各余类各自精度的下确界。若预算在临界只给根极限，不能凭这里的严格内移直接说全部取到。下文另用[临界线分配](boundary_matching.md)解决所有自由位为次指数的情形。
