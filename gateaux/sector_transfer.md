# 每四阶锁两阶：把扇形的未知边界传回来

[上一轮的指数精度曲线](exponential_tolerance.md) · [几何下界](subexponential_tolerance.md) · [离点解析引理](analytic_smoothing.md)

四正四负不断循环。现在把第 $`0,1,4,5,8,9,\ldots`$ 阶全部锁死，只许在其余的一半位置做很小的改动。比如容差是 $`0.9^k`$，**最低代价与每一阶都准改时相同**。

这里不能沿用「所有方向都有系数预算」的原证：被锁住的那半份多项式没有预算。办法是先允许一条边上有未知损失，把它传到另一条射线时只付其中一个严格小于 1 的比例。转过直角，把这条射线的读数搬回原边；两者的差只含有预算的项。于是未知损失可以移到同一边消掉。

## 1　精确结论

取 $`M_k=\sum_{n\ge1}n^k/n!`$，从第 0 阶起记 $`s_k=(-1)^{\lfloor k/4\rfloor}`$。$`J(c)`$ 是实现 $`f^{(k)}(0)=k!M_k c_k`$ 的双侧光滑函数的局部增长率下确界，增长率按[端点检验](endpoint_jets.md)归一。令

```math
 \mathcal A=\{k:k\equiv0,1\pmod4\},\qquad
 \mathcal B=\{k:k\equiv2,3\pmod4\}.
```

设 $`\epsilon_k\ge0`$ 在 $`\mathcal B`$ 上最终为正，沿该集有

```math
 \lim\epsilon_k^{1/k}=\rho,\qquad 1/\sqrt2<\rho<1.
```

不要求根的收敛速度。置 $`\theta=\pi/4`$，$`\tau=\arccos\rho`$。则

```math
 \boxed{\quad
 \min_{\substack{c_k=s_k\ (k\in\mathcal A)\\|c_k-s_k|\le\epsilon_k\ (k\in\mathcal B)}}J(c)
 =\frac{2\rho}{1+\sin(\theta-\tau)}=:D_* .
 \quad}                                                           \tag{1}
```

只要求未锁位置最终满足误差也得同一答案；反过来，要求任意有限前缀完全不改也可以。最小值由一条实函数在固定双侧邻域上达到，还可使其离零实解析。

**下界。** 规定位置不能改动只会缩小可选集合。更具体地，全部改动满足 $`\limsup |c_k-s_k|^{1/k}\le\rho`$，有限前缀无关；原周期串只有 $`\pm\pi/4,\pm3\pi/4`$ 四根频率，到实轴的最近夹角为 $`\pi/4`$。用[次指数文 §5 式 (4)](subexponential_tolerance.md)即得 (1) 的下界。以下证明上界。

## 2　一半有预算，一半没有

记 $`S(r)=\sqrt{r\log(e+r)}`$，$`r\ge0`$。令

```math
 \gamma=\theta-\tau,\qquad \omega=\pi/2-\gamma=\theta+\tau,
 \qquad A=\sqrt{2/\rho},\qquad
 \sigma=A\cos(\omega/2)=\sqrt{2/D_*}.
```

注意 $`0<2\tau<\omega`$，且 $`\gamma+2\tau=\omega`$。暂将 $`\mathcal B`$ 上有限个零容差改成正数，最后改回。对复多项式 $`P(z)=\sum p_kz^k`$ 只给两个预算：

```math
 U(P)=\sum_{k\in\mathcal B}|p_k|k!M_k\,\frac{\epsilon_k}{(k+1)^2}\le1,\qquad
 V(P)=\sup_{t\in\mathbb R} W(t)|P(it)|\le1,                       \tag{2}
```

其中 $`W(t)=\exp[-\sigma S(|t|)+b(|t|)]`$，连续次阶量 $`b(r)=o(S(r))`$ 在下面固定。目标是对所有次数统一证明

```math
 \left|\mathcal L(P)\right|=
 \left|\sum_k p_k k!M_k s_k\right|\le C .                         \tag{3}
```

取 $`P_j(z)=(P(z)+(-1)^jP(-z))/2`$，$`j=0,1`$。两个预算分别仍不超过 1，因为虚轴权偶对称。固定一条奇偶链，后面记 $`R=P_j`$，$`Q`$ 为 $`R`$ 中次数属于 $`\mathcal B`$ 的部分。此时 $`R-Q`$ 的各次数都等于 $`j\bmod4`$，$`Q`$ 的各次数都等于 $`j+2\bmod4`$。因此

```math
 R(z)=(\pm i)^{-j}R(\pm iz)+2Q(z).                               \tag{4}
```

两个符号任取，**不要求多项式的系数为实数**。

先只估计 $`Q`$。由[指数精度 §2](exponential_tolerance.md)的径向界，存在与多项式无关的非负 $`e_0(r)\to0`$，使大 $`r`$ 时

```math
 |Q(re^{i\phi})|\le\exp[(A+e_0(r))S(r)] \qquad(\phi\in\mathbb R).   \tag{5}
```

确实，任取 $`0<c<\rho`$，未锁位上有 $`\epsilon_k\ge C_c c^k`$。用 $`M_k\ge n^k/n!`$ 得上界 $`C_c^{-1}n!(x^2+3x+1)e^x`$，其中 $`x=r/(cn)`$；取 $`n=\lfloor\sqrt{2r/(c\log r)}\rfloor`$ 后再令 $`c\uparrow\rho`$ 即可。固定圆盘上 $`Q`$ 也一致有界。**此时不能说 $`R`$ 在整个圆盘上有共同界。**

## 3　扇形估计：边上的损失只传来一部分

沿用[指数精度 §3](exponential_tolerance.md)的慢变修正。在上扇形 $`0\le\arg w\le\omega`$ 取

```math
 q(w)=\sum_{m\ge1}\frac{2^{-m}}{1+(w/R_m)^{1/8}},\qquad
 F(w)=\left(A+e^{i(\pi/2-\tau/2)}q(w)\right)\sqrt w\sqrt{\log(e+w)}.
```

幂与对数取主支。让 $`R_m\uparrow\infty`$ 足够快，使对大 $`r`$

```math
 q(r)\ge e_0(r)/\sin(\tau/2)+1/\sqrt{\log(e+r)} .
```

例如先将右边在 $`r\ge r_m`$ 上压到 $`2^{-m-1}`$，再取 $`R_m\ge r_{m+1}`$。一项就能覆盖 $`[r_m,r_{m+1}]`$。固定 $`b(r)=4q(r)S(r)`$，则 $`q(r)\to0`$，权 $`W`$ 已不依赖多项式。记

```math
 H(r,\eta)=\operatorname{Re}F(re^{i\eta})\qquad(0\le\eta\le\omega).
```

下半平面用共轭反射后的全纯函数，故两侧共用同一个 $`H`$。以下性质均有统一常数：

```math
 \begin{aligned}
 |Q(re^{i\phi})|&\le C_Q e^{H(r,0)},\\
 |R(\pm ir)|&\le C_V e^{H(r,\omega)},\\
 H(r,2\tau)&\le \sqrt{2\rho}\,S(r)-\kappa\sqrt r+C_1,\\
 H(r,2\tau)&\le H(r,0)+C_2 ,
 \end{aligned}                                                     \tag{6}
```

其中 $`\kappa>0`$。重述原因：$`H(r,0)=(A+\sin(\tau/2)q(r))S(r)`$，故第一行由 (5) 及小圆盘上的 $`Q`$ 界给出。又

```math
 H(r,\eta)= S(r)\left[A\cos(\eta/2)+
 \operatorname{Re}\left(e^{i(\pi/2-\tau/2+\eta/2)}q(re^{i\eta})\right)\right]
 +O(\sqrt{r/\log r})
```

对大 $`r`$ 一致；$`\tfrac12 q(r)\le |q(re^{i\eta})|\le 2q(r)`$，辐角在 $`[-\eta/8,0]`$。在 $`\eta=\omega`$ 处用 $`V`$ 的预算。在 $`\eta=2\tau`$ 处修正项的相位至少是 $`\pi/2+\tau/4`$、至多 $`\pi/2+\tau/2`$，故能扣去常数乘 $`\sqrt r`$，且 $`A\cos\tau=\sqrt{2\rho}<A`$。剩余有界半径只涉及连续函数 $`H`$、权 $`W`$ 或已有界的 $`Q`$。

**未知边界常数。** 不在 $`\eta=0`$ 处预设 $`R`$ 有界。令

```math
 L_R=\max\left(0,\ \sup_{\delta=\pm1,\ r>0}
       \left\{\log|R(re^{i\delta\gamma})|-H(r,0)\right\}\right).
```

它对每个固定多项式有限，因为 $`H(r,0)`$ 在无穷远快于任意固定倍数的 $`\log r`$，原点处连续。要点是扇形内有

```math
 \log|R(re^{i\delta(\gamma+\eta)})|
 \le H(r,\eta)+C_3+(1-\eta/\omega)L_R,\qquad \delta=\pm1.          \tag{7}
```

在上扇形对全纯函数

```math
 R(e^{i\gamma}w)
 \exp\!\left[-F(w)-L_R-\frac{i L_R}{\omega}\log w\right]
```

用最大模原理。额外因子的模正是 $`e^{-(1-\eta/\omega)L_R}`$；两条直边的界分别为 1 和 $`C_V`$。远弧对每个固定多项式一致趋零，因 $`H(r,\eta)/S(r)`$ 有正下界。小圆弧也不用共同的圆盘界：只需对每个固定 $`R`$ 令半径趋零，模的上极限至多 $`|R(0)|\le1`$，最后一不等式来自 $`V`$ 和 $`W(0)=1`$。因此 $`C_3`$ 独立于次数与 $`R`$。再对 $`\overline{R(\bar z)}`$ 用同一论证，即得下扇形。

**回传并吸收。** 在 (7) 取 $`\eta=2\tau`$，令 $`\lambda=1-2\tau/\omega\in(0,1)`$。由于 $`\gamma+\omega=\pi/2`$，

```math
 (-\delta i)re^{i\delta\gamma}=re^{-i\delta\omega}.
```

这正是另一侧的目标射线。对 (4) 取相应的符号，用 (6)(7)，得到

```math
 \begin{aligned}
 |R(re^{i\delta\gamma})|
 &\le e^{H(r,2\tau)+C_3+\lambda L_R}+2C_Qe^{H(r,0)}\\
 &\le C_4 e^{H(r,0)+\lambda L_R}.
 \end{aligned}
```

取 $`C_4\ge1`$，于是 $`L_R\le\log C_4+\lambda L_R`$，从而 $`L_R\le\log C_4/(1-\lambda)`$，不再依赖 $`R`$。回代 (7) 得

```math
 |P_j(re^{\pm i(\theta+\tau)})|
 \le C\exp\{\sqrt{2\rho}\,S(r)-\kappa\sqrt r\},\qquad j=0,1.        \tag{8}
```

这个常数不要求在 $`\rho\uparrow1`$ 时一致。

## 4　由射线估计恢复精确锁位

在 $`k\equiv j\bmod 2`$ 的链上，令 $`B_j=(1-i)e^{-ij\theta}/2`$，有

```math
 s_k=B_je^{ik\theta}+\overline{B_j}e^{-ik\theta}.
```

确实取 $`k=2m+j`$，右边是 $`\operatorname{Re}((1-i)i^m)`$。所以 (3) 中每条链只需控制两个泛函

```math
 \sum_{n\ge1}\frac{e^{\pm i\tau}}{n!}
       \int_0^\infty e^{-u e^{\pm i\tau}}
          P_j(nu e^{\pm i(\theta+\tau)})\,du .
```

这是先将 $`k!`$ 写成积分再将积分射线分别转过 $`\pm\tau`$；对多项式逐项成立。由 (8) 其绝对值的积分按

```math
 \exp\{-\rho u+\sqrt{2\rho}\,S(nu)-\kappa\sqrt{nu}\}
```

估计。照[指数精度 §4](exponential_tolerance.md)，在 $`u\ge Kn\log n`$ 上取 $`K`$ 足够大，大 $`n`$ 时指数至多 $`-\rho u/2`$；其余段对 $`\sqrt u`$ 配方，所得最大指数不超过 $`n\log n-c n\sqrt{\log n}`$。除以 $`n!`$ 后总和有限，常数与多项式无关。这给出 (3)。

最后令 $`\lambda_k=k!M_k\epsilon_k/(k+1)^2`$，将 $`\mathcal L`$ 视为

```math
 P\longmapsto\big((\lambda_k p_k)_{k\in\mathcal B},\ W(t)P(it)\big)
 \quad\text{在}\quad
 \ell^1(\mathcal B)\oplus_\infty C_0(\mathbb R,\mathbb C)
```

的像空间上的有界泛函。用复 Hahn–Banach 延拓，得有界串 $`(z_k)_{k\in\mathcal B}`$ 和有界泛函 $`\Lambda`$，满足

```math
 \mathcal L(P)=\sum_{k\in\mathcal B}z_k\lambda_k p_k+\Lambda(W(t)P(it)).
```

取 $`f(x)=\operatorname{Re}\Lambda(W(t)e^{itx})`$。因每个 $`0<\sigma'<\sigma`$ 都有 $`W\le C_{\sigma'} e^{-\sigma'S}`$，可在一致范数下逐阶求导。代入单项式，

```math
 \frac{f^{(k)}(0)}{k!M_k}=
 \begin{cases}
 s_k,& k\in\mathcal A,\\
 s_k-\operatorname{Re}(z_k)\epsilon_k/(k+1)^2,&k\in\mathcal B .
 \end{cases}
```

注意：第一分量根本没有锁定位的坐标，所以那里没有一丝误差。未锁位的误差最终达标，有限个要改回的初项加多项式即可。按[端点矩估计](endpoint_jets.md)并令 $`\sigma'\uparrow\sigma`$，同一个 $`f`$ 的全实轴增长率至多 $`2/\sigma^2=D_*`$；有限多项式改动后任一固定紧区间上仍有此界。[离点解析引理](analytic_smoothing.md)还可保住导数和增长率使其在零点外实解析。上下界合并，证毕。

**可换的锁法。** 每条奇偶链也可改锁另一个模 4 余类。只需在 (4) 中将相位因子的指数 $`-j`$ 换为该链所锁余类的相反数；其余证明不变。因而每模 4 周期锁一个偶类、一个奇类的四种选择，对本串给出同一答案。这里没把锁满一整条奇偶链的情形包含进去。
