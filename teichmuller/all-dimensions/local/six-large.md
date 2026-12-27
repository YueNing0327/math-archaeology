# 六维大相对价：把正向补差分给两种列差

在 $`7.91633\le p\le7.916331,\ z\ge2.78`$ 证明全平片预算。置
```math
 c=\log 2,\quad d=.157,\quad A_0=2c/d,\quad \rho=1/A_0,\quad
 M=1.0472,\quad F=1+M,\quad\alpha=.65,\quad A=11.70 .
```
令 $`A_M`$ 在负侧为零，正侧取 $`e^x-1-x`$ 至 $`\log F`$ 后沿切线延伸。用[六维法向价](six-normal.md)的 $`B`$，这里只需其一阶连续、凸、非减、在负侧取零，
$`0\le B'\le M,\ B(t)\le M(t-1+e^{-t})`$ 对 $`t\ge0`$ 成立。置 $`P(x)=A_M(x)-B(-x),\ \Psi(x)=1+x+P(x)`$。由[端点加强式](ten.md)末段，
```math
 [(A_0+2)^p+A_0^p-1]/A^p>.6501388>\alpha .
```
因此坏行第二层可以实际分得 $`\alpha w(Av)+(1-\alpha)w(0)`$，其中 $`v=\delta(I)/(2c)`$，$`I`$ 为原纵线。$`\alpha,A`$ 均不按平片改变。

## 1. 第一层的两处余量

沿用 [budget.md](budget.md) 的归一化与积分。非空纵线底长为 1，纵线长 $`l`$，$`0\le v\le l/2`$，坏线占比 $`b=|\{v\gt0\}|`$，第一层高 $`f=l-v`$。原图与第一层分别为 $`H,H_1`$，$`\mathcal C`$ 是在图内积分 $`\Psi(\log(L_j/L_i))`$，$`i,j`$ 分别为纵、横。写 $`V_2=\int v`$。由[换尺度公式](seven-next-scale.md)及[精细核](six-height.md)，对每片每个 $`z`$，只须找到尺度 $`\eta\in(0,\infty]`$，使
```math
 \boxed{1-\mathcal C(H)-h[1-\mathcal C(H_1)]
        +Db^2-\mathcal T+sV_2\ge0.}\qquad (1)
```
其中
```math
 \gamma=1-1/p,\quad\tau=z^{-p},\quad X=(1+\tau)^\gamma,\quad
 h=(X/z-\tau)/\gamma,\qquad T=\alpha A X/z .
```
有限尺度置 $`x=(\eta A/z)^p,\ \xi_{\mathrm{ker}}=1/x`$，
```math
 \begin{aligned}
 Y&=X/(1+x)^\gamma,\quad D=(1-\alpha)X+\alpha Y,\quad s=\alpha xY/\eta-\tau,\\
 h_2&=T[1-(1+1/x)^{-\gamma}]/\gamma,\qquad
 \mathcal T=T T_{K_{\xi_{\mathrm{ker}}}}\le h_2T_2 .
 \end{aligned}
```
无穷尺度则为 $`D=(1-\alpha)X,\ s=T-\tau,\ \mathcal T=0`$。若 $`b=0`$，(1) 化为 $`(1-h)[1-\mathcal C(H_1)]\ge0`$。下文令 $`b\gt0`$。所用尺度均满足 $`0\lt D\le1`$：有限尺度有 $`\eta A\gt3`$，故由凹性
```math
 D\le [1+\tau-\alpha x(1+\tau)/(1+x)]^\gamma\le1
```
（因 $`\tau+(\eta A)^{-p}\lt\alpha`$），无穷尺度直接代入。还将逐段核验 $`s\gt0`$。

**只给横向乘 $`F`$。** 令 $`\psi(t)=1-t+t\log t,\ \widetilde\psi(t)=\psi(t)-tA_M(-\log t)`$，后者在 $`t\lt1/F`$ 为 $`\psi(Ft)`$，在 $`[1/F,1]`$ 为零，在 $`t\gt1`$ 为 $`\psi(t)`$。记 $`\mathcal H^*=-\int_H\log L_j`$，第一层相应为 $`\mathcal H_1^*`$。在 $`\Psi(-\log f+\log L_j^{H_1})`$ 中单独拿出第二项用 Lipschitz 界，得
```math
 1-\mathcal C(H_1)\le \int[\widetilde\psi(f)+fB(\log f)]+F\mathcal H_1^* .
```
$`fB(\log f)`$ 凸，光滑段的二阶导数是 $`(B'+B'')/f`$；在 $`f\le1`$ 时为零，$`f\gt1`$ 时至多 $`M\psi(f)`$。由[两层熵比较式 (6)–(8)](../../limit-closure/alternate.md)，有 $`\mathcal H_1^*\le(1+\rho)\mathcal H^*`$：原证明中两类差集的系数仍是 $`1/2,\rho`$，不要求 $`d=1/6`$。

**原图中没有花掉的正向补差。** 设一列在好、坏行里各占比例 $`g,u`$，实际列长 $`\beta=(1-b)g+bu`$，$`b=1`$ 时取 $`g=0`$。在坏行写 $`\xi=-\log l+2cv/l`$。取两种非负参数
```math
 (m_d,m_g)=(m,m),\quad 0\le m\le.32;\qquad
 \text{或}\qquad (m_d,m_g)=(0,m_g),\quad 0\le m_g\le.115 .
```
记 $`A^+(t)=(1-b)\max(A_M(t),m_g)+b\max(A_M(t),m_d)`$。它仍非减且凸。则坏行每个占据点上有
```math
 P(\xi+\log L_j)\le A^+(\xi)
 -(1-b)m_g(1-g)-b m_d(1-u).\qquad (2)
```

证明：令 $`R=A_M(\xi)`$。因 $`L_j\le\beta`$，首先有
```math
 P(\xi+\log L_j)\le R-\min(R,.32)(1-\beta).
```
若 $`\xi\le\log F`$，函数 $`y\mapsto A_M(\xi+\log y)`$ 在 $`[0,1]`$ 上凸，零端取零，故在 $`\beta`$ 处不超过 $`\beta R`$。若 $`\xi\ge\log F`$，由 $`A_M`$ 凸，$`A_M(\xi)-A_M(\xi+\log\beta)`$ 不小于在 $`\xi=\log F`$ 时的差，而 $`A_M(\log F)=M-\log F\gt.32`$。把 $`1-\beta`$ 拆成 $`(1-b)(1-g)+b(1-u)`$，在两部分分别用 $`\min(R,m_g),\min(R,m_d)`$。对 $`y\in[0,1]`$ 有 $`R-\min(R,m)(1-y)\le\max(R,m)-m(1-y)`$，从而得到 (2)。好行只用原来的 $`P\le A_M`$ 和 $`L_j\le1`$。

## 2. 同一笔补差如何在联合熵里用掉

取
```math
 a=1-h,\quad U=1+a,\quad a_0=1-Fh,\qquad 0<L\le 1-(1+\rho)Fh.
```
以下同时验 $`a_0\gt0`$。写 $`H_0(u)=-u\log u`$，$`J_0(u)=u(1-u)`$。根据[双熵表](six-height-dual.md)，有限尺度每行表给出一条同时有效的界
```math
 \mathcal T\le b\,W\int [(C-Qm)H_0(u)+mJ_0(u)]\,dx,\qquad 0\le m\le.30 .
```
这里的 $`m`$ 是高度核的插值参数，与 $`m_d`$ 不同。因只归一坏行测度而不改高度轴，系数为一个 $`b`$。使用下列放宽后的有理数，逐行只须对照原表 $`m=0,.30`$ 的两端。

| $`W`$ | $`\xi_{\mathrm{ker}}`$ 的上界 | $`C`$ | $`Q`$ |
|---|---:|---:|---:|
| $`T`$ | 不限 | .623 | .69 |
| $`T`$ | 2 | .509 | .55 |
| $`T`$ | 2.5 | .535 | .57 |
| $`T`$ | 3 | .554 | .58 |
| $`T`$ | 3.5 | .570 | .58 |
| $`T`$ | 4 | .580 | .59 |
| $`T`$ | 5 | .595 | .61 |
| $`h_2`$ | 不限 | .974 | .40 |

固定 $`b\in[l_0,r_0]\subset[0,1]`$，$`b=0`$ 只作极限。将 (2) 积分，除原熵外，坏行两组差额是
```math
 b\int[(1-b)m_g(1-g)u+b m_d J_0(u)]\,dx .
```
取 $`Wm=\min(.30W,l_0 m_d)`$，方差项可付清。令
```math
 0<N\le L-CW+Q\min(.30W,l_0m_d).
```
可任选一条适用的表项，因它们约束的是同一个损失。无穷尺度直接取 $`N=L`$。

取 $`K=L`$，或当 $`l_0\gt0`$ 时取 $`K`$ 至多为 $`L+m_g(1-l_0)/(-\log l_0)`$ 且不小于 $`L`$。于是
$`-K\log b\le -L\log b+m_g(1-b)`$。设
```math
 P_0=\min\{L(1-b),N\},\qquad J=\min\{-2K\log b,P_0/\rho\}.
```
逐列有
```math
 L H_0(\beta)+(1-b)m_g b(1-g)u
 \ge b[(1-g)uJ/2+g(1-u)P_0+(L-N)H_0(u)] .
```
仍按[七维联合熵式 (2)](seven-next.md)验 $`g=0,1`$。$`g=0`$ 用刚得的 $`K`$ 界，$`g=1`$ 用
$`G(1-b+bu)\ge1-b+bG(u)`$，其中 $`G(x)=H_0(x)/(1-x)`$，$`G(1)=1`$。这里 $`L-N`$ 支付剩余的坏行高度核熵项。

最后，设好行长度为 $`y`$。若 $`b\lt1`$，独立从好行、坏行抽取一对，坏行、好行独占段的长度分别记为 $`R,S`$。由 $`v\le R/2+\rho S,\ R-S=l-y`$，每对都满足
```math
 JR/2+P_0 S\ge Jv+E_0(y-l+2v),\qquad
 0\le E_0\le(P_0-\rho J)/(1+2\rho).
```
写 $`E_0=e(1-b)`$。和七维一样，将各列积分后，好行每行至少多出 $`be y`$，坏行每行多出 $`Jv-E_0(l-2v)`$。$`b=1`$ 时直接取 $`P_0=J=E_0=0`$，没有好行。

## 3. 从列差回到两根行的端点

取 $`a_0\gt0,\ 0\le e\le Fa`$。对好行，由第一层实价估计，每行贡献至少
```math
 a\widetilde\psi(y)-hy B(\log y)+be y
 \ge a[1-\exp(-be/(Fa))].
```
在 $`y\le1`$ 用 $`B=0`$ 直接求极小，在 $`y\gt1`$ 用 $`a-hM=a_0\gt0`$。均摊到每根坏行后，可以取回 $`(1-b)g_0`$，其中
```math
 0\le g_0\le\frac{a}{b}[1-\exp(-be/(Fa))],\qquad g_0\le1/2 .
```
这是一个下界的选择，允许向下舍入。将 $`Db^2`$ 也均摊后，按 [budget.md §3](budget.md) 展开，使用 (2) 和 §2 的结果，坏行只须
```math
 \begin{aligned}
 Db+(1-b)g_0+\psi(l)-lA^+(\xi)
 &-h[\widetilde\psi(f)+fB(\log f)]\\
 &+(s+J-2c)v-E_0(l-2v)\ge0 .
 \end{aligned}\qquad (3)
```
固定 $`l`$，所有非仿射项都凹，只验 $`v=0,l/2`$。

**第一端。** 令 $`\bar m=(1-b)m_g+b m_d`$，则 $`A^+\le A_M+\bar m`$。在 $`v=0`$ 时，(3) 左侧至少为
$`Db+a_0\widetilde\psi(l)-(\bar m+E_0)l`$。在 $`l\ge1`$ 取得最小，故只须
```math
 \bar m+E_0\le a_0\log(1+Db/a_0).\qquad (4)
```

**删半端。** 记 $`t=l/2=v=f,\ Y_b=a+Db+(1-b)g_0`$，$`\Delta=U-Y_b`$，则 $`0\le\Delta`$ 且 $`\Delta\ge(1-b)/2`$。式 (3) 化为
```math
 -\Delta+U\widetilde\psi(t)+(s+J)t
 -2t[A^+(-\log t)-A_M(-\log t)]-htB(\log t)\ge0 .\qquad (5)
```
充分判据是
```math
 \boxed{s+J\ge FU\log(U/Y_b),\qquad
        s+J\ge 2m_d+U\log(U/Y_b).}\qquad (6)
```
后一式在 $`m_d=0`$ 时自动满足。下面逐项说明为什么没有漏付 (2) 的代价。

* 若方括号为零，对 $`t\le1`$ 用 $`\widetilde\psi`$ 的显式公式和第一式，最小值为 $`Y_b-U\exp[-(s+J)/(FU)]`$。对 $`t\gt1`$，有 $`U\widetilde\psi(t)-htB(\log t)\ge(2-Fh)\psi(t)\ge0`$，且 $`s+J\ge F\Delta`$。
* 若 $`m_g=m_d=m`$ 且方括号为正，则它等于 $`m-A_M(-\log t)`$。将 $`\widetilde\psi(t)`$ 展开，因 $`2-U=h\ge0`$，在 $`t\le1`$ 只须 $`-\Delta+U\psi(t)+(s+J-2m)t\ge0`$，由第二式即得。对 $`t\gt1`$ 再用 $`s+J-2m\ge\Delta`$ 即可。
* 若 $`m_d=0,\ m_g\le.115`$，方括号不超过 $`.115(1-b)`$，且仅在 $`t\gt.64`$ 才可能正，因为 $`A_M(\log(25/16))\gt.115`$。有 $`F-25/16\gt.46`$，所以
  ```math
    s+J\ge F\Delta\ge(25/16)\Delta+.23(1-b).
  ```
  代入 (5)，利用 $`U\widetilde\psi(t)-htB(\log t)\ge0`$ 即得。

## 4. 全部 $`b,z`$ 的有理区间验证

### 4.1 有限段 $`2.78\le z\le20`$

固定闭盒 $`b\in[l_0,r_0],\ z\in[z_l,z_r]`$。每盒覆盖页首整个指数段。用 $`a,a_0,D,L,s`$ 正下界，$`U=1+a`$ 同换；以该 $`L`$ 再计算 $`N`$ 下界。$`s`$ 中的 $`x/(1+x)^\gamma`$ 随 $`x`$ 增加，故可代入 $`x`$ 左端。前述替换的方向来自：

* $`y\log(1+x/y)`$ 对 $`y\gt0`$ 非减，故可以小的 $`a_0,D`$ 验 (4)。
* 固定 $`q_0\ge0`$ 时，$`(1+a)\log[(1+a)/(a+q_0)]`$ 对 $`a`$ 非增，因为导数是 $`\log y+1-y\le0`$，$`y=(1+a)/(a+q_0)`$。故 (6) 的两支均可以小的 $`a,D,g_0`$ 检查。

若 $`l_0=0`$，取 $`m_d=m_g=e=0,\ K=L`$。否则取 $`K=L+m_g(1-l_0)/(-\log l_0)`$ 的下界。在 (4) 左侧把 $`b`$ 换成 $`l_0`$ 只会增大它，因为两种参数都满足 $`m_d\le m_g`$；右侧只会减小。若 $`e=0`$ 可通过此式，可增大 $`e`$ 至不超过以下三数：
```math
 Fa,\qquad
 \frac{a_0\log(1+D l_0/a_0)-(1-l_0)m_g-l_0 m_d}{1-l_0},\qquad
 \frac{\min(L,N/(1-l_0))+2\rho K\log(l_0)/(1-l_0)}{1+2\rho}.
```
须三数皆正才取正的 $`e`$。末项保证 $`P_0\ge-2\rho K\log b+(1+2\rho)e(1-b)`$，因 $`(-\log b)/(1-b)`$ 非增。此时 $`J=-2K\log b`$，并可取
```math
 g_0=\frac eF(1-t/2+t^2/6-t^3/24),\qquad t=r_0e/(aF)
```
的向下舍入值。这里 $`(1-e^{-t})/t`$ 非增，四项式由指数的 Taylor 余项给出；$`t\le1`$。$`e=0`$ 时仍按 $`J`$ 的完整定义。

对 $`W=FU,U`$ 分别求
```math
 \max_{l_0\le b\le r_0}\left[W\log\frac U{a+g_0+(D-g_0)b}-J\right].
```
$`e=0`$ 时，$`J`$ 的常数支取左端，仿射支由凸性验两端。两种情形的对数支导数符号都由 $`2K(a+g_0)-(W-2K)(D-g_0)b`$ 决定，故只须一个端点或区间内的驻点。这里 $`b=0`$ 在对数支按极限处理。

[证书](verify_six_large.py) 的浮点运算只负责猜测盒上的尺度和 $`m_d,m_g`$。每次通过都由独立的有理区间运算重验全部条件，不以浮点结果决定是否通过或跳过任何子域。按脚本中的 30 个 $`b`$ 闭区间分别二分 $`z`$。默认共 1,964 盒，(6) 最小认证余量 $`\ge5.49171\cdot10^{-7}`$；加密两次 7,856 盒，余量 $`\ge6.706068\cdot10^{-6}`$。这是本次实跑的统计；不同提议次序可有不同盒数。

### 4.2 无穷段 $`z\ge20`$

取 $`\eta=.48`$，$`3\lt\eta A\lt6`$，$`x\lt.001,\ \tau\lt10^{-6}`$，$`.87\lt\gamma\lt.875`$。故 $`1\le X\lt1.001,\ .998\lt Y\le1,\ .998\lt D\le1`$。用 $`h\le1.001/(20\cdot.87)`$，有
```math
 a>.94,\quad a_0>.87,\quad
 L=.865,\qquad N=.62
```
可用。此处仅取全尺度的 $`C=.623`$，由 $`L-.623 T\gt.62`$ 得到 $`N`$。

* $`0\lt b\le1/2`$：取 $`m_d=m_g=e=0,\ K=L`$。有 $`FU\log(U/a)\lt8N`$，$`FU\log[U/(a+D/2)]\lt4L`$，足以支付常数和仿射罚项两支。对数支由 $`2L(a+D/2)\gt FUD/2`$ 知递增，右端 $`FU\log[U/(a+D/2)]\lt2L\log2`$。
* $`1/2\le b\le1`$：取 $`m_d=0,\ m_g=.10,\ K=.936,\ e=.38,\ g_0=.166`$。因 $`(K-L)2\log2\lt.10,\ \min(L,2N)-4\rho K\log2\gt(1+2\rho)e`$，且 $`a_0\log(1+D/(2a_0))\gt(e+.10)/2`$，故可用。此处 $`g_0`$ 由更简单的 $`e/F\,(1-e/(2Fa))`$ 向下取。对数支由 $`2K(a+D)\gt FU(D-g_0)`$ 知递增。

只剩 $`b=1`$，置 $`k=1-D`$，则 $`s\gt.999\alpha xY/\eta`$，$`k\le\alpha\gamma xY`$，且 $`k/U\lt.01`$。由 $`F\eta\gamma\lt.999\cdot.99`$，用 $`-\log(1-k/U)\le k/(U-k)`$ 即得 (6)。尾部数值界亦由同一脚本用有理运算检查。

至此 (1) 对全部所述参数及平片成立。复算时须连同[双熵界](six-height-dual.md)与[精细核](six-height.md)的证书一并核对：

~~~sh
python -B verify_six_height.py --refine 2
python -B verify_six_height_dual.py --refine 2
python -B verify_six_large.py --refine 2
~~~
