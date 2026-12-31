# 第二临界点右侧的真解：移动全部接触点，再锁住最后一个自由量

**直接看原问题：** [κ 的含义、固定目标判据和已知结构](Guide.md)。下文单独研究更早的一段临界分支。

[第十一辑主文](../../11/kappa/README.md)给出实解析的四方程分支。它的全部幂次展开都正确，却不是真值。[指数层](../../11/kappa/Gap.md)说明修补极点可以保住每一枚格点的值，但没有保住相切。本篇把**值与斜率一起修复**。修复后还要移动插值核，否则对偶证书不再精确。

结果是一个有收敛保证的局部方程组：解它就得到全局最小值和唯一最优势，不需再对任何竞争势做优化。它是一个有界序列空间上的方程组，不是把原来的四个标量方程直接当成答案。第 9 节给出全部取等行，第 10 节刻画最后一个自由方向偏离最优时的精确二次代价。

## 1. 结论与输入

仍是连续归一化、没有额外同熵条件的问题。给定 $`a>0`$，求最小的 $`L`$，使 $`Q(0)=0`$，$`Q(\zeta^2)`$ 为实偶整函数，满足

```math
 |Q(\zeta^2)|\le C(1+|\zeta|^2)e^{2a|\Im\zeta|},\qquad
 \operatorname{clip}(u-v,-1,1)\le L(u+v+1)+Q(u)-Q(v)
 \quad(u,v\ge0).
```

记最小值为 $`\lambda(a)`$。设 $`a=a_*+t,\ a_*=a_2,\ \sigma=2a`$，下文只取充分小的 $`t>0`$。用第十一辑的四方程解 $`\ell,k,r,y`$，令

```math
 X=1+y,\qquad w=k^2+(1/\ell-1)/2,\qquad
 \xi=w-r^{-2},\qquad p=e^{-\sigma/r}.
```

其中 $`r=t+O(t^2)`$。字母 $`p`$ 不是代价。主结论如下：

1. **精确表征。** 第 3 节的方程 (7) 在给定小球内有唯一解。其 $`L=\ell+\delta`$ 恰为 $`\lambda(a)`$，其 $`Q`$ 是全局唯一的归一化最优势。第 5、6 节分别证明可行性与全局唯一性。局部方程的唯一性本身不足以推出这两点。
2. **正则性。** 真值在小的开右邻域内实解析。把它从右边延至 $`t=0`$，它与 $`\ell(t)`$ 有相同的全部单侧导数，且在端点的右邻域恰为 Gevrey 2 阶，不能降低阶数。这不是跨越临界点的双侧光滑性。
3. **整个第一指数层。** 定义 $`A(t)`$ 为固定 $`a,r,y`$、通过 $`P(0)=0`$ 消去 $`k`$ 后，未修补相邻余量 $`S(y)`$ 关于 $`\ell`$ 的偏导。记 $`V`$ 为第十一辑的公共核值，定义
   ```math
   B(t)=\frac{16\ell V}{A(t)}
   \left(\frac{1-rk}{1+rk}\right)^2
   \frac1{(1-wr^2)(1+(X-w)r^2)(1+(y-w)r^2)} .
   ```
   则 $`B(t)`$ 在零点实解析，$`B(0)=16\ell_*V_*/Z_*>0`$，且
   ```math
   \boxed{\quad \lambda(a_*+t)=\ell(t)-B(t)r^3p^2
                   +O(r^{-10}p^4).\quad} \tag{1}
   ```
   这里保留了第一指数层中全部代数阶的变化，余项已到下一个指数尺度。幂次 $`-10`$ 只为留足余量。

### 使用的上辑事实

为区别修补前后的核，本篇把第十一辑的 $`K`$ 写成 $`K^0`$，把其 $`\widetilde K`$ 写成 $`K`$。取 $`z^2=u-w`$，记

```math
 \begin{aligned}
 E(z)&=(z-ik)^2 e^{i\sigma z}\frac{1-irz}{1+irz},\\
 P(u)&=\frac{3+\ell}{2}+\ell\,\frac{E(z)+E(-z)}2,\\
 K^0(u)&=-u\,\frac{E(z)-E(-z)}{2iz(1+r^2z^2)},\\
 S(v)&=2\ell(1+v)+P(1+v)-P(v)-1 .
 \end{aligned}
```

四个等式是 $`P(0)=S(y)=S'(y)=0`$ 和 $`K^0(X)=K^0(y)=V`$。由[上辑主文第 2、3 节](../../11/kappa/README.md)，$`V_*>0,\ S_*''(y_*)>0,\ A(0)=Z_*>0`$。其中 $`A`$ 的定义只涉及有限点的解析方程。

取上辑两枚负根 $`\nu_\pm`$，置

```math
 \Pi(u)=(u-\nu_+)(u-\nu_-),\quad
 R(u)=\frac{(u-\xi)^2}{\Pi(u)},\quad K=K^0R,\quad
 \gamma=-\frac{\ell r\Pi(\xi)}{\xi},\quad
 C(u)=\gamma\,\frac{K(u)}{u-\xi},\qquad \bar P=P+C .
```

依[上辑指数层第 1、3 节](../../11/kappa/Gap.md)，对充分小的正实 $`t`$，$`K,\bar P`$ 均为上述型和增长阶的归一化整函数。$`K`$ 的全部零点是 0 和简单物理格点 $`x_j`$，$`j\ge0`$。有 $`x_0>X,\ x_1-x_0>1`$，余量在临界极限均严格。$`x_0`$ 在 $`w`$ 左侧；对 $`j\ge1`$，

```math
 x_j=w+z_j^2,\qquad
 \vartheta(z_j)=j\pi,\quad
 \vartheta(z)=\sigma z-2\arctan(k/z)-2\arctan(rz).
```

令 $`\epsilon_j=(-1)^j`$，$`\beta_j=1`$（偶）或 $`2`$（奇），写出两条带边

```math
 B_j^L(u)=\beta_j+L\big(\mathbf1_{j\ {\rm 偶}}+\epsilon_j u\big).
```

偶为上边，奇为下边。旧节点满足

```math
 P(x_j)=\bar P(x_j)=B_j^\ell(x_j),\qquad
 P'(x_j)=\epsilon_j\ell,\qquad
 \operatorname{sgn}P''(x_j)=\operatorname{sgn}K'(x_j)=-\epsilon_j . \tag{2}
```

**最后一个斜率等式是给 $`P`$ 的，不是给 $`\bar P`$ 的。** 这正是必须重做接触的原因。

## 2. 有界值插值和移动核

对有界序列 $`d=(d_j)`$，定义

```math
 (\mathcal I d)(u)=K(u)\sum_{j\ge0}
              \frac{d_j}{K'(x_j)(u-x_j)} . \tag{3}
```

对小的有界位移 $`\tau=(\tau_j)`$，定义

```math
 K_\tau(u)=K(u)\prod_{j\ge0}\left(1+\frac{\tau_j}{x_j-u}\right),
 \qquad \widehat x_j=x_j+\tau_j. \tag{4}
```

两式在节点处取可去值。$`\mathcal I d`$ 在 $`x_j`$ 的值是 $`d_j`$，在 0 为零。对充分小的正实 $`t`$，$`K_\tau`$ 的零点是 0 和 $`\widehat x_j`$，均简单。两个算子分别用于**原格上的函数修正**和**新格上的对偶证明**，不应把它们混用。

### 一致估计

下列估计可同时用于实 $`t>0`$ 和充分窄的小复扇形

```math
 0<|t|<t_0,\qquad |\arg t|<\omega,\quad 0<\omega<\pi/4 .
```

扇形只用于正则性；复参数下只延拓指定的节点、局部函数值和估计，不要求对其他复零点作断言。第 5、6 节均回到实轴。记

```math
 M_j=\frac{(1+j)^2}{1+|r|^2(1+j)^2}.
```

有一致的 $`\rho>0`$，使旧节点的 $`4\rho`$ 圆盘互不相交，且

```math
 \begin{gathered}
 |x_j|\asymp(1+j)^2,\qquad
 |x_i-x_j|\gg |i-j|(1+i+j),\\
 |K'(x_j)|\asymp M_j,\qquad |P''(x_j)|\asymp1,\qquad
 |\gamma|\ll |p|^2/|r|,\qquad
 E_0:=K(X)-K(y)=O(|p|^2/|r|). \tag{5}
 \end{gathered}
```

在 $`|u-x_j|\le 2\rho`$ 上，以下上界连同固定阶导数成立：

```math
 |P-B_j^\ell|\ll1,\quad |K|\ll M_j,\quad
 |\mathcal I d|\ll M_j\|d\|_\infty,\quad |C|\ll|\gamma| . \tag{6}
```

在 $`0,y,X`$ 的固定小邻域，$`P,K`$ 有界，$`\mathcal I d=O(\|d\|_\infty)`$，$`C=O(|r|^2|\gamma|)`$。在 $`y,X`$ 的邻域，(4) 关于 $`\tau`$ 在固定小球上解析且有界。

**核对这些一致界。** 四方程分支在零点解析，$`\Re(\sigma/r)\gg1/|t|`$。上辑的负根方程

```math
 \rho_\pm=\pm p\frac{(1+\rho_\pm-rk)(2+\rho_\pm)}
                        {1+\rho_\pm+rk}\,e^{-\sigma\rho_\pm/r},
 \qquad \nu_\pm=w-r^{-2}(1+\rho_\pm)^2
```

在 $`|\rho_\pm|\le3|p|`$ 上仍为收缩，导数为 $`O(|p|/|r|)`$。于是 $`\rho_\pm=\pm 2(1-rk)p/(1+rk)+O(|p|^2/|r|)`$。在固定紧集和节点圆盘内 $`|u-\xi|\gg (1+j)^2+|r|^{-2}`$（紧集只需后项），故按两根之和与积展开，$`R=1+O(|p|^2/|r|)`$。这给出 $`\gamma,E_0`$ 的界。

说明节点估计不依赖于把大编号当成固定数。令 $`v=\sigma z`$，大编号的方程为

```math
 v=j\pi+2\arctan(\sigma k/v)+2\arctan(rv/\sigma).
```

在 $`|v-j\pi|\le C_0`$ 的固定圆盘上，右端修正有界，导数 $`O(1/j)`$：第一项用零点附近的分支，第二项用正半轴所在的窄扇形，其中 $`|1+\zeta^2|\gg1+|\zeta|^2`$。先取 $`C_0`$ 大，再取起始编号大，即得一致解析的收缩解。比较两解时，沿连接它们的线段应用同一导数界，得 $`|v_i-v_j|\asymp |i-j|`$，且 $`|v_i+v_j|\asymp i+j`$。有限个低编号用简单根延拓。这也给出上面用到的 $`|u-\xi|`$ 下界，因为大编号的 $`z_j^2`$ 与 $`r^{-2}`$ 在同一开角小于 $`\pi`$ 的锥内。

在大编号的固定 $`u`$ 圆盘中，$`\vartheta(z)-j\pi=O(1/j)`$，$`\vartheta'(z_j)`$ 一致远离零。使用

```math
 P(u)=\frac{3+\ell}{2}+\ell(z^2+k^2)\cos\vartheta(z),
 \qquad
 K(u)=-\frac{u(z^2+k^2)R(u)}{z(1+r^2z^2)}\sin\vartheta(z)
```

即得 (5)、(6) 中关于 $`P,K,C`$ 的断言；例如 $`P''(x_j)=-\epsilon_j\ell(z_j^2+k^2)\vartheta'(z_j)^2/(4z_j^2)`$。首格用上辑的简单双曲根平方公式。由间距下界，$`\sum_{i\ne j}|x_i-x_j|^{-1}`$ 一致有界；(3) 提出本格项后直接得到 (6)，固定阶导数用稍大圆盘的 Cauchy 估计。(3)、(4) 在避开节点的紧集上正规收敛。

对固定的实 $`t>0`$，$`\mathcal I d`$ 具有规定的整势增长界。确实，在所有节点圆盘外，取距 $`u`$ 最近的一枚节点，其余距离至少为相应节点间距的一半，故 (3) 中的和一致有界。在盘内用 (6)。这也说明加入 $`\mathcal I d`$ 不会偷偷增加型。

## 3. 真解方程：三条标量方程和两列有界方程

取未知量

```math
 v=(\delta,h,\eta,d,\tau)\in
 \mathbb C^3\times\ell^\infty\times\ell^\infty ,
```

用各分量最大范数。置

```math
 L=\ell+\delta,\quad Y=y+\eta,\quad
 Q=(1+\delta/\ell)\bar P+hK+\mathcal I d,\qquad
 S_Q(b)=2L(1+b)+Q(1+b)-Q(b)-1 .
```

所求小解由以下方程定义：

```math
 \boxed{
 \begin{aligned}
 Q(\widehat x_j)-B_j^L(\widehat x_j)&=0 &(j\ge0),\\
 Q'(\widehat x_j)-\epsilon_j L&=0 &(j\ge0),\\
 S_Q(Y)=S_Q'(Y)&=0,\\
 K_\tau(1+Y)-K_\tau(Y)&=0 .
 \end{aligned}} \tag{7}
```

第一行的增长问题由缩放消除：

```math
 (1+\delta/\ell)P-B_j^L
 =(1+\delta/\ell)(P-B_j^\ell)+\beta_j\delta/\ell .
```

因此改变代价只留下**有界**的节点数据。最后一式不是又加了一条接触。它使插值公式的一个自由量在比较两势时精确抵消。

## 4. 为什么方程确有小解

令 $`\mathcal F(v)`$ 为 (7) 左边的余量向量。为求预条件算子，先把 $`\bar P`$ 换回 $`P`$，其余不动，取在 $`v=0`$ 的导数，记为 $`\mathcal L`$。这一步只在各小圆盘中使用亚纯势，不声称它是整势。

写 $`\Delta g=g(X)-g(y)`$，$`W=\Delta K'`$，$`q_j=P''(x_j)`$，$`\kappa_j=K'(x_j)`$，并记

```math
 L_j=\frac{K(X)}{x_j-X}-\frac{K(y)}{x_j-y}.
```

由 (2)、旧星行相切和 (4)，$`\mathcal L`$ 的五组分量依次为

```math
 \begin{aligned}
 &d_j+\beta_j\delta/\ell,\\
 &q_j\tau_j+\kappa_j h+(\mathcal I d)'(x_j),\\
 &\delta/\ell+E_0h+\Delta\mathcal I d,\\
 &Wh+S''(y)\eta+\Delta(\mathcal I d)',\\
 &W\eta+\sum_j L_j\tau_j .
 \end{aligned} \tag{8}
```

前两行可逐项消去 $`d,\tau`$。后三行对 $`\delta,h,\eta`$ 的矩阵成为

```math
 \begin{pmatrix}
 A_0&E_0&0\\
 -\Delta(\mathcal I\beta)'/\ell&W&S''(y)\\
 \sum_j L_j(\mathcal I\beta)'(x_j)/(\ell q_j)&H&W
 \end{pmatrix},
 \quad
 A_0=\frac{1-\Delta\mathcal I\beta}{\ell},
 \quad H=-\sum_j L_j\kappa_j/q_j . \tag{9}
```

**两个非退化量。** 一是 $`A_0\to Z_*>0`$。在固定紧集上，(3) 对 $`\beta`$ 逐项趋于临界插值，尾部由常数乘 $`\sum j^{-2}`$ 控制，记极限为 $`\mathcal I_*\beta`$。由旧核在临界时 $`K_*(X_*)=K_*(y_*)`$，直接相减得到

```math
 \Delta_*\mathcal I_*\beta=\sum_j(-1)^j c_{j,*}\beta_j,\quad
 c_{j,*}=\frac{V_*}{|K_*'(x_{j,*})|(x_{j,*}-X_*)(x_{j,*}-y_*)}.
```

把第十一辑主文 (6) 用于临界归一势 $`P_*`$，再用 $`S_*(y_*)=0`$ 和 $`P_*(x_{j,*})=B_j^{\ell_*}(x_{j,*})`$，就有

```math
 \frac{1-\sum_j(-1)^j c_{j,*}\beta_j}{\ell_*}
 =2X_*+\sum_{j\ {\rm 偶}}c_{j,*}(1+x_{j,*})
        +\sum_{j\ {\rm 奇}}c_{j,*}x_{j,*}=Z_*.
```

二是 $`H`$ 的极限严格为负。写

```math
 L_j=\frac{K(y)}{(x_j-X)(x_j-y)}+\frac{E_0}{x_j-X}.
```

于是 $`\sum |L_j|M_j=O(1)`$：第一项由可和的 $`O((1+j)^{-2})`$ 控制；第二项总和 $`O(|E_0|/|r|)=o(1)`$。故 $`H`$ 收敛到

```math
 -V_*\sum_j
 \frac{K_*'(x_{j,*})/P_*''(x_{j,*})}
 {(x_{j,*}-X_*)(x_{j,*}-y_*)}<0 .
```

每个分子都严格正，首格已足以排除零。因而 (9) 的行列式趋于

```math
 Z_*\big(W_*^2-S_*''(y_*)H_*\big)>0 .
```

这一步同时控制了最后一个插值自由量和星行的移动，不需要假定 $`W_*\ne0`$。

对有界的非齐次右端，前两行消元带入后三行的项由 (6) 和 $`\sum|L_j|M_j=O(1)`$ 一致控制。回代时只有节点斜率可能损失 $`O(|r|^{-2})`$，故

```math
 \|\mathcal L^{-1}\|\ll |r|^{-2}.
```

**收缩。** (5)、(6) 使 $`\mathcal F`$ 在固定小球内解析，二阶导数范数 $`O(|r|^{-2})`$。这可由每个分量在稍大球上的一致界用 Cauchy 估计直接得到：沿任意直线作 Taylor 展开，系数在全部编号上一致受控，故级数在最大范数内收敛。对 $`t`$ 也一样，先在扇形内部的小复圆盘上操作。又

```math
 \|\mathcal F(0)\|+\|D\mathcal F(0)-\mathcal L\|
       \ll |p|^2/|r|.
```

这里用到 $`C(x_j)=0`$ 和 $`C'`$ 的一致界，兼容式在旧格的失配仅为 $`E_0`$。

在闭球 $`\|v\|\le |r|^{-4}|p|^2`$ 上，映射

```math
 v\ \longmapsto\ v-\mathcal L^{-1}\mathcal F(v) \tag{10}
```

把原点送到 $`O(|r|^{-3}|p|^2)`$ 以内，导数范数为 $`O(|r|^{-8}|p|^2)=o(1)`$。因此充分靠近临界点时，它把球送入自身并严格收缩。存在唯一小解，且

```math
 \|v\|\ll |r|^{-3}|p|^2 .
```

实轴上由共轭对称性它为实解。复扇形内迭代在每个紧子集上一致收敛，各分量全纯。这里关于复参数只使用局部函数值，未把复数代价解释成优化问题。

## 5. 局部相切为什么足以控制整条非负轴

本节只取实 $`t>0`$。(3) 和上辑的修补保证 $`Q`$ 是规定型的归一化整势。还须排除两次相切之间、尤其任意远处的越界。

**固定区间。** $`Q`$ 在每个固定紧集上连同任意固定阶导数都趋于临界势。因而[上辑主文第 3 节](../../11/kappa/README.md)的以下严格界保持：在 $`[0,w]`$ 上 $`Q'>0,\ Q''<0`$；在 $`[0,w-1]`$ 上 $`Q'-L>0,\ S_Q''>0`$。$`Y`$ 仍是该段内点，(7) 给出 $`S_Q\ge0`$。在 $`[0,w]`$ 上，临界上带只在首格接触，其余部分在去掉首格一个固定小邻域后严格分离。在首格附近，由 (2) 的严格曲率与新点相切，$`Q\le1+L+Lu`$，等号只在 $`\widehat x_0`$。

如[上辑指数层第 2 节](../../11/kappa/Gap.md)所证，可取固定小 $`\varepsilon>0`$，使 $`w\le u\le w+\varepsilon^2`$ 时上带仍严格，$`Q(u)+Lu>1`$，并且所有正向行 $`(u,v),0\le v\le u`$ 都严格。理由是临界 $`u=w_*`$ 处若正向行取等，必须 $`w_*-v\ge1`$ 且 $`v`$ 为首格，但 $`x_{0,*}>w_*-1`$。这一步不要求在 $`z=0`$ 处恢复旧的下带接触。

**从固定距离到无穷远。** 在 $`u=w+z^2,\ z\ge\varepsilon`$ 上，记 $`D(u)=\min_{j\ge1}|u-x_j|`$。旧势到两条带边的较小距离为

```math
 \ell(z^2+k^2)(1-|\cos\vartheta(z)|)\ \ge\ c D(u)^2 . \tag{11}
```

对充分大的 $`z`$，$`\vartheta'`$ 一致上下有界且有正下界；选最近的相位整倍点，则 $`|z-z_j|\ll\operatorname{dist}(\vartheta(z),\pi\mathbb Z)`$，$`D(u)\le |z^2-z_j^2|`$。这给出 (11)。在剩下的固定紧段，由临界时只有列出的实相位根、且它们都是简单相位根，(11) 也一致成立。类似地，取 $`u`$ 的最近格点，利用 $`\sin\vartheta(z_j)=0`$ 和 (6) 前的正弦公式，得

```math
 |K(u)|\ll r^{-2}D(u).
```

当 $`D(u)\ge\rho`$ 时，(3) 中的和为 $`O_\rho(\|d\|_\infty)`$。故 $`Q`$ 相对缩放后的旧势的扰动，连同缩放带边引入的常数项，至多为

```math
 O_\rho\left(|\delta|+
 r^{-2}(|h|+\|d\|_\infty+|\gamma|)\,D(u)\right)=o(1)D(u)^2 .
```

这里的 $`o(1)`$ 对整个远端一致。不能只靠固定紧集连续性得到这一结论。

在剩下的 $`D(u)<\rho`$ 内，(5)、(6) 允许先把 $`\rho`$ 取小，使 $`P''`$ 保持在节点处的符号且绝对值有正下界；再把 $`t`$ 取小，$`Q''`$ 也有同样性质。由 (7) 在 $`\widehat x_j`$ 的二次接触，对应带边没有越界，且只在那里取等。另一带边与此处一致分离，因为两带之宽 $`2Lu+L-1`$ 在这些邻域有一致正下界，而到相切带的距离至多为常数乘 $`\rho^2`$。至此得到

```math
 Q(u)\le1+L+Lu\quad(u\ge0),\qquad
 Q(u)\ge2-Lu\quad(u\ge w+\varepsilon^2),\qquad
 Q(u)+Lu\ge0\quad(u\ge0).
```

**核对行约束。** 设 $`u\ge v`$。正向行在 $`u\ge w+\varepsilon^2`$ 由上下带保证，跨接小段已查。若 $`u\le w`$ 且 $`u-v\ge1`$，因 $`Q(v)-Lv`$ 递增，最紧的是 $`v=u-1`$，已由 $`S_Q\ge0`$ 保证。若 $`u\le w`$ 且 $`u-v\le1`$，关于 $`u`$ 的余量凹，只需检查 $`u=v`$ 和 $`u=\min(v+1,w)`$。反向行 $`(v,u)`$ 在间距至少 1 时由上带及 $`Q(v)+Lv\ge0`$ 保证；间距不足 1 且 $`v\ge w`$ 时用 $`Q(v)+Lv>1`$。其余情形是固定紧集上的严格不等式，由上辑主文第 3 节的临界余量保持。

## 6. 移动核的精确证书和全局唯一性

这是可独立使用的插值步骤。设 $`H`$ 是任意同型归一化整势差，$`U,V'`$ 均不是新节点，且 $`K_\tau(V')\ne0`$。则

```math
 \begin{aligned}
 H(U)-\frac{K_\tau(U)}{K_\tau(V')}H(V')
 =-K_\tau(U)(U-V')\sum_{j\ge0}
 \frac{H(\widehat x_j)}
 {K_\tau'(\widehat x_j)(\widehat x_j-U)(\widehat x_j-V')}.
 \end{aligned} \tag{12}
```

这里 $`V'`$ 是求值位置，不是导数。$`U`$ 移到节点处按可去值取极限，$`V'`$ 始终要求 $`K_\tau(V')\ne0`$。

**为什么移动无限多个零点仍可插值？** 先固定 $`t>0`$。在第十一辑所用的方形 $`|\Re z|,|\Im z|\le R_N=(N+1/2)\pi/\sigma`$ 的边界，$`u=w+z^2`$，有

```math
 |K(u)|\asymp_t |z|e^{\sigma|\Im z|},\qquad
 |H(u)|\ll_{t,H}(1+|z|^2)e^{\sigma|\Im z|}.
```

第一式由上辑消去两枚负根后的核公式得到。第二式用 $`|\Im\sqrt{w+z^2}|\le|\Im z|`$。对固定 $`r>0`$，$`z_j=(j+1)\pi/\sigma+O_t(1/j)`$，故

```math
 \sum_j |x_j-u|^{-1}=O_t(\log R_N/R_N)
```

在边界上一致：竖边用 $`|z-z_j||z+z_j|`$ 和半格错开，横边对 $`j\ll_t R_N`$ 的每项用 $`R_N^{-2}`$，其余按 $`j^{-2}`$ 求和。因此 $`K_\tau/K\to1`$ 一致成立。积分

```math
 \frac{H(w+z^2)}{K_\tau(w+z^2)}\,2z
 \left(\frac1{w+z^2-U}-\frac1{w+z^2-V'}\right)dz .
```

外圈总量为 $`O_{t,H}(R_N^{-1})`$；$`u=0`$ 处因归一化可去。合并正负根的留数即得 (12)。若求值退化到 $`z=0`$，连续延拓即可。

还需核对导数与级数。由 (5)、(6)，

```math
 \frac{K_\tau'(\widehat x_j)}{K'(x_j)}
 =\frac{K(x_j+\tau_j)}{\tau_j K'(x_j)}
   \prod_{i\ne j}\left(1+\frac{\tau_i}{x_i-x_j-\tau_j}\right)
 =1+O(\|\tau\|_\infty)
```

对全部编号一致，零位移按极限读。因此 (12) 的级数绝对收敛，因 $`H(\widehat x_j)=O_{t,H}(1+j^2)`$，而导数倒数为 $`O((1+j)^{-2}+r^2)`$。**(12) 仅需位移在最大范数内小，并不要求位移序列可和。** 取 $`\tau=0`$ 还能读出：一个归一化同型整势若节点值为有界序列 $`d`$，必等于 $`\mathcal I d+cK`$。

### 消去自由量

由 (7)，$`\widehat V=K_\tau(1+Y)=K_\tau(Y)>0`$。置

```math
 \begin{aligned}
 \widehat c_j&=\frac{\widehat V}
 {|K_\tau'(\widehat x_j)|(\widehat x_j-1-Y)(\widehat x_j-Y)},\\
 \widehat b_0&=\widehat c_0-\sum_{j\ {\rm 奇}}\widehat c_j,\qquad
 \widehat b_j=\widehat c_j\quad(j\ge1).
 \end{aligned}
```

节点顺序与导数符号保持。各 $`\widehat c_j`$ 都严格正，且 $`j\ge1`$ 时 $`\widehat c_j\ll j^{-6}+r^2j^{-4}`$。支配收敛及[上辑的临界正权](../../11/kappa/README.md)给 $`\widehat b_0\to b_{0,*}>0`$。故所有权都严格正，连乘行质量后也可和。

下列行在 $`Q,L`$ 处精确取等：

```math
 \widehat R_\star=(1+Y,Y),\quad
 \widehat R_j=
 \begin{cases}
 (0,\widehat x_j),&j\ {\rm 偶},\\
 (\widehat x_j,\widehat x_0),&j\ {\rm 奇}.
 \end{cases}
```

这里 $`\widehat x_0>1+Y,\ \widehat x_1-\widehat x_0>1`$ 仍严格。任取另一可行解 $`Q_1,L_1`$，以 $`T_\star,T_j`$ 记它在这些行的余量，以 $`N(u,v)=u+v+1`$ 记质量。对 $`H=Q_1-Q`$ 在 (12) 中取 $`U=1+Y,V'=Y`$，得到

```math
 H(1+Y)-H(Y)=\sum_j\epsilon_j\widehat c_j H(\widehat x_j).
```

于是

```math
 T_\star+\sum_j\widehat b_j T_j
 =\left[N(\widehat R_\star)+\sum_j\widehat b_j N(\widehat R_j)\right](L_1-L).
 \tag{13}
```

这就证明全局最优性。若代价相同，所有这些行都取等，故 $`H`$ 在新网格上处处为零。由 (12) 有 $`H=cK_\tau`$。又 $`Q_1`$ 和 $`Q`$ 都在 $`\widehat x_0>1`$ 与上带相切，因为行 $`(0,u)`$ 在其邻域给出同一可微上界。故 $`H'(\widehat x_0)=0`$，而该节点为核的单根，只能 $`c=0`$。唯一性证毕。

## 7. 提取完整的第一指数层

这一节不用逐阶解 (7)。令 $`\Delta`$ 仍表示在 $`X,y`$ 两点作差。由 (8) 的 Taylor 余项和小解的范数界，

```math
 \|d+\beta\delta/\ell\|_\infty=O(r^{-10}p^4),\qquad
 0=\Delta C+A_0\delta+O(r^{-10}p^4). \tag{14}
```

确实，第一行的常数项是 $`C(x_j)=0`$，星行的常数项为 $`\Delta C`$，自由量项 $`E_0h`$ 至多 $`O(r^{-4}p^4)`$。其余非线性项的范数由 $`O(r^{-2}\|v\|^2+|\gamma|\|v\|)`$ 控制。

**用有限点偏导代替无限插值系数。** 记点号为固定 $`a,r,y`$，用 $`P(0)=0`$ 消去 $`k`$ 后对 $`\ell`$ 求导，所有函数值都在固定 $`u`$ 处求导。则

```math
 G=\dot{\bar P}-\bar P/\ell
```

仍是同型归一化整势。这里的导数不会提高型：固定 $`t>0`$ 在 $`\ell`$ 的小复圆盘内，$`k,w`$ 及负根均解析，极部在整族中消去，在大 $`|u|`$ 处使用原公式后对参数用 Cauchy 估计即可。由于载波 $`\sigma`$ 不变且 $`w`$ 在紧集内，指数增长界不变。

由旧势相切，$`\dot P(x_j)=\mathbf1_{j\ {\rm 偶}}+\epsilon_j x_j`$，而 $`\dot C(x_j)=-C'(x_j)\dot x_j`$。有 $`\sup_j|\dot x_j|=O(1)`$：首格用简单根，其余格在相位式求导，$`\dot z_j=O(1/j)`$。因此

```math
 G(x_j)=-\beta_j/\ell+O(p^2/r)
```

一致成立。在固定紧集上 $`C`$ 连同此次参数导数均为 $`O(rp^2)`$，由负根方程在固定小参数圆盘上的一致界即可。应用 (12) 的原格版本，$`G=\mathcal I[(G(x_j))_j]+cK`$，且在 $`y`$ 处求值给 $`c=O(1)`$。从而

```math
 \Delta G=-\Delta\mathcal I\beta/\ell+O(p^2/r).
```

另一方面，直接由 $`\Delta P=1-2\ell X`$ 以及 $`A(t)=2X+\Delta\dot P`$ 得 $`\Delta G=A(t)-1/\ell+O(rp^2)`$。比较两式即得

```math
 A_0=A(t)+O(p^2/r). \tag{15}
```

**负根的对称量。** 在负根方程中暂把 $`p`$ 换成独立复变量 $`b`$。当 $`|b|\le c r`$、常数 $`c>0`$ 足够小时，两个根由同一个解析函数在 $`b,-b`$ 的取值给出，且 $`|\rho_\pm|\ll|b|`$。故

```math
 \Pi(\xi)=-16r^{-4}\left(\frac{1-rk}{1+rk}\right)^2p^2
               +O(r^{-6}p^4).
```

这是因为 $`r^4\Pi(\xi)=\rho_+(2+\rho_+)\rho_-(2+\rho_-)`$ 为偶函数，除去 $`b^2`$ 后在该圆盘有界。再用 $`K^0(X)=K^0(y)=V`$ 和 $`R=1+O(p^2/r)`$，得

```math
 \Delta C=-\frac{\gamma V}{(X-\xi)(y-\xi)}+O(p^4).
```

将 $`\gamma=-\ell r\Pi(\xi)/\xi`$ 代回，结合 (14)、(15) 得到 (1)。特别地，符号为严格下降，与第十一辑的首项一致。

## 8. 右侧恰为 Gevrey 2 阶

实轴上的 $`\delta=\lambda(a_*+t)-\ell(t)`$ 已由第 4 节延拓到扇形，且在那里 $`|\delta(t)|\ll \exp(-c/|t|)`$。对每个正实小 $`t`$，取半径为固定小常数乘 $`t`$ 的复圆盘，Cauchy 估计给

```math
 |\delta^{(m)}(t)|\le C\,m!\,(C'/t)^m e^{-c'/t}.
```

每个固定阶数在零端都趋于零，故补 $`\delta^{(m)}(0+)=0`$ 后确为逐阶右导数。再用 $`x^m e^{-x}\le m!`$，得 $`|\delta^{(m)}(t)|\le C B^m(m!)^2`$ 一致成立。加上解析的 $`\ell(t)`$ 即为右侧的 Gevrey 2 界。

反过来，若有 $`1<s<2`$ 及上界 $`C B^m(m!)^s`$，减去解析分支后仍有同样类型的界。由全部右导数为零和 Taylor 余项，

```math
 |\delta(t)|\le C(Bt)^m(m!)^{s-1}.
```

取 $`m`$ 为充分小常数乘 $`t^{-1/(s-1)}`$ 的整数部分，便得到 $`O(\exp(-c t^{-1/(s-1)}))`$。这与 (1) 的非零第一指数层矛盾。更小的阶当然也不可能。特别地，第十一辑算出的负三次首项现在也可用于导数：充分靠近临界点的开右邻域内，真曲线严格递减且严格凹。

## 9. 最优势唯一，最优行的配法却不唯一

由第 5 节中各个严格余量，全部取等行恰为

```math
 (1+Y,Y),\qquad (0,\widehat x_{2i}),\qquad
 (\widehat x_{2j+1},\widehat x_{2i})\quad(0\le i\le j).
 \tag{16}
```

确实，远端正向取等须同时命中下、上两带，且两坐标相距至少 1；反向取等须小坐标为 0、大坐标命中上带。近端相邻余量严格凸，只在 $`Y`$ 取零。格间距条件除首两格外也成立：第十一辑实相位满足 $`\vartheta'<\sigma`$，故 $`z_{j+1}-z_j>\pi/\sigma`$，相应 $`u`$ 间距在本邻域一致大于 1。小位移不改变顺序和这些严格不等式。

把一个最优行证书定义为有限一阶矩的非零正行测度，要求对每个同型归一化整势 $`H`$ 有 $`\int(H(u)-H(v))=0`$，且 $`\int\operatorname{clip}(u-v,-1,1)=L\int N(u,v)`$。则由积分余量非负，它只能支撑在 (16)。把星行系数记作 $`\alpha`$，第二组记作 $`a_i`$，第三组记作 $`b_{ji}`$。所有这类证书恰由以下非负配法给出：

```math
 \sum_{i=0}^j b_{ji}=\alpha\widehat c_{2j+1},\qquad
 a_i+\sum_{j\ge i}b_{ji}=\alpha\widehat c_{2i}.
 \tag{17}
```

充分性由 (12) 及取等直接得到，有限一阶矩由权重的可和性保证。必要性只须用

```math
 H_j(u)=\frac{K_\tau(u)}
 {K_\tau'(\widehat x_j)(u-\widehat x_j)}
```

逐点检验节点系数。这些函数确属所需空间：(4) 的乘积在所有旧节点盘外一致有界，在盘内由最大模原理和 (6) 控制 $`K_\tau`$，再取可去值。由 (17)，非零证书必有 $`\alpha>0`$。第 6 节给出的配法把全部奇点的质量送往首格；也可从任一 $`j\ge1`$ 移一小份送往另一个允许的偶点，相应调整两个 $`a_i`$，仍是最优证书。于是唯一的是势和给定星行尺度后的节点边际，不是行的配对。

## 10. 钉住一个值：自由方向的精确二次代价

本节固定任意一个充分小的实 $`t>0`$，不对随后扰动的允许半径作关于 $`t`$ 的一致声明。记

```math
 a_j=\widehat x_j,\qquad D=K_\tau,\qquad
 Z=N(\widehat R_\star)+\sum_j\widehat b_j N(\widehat R_j),\qquad
 W=D'(1+Y)-D'(Y).
```

这里 $`a_j`$ 是位置，不再是第 9 节的权。对小实数 $`b`$，另加一个钉值条件

```math
 Q_1(Y)=Q(Y)+b\,\widehat V.
```

令此时最小代价为 $`\Lambda(b)`$。则它在零点附近实解析，有唯一归一化最优势，而且

```math
 \boxed{\quad
 \Lambda(0)=L,\quad \Lambda'(0)=0,\quad
 \Lambda''(0)=
 \frac1Z\left(\frac{W^2}{S_Q''(Y)}
 +\sum_{j\ge0}\widehat c_j
               \frac{D'(a_j)^2}{|Q''(a_j)|}\right)>0 .
 \quad} \tag{18}
```

这个式子把星行移动的代价和所有带边相切点的代价分开了。

**构造。** 现在以精确的 $`L,Q,Y,a_j,D`$ 代替旧数据。以 $`D,a_j`$ 在 (3) 定义相应的 $`\mathcal I_D`$，写试探势为

```math
 Q_b=(1+\delta_b/L)Q+h_bD+\mathcal I_D d_b.
```

仍列出 (7) 前两组网格值和斜率方程、星行值及导数方程，但把最后的核兼容式改为钉值条件。以 $`\eta_b`$ 记星行移动量，以 $`\tau_{j,b}`$ 记格点移动量。所有未知量在 $`b=0`$ 时都为零。固定 $`t`$ 下，(6) 的圆盘估计与 (4) 的乘积估计仍适用于新基格；对 $`Q`$ 估计的是减去对应带边后的量。

线性化后先消去两组序列。星行值方程中 $`h_b`$ 系数为零，$`\delta_b`$ 系数是 $`(1-\Delta_Y\mathcal I_D\beta)/L=Z`$，其中 $`\Delta_Y g=g(1+Y)-g(Y)`$，等式由 (12)、(13) 所用的节点恒等式给出。钉值方程随后以非零系数 $`D(Y)=\widehat V`$ 解出 $`h_b`$，星行导数方程最后以 $`S_Q''(Y)>0`$ 解出 $`\eta_b`$。故线性化有有界逆。与 (10) 相同的局部收缩给出解析解，且在零点

```math
 \delta_b'=0,\qquad h_b'=1,\qquad
 \partial_b Q_b=D,\qquad
 \eta_b'=-W/S_Q''(Y),\qquad
 \tau_{j,b}'=-D'(a_j)/Q''(a_j).
```

它确实可行。第 5 节的论证只用值和斜率接触，不用最后一条核兼容式；这次在尾部用到的界是到新基格的距离平方控制余量。该界在节点小盘内由严格二阶导数给出，在盘外由 (11) 及小扰动给出。$`D,\mathcal I_D`$ 在盘外仍至多按距离线性增长。因此同一证明适用。

**为什么钉值问题也有严格正权。** 记移动后的核为 $`D_b`$，星点为 $`Y_b=Y+\eta_b,\ X_b=1+Y_b`$，节点为 $`a_{j,b}=a_j+\tau_{j,b}`$。第二次移动仍可使用同一插值定理，因为逐因子有

```math
 \left(1+\frac{\tau_j}{x_j-u}\right)
 \left(1+\frac{\tau_{j,b}}{x_j+\tau_j-u}\right)
 =1+\frac{\tau_j+\tau_{j,b}}{x_j-u}.
```

两钉值竞争势的差 $`H`$ 满足 $`H(Y)=0`$。在 (12) 中用 $`D_b`$ 作核，分别取 $`U=X_b,Y_b`$ 而把第二个求值位置固定在 $`Y`$。相减后，节点项的有符号系数为 $`\epsilon_j`$ 乘

```math
 \frac{1}{|D_b'(a_{j,b})|(a_{j,b}-Y)}
 \left[
 \frac{D_b(X_b)(X_b-Y)}{a_{j,b}-X_b}
 -
 \frac{D_b(Y_b)(Y_b-Y)}{a_{j,b}-Y_b}
 \right].
```

提出 $`1/(a_{j,b}-X_b)`$ 后，余下第一项趋于 $`\widehat V>0`$，第二项一致为 $`O_t(|b|)`$。因此各权为正，首格扣去奇项和后仍为正。重做 (13) 即证 $`\Lambda(b)=L+\delta_b`$。若两个代价都最优，差在所有移动节点为零，又在固定的 $`Y`$ 为零，由插值公式即得唯一性。

**计算曲率。** 把 $`Q_b`$ 作为竞争势代入原来的 (13)。星行旧点的余量为
$`b^2 W^2/(2S_Q''(Y))+O_t(|b|^3)`$。在每个旧节点，至对应带边的非负距离为

```math
 \frac{b^2}{2}\frac{D'(a_j)^2}{|Q''(a_j)|}+O_t(|b|^3).
```

这是在移动相切点向原节点作 Taylor 展开的直接结果，余项由有界序列空间的解析性及节点圆盘估计对全部编号一致。奇行要加上首格的距离，故收集后正好是 $`\widehat c_j`$ 而不是 $`\widehat b_j`$。代回即得 (18)，首格一项已严格正。

虽然本节固定 $`t`$ 讨论，曲率本身仍有正的临界极限。由 (5)、(6) 与第 6 节的导数比，(18) 内的级数项被常数乘 $`M_j/(1+j)^4\le(1+j)^{-2}`$ 控制。故逐项取极限，得到

```math
 \lim_{t\downarrow0}\Lambda''(0)
 =\frac{W_*^2/S_*''(y_*)-H_*}{Z_*}>0 ,
```

其中 $`H_*`$ 是 (9) 的负极限。因此第 4 节线性化中排除退化的那个因子，正对应于被钉住的核方向的二次代价。

**近最优性的尖锐读法。** 对任意固定复紧集 $`F`$，用 $`\|\cdot\|_F`$ 表示上确界范数，则

```math
 \lim_{\varepsilon\downarrow0}
 \sup_{\substack{Q_1,L_1\ {\rm 可行}\\L_1\le L+\varepsilon}}
 \frac{\|Q_1-Q\|_F}{\sqrt\varepsilon}
 =\|D\|_F\sqrt{\frac{2}{\Lambda''(0)}} .
 \tag{19}
```

事实上 (13) 给出 $`\sum\widehat c_j |(Q_1-Q)(a_j)|=O_t(\varepsilon)`$：先从偶行读出首格，再把它代入奇行。由 (12)，写 $`b=(Q_1-Q)(Y)/\widehat V`$，则 $`Q_1-Q=bD+O_{t,F}(\varepsilon)`$。这里固定紧集上有限个可能的分母零由 $`D`$ 的单零点消掉，尾项与 $`\widehat c_j`$ 的比一致有界。又 $`b`$ 必趋于零：否则将竞争势与 $`Q`$ 作凸组合可在某个固定小的正或负钉值处逼近代价 $`L`$，与 (18) 矛盾。再由 $`\Lambda(b)\le L+\varepsilon`$ 得上界；下界取小正 $`b`$ 使 $`\Lambda(b)=L+\varepsilon`$，应用刚构造的最优势即可。

**范围。** 这里只证明第二临界点的充分小右邻域。新的插值自由量由移动核的兼容式消掉，序列方程的收缩给出精确真解；没有断言它能穿过下一次接触结构改变，也没有把单侧的极平正则性说成左右两侧的共同正则性。
