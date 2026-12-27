# 临界点也有定量稳定性：只用一小段严格余量

**结论。** 若每一行都是严格正系数的对角加权 $`\ell^p`$ 范数，在 $`p=p_{\mathrm{rect}}`$ 时，同体积最优形状仍唯一到零测差异。费用超额还给出形状偏差的二次控制。这里不要求[两层证明](alternate.md)中的所有标量界都严格；只需在一个正概率的小区间内确实多出一份费用，用它支付把坏线移到底部时消失的错位费。

全篇依赖[两层证明](alternate.md)已经得到的非负性和[法向报价](../wall-prices/normal-price.md)，不从低指数的稳定性直接取极限。系数依赖维数和具体单价，不主张最优。

## 1. 记号与实付费用

在最佳盒已经归一化成单位盒的坐标中工作。固定一行 $`i`$，记其单价为 $`w`$，面均值、其他方向边际及其总和分别为 $`F,q_j,Q`$。取线性对照单价 $`L(x)=\sum_j|x_j|`$，其参数为 $`F_L=(n+1)/2,\ q_{Lj}=1/2,\ Q_L=(n-1)/2`$。令
```math
c=\log 2,\quad d=1/6,\qquad
\delta(I)=\inf_{t\ge0}\{c|I\setminus(0,t)|+d|(0,t)\setminus I|\}.
```
在正象限的有界集合 $`H`$ 上，$`\mathcal L_j^*(H)`$ 为沿 $`j`$ 向逐线积分的 $`|I|\log|I|-\delta(I)`$，$`\mathcal L_j(H)`$ 不扣错位费，$`0\log0=0`$。本行实付只要求几乎每根 $`i`$ 向截线为有限个区间的并，按零测差异理解；其余轴只用可测截长和错位费。在 §5 合并各行时才要求各轴切片都满足区间条件。第 $`i`$ 方向的实付费用 $`P_i^{+,w}(H)`$ 计全部正端点，不计零端。置
```math
\begin{aligned}
\Delta&=\mathcal L_i(H)-\mathcal L_i^*(H)=\int\delta(I_y)\,dy=2c V_2,\\
J_w(H)&=P_i^{+,w}(H)-F|H|+Q\mathcal L_i^*(H)
-\sum_{j\ne i}q_j\mathcal L_j^*(H).
\end{aligned}
```
其中 $`I_y`$ 是第 $`i`$ 向截线，$`V_2`$ 是第二层体积。类似地定义 $`J_L(H)`$。沿 $`i`$ 把 $`I_y`$ 移成等长初始区间，得到 $`H^\circ`$。这个操作只在当前行的证明中使用。

## 2. 小 $`Z`$ 能为任意坏线支付正份额

沿用[两层证明式 (2)–(4)、(11)–(12)](alternate.md)的标量记号：
```math
\gamma=1-1/p,\quad r_0=a_i^{1/p},\quad
Z=\sum_{j\ne i}a_j U_j^p/a_i,\quad z=Z^{1/p},\quad
q=Z(1+Z)^{-\gamma},\quad r_B=(1+Z/B^p)^{-\gamma}.
```
这里 $`U_j`$ 独立均匀于 $`[0,1]`$，$`q`$ 没有下标，表示被积函数，不是边际积分。令 $`A=12\log 2,\ \alpha=7/20`$。固定 $`0\lt Z\le1/32`$，则 $`z\lt1`$，对每个坏线占比 $`0\lt b\le1`$ 都用区域 I。下面直接证明其标量余量至少为 $`1/Z`$。

先有
```math
h=\frac{(1+Z)^\gamma-1}{\gamma Z},\quad
a=1-h\ge\frac{(1-\gamma) Z}{2(1+Z)^{2-\gamma}}
\ge Z/12 .
```
第一步是对 $`s\mapsto(1+s)^\gamma`$ 的二阶余项取下界，第二步用 $`p\lt51/10`$。由 $`A\gt8`$、$`p\gt5`$ 及 $`32Z/33\le q\le Z`$，得到
```math
\begin{aligned}
h_2&=\frac{\alpha A(1-r_A)}{\gamma q}
\le \alpha A^{1-p}(1+Z)^\gamma<1/1000,\\
J&=h(1+d)+(41/10)h_2<2,\\
s&=\frac{\alpha A r_A-r_1}{q}
\ge \frac{(7/20)\,8\,(32/33)-1}{Z}>\frac{17}{10Z},\\
D_0&=\frac{(1-\alpha)z+\alpha A[(1+Z/A^p)^{1/p}-1]}{q}>0 .
\end{aligned}
```
这里 $`J`$ 为区域 I 表中的标量，非整行差值。$`u=2-h\in(1,2)`$，$`m_0 C_b\ge0`$，故
```math
s-J-u\log\frac{u}{a+D_0 b}+m_0 C_b
\ge\frac{17}{10Z}-2-2\log(24/Z)\ge\frac1Z.
\qquad (1)
```
末步因为 $`Z(2+2\log(24/Z))`$ 在该段递增，在 $`1/32`$ 处小于 $`1/2`$（$`\log768\lt7`$）。

这意味着在两层证明的 (11) 中，把 $`s`$ 换成 $`s-1/Z`$ 后式子仍非负：$`v=0`$ 端不变，$`v=l/2`$ 端恰由 (1) 保证，中间由凹性。故每个归一化平面截片上的原下界至少为该片的 $`V_2/Z`$。$`b=0`$ 时 $`V_2=0`$，结论仍对。还原两轴尺度，双方同比例放缩；对其余坐标积分，每个方向都给整个 $`V_2/Z`$。其余 $`Z`$ 已由两层证明给非负贡献。利用式 (3) 中 $`\sum_j\pi_j=1`$ 和 $`q/Z\ge32/33`$，得到
```math
\boxed{J_w(H)\ge\eta_w\Delta,\qquad
\eta_w=\frac{16r_0}{33c}\,
\mathbb P(0<Z\le1/32)>0 .}
\qquad (2)
```
正概率只用有限维和严格正系数：所有 $`U_j`$ 同时充分接近 0 的小立方体即可，删去原点不改体积。不需要在所有方向上为每条线各付一次 $`V_2`$。

## 3. 压底后仍能保留一份线性差值

存在 $`\sigma_w\gt0`$，使
```math
J_w(H^\circ)\ge\sigma_w J_L(H^\circ),\qquad J_L(H^\circ)\ge0 .
\qquad (3)
```
这是[截长熵单行余量 §7](../high-limit/row-entropy.md)在**本轴已经压到底**时的修正版。为避免把普通熵的指数限制带入，下面列出归纳中需要的所有估计。

在 $`H^\circ\cap(0,t)^n`$ 上分面求导，约去共同因子 $`t^{n-1}`$。使用[投影余量证明 §2–3](../wall-prices/projection-rebate.md)中的 $`B,D_0,r,\theta,w',q'_j,D_j`$ 以及切向面的非负导数余项 $`Z_k`$。一维的两个差值都为零，可取 $`\sigma=1`$。

**法向面。** [法向报价式 (5)](../wall-prices/normal-price.md)给这一面的贡献下界
```math
\sum_{j\ne i}(q_j-\widehat q_j)[-\mathcal L_j^*(S)] .
```
这里 $`S`$ 是该面上继续向上伸展的部分；$`q_j\gt\widehat q_j`$ 由严格的幂函数凹性得到。对照行的法向贡献恰为 $`\frac12\sum_{j\ne i}[-\mathcal L_j^*(S)]`$。单位面上的每个负报价非负。

**切向面 $`k`$。** 记 $`L'`$ 为低一维的一范数，$`Q'=\sum_{j\ne i,k}q'_j`$，并设
```math
A_k=\theta(F'-Q')\ge2q_k+\sum_{j\ne i,k}D_j,\qquad
K_k=q_k+\sum_{j\ne i,k}D_j.
```
由幂平均拆分和投影界，即投影余量证明式 (8) **前**的展开，减去 $`(1-\theta)J_{w'}(B)`$ 后至少剩
```math
\int_{D_0}\big[A_k(1-r)+K_k r\log r\big]\,du+q_k Z_k.
```
这里舍掉了非负的投影余量和 $`-D_j\mathcal L_j^*(B)`$。$`K_k\ge q_k`$ 且 $`A_k\ge K_k+q_k`$，故方括号至少为 $`2q_k[1-r+\tfrac12 r\log r]`$，因为 $`1-r+r\log r\ge0`$。而对照行在此面的实际贡献恰是
```math
J_{L'}(B)+\int_{D_0}(1-r+\tfrac12 r\log r)\,du+\tfrac12 Z_k .
```
合并坐标时多出的自身线性项在差值中相消。$`B`$ 仍沿 $`i`$ 压底，$`Z_k`$ 与单价无关，非负性由[前缀导数界](../wall-prices/normal-price.md)给出。所有对照贡献均非负。因此可以递归选取
```math
\sigma_w=\min_{k\ne i}
\{\,2(q_k-\widehat q_k),\ (1-\theta_k)\sigma_{w'_k}\,\}>0,
\quad \theta_k=\frac{a_k}{a_i+a_k},
```
其中 $`w'_k`$ 合并第 $`i,k`$ 坐标，系数仍严格正。积分各面导数即得 (3)。这一段不使用 $`h_p(v)\le-\log v`$。

## 4. 恢复端点，消去坏线的损失

设 $`\mu_w=\min_{L(x)=1} w(x)\gt0`$，取 $`\varepsilon_w=\min(\sigma_w,\mu_w/2)`$。在原集合 $`H`$ 的一根非空正截线上记最远端点为 $`u`$，总长为 $`l`$。首段空隙及各中间空隙的总长 $`u-l`$ 不超过其余正端点的坐标和。故线性行从压底到实付，额外费用不超过其余正端点的线性费用之和的两倍；非线性行则因 $`w(u,y)\ge w(l,y)`$，额外费用至少是同一费用和的 $`\mu_w`$ 倍。

各异轴的报价增量 $`\mathcal L_j^*(H^\circ)-\mathcal L_j^*(H)`$ 对 $`j\ne i`$ 非负，见[法向报价 §6](../wall-prices/normal-price.md)。这些增量在恢复截线时分别乘 $`q_j\ge\varepsilon_w/2`$，本轴则损失 $`Q\Delta`$。因此由 (3) 得
```math
J_w(H)\ge \varepsilon_w\,[J_L(H)+Q_L\Delta]-Q\Delta .
```
方括号本身非负：它就是压底的线性差值、线性额外端点费和异轴报价增量的正组合。将此式与 (2) 作凸组合，前式权重取 $`\eta_w/(Q+\eta_w)`$，得
```math
\boxed{J_w(H)\ge \tau_w[J_L(H)+Q_L\Delta]\ge \tau_w J_L(H),
\qquad \tau_w=\frac{\eta_w\varepsilon_w}{Q+\eta_w}>0 .}
\qquad (4)
```
由于第一个方括号非负，$`\tau_w`$ 可替换成任意更小的正数。这一步不需要分别证明未压底的线性差值非负。

## 5. 不同方向合并，及无界集合的极限

设 $`n\ge2`$。各方向都在同一最佳盒归一化下，令 $`\tau=\min_i\tau_{w_i}`$。对正象限中有界的 $`H`$，逐行用 (4) 的共同系数，然后求和。由于原矩阵的边际流平衡，线性行组成的全一表也平衡，双方的全部修正报价分别消掉。令 $`C_*=\sum_i F_i`$、$`C_L=n(n+1)/2`$，得到
```math
\sum_iP_i^{+,w_i}(H)-C_*|H|
\ge \tau\left(\sum_iP_i^{+,L}(H)-C_L|H|\right).
\qquad (5)
```

现令 $`E`$ 是全空间中正有限体积、有限周长的集合。若 $`P_w(E)=\infty`$，最后的单位费用结论直接成立。否则 $`P_L(E)\lt\infty`$，因为 $`w_i\ge\mu_{w_i} L`$。对每个开象限分别反射到正象限，再与 $`(0,R)^n`$ 相交。对所得真正截断的集合用 (5)。注意恢复压缩时，比较的是**同一截断射线**的总长和端点，绝不把原最远端与截短后长度混在一起。

由一维 BV 切片，几乎每条原截线是有限个有界区间的并（模零）。截断时若整条射线仍在底投影范围内，就删除了一些区间，或将最后保留的远端向内移；若底点在截断盒外，整条射线不再参与。由于单价非负、逐坐标单调，截断射线的正端点费不超过原始正端点费，并且对几乎每条射线在足够大 $`R`$ 时最终相同。因此对两种费用均可沿 $`R\to\infty`$ 用支配收敛。各开象限内的正端点没有重复计算。坐标面上的真实跳跃另计一次；因 $`\tau\le\mu_{w_i}`$，这些跳跃的非线性费用也至少为对应线性费用的 $`\tau`$ 倍。故
```math
P_w(E)-C_*|E|\ge\tau[P_L(E)-C_L|E|] .
```

对位置一范数用[立方体定量稳定性](../research-next/cube-stability.md)，再还原对角换元。记 $`B_*`$ 为与 $`E`$ 等体积、居中且比例最优的盒，$`\beta=|E\triangle B_*|/|E|`$。相对体积和单位费用均不受上述坐标变换影响，于是
```math
\boxed{\displaystyle
\frac{P_w(E)}{|E|}-C_*
\ge \frac{\tau(n-1)}{4n(1+\beta/2)^{1/n}}\,\beta^2 .}
```
所以端点处也只有这个盒取等，按零测差异识别。证明没有把“低指数时有余量”外推到端点；严格余量来自固定价格行在小 $`Z`$ 上的正概率和法向系数的严格不等式。
