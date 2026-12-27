# 第二层的计量尺度可随平片及面参数选择

**结论。** [十五维换尺度](fifteen.md)把第二层实际支付的 $`w(Av,y)`$ 写成辅助行 $`w_{\eta A}(v/\eta,y)`$。这里直接用原来的 $`w(Av,y)`$ 做一次[盒核分层](../../binary-transfer/box-kernel.md)。在已经分给每个方向、每条底线、每个均匀变量取值的积分内，$`\eta`$ 只是切开高度积分的分界。因此在[平片预算](fifteen.md)式 (1) 中，$`\eta`$ 可以随方向、平片、相对价 $`z`$、坏行比例 $`b`$ 改变，还可取极限 $`\eta=\infty`$。实际的支付参数 $`\alpha,A`$ 和原图高度 $`v`$ 不随之改变。

这一步不从几条已经取过期望的下界中逐点挑最好的项。以下给出取期望**之前**的共同被积量，以及它对每个尺度都成立的下界。

## 1. 一份固定的第二层积分

沿用 [budget.md §1](budget.md)。先除以自身单价 $`a_i^{1/p}`$，记
```math
w(x,y)=\left(x^p+\sum_{j\ne i}\lambda_j y_j^p\right)^{1/p},
\quad \lambda_j=a_j/a_i,\qquad \gamma=1-1/p.
```
取独立单位均匀变量 $`U_j`$，写
```math
 Z=z^p=\sum_{j\ne i}\lambda_j U_j^p,\qquad
 \pi_j=\lambda_j U_j^p/Z,\qquad
 S_z(u)=1-(1+Zu^p)^{-\gamma}.
```
几乎处处 $`z\gt0,\ \sum_j\pi_j=1`$。非空原线的底集为 $`D_{\mathrm{base}}`$，坏线底集为 $`E=\{v\gt0\}`$。原长 $`l`$，第一层高 $`l-v`$，第二层物理支付为
```math
 \int_E[\alpha w(Av,y)+(1-\alpha)w(0,y)]\,dy .
```
这里 $`v=\delta/(2\log2)`$；$`0\le\alpha\le1,\ A\gt0`$ 须已由[端点比较](ten.md)保证可用。本页不改变端点的分派。

固定 $`j`$ 和除 $`y_j`$ 之外的底变量，记该条底线上
```math
 B=|E_j|,\quad \ell(t)=|\{y_j\in E_j:v(y)>t\}|,\quad
 V_2=\int_{E_j}v\,dy_j=\int_0^\infty\ell(t)\,dt .
```
此处先不归一化，$`B`$ 是实际底长。对 $`w(Av,y)`$ 应用[盒核 (6)](../../binary-transfer/box-kernel.md)，把有效长度放小为普通长度，并将该式中的高度变量换成 $`At`$。除去零测层，截线长为 $`B-\ell(t)`$。把自身项 $`A\int_E v`$ 按 $`\sum_j\pi_j=1`$ 分摊，得到
```math
\begin{aligned}
 \int_E w(Av,y)\,dy
 &\ge\sum_{j\ne i}\int_{y_{\widehat j}}
       \mathbb E_U[\pi_j\,\mathcal B_A]\,dy_{\widehat j},\\
 \mathcal B_A&=A V_2+A\int_0^\infty
 (B-\ell(t))S_z\!\left(\frac{B-\ell(t)}{At}\right)dt .
\end{aligned}\qquad (1)
```
这里 $`y_{\widehat j}`$ 仅指其余底变量。各项非负，可用 Tonelli。对于 $`w(0,y)`$ 以同一底集 $`E`$ 和零高度使用 (1)，得到相应的被积量
```math
 \mathcal B_0=A\int_0^\infty B S_z(B/(At))\,dt=zB^2.
```
因为 $`S_z(B/(At))`$ 的原函数为 $`t-(t^p+Z(B/A)^p)^{1/p}`$，在无穷处趋于零。空线 $`B=0`$ 时全部取零。

## 2. 高度积分的分界

以下固定 (1) 中的 $`j,y_{\widehat j},U`$，且 $`B\gt0`$。令
```math
 r_L=(1+Z/L^p)^{-\gamma},\quad
 \Lambda=\eta A,\quad R=r_\Lambda,\quad c_\eta=1-R,
\qquad 0<\eta<\infty .
```
用原高度的[第二层核](paths.md)：
```math
 m_p(u)=\gamma(1-u)[1-(1-u)^p],\qquad
 T_2=\int_0^\infty B\,m_p(\ell(t)/B)\,dt .
```
写 $`u=\ell(t)/B,\ r=1-u`$。因 $`s\mapsto 1-(1+Zs)^{-\gamma}`$ 凹且零点取零，
```math
 Br S_z(rB/(At))\ge B r^{p+1} S_z(B/(At)).
```
在 $`t\le\eta B`$ 时，最后的 $`S_z`$ 至少为 $`c_\eta`$；在 $`t\gt\eta B`$ 时，至多为 $`c_\eta`$，此时只对减去的 $`(1-r^{p+1})S_z`$ 用上界。利用 $`1-r^{p+1}=u+m_p(u)/\gamma`$，两段合为
```math
 Br S_z(rB/(At))\ge
 B\begin{cases}
 c_\eta,& t\le\eta B,\\
 S_z(B/(At)),& t>\eta B
 \end{cases}
 -c_\eta\,[\ell(t)+B m_p(u)/\gamma].
```
右侧首项积分再乘 $`A`$，由 §1 的原函数恰为
```math
 \Lambda B^2[c_\eta+(1+Z/\Lambda^p)^{1/p}-1]
 =\Lambda (Z/\Lambda^p)R\,B^2 .
```
所以，对同一个 $`\mathcal B_A`$，**同时对所有 $`\eta\gt0`$** 有
```math
 \boxed{\quad
 \mathcal B_A\ge
 A R V_2+\Lambda(Z/\Lambda^p)R\,B^2
 -\frac{A(1-R)}{\gamma}T_2 .
 \quad}\qquad (2)
```
体积与高度核的前因子是 $`A`$，不是 $`\Lambda`$；底长平方项则含 $`\Lambda`$。令 $`\eta\to\infty`$，(2) 给出 $`\mathcal B_A\ge A V_2`$，也可直接从 (1) 丢去非负积分得到。无需交换极限和期望。

**所有尺度还能一次取完。** 令 $`W=V_2+T_2/\gamma`$。由
```math
 R=\left(\frac{\Lambda^p}{\Lambda^p+z^p}\right)^\gamma,\qquad
 \Lambda(Z/\Lambda^p)R
 =z\left(\frac{z^p}{\Lambda^p+z^p}\right)^\gamma ,
```
式 (2) 右侧加上 $`A T_2/\gamma`$ 是向量 $`(AW,zB^2)`$ 与一个单位 $`\ell^{1/\gamma}`$ 向量的内积。取 $`\eta=W/B^2`$ 即在 Hölder 不等式中达到等号。因此 (2) 的全部下界等价于
```math
 \mathcal B_A\ \ge\
 \big[(AW)^p+(zB^2)^p\big]^{1/p}-A T_2/\gamma .
```
当 $`W=0`$ 时用 $`\eta\downarrow0`$ 的极限。这里取的是**式 (2) 右端的上确界**，并未断言未估计的盒核在此取等。即使逐片另选便于检验的尺度，也只是在这同一个上确界下取值。

## 3. 回到平片预算

设当前平片的非空原线底长为 $`B_0\gt0`$，令 $`b=B/B_0`$。两轴同时除以 $`B_0`$，不移动底集。此时 $`\ell_{\mathrm{new}}(t)=\ell(B_0t)/B_0`$，所以 $`V_2,T_2,B^2`$ 及 (1) 的全部被积量都同除以 $`B_0^2`$；$`\eta`$ 不变。以下用 $`V_2,T_2`$ 表示归一化后的值。空平片跳过。

置 $`q=Zr_1,\ h=(1-r_1)/(\gamma q)`$。第一层仍用 [paths.md 式 (5)](paths.md)。在固定 $`j,y_{\widehat j},U`$ 后，其贡献按 $`\pi_j`$ 分摊为
```math
 r_1(|H|-V_2)+q-\frac{1-r_1}{\gamma}[1-\mathcal C(H_1)] .
```
这里 $`H`$ 是归一化的原图，$`H_1`$ 是第一层贴底图，$`\mathcal C`$ 见 [lower-small.md §1](lower-small.md)。加上 $`\alpha\mathcal B_A+(1-\alpha)\mathcal B_0`$ 的上述下界，再扣除目标 $`r_1|H|+q\mathcal C(H)`$。结果除以 $`q`$ 后正是
```math
 1-\mathcal C(H)-h[1-\mathcal C(H_1)]
 +D b^2-h_2T_2+sV_2,\qquad (3)
```
其中
```math
 D=\frac{(1-\alpha)z+\alpha\Lambda(Z/\Lambda^p)R}{q},\qquad
 h_2=\frac{\alpha A(1-R)}{\gamma q},\qquad
 s=\frac{\alpha A R-r_1}{q}.
```
对 $`0\lt\eta\lt\infty`$，置 $`x=(\Lambda/z)^p,\ \tau=z^{-p},\ X=(1+\tau)^\gamma,\ Y=X/(1+x)^\gamma`$。于是
```math
 q=z/X,\quad R=(1+1/x)^{-\gamma},\qquad
 D=(1-\alpha)X+\alpha Y,\quad
 h_2=\frac{\alpha A X}{\gamma z}(1-R),\quad
 s=\frac{\alpha xY}{\eta}-\tau .
```
在 $`\eta=\infty`$ 则直接用
```math
 D=(1-\alpha)X,\qquad h_2=0,\qquad s=\alpha A X/z-\tau .
```

因此只要每个平片、每个 $`z\gt0`$ **存在**一个使 (3) 非负的尺度，(1) 中不含尺度的固定被积量就足以结清该片。积分时直接使用这个结论，乘回 $`a_i^{1/p}B_0^2 q\pi_j`$；无须对未选定的尺度作可测选择，也不需断言原坐标上的端点费能逐点分给每一条边。单独投影上界亦未丢失：对所有尺度 $`D\le X,\ s\le\alpha A X/z,\ h,h_2\ge0`$，且 $`1-\mathcal C(H_1)\ge0`$。故若每个 $`z`$ 均可结清，便有 $`1-\mathcal C(H)+X b^2+(\alpha A X/z)V_2\ge0`$。令 $`z\to\infty`$ 即得 $`\mathcal C(H)\le1+b^2`$，即使所选 $`\eta`$ 随 $`z`$ 改变也成立。

## 4. 七维所需的熵常数

固定 $`c=\log2,\ d=1/6`$，$`7\le p\le7.141`$。由
```math
 \frac{m_p(u)}{p-1}=(1-u)\int_{1-u}^1 t^{p-1}\,dt
```
知 $`m_p(u)\le(p-1)m_7(u)/6`$。由[第二层熵界](lower-second.md)及[有理证书](verify_lower_second.py)中 $`P=7`$ 一行，原图横线熵 $`\mathcal H`$ 满足
```math
 T_{2,p}\le\frac{6.141}{6}\,T_{2,7}
 \le\frac{6.141}{6}\cdot .876562380\,\mathcal H
 =.89716159593\,\mathcal H<.90\,\mathcal H
 \quad(\mathcal H>0).
```
熵为零时 $`T_2=0`$。只对坏行按 $`dy/b`$ 归一时，同一证明适用；其左端是 $`T_{2,p}/b`$，因为并未改变高度轴。因此[联合熵比较](eight.md)式 (1)–(3) 可用 $`C=.90`$，无需让 $`C`$ 随 $`\eta`$ 改变。
