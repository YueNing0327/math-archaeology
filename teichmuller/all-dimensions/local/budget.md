# 两层预算：接回原形状

这是[高维主定理](README.md)从压底图回到任意截线的一步。固定 $`5.0749\le p\le5.076`$，只对满足[投影条件](paths.md)式 (4) 的价格使用本篇。记
```math
\Psi(u)=1+u+P(u),\qquad P(u)=A(u)-B(-u),\qquad \lambda=1/1000 .
```
$`A,B`$ 取[法向与环引理](actual.md)的两个补差，负自变量均延拓为零。$`A`$ 凸，$`0\le A'(u)\le (e^u-1)_+`$，且
```math
P(0)=0,\quad P\text{ 非减且为 }\lambda\text{-Lipschitz},\quad
0\le B\le\lambda,\quad B(t)=0\ (t\le1).
```
这些条件对 $`m\ge8000`$ 满足。$`m`$ 在合并坐标时不变。取 $`c=\log2,\ d=1/6`$，非空线 $`I`$ 原长 $`l`$，置
```math
\delta(I)=\inf_{t\ge0}\{c|I\setminus(0,t)|+d|(0,t)\setminus I|\},\qquad
L(I)=l\exp[-\delta(I)/l].
```

令 $`H`$ 是正象限内的有界网格并。任取自身方向 $`i`$ 和严格正系数的齐次幂根行 $`w`$，沿 $`i`$ 方向的所有正端点按 $`w`$ 计费，底积分为 $`W_i(H)`$。$`G,q_j,\widehat q_j`$ 按[局部投影 §1](paths.md)定义。$`L_i,L_j`$ 在体积分中都是过点的真实截线的修正长度。要证
```math
\boxed{\quad W_i(H)\ge G|H|+\sum_{j\ne i}q_j C_{ij}(H),\qquad
 C_{ij}(H)=\int_H\Psi(\log(L_j/L_i)).\quad} \qquad (1)
```
并同时证明 $`C_{ij}(H)\le M_j(D)+M_j(E)`$。$`D,E`$ 是非空及坏 $`i`$ 线的底集，$`M_j`$ 是沿 $`j`$ 的底截长平方积分。$`C_{ij}`$ 可以为负，不将它逐点截成零。

## 1. 两种局部部件，合成一个平面不等式

沿用[两层拆分 §§1–2](../../limit-closure/alternate.md)。置
```math
v=\delta(I)/(2c),\quad f=l-v,\quad D=\{l>0\},\quad E=\{v>0\},\qquad
a_0=12c,\quad \alpha=7/20,\quad\gamma=1-1/p.
```
$`H_1,H_2`$ 分别是高 $`f,v`$ 的贴底图。最远端付第一层，其他正端点坐标和至少为前方空长，故至少为 $`a_0 v`$。第二层按 $`\alpha`$ 用 $`w(a_0 v,y)`$，按 $`1-\alpha`$ 用 $`w(0,y)`$，见所引证明式 (1)。前者用[固定底长核](paths.md)，后者只用纯投影。第一层用[同文式 (5)](paths.md)。

在每个 $`(i,j)`$ 平面同时缩放两轴使 $`|D|=1`$，空片略去。此处 $`D,E`$ 指对应平片的底集，$`b=|E|`$，$`V_2=\int_E v`$。定义
```math
\begin{aligned}
\psi(t)&=1-t+t\log t,\quad\widetilde\psi(t)=\psi(t)-tA(-\log t),\\
\mathcal H^*&=-\int_H\log L_j,\quad \mathcal H_1^*=-\int_{H_1}\log L_j^{H_1},
\quad \mathcal P(H)=\int_H P(\log(L_j/L_i)),\\
U&=1+b^2-C_{ij}(H)=\int_D\psi(l)+b^2+\mathcal H^*-2cV_2-\mathcal P(H),\\
R_1&=1-C_{ij}(H_1)=\int_D\psi(f)+\mathcal H_1^*-\mathcal P(H_1).
\end{aligned}
```
$`\psi,\widetilde\psi`$ 在 0 处取 1。后者非负，因为 $`1+u+A(u)\le e^u`$。它也是凸函数：$`t\ge1`$ 时为 $`\psi(t)`$，$`e^{-4/m}\le t\le1`$ 时为零，更小时为 $`\psi(te^{4/m})`$，接点一阶导数相接。

第二层损失记为 $`T_2`$。全部横向估计如下：
```math
\begin{aligned}
\mathcal H^*&\ge C_b V_2,\quad C_b=\min\{12c(1-b)(-\log(1-b))/b,-2\log b\},\\
\mathcal H_1^*&\le\min\{\mathcal H^*+(1+d)V_2,\ (9/8)\mathcal H^*\},\\
0\le T_2&\le\min\{4.1 V_2,\ (21/16)\mathcal H^*\}.
\end{aligned}\qquad (2)
```
前两条出自[两层拆分 (5)–(8)](../../limit-closure/alternate.md)；末条由[新第二层价格](paths.md)式 (1) 及 $`\mathcal H\le\mathcal H^*`$。$`C_1=0`$，$`b=0`$ 不用第一式。$`0\lt b\le1/16`$ 时 $`C_b\ge8c`$，$`b\ge1/16`$ 时 $`C_b=-2\log b`$。

设 $`U_i=1`$、其余 $`U_j`$ 独立单位均匀，记
```math
\begin{aligned}
Z&=\sum_{j\ne i}a_j U_j^p/a_i,\quad z=Z^{1/p},\quad
\pi_j=a_j U_j^p/(a_i Z),\quad r_B=(1+Z/B^p)^{-\gamma},\quad q=Zr_1,\\
h&=(1-r_1)/(\gamma q),\quad h_2=\alpha a_0(1-r_{a_0})/(\gamma q),\\
k&=1-\frac{(1-\alpha)z+\alpha a_0(Z/a_0^p)r_{a_0}}q,\qquad
s=\frac{\alpha a_0 r_{a_0}-r_1}q .
\end{aligned}
```
其中 $`a_i,a_j`$ 是本行各系数，$`\gamma=1-1/p`$，$`0\lt h\lt1`$，$`k`$ 不必非负。只须逐片对每个 $`z\gt0`$ 证
```math
\boxed{U-hR_1-h_2T_2-kb^2+sV_2\ge0.}\qquad (3)
```
确实，如[两层拆分式 (3)](../../limit-closure/alternate.md)，把两层的价代入 (1) 左减右，得到下界为上式左侧复原底长平方并沿外坐标积分后，按 $`a_i^{1/p}q\pi_j`$ 加权再对 $`j`$ 求和、对均匀变量取期望。第一层基准给 $`M_j(D)`$，第二层两部分共同给 $`(1-k)M_j(E)`$。两份投影损失恰占 $`h,h_2`$，自身部分差额为 $`sV_2`$，用 $`\sum_j\pi_j=1`$ 分摊一次。**单独所需的 $`U\ge0`$ 也由 (3) 得到**：对固定平片，(3) 对每个数值 $`z\gt0`$ 都成立，令 $`z\to\infty`$，四个系数 $`h,h_2,k,s`$ 都趋零。若 $`b=0`$，则 $`H=H_1,\ U=R_1\ge0`$，(3) 直接成立。

## 2. 小相对高度：$`0\lt z\le 5/2`$

这里 $`h`$ 可任意接近 1，不能把两层的扰动绝对值分别估计。采用
```math
\mathcal P(H)-h\mathcal P(H_1)\le
(1-h)\int_D lA(-\log l)+128\lambda V_2+
18\lambda\int_E v(-\log l)_+ . \qquad (4)
```

证明：把左侧写成 $`(1-h)\mathcal P(H)+h(\mathcal P(H)-\mathcal P(H_1))`$。第一项用 $`L_j\le1`$、$`\log L_i=\log l-2cv/l`$，除 (4) 首项外只需 $`2c\lambda V_2`$。比较差值时，[旧预算 §3](../../finite-threshold/ramp-budget.md)的两个基础估计为
```math
|I\triangle(0,l-v)|\le(4c/d+1)v<18v,\qquad
\min(|I|,|J|)\left|\log\frac{L(I)}{L(J)}\right|\le(1+2c)|I\triangle J|.
```
前一式对 $`v=0`$ 理解为等号，后一式用于非空线。故公共部分沿两轴各用一次第二式，花费至多 $`36(1+2c)\lambda V_2`$。仅在 $`H`$ 中的点，正补差至多 $`\lambda[c+(-\log l)_+]`$；仅在 $`H_1`$ 中的点，负补差绝对值至多 $`\lambda`$。用第一式逐行积分即得 (4)，因为 $`2c+36(1+2c)+18(1+c)\lt128`$。

置
```math
a=1-h,\quad D_0=1-k-\gamma h_2,\quad J=h(1+d)+4.1h_2,\quad u=2-h,\quad u_+=u+20\lambda .
```
这里 $`u_+`$ 是增大的常数，不指正部。由 (2) 可用 $`T_2\le\gamma b^2+4.1 V_2`$，并用 $`\mathcal H_1^*`$ 的第一界。把 $`D_0 b^2`$ 均摊到 $`E`$ 上，(3) 的好行下界为 $`a\widetilde\psi(l)`$。坏行则只须
```math
\begin{aligned}
\psi(l)-h\psi(l-v)-a l A(-\log l)+D_0 b\\
+\big[s-2c-J+a C_b-128\lambda-18\lambda(-\log l)_+\big]v\ge0.
\end{aligned}
```

关于 $`v`$ 凹，故只查 $`0,l/2`$。在 $`v=0`$ 处得 $`a\widetilde\psi(l)+D_0 b`$。在 $`v=l/2=t`$ 处，用 $`\psi(2t)=1+2t(\log t-1)+2ct`$，以及 $`A(-\log l)\le\lambda(-\log l)_+`$，所需量下界为
```math
a+D_0 b+ut(\log t-1)+(s-J-128\lambda+a C_b)t-20\lambda t(-\log t)_+ .
```
当 $`t\le1`$，可把含对数的两项放小成 $`u_+t(\log t-1)`$。当 $`t\ge1`$，保留原 $`u`$。利用 $`\min_{t\gt0}\{Vt(\log t-1)+Lt\}=-V e^{-L/V}`$，且 $`V\log(V/q)`$ 为正时随 $`V`$ 增加（$`q\gt0`$），充分条件是
```math
a,D_0>0,\qquad s\ge J+128\lambda+
\max\left(0,u_+\log\frac{u_+}{a+D_0 b}-a C_b\right).\qquad (5)
```

## 3. 大相对高度：$`z\ge5/2`$

归一化后 $`L_j\le1`$，故
```math
\mathcal P(H)\le\int_D l A(2cv/l-\log l),\qquad
R_1\le(1+\lambda)\left[\int_D\widetilde\psi(f)+\mathcal H_1^*\right].
```
第二式先把第一层的横向负对数单独拿出，花 $`\lambda\mathcal H_1^*`$；再用 $`f B(\log f)\le\lambda\widetilde\psi(f)`$，因为 $`B`$ 在 1 以前为零，且 $`\log f\ge1`$ 时 $`f(\log f-1)\le\psi(f)=\widetilde\psi(f)`$。

改记
```math
H'=(1+\lambda)h,\quad a=1-H',\quad D_0=1-k,\quad
M=1-9H'/8-21h_2/16,\qquad u=2-H'.
```
用 (2) 的两条纯熵上界。若 $`a,D_0,M,s\gt0`$，好行下界为 $`a\widetilde\psi(l)`$，每条坏行只需
```math
\psi(l)-lA(2cv/l-\log l)-H'\widetilde\psi(l-v)+D_0 b+(s-2c+M C_b)v\ge0 .
```
$`A,\widetilde\psi`$ 都凸，故仍只验两个端点。$`v=0`$ 给 $`a\widetilde\psi(l)+D_0 b`$。$`v=l/2=t`$ 时两个修正长度恰好都变成 $`t`$，目标为
```math
a+D_0 b+u[\widetilde\psi(t)-1]+(s+M C_b)t\ge0 .\qquad (6)
```
这一步不能再向第二层扣一份普通的 $`\psi(t)`$：在 $`e^{-4/m}\le t\lt1`$ 时它严格为正，而 $`\widetilde\psi(t)=0`$。

置 $`r=e^{-4/m}\ge1/(1+\lambda)`$，对任意 $`L\ge0`$，
```math
\min_{t>0}\big\{u[\widetilde\psi(t)-1]+Lt\big\}=-u e^{-rL/u}.
```
因为在 $`t\le r`$ 时用 $`\psi(t/r)`$ 直接求导，$`t\ge r`$ 时函数非减。于是以下三个比较足够：
```math
\begin{aligned}
 2M(a+D_0)&>(1+\lambda)uD_0,\\
 s(u-k)&>(1+\lambda)u k,\\
 s+8cM&>(1+\lambda)u\log(u/a).
\end{aligned}\qquad (7)
```

$`b\le1/16`$ 时取第三式。$`b\ge1/16`$ 时只要
$`s\ge(1+\lambda)u\log(u/(a+D_0 b))+2M\log b`$；在对数项为负时 (6) 已自动成立。右侧关于 $`\log b`$ 的导数由第一式为正，故最坏在 $`b=1`$。此时 $`a+D_0=u-k`$，用 $`\log(u/(u-k))\le k/(u-k)`$ 与第二式即得。这里取 $`r`$ 的下界用于非负的 $`L`$，没有将负数同方向放大。

## 4. 无界端与连续证书

* $`0\lt z\le1/2`$：$`Z\lt1/32`$。沿用[旧标量证明 §3](../../finite-threshold/ramp-slack.md)，$`1-h\gt Z/12,\ s\gt1.7/Z,\ h_2\lt0.001`$，$`D_0q=(1-\alpha)z+\alpha a_0[(1+Z/a_0^p)^{1-\gamma}-1]\gt0`$。故 (5) 右端至多 $`1.3+2.02\log(25/Z)`$；乘 $`Z`$ 后递增，上端小于 $`(1.3+2.02\cdot7)/32\lt1.7`$。
* $`z\ge64`$：置 $`\tau=z^{-p},\ D_*=a_0^p,\ X=(1+\tau)^\gamma,\ Y=[(1+\tau)/(1+D_*\tau)]^\gamma`$。由 $`D_*\tau\lt.001`$，有 $`1\le X\lt1.001,\ .999\lt Y\le1`$，且
```math
D_0=(1-\alpha)X+\alpha Y,\quad s=\tau(\alpha D_*Y-1),\quad
h=(X/z-\tau)/\gamma,\quad h_2=\alpha a_0(1-r_{a_0})X/(\gamma z).
```

  由此 $`.999\lt D_0\lt1.001,\ H'\lt.021,\ h_2\lt.064,\ M\gt.892`$。这里 $`a\gt.979,\ 1.979\lt u\lt2`$，代入及 $`\log t\le t-1`$ 足付 (7) 第一、三式。第二式用 $`s\gt.998\alpha D_*\tau`$ 及 $`k\le\alpha(1-Y)\le.81\alpha D_*\tau`$；若 $`k\gt0`$，左减右除以 $`\alpha D_*\tau`$ 后仍大于 $`.998\cdot1.978-1.001\cdot2\cdot.81\gt0`$，否则显然。
* 其余区间由[有理验证器](verify_slope.py)覆盖完整的 $`5.0749\le p\le5.076`$。在 (5) 中关于 $`b`$ 的上包络按[旧证明 §4](../../finite-threshold/ramp-slack.md)消去：$`C_b`$ 第一支给凸函数，只查 0 和 1；第二支对 $`\log b`$ 求导，最大值在 $`b=\min(1,2a^2/[D_0(u_+-2a)])`$。实际用 $`a,D_0`$ 的下界和 $`u_+`$ 的上界，若对数项本已为负则以零控制。$`[1/2,5/2]`$ 共 77 段，(5) 余量 $`\gt0.00231`$；$`[5/2,64]`$ 共 96 段，(7) 三项余量依次 $`\gt0.00878,\ \gt5.78\cdot10^{-7},\ \gt1.45`$。这是向外取整的连续证书，不是取若干网格点试算。

由此 (3) 对所有相对高度及全部平面同时成立，完成 (1) 和单独的投影上界。
