# 有限维爬坡价：压底图的投影余量

**结论。** 固定目标维数 $`n=m+1\ge4`$，取 $`\tau=1/m`$。把普通对数边价在两个窗口内加大斜率，仍能保留原来整笔投影余量。下文的充分取值是
```math
 0\le\varepsilon\le\frac{\tau}{3}.
```
关键在于：沿一条切向轴扩张时，向该轴报价的导数每条底线至多为 2。即使坡道的正端越来越靠近原点，旧证明里的余量也足以按维数缩小的比例付清附加费。

本篇沿用[投影余量证明](../wall-prices/projection-rebate.md)的合并归纳，但不假设带新价格的法向估计自动成立。所需法向条件单独列在 (N)。这里只处理图已沿收费方向压到底的情形；不处理还原非初始截线的端点费用。

## 1. 固定价格和法向假设

置 $`c=\log2,\ d=1/6`$。对正半轴上长度有限的可测集 $`A`$，记
```math
 \ell=|A|,\qquad
 \delta(A)=\min_{s\ge0}\{c|A\setminus[0,s]|+d|[0,s]\setminus A|\},
 \qquad
 L(A)=\ell e^{-\delta(A)/\ell}.
```
空集取 $`L=0`$；非空时 $`\ell/2\le L\le\ell`$。修正长度在等比缩放下仍按长度缩放。定义
```math
\begin{aligned}
 P(u)&=\min\{(u-\tau)_+,3m\}-\min\{(-u-1)_+,3\},\\
 \Psi(u)&=1+u+\varepsilon P(u),\\
 H_\varepsilon(L)&=-\log L+\varepsilon\min\{(-\log L-1)_+,3\}
              =1-\Psi(\log L),\qquad 0<L\le1 .
\end{aligned}
\qquad (1)
```
$`P`$ 非减且 1-Lipschitz；可取 $`P'=\mathbf1_{(-4,-1)\cup(\tau,\tau+3m)}`$，在折点取零。下文降到较低维数时，**不改** $`m,\tau,\varepsilon`$ 和价格函数。

当前维数记为 $`N\le n`$，收费方向为 $`i`$。取 $`1\lt p\lt\infty`$，$`w(x)=(\sum a_j |x_j|^p)^{1/p}`$，$`a_j\gt0`$。令 $`U_i=1`$，其余独立均匀于 $`(0,1)`$。记
```math
\begin{aligned}
 F&=\mathbb E w(U),\quad
 q_j=\mathbb E[U_j\partial_jw(U)]\quad(j\ne i),\quad
 G=F-\sum_{j\ne i}q_j=\mathbb E\partial_i w(U),\\
 \gamma&=1-1/p,\qquad Z=\sum_{j\ne i}a_jU_j^p,\\
 \widehat q_j&=\mathbb E\left[
 a_jU_j^p\int_0^1\frac{a_i\,dv}{(a_i+vZ)^{1+\gamma}}\right],
 \qquad b_j=q_j-\widehat q_j\ge0 .
\end{aligned}
```
系数分解及非负性见[法向证明 §§2–3](../wall-prices/normal-price.md)。在单位面上令 $`g(y)=\partial_i w(1,y)`$，以 $`i`$ 为第一坐标。对面片 $`S\subset(0,1)^{N-1}`$ 内一点，记 $`L_j^S`$ 为过该点的第 $`j`$ 向截线的修正长度。假设本行和归纳中出现的每条合并行对所有可测面片都满足
```math
 \boxed{\quad
 \int_S(G-g)\le
 \sum_{j\ne i}\widehat q_j\int_S H_\varepsilon(L_j^S).
 \quad}
 \qquad (N)
```
这里不可先把 $`\widehat q_j`$ 放宽成 $`q_j`$，因为还要保留差额。

## 2. 投影结论与非负性

在正象限内取有界可测压底图
```math
 A=\{(x_i,y):0<x_i<f(y)\},\qquad D=\{y:f(y)>0\}.
```
记 $`L_j^A`$ 为图内的修正截长，$`\ell_j^D`$ 为底集的**普通**截长。约定
```math
\begin{aligned}
 C_{ij}(A)&=\int_A\Psi\left(\log\frac{L_j^A}{f(y)}\right)\,dx,\\
 M_j(D)&=\int_D\ell_j^D\,dy,\qquad
 R_{\varepsilon,j}(A)=M_j(D)-C_{ij}(A),\\
 J_{w,\varepsilon}(A)&=\int_D w(f(y),y)\,dy-G|A|-\sum_{j\ne i}q_j C_{ij}(A).
\end{aligned}
\qquad (2)
```
$`M_j`$ 是截长平方在低一维底上的积分。$`\varepsilon=0`$ 时，(2) 正好是[旧投影证明 §1](../wall-prices/projection-rebate.md)中的 $`R_j^*,J_w^*`$。

**定理。** 在上述取值下，
```math
 \boxed{\quad R_{\varepsilon,j}(A)\ge0,\qquad
 J_{w,\varepsilon}(A)\ge\sum_{j\ne i}b_jR_{\varepsilon,j}(A).\quad}
 \qquad (3)
```
第一个结论不需要 (N)。事实上 $`\varepsilon\le2\tau`$ 时就有 $`\Psi(u)\le e^u`$：$`u\le\tau`$ 时用 $`P(u)\le0`$，$`u\gt\tau`$ 时用
```math
 e^u-1-u\ge u^2/2\ge 2\tau(u-\tau)\ge\varepsilon P(u).
```
又 $`L_j^A\le\ell_j^D`$，沿 $`i`$ 轴积分即得 $`C_{ij}(A)\le M_j(D)`$。以下证明第二个结论。

## 3. 切向增长的关键导数

把图截为 $`A_t=A\cap(0,t)^N`$。先只算第 $`k`$ 向外扩产生的 $`C_{ik}`$ 导数，$`k\ne i`$。图高被截到 $`t`$ 后随 $`t`$ 增加产生的变化归给 $`i`$ 面，不归给 $`k`$ 面。固定剩余的 $`N-2`$ 个坐标，按当前尺度 $`t`$ 归一，记第 $`k`$ 坐标为 $`y\in(0,1)`$，归一后的图高为 $`h(y)\le1`$，正在进入的新线高度为 $`r=h(1)`$。这里的边值取自实际的可测函数，公式仅需对几乎处处的 $`t`$ 成立。若 $`r=0`$，本面贡献为零。以下设 $`0\lt r\le1`$。

对 $`0\lt x\lt1`$ 置
```math
 B_x=\{y:h(y)>x\},\quad
 \beta(x)=|B_x|,\quad \delta_x=\delta(B_x),\quad
 \theta_x=\log\beta(x)-\delta_x/\beta(x).
```
写 $`\dot\delta_x`$ 为该截线在右端扩张时的前缀导数，即对 $`\delta`$ 的**未缩放**前缀长度参数求导后在当前尺度取值。对 $`x\lt r`$，普通截长的前缀导数为 1，而 $`0\le\dot\delta_x\le c`$，见[前缀导数界](../wall-prices/normal-price.md)。设 $`E_x`$ 表示在 $`B_x`$ 上取平均。约去本线内层积分的尺度 $`t`$ 后，该线的贡献为
```math
 \mathcal C_k=
 \int_0^r\left[
  \Psi(\theta_x-\log r)
  +\left(1+\frac{\delta_x}{\beta(x)}-\dot\delta_x\right)
       E_x\Psi'(\theta_x-\log h(y))
 \right]\,dx .
 \qquad (4)
```
第一项是新加入的线，第二项是老点的分子修正长度变化。确切地说，未缩放截长为 $`t\beta`$，未缩放错位费为 $`t\delta_x`$，因此 $`\log L`$ 的导数为 $`(1+\delta_x/\beta-\dot\delta_x)/(t\beta)`$。对老点积分后正好抵消分母 $`t\beta`$。下节补充求导的正则性细节。

**主估计：$`\mathcal C_k\le2`$。** 把 (4) 写为 $`\mathcal C_k^0+\varepsilon \mathcal C_k^1`$。常数项为
```math
 \mathcal C_k^0=2r-r\log r+\int_0^r(\log\beta-\dot\delta_x)\,dx .
```
因 $`1-r+r\log r\ge0`$，
```math
 2-\mathcal C_k^0\ge
 S_0:=1-r+\int_0^r-\log\beta(x)\,dx .
 \qquad (5)
```
对扰动分三部分计算。

* **新线。** 由 $`\theta_x\le0`$ 及 $`P(u)\le u_+`$，
  $`\int_0^r P(\theta_x-\log r)\,dx\le-r\log r\le1-r`$。
* **老点，负窗口。** 若 $`\theta_x-\log h(y)\lt-1`$，则 $`-\theta_x\gt1`$。但当 $`\beta\ge1/2`$ 时，取全长前缀得 $`\delta_x\le d(1-\beta)`$，故 $`-\theta_x\le\log2+d\lt1`$。因此处在负窗口的条件比例对 $`x`$ 的积分至多为 $`S_0/\log2`$。
* **老点，正窗口。** 置 $`z=e^{-\tau}`$。若 $`\theta_x-\log h(y)\gt\tau`$，则 $`h(y)\lt z`$，所以 $`x\lt z`$。此时 $`B_z\subset B_x`$，条件比例至多为 $`1-\beta(z)/\beta(x)\le1-\beta(z)`$。利用 $`\beta`$ 非增，
```math
  (1-z)(1-\beta(z))
   \le \int_z^1(1-\beta(x))\,dx
   \le 1-r+\int_0^r-\log\beta(x)\,dx=S_0 .
```
  因而该条件比例对 $`x`$ 的积分至多为 $`z(1-\beta(z))\le S_0/(e^\tau-1)`$。这一估计也覆盖 $`r\lt z`$ 或 $`\beta(z)=0`$ 的情形。

由 $`0\le 1+\delta_x/\beta-\dot\delta_x\le1+c`$ 可得
```math
 \mathcal C_k^1\le K_\tau S_0,\qquad
 K_\tau=1+(1+\log2)\left(\frac1{\log2}+\frac1{e^\tau-1}\right).
 \qquad (6)
```
$`\tau\le1/3`$ 时，$`e^\tau-1\ge\tau`$ 和 $`2/3\lt\log2\lt.7`$ 给
```math
 \tau K_\tau\le 1+\log2+\tau(2+1/\log2)<3 .
```
由 (5)–(6) 得 $`\mathcal C_k\le2`$。实际只需 $`\varepsilon K_\tau\le1`$ 以及 §2 的 $`\varepsilon\le2\tau`$。

## 4. 分面求导的正则性与法向贡献

为核对移动边界的项，把一对方向 $`i,j`$ 以外的原始坐标固定为 $`u`$，原始 $`i`$ 坐标记 $`x\gt0`$，$`j`$ 坐标记 $`y`$。在 $`t\gt\max(x,\|u\|_\infty)`$ 时，$`C_{ij}(A_t)`$ 中这条线的贡献为
```math
 \int_{B_t^*}\Psi\big(\theta_t^*-\log f_t(y,u)\big)\,dy,
 \quad B_t^*=\{0<y<t:f(y,u)>x\},
 \quad f_t=\min(f,t),\quad
 \theta_t^*=\log L(B_t^*).
```
空线的积分为零。记 $`\beta_t^*=|B_t^*|`$。前缀截长和错位费绝对连续，$`0\le(\delta(B_t^*))'\le c(\beta_t^*)'`$。在 $`\beta_t^*\gt0`$ 上，$`\theta_t^*`$ 局部绝对连续。对固定 $`y`$，老点内层的导数分成两项：
```math
 \Psi'(\theta_t^*-\log f_t)
 \left[(\theta_t^*)'-\frac{\mathbf1_{\{f(y,u)>t\}}}{t}\right].
 \qquad (7)
```
括号第一项归给 $`j`$ 面，第二项归给 $`i`$ 面。折点处可按 (1) 给 $`P'`$ 取零，因为绝对连续函数在每个固定水平集上导数几乎处处为零；分开记账时两项须用**同一个**斜率。另有上端 $`y=t`$ 处新点的贡献，归给 $`j`$ 面。由此得到 (4)。几乎处处在增长的线都有 $`\beta_t^*\gt0`$：在 $`\beta_t^*=0`$ 的集合上其前缀导数几乎处处为零。

这些导数在 $`0\lt t\lt R`$ 上绝对可积，$`R`$ 为固定上界。具体地，式 (7) 两项沿 $`y`$ 的绝对积分分别至多是
```math
 (1+\varepsilon)(1+c)(\beta_t^*)',\qquad
 (1+\varepsilon)\beta_t^*/t\le1+\varepsilon .
```
上端新点项的绝对值至多为
$`C_R(\beta_t^*)'(1+|\log\beta_t^*|+|\log x|)`$，因为入场时 $`x\le f_t\le R`$，$`L\in[\beta_t^*/2,\beta_t^*]`$。其中 $`(\beta_t^*)'|\log\beta_t^*|`$ 的积分由 $`\int_0^R|\log b|\,db`$ 控制。$`\beta_t^*\downarrow0`$ 时线积分趋零，故可从正截长部分延拓。以上先在正截长的紧子区间逐点用微积分基本定理，再用 Fubini；无需 $`f`$ 的光滑性。

最后还有 $`t=\max(x,\|u\|_\infty)`$ 时整个线积分的入场值。它由 $`C_R[\beta_t^*(1+|\log x|)+\beta_t^*|\log\beta_t^*|]`$ 控制。对 $`x,u`$ 按最大坐标分区，入场值可积，且各入场时间的积分都可写成对该最大坐标的普通积分；并列最大仅在零测集上出现。入场来自 $`x`$ 时归 $`i`$ 面，来自某个 $`u_k`$ 时归 $`k`$ 面。这就证明各 $`C_{ij}(A_t)`$ 的绝对连续性及分面公式。图积分、体积和 $`M_j`$ 同样按截断高度及截长平方求导，见[投影证明 §2](../wall-prices/projection-rebate.md)。各量在 $`t\downarrow0`$ 时趋零。以下各面导数均已除去 $`t^{N-1}`$：图高、普通截长和修正截长同时按 $`t`$ 缩放，价格的对数比不变。

**法向面 $`x_i=t`$。** 令 $`S=\{u\in(0,1)^{N-1}:f(tu)\gt t\}`$，记 $`C_{ij}^{[i]}`$ 为 $`C_{ij}`$ 的这一面贡献。入场给 $`\int_S\Psi(\log L_j^S)`$；对仍在长高的旧线，式 (7) 中分母项沿 $`0\lt x\lt t`$ 积分至多为 $`-1`$，因为 $`\Psi'\ge1`$。所以
```math
 C_{ij}^{[i]}
 \le\int_S[\Psi(\log L_j^S)-1]
 =-\int_S H_\varepsilon(L_j^S).
```
$`M_j(D)`$ 在该面没有导数。于是 $`J_{w,\varepsilon}-\sum b_jR_{\varepsilon,j}`$ 的法向贡献为
```math
 \int_S(g-G)-\sum_{j\ne i}\widehat q_j C_{ij}^{[i]}\ \ge\ 0
```
最后一步恰是 (N)。

## 5. 切向面与投影归纳

对 $`N`$ 归纳，一维没有出边，(3) 取等。固定 $`k\ne i`$，在 $`x_k=t`$ 面上把其余 $`N-2`$ 个底坐标按 $`t`$ 缩放后记为 $`u`$。记新线高度为 $`r=r(u)`$，并置
```math
 D_0=\{u:r(u)>0\},\qquad
 B=\{(z,u):0<z<r(u)\},\qquad
 C_k^{[k]}=\int_{D_0}\mathcal C_k(u)\,du .
```
此处 $`z`$ 是归一的 $`i`$ 坐标。当 $`N=2`$ 时，空元组的底空间按单点质量 1 处理。下文省略 $`R,J`$ 的 $`\varepsilon`$ 下标，未特别标出的求和均对 $`j\ne i,k`$。

对 $`j\ne i,k`$，$`C_{ij}`$ 的这一面贡献就是 $`C_{ij}(B)`$，相应的 $`R_j`$ 贡献是 $`R_j(B)`$。第 $`k`$ 向的投影截长平方给出 $`2\rho(u)`$，$`\rho(u)`$ 为 §3 中 $`\{h\gt0\}`$ 的长度。故
```math
 R_k^{[k]}=\int_{D_0}2\rho\,du-C_k^{[k]}
 \ \le\ Y_k:=2|D_0|-C_k^{[k]},\qquad Y_k\ge0.
 \qquad (8)
```
最后一个非负性正是 §3；不要求 $`R_k^{[k]}`$ 自身非负。$`J_w`$ 的该面贡献为
```math
 J_w^{[k]}=\int_{D_0}w(r,1,u)\,du-G|B|
       -\sum_j q_j C_{ij}(B)-q_k C_k^{[k]} .
```

合并 $`i,k`$ 两个坐标，置 $`w'(z,u)=w(z,z,u)`$，$`\alpha=a_k/(a_i+a_k)`$，相应各量用撇号。按[原投影证明 §3](../wall-prices/projection-rebate.md)逐项沿 $`U_k`$ 分部积分，得
```math
 F'=F+q_k,\quad q'_j=q_j-D_j,\quad
 D_j=-\mathbb E[U_kU_j\partial_{kj}w(U)]\ge0,\qquad
 G'-G=2q_k+\sum_jD_j .
```
又 $`\alpha G'=\mathbb E_u\partial_k w(1,1,u)\ge2q_k+\sum_jD_j`$，这是积分 $`\partial_k(U_k^2\partial_k w)`$ 再用齐次性和混合偏导非正。使用同一证明的投影界和幂平均不等式，
```math
 \int_{D_0}w'(1,u)\,du\ge G'|D_0|+\sum_j q'_j M_j(D_0),
 \qquad
 w(r,1,u)\ge(1-\alpha)w'(r,u)+\alpha w'(1,u).
```
因而
```math
\begin{aligned}
 J_w^{[k]}\ \ge\
 &(1-\alpha)J_{w'}(B)+\alpha\sum_j q'_j R_j(B)\\
 &+\alpha G'(|D_0|-|B|)+(G'-G)|B|
   -\sum_jD_j C_{ij}(B)-q_k C_k^{[k]}\\
 \ge\ &(1-\alpha)J_{w'}(B)
       +\sum_j(\alpha q'_j+D_j)R_j(B)+q_kY_k .
\end{aligned}
\qquad (9)
```
第二步使用 $`|D_0|\ge|B|`$ 和 $`M_j(D_0)\le|D_0|`$，后者来自单位底面内截长至多为 1。这个写法无需单独对爬坡扰动分配体积项。

最后由系数的积分公式，
```math
 (1-\alpha)\widehat q'_j\le\widehat q_j,
```
因为乘上 $`1-\alpha`$ 后两边分子相同，且
$`a_i+a_k+v(Z-a_kU_k^p)\ge a_i+vZ`$ 对 $`0\le v\le1`$ 成立。故代入归纳假设后，$`R_j(B)`$ 的系数是
```math
 (1-\alpha)b'_j+\alpha q'_j+D_j
 =q_j-(1-\alpha)\widehat q'_j\ge b_j .
```
这里使用 §2 的 $`R_j(B)\ge0`$。又 $`q_kY_k\ge b_kY_k\ge b_k R_k^{[k]}`$，由 (8) 即可。每个切向面都能支付所需的投影余量；与法向面相加，对 $`t`$ 积分到立方体覆盖原图，得到 (3)。
