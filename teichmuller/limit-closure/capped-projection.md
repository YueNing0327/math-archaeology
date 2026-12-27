# 第二层的投影估计：让很短的截线不再欠下无界的对数费用

第二层只放真正错开的那部分截线。它的底集可能非常小。若照搬第一层的截长熵，单位长度可能要付一项无界的对数。这里从单价本身的法向损失出发，把这一项换成有上限的函数。代码不参与本篇证明。

## 1. 命题

取 $`1\lt p\lt\infty`$，$`\gamma=1-1/p`$。在正象限，沿方向 $`i`$ 收费，单价为
```math
w(x)=\left(\sum_j a_j x_j^p\right)^{1/p},\qquad a_j>0 .
```
记 $`U_i=1`$，其余 $`U_j`$ 独立均匀于 $`[0,1]`$，并置
```math
\begin{aligned}
F&=\mathbb E w(U),\quad q_j=\mathbb E[U_j\partial_jw(U)]\quad(j\ne i),
\qquad \bar g=\mathbb E\partial_i w(U)=F-\sum_{j\ne i}q_j,\\
W&=\sum_{j\ne i}a_jU_j^p,\qquad
\widehat q_j=\mathbb E\left[a_j U_j^p\int_0^1
 \frac{a_i\,dv}{(a_i+vW)^{1+\gamma}}\right].
\end{aligned}
```
这与[第一层的记号](../wall-prices/projection-rebate.md)一致，$`0\lt\widehat q_j\lt q_j`$。

在有界底集 $`D`$ 上给一个有界可测高度 $`f\gt0`$，视为沿 $`i`$ 方向从零开始的下图。令 $`y=x_{\widehat i}`$。固定除 $`i,j`$ 外的其余坐标，记底集在该 $`j`$ 截线上的长度为 $`L`$，高度超过 $`x`$ 的部分长度为 $`\ell(x)`$。置
```math
\begin{aligned}
h_p(v)&=\gamma\frac{1-v}{v}[1-(1-v)^p],\qquad 0<v\le1,\\
\Phi(z)&=
\begin{cases}
\gamma z,&z\le0,\\
h_p(e^{-z}),&z\ge0 ,
\end{cases}\\
T_\gamma(f)&=\gamma L^2+\int_0^\infty
     \ell(x)\Phi\!\left(\log\frac{x}{\ell(x)}\right)dx .
\end{aligned}
\qquad (1)
```
当 $`\ell=0`$ 时被积项取零。用 $`\mathcal T_j(f)`$ 表示把 $`T_\gamma`$ 对固定的那些坐标积分，$`\mathcal B_j(D)`$ 表示相应的 $`L^2`$ 积分，亦即 $`\int_D L_j^D\,dy`$，其中 $`L_j^D`$ 为过当前点的 $`j`$ 向底集截长。

**有上限的投影定理。** 在每一维都有
```math
\boxed{\displaystyle
\int_D w(f(y),y)\,dy
\ \ge\ \bar g\int_D f
+\sum_{j\ne i}q_j\mathcal B_j(D)
-\sum_{j\ne i}\widehat q_j\mathcal T_j(f).}
\qquad (2)
```
本篇没有使用 $`p`$ 的临界条件，也不要求 $`D`$ 是乘积集或 $`f`$ 自身单调。

## 2. 核函数的三个性质

令 $`K(x,l)=l\Phi(\log(x/l))`$，$`K(x,0)=0`$。当 $`l\le x`$ 时，
```math
K(x,l)=\gamma(x-l)\big[1-(1-l/x)^p\big].
```

1. $`0\le T_\gamma(f)\le\gamma L^2+(p-1)\int f`$，其中 $`\int f`$ 是该平面内沿底的积分。上界来自 $`h_p(v)\le p-1`$；下界只需看 $`0\lt x\lt L`$，因为此时 $`K(x,l)\ge\gamma L\log(x/L)`$ 对 $`0\le l\le L`$ 成立，后者积分为 $`-\gamma L^2`$。
2. $`K`$ 一次齐次，故平面的 $`T_\gamma`$ 随长度缩放为二次齐次。
3. 对 $`0\lt x\le1,\ 0\le l\le1`$，有
```math
\partial_l K(x,l)=
\begin{cases}
\gamma[(p+1)(1-l/x)^p-1], & l\le x,\\
\gamma[\log(x/l)-1], & l\ge x
\end{cases}
\ \ge\ \gamma(\log x-1).
\qquad (3)
```
两段在 $`x=l`$ 处导数一致，零长取右导数。特别是，靠近 $`l=0`$ 没有新的奇性。负半轴取 $`\gamma z`$ 而不是 $`z`$，是为了在接缝处配平。

## 3. 逐面计算

记 (2) 左侧减右侧为 $`\mathcal D_w(f)`$。对维数归纳，一维两边相等。将原下图与 $`(0,t)^n`$ 相交，对 $`\mathcal D_w`$ 求导；各面缩放到单位大小，以下除去了共同的 $`t^{n-1}`$。

为明确导数的含义，每个 $`\mathcal T_j`$ 都可写成对其余坐标的外积分，内层为 $`\gamma L(t)^2+\int_0^t K(x,\ell(x,t))\,dx`$。当底沿 $`j`$ 轴增长，$`L(t),\ell(x,t)`$ 是前缀截长，绝对连续，导数分别是该点入底和高度超过 $`x`$ 的指示数。当 $`t\le T`$ 时，$`\partial_lK`$ 的绝对值由常数乘 $`1+|\log(x/T)|`$ 控制，可积。外层每个点从其最大坐标等于 $`t`$ 起参与，拆成入场值和随后导数的积分，按 Fubini 求和即可。其余各项同[投影余量证明 §2](../wall-prices/projection-rebate.md)。例如当其他底坐标已经固定时，内层变上限积分可以写成
```math
\int_0^t K(x,\ell(x,x))\,dx+
\int_0^t\!\int_0^s \partial_l K(x,\ell(x,s))\,\mathbf1_{\{f(s)>x\}}\,dx\,ds ,
```
在底集外延 $`f=0`$。这分别对应顶面与侧面的贡献。因此各项局部绝对连续，导数按几乎处处理解，起始值为零。

### 3.1 法向面

在 $`x_i=t`$，设 $`S=\{u\in(0,1)^{n-1}:f(tu)\gt t\}`$（底集外延零）。令 $`g(u)=\partial_i w(1,u)`$，$`v_j`$ 为 $`S`$ 在 $`j`$ 方向的截长。投影项 $`\mathcal B_j`$ 在本面不增长。$`\mathcal T_j`$ 新增的正是 $`K(1,v_j)=v_jh_p(v_j)`$。所以非负导数等价于
```math
\int_S(\bar g-g)\le\sum_{j\ne i}\widehat q_j\int v_jh_p(v_j).
\qquad (4)
```
这里对任意面片都可以保留 $`\widehat q_j`$。因为 $`g`$ 逐轴非增，沿每一轴把 $`S`$ 向上压缩，左边不减。$`v h_p(v)=\gamma[(1-v)-(1-v)^{p+1}]`$ 凹，异轴截长在压缩后按凸序变得更分散，故右边不增。压缩保留已完成的其他轴上集性质，最后只须在上集上证明。此时 (4) 正是[法向证明 §3 式 (6)](../wall-prices/normal-price.md)，尚未使用任何关于错位费的标量假设。

### 3.2 切向面

在 $`x_k=t`$，$`k\ne i`$，以 $`u`$ 记除 $`i,k`$ 外的归一化坐标。令
```math
r(u)=\min\{1,f(y_k=t,y_{\widehat k}=tu)/t\},\quad D_0=\{r>0\}.
```
$`D_0`$ 上记 $`\rho\in[0,1]`$ 为底集原第 $`k`$ 向截长在 $`(0,t)`$ 内的长度除以 $`t`$。各项在此面的贡献为：

- 左侧成本为 $`\int_{D_0} w(r,1,u)`$，体积为 $`\int_{D_0} r`$。
- 若 $`j\ne i,k`$，$`\mathcal B_j,\mathcal T_j`$ 只从外层入场，给出低一维的 $`\mathcal B_j(D_0),\mathcal T_j(r)`$。
- $`\mathcal B_k`$ 来自截长平方，给出 $`2\int_{D_0}\rho`$。$`\mathcal T_k`$ 的贡献用 (3) 下界为
```math
\gamma\int_{D_0}\left[2\rho+\int_0^r(\log x-1)dx\right]
=\gamma\int_{D_0}[2\rho-2r+r\log r]
\ge -2\gamma\int_{D_0}(1-\rho).
\qquad (5)
```
最后一步由 $`2-2r+r\log r\ge0`$。该导数本身不必非负。

## 4. 为什么合并以后仍付得起？

令 $`w'(z,u)=w(z,z,u)`$，$`G(u)=w'(1,u)`$，$`\theta=a_k/(a_i+a_k)`$。用撇号表示低一维的量，以下各和只对 $`j\ne i,k`$。由[投影余量证明 §3](../wall-prices/projection-rebate.md)的分部积分和凸支撑，
```math
\begin{aligned}
F'&=F+q_k,\quad D_j=q_j-q'_j\ge0,\quad
\bar g'=\bar g+2q_k+\sum_j D_j,\quad
A=\theta\bar g'\ge 2q_k+\sum_jD_j,\\
\int_{D_0}G&\ge\bar g'|D_0|+\sum_j q'_j\mathcal B_j(D_0),\\
w(r,1,u)&\ge(1-\theta)w'(r,u)+\theta G(u),\qquad
(1-\theta)\widehat q'_j\le\widehat q_j .
\end{aligned}
```
特别是最后一个系数比较，在积分表示中只是 $`a_i+a_k+v(W-a_kU_k^p)\ge a_i+vW`$。

将 $`w'`$ 的归纳假设乘 $`1-\theta`$，加上 $`\theta`$ 倍的 $`G`$ 投影界。因 $`\mathcal T_j(r)\ge0`$，处理完 $`j\ne i,k`$ 的损失后，$`\mathcal D_w`$ 的本面贡献由 (5) 下界为
```math
\begin{aligned}
& A\int_{D_0}(1-r)
+(2q_k+\sum_j D_j)\int_{D_0}r
-2q_k\int_{D_0}\rho
-\sum_j D_j\mathcal B_j(D_0)
-2\gamma\widehat q_k\int_{D_0}(1-\rho)\\
&\qquad\ge 2(q_k-\gamma\widehat q_k)\int_{D_0}(1-\rho)
+\sum_j D_j\big[|D_0|-\mathcal B_j(D_0)\big]\ge0 .
\end{aligned}
```
这里用了 $`r\le1`$ 和 $`L_j^{D_0}\le1`$。零个剩余坐标时按单点质量 1 理解。逐面相加，再积分至整个下图已被包含，(2) 得证。

**使用范围。** 这个定理只管一层图。它不给出一般形状的最终结论；[两层证明](alternate.md)把它用于第二层，第一层另用原来的、带错位费的投影定理。
