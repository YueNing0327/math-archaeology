# 六维法向和切向：保留返回边的曲率及旧格未花的额度

**局部定理。** 取 $`n=6,\ 1\lt p\le R_6`$，$`R_6`$ 为[矩形门槛](../../high-limit/rect-limit.md)。对
```math
 c=\log2,\quad .157\le d\le1/6,\quad
 Q=1.04715,\quad Q\le M\le1.1,\quad F=1+M
```
给出同一份价格，满足法向 (N)（含任意合并行）、环引理、第一层压底图的切向导数界、负价指数预算和跨层边际落差界 $`\mu=.86`$。这里不证明两层总预算。各小数均为有理数。

相较于[七维拼接价](seven-next-normal.md)，六维矩形接触处的斜率已超过 2。回到固定面的边不能只按步长的线性部分估计；这里直接使用全额返回费的对偶函数。切向导数则在[七维新线退费](seven-rebate.md)之外，再使用处于负坡的旧点没有花掉的正坡预算。

## 1. 返回边的对偶费用

依旧取
```math
 C(a)=(1+a)\log(1+a)-a,\quad
 A(u)=\max_{0\le a\le M}\{au-C(a)\},\quad
 \Psi(u)=1+u+A(u)-B(-u),\quad H(t)=t+B(t).
```
$`A`$ 在负半轴为零，$`A'(u)=\min\{M,(e^u-1)_+\}`$。沿用 [actual.md 式 (6)](actual.md) 的环账。扣过线性步长和首尾相消的常数后，返回固定面的步 $`s\ge0`$ 还支付 $`J(s)=2(e^s-1)-s`$。其对偶费用为
```math
 C_{\mathrm{ret}}(a)=\sup_{s\ge0}[as-J(s)]=
 \begin{cases}
 0,&0\le a\le1,\\
 (1+a)\log((1+a)/2)-(a-1),&a\ge1 .
 \end{cases}
```
令
```math
 \mathcal B(t)=\max_{0\le a\le Q}\{at-4C(a)-C_{\mathrm{ret}}(a)\}.
```
若 $`B`$ 凸非减、$`B(0)=0,\ B\le\mathcal B`$，则整环非负。确实，普通正步至多四个：过固定面时去掉首末两边；不过固定面时至多五边且在非零环上至少有一步下降。设普通正步之和为 $`X`$，负步为 $`-t_i`$，内部环令 $`s=0`$。用 $`B`$ 的超可加性、逐个 $`a`$ 用对偶界、再对 $`A`$ 用补零 Jensen，
```math
 \sum_i B(t_i)\le B(X+s)\le\mathcal B(X+s)
 \le4A(X/4)+J(s)\le\sum_{\rm 普通正步}A(u)+J(s).
```
这里不需要 $`A'\le1`$。特别地取 $`s=0`$ 得 $`B(t)\le4A(t/4)\le e^t-1-t`$ 对 $`t\ge0`$ 成立。

写 $`t_2=5\log(1+Q)-c`$。求导得
```math
 t+\mathcal B(t)=
 \begin{cases}
 4(e^{t/4}-1),&0\le t\le4c,\\
 5(e^{(t+c)/5}-1)-1,&4c\le t\le t_2,\\
 (1+Q)t-[4C(Q)+C_{\mathrm{ret}}(Q)],&t\ge t_2.
 \end{cases}\qquad (1)
```
前两支恰是 $`t=\log(2/v)`$ 下的真实矩形最小费用；最后一支在 $`t_2`$ 处由第二支相切延续。

## 2. 负价的拼接

设
```math
 j=.535,\quad K=.52,\quad t_1=4\log(1+j),\quad
 b_1=.35/3-.06/4,\quad m_1=.29,
```
```math
 K_1=\frac{(j-m_1)^2}{2[b_1-j+4C(j)]},\qquad
 t_a=1+\frac{j-m_1}{K_1}.
```
有 $`.518\lt K_1\lt K,\ 1\lt t_a\lt1.475\lt t_1\lt4c\lt t_2`$。在负半轴 $`B=0`$，在正半轴取
```math
 B(t)=
 \begin{cases}
 .35t^3/3-.06t^4/4,&0\le t\le1,\\
 b_1+m_1(t-1)+K_1(t-1)^2/2,&1\le t\le t_a,\\
 jt-4C(j),&t_a\le t\le t_1,\\
 \mathcal B(t),&t\ge t_1 .
 \end{cases}\qquad (2)
```
$`K_1`$ 的选择使 $`t_a`$ 处的值和斜率相接；后面的直线正是 $`\mathcal B`$ 在 $`t_1`$ 处的切线。因此 $`B`$ 凸非减、一阶连续。第一段 $`B''=.70t-.18t^2\le K`$，末段的两段指数分别满足 $`B''=(1+B')/4`$ 及 $`B''=(1+B')/5`$。于是全局
```math
 0\le B'\le Q,\qquad 0\le B''\le K\quad\text{（光滑段）}.
```

核对环上界。$`t\le1`$ 的非负部分有 $`B(t)\le.35t^2/3\lt t^2/8\le\mathcal B(t)`$（零点取等）。在 $`[1,t_a]`$ 上 $`\mathcal B''\le(1+j)/4\lt K_1`$，故 $`\mathcal B-B`$ 凹，两端非负；在 $`[t_a,t_1]`$ 用切线。这样 (2) 在全轴满足 §1 的环引理。

又 $`B'(t)\le\min(Q,Kt)`$ 对 $`t\ge0`$ 成立。因 $`Q/(2K)\gt1`$，
```math
 B(t)\le\int_0^t\min(Q,Kx)\,dx\le Q(t-1+e^{-t})\le M(t-1+e^{-t}).\qquad (3)
```
中间比较在 $`t\ge Q/K`$ 直接用直线。之前右减左的导数为 $`Q(1-e^{-t})-Kt`$，它凹且起点为零、终点为负，故原差的最小值在两端。

## 3. 法向末端线与矩形接触

用 $`\gamma_p=1-1/p,\ \theta=d/(c+d)`$，有 $`.18\lt\theta\lt.2`$。所需比较为
```math
 h_p(v)=\gamma_p(1-v)[1-(1-v)^p]/v\le H(t),
 \quad t=-\log v+\min\{c,d(1-v)/v\},\quad0<v\le1 .\qquad (4)
```
记 $`P_-=7.91633,\ P_+=7.916331`$。

**长段 $`v\ge\theta`$。** 先取 $`p=P_+`$，把 $`t`$ 换成较小的 $`t_*=-\log v+.157(1-v)/v`$。当 $`v\ge.6`$ 时 $`-v\log v/(1-v)\gt3/4`$（在 1 取极限），且 $`\gamma_{P_+}\lt3/4+.157`$，足以比较。其余考察稍大的 $`[.18,.6]`$。置
```math
 g(v)=vH(t_*)-\gamma_{P_+}(1-v)[1-(1-v)^{P_+}] .
```
在光滑段，
```math
 g''(v)=\frac{B''(t_*)(1+.157/v)^2-1-B'(t_*)}{v}
 +(P_+^2-1)(1-v)^{P_+-1}
 \le(4K-1)/.18+(P_+^2-1)\cdot.82^6<26.
```
因 $`g`$ 一阶连续，逐片用两端较小值减 $`26(\Delta v)^2/8`$ 得下界。[定向证书](verify_six_normal.py)以 27 个闭区间得 $`g\gt.0002`$。

长段也不可能是矩形接触所在。此时 $`v\gt1/8`$，矩形费用为 $`4(e^{u/4}-1)`$，其中 $`u=\log(2/v)\ge t`$，故由 §1 它至少为 $`H(t)`$。上述比较在 $`v\lt1`$ 严格；在 $`v=1`$ 时 $`u\gt0=t`$。

**短段。** 令 $`u=\log(2/v)`$，$`f_p(u)=h_p(2e^{-u})`$。在 $`P_-\le p\le P_+`$、$`u\ge\log10`$ 上，$`f_p`$ 凹。按 [seven-normal.md §3](seven-normal.md) 的二等分梯形界，只须验
```math
 (1-v)^{1-p}+2\left(\frac{1-v/2}{1-v}\right)^{p-1}\le3+4pv.
```
左侧凸，故只验 $`0,1/5`$；在零点取等，在另一端用
$`(5/4)^7+2(9/8)^7\lt3+4P_-/5`$。另有
```math
 f'_p(u)=\gamma_p[(1-(1-v)^p)/v-p(1-v)^p]
```
随 $`p`$ 增加，理由同所引原文。

为定位接触，用 (1) 前两支定义真实矩形费 $`W(u)`$，**第二支一直延伸到无穷**。在 $`4c`$ 处值为 4、斜率为 2。故 $`G_p=W-f_p`$ 一阶连续，且 $`G_p''\ge1/4`$ 于各光滑段（第二支 $`W''\ge2/5`$）。令
```math
 v_0=.111255,\quad v_1=.111256,\quad u_i=\log(2/v_i).
```
两点均在 $`v\lt1/8`$ 分支。有理区间验证
```math
 \begin{aligned}
 &G_{P_-}(u_0)>1.3\cdot10^{-7},\qquad
 0<G'_{P_-}(u_0)<5\cdot10^{-6},\\
 &G_{P_+}(u_0)<-2.6\cdot10^{-7},\qquad
 G'_{P_+}(u_0)>4\cdot10^{-6},\qquad G'_{P_-}(u_1)<-8\cdot10^{-6}.
 \end{aligned}
```
第一行推出 $`G_{P_-}(u)\ge G_{P_-}(u_0)-2G'_{P_-}(u_0)^2\gt0`$。由长段严格比较、负见证、严格凸性与导数单调性，故
```math
 \boxed{7.91633<R_6<7.916331,\qquad .111255<v_*<.111256 .}
```
唯一接触在末宽不满 1 的分支，$`q_*=(4/v_*)^{1/5}-1`$ 满足 $`1\lt q_*\lt Q`$。当 $`v\le\theta`$ 时 $`t=u\ge\log10\gt t_1`$。于是由公切线和对偶定义
```math
 h_p(v)\le f_{R_6}(u)\le(1+q_*)u-4C(q_*)-C_{\mathrm{ret}}(q_*)\le H(u),
```
这就证明了 (4) 对所有 $`1\lt p\le R_6`$ 成立。

## 4. 不规则线：在自变量中保留仿射截距

沿 [actual.md §3](actual.md) 的两端弦，连接 $`(u,cu),(w,d(1-w))`$，其中 $`u\le\theta\le w`$、$`u\lt w`$。记弦为 $`a_0x+b_0`$，则 $`0\le b_0\le d`$，$`a_0\ge-d`$，$`R=b_0/x\le c+d`$。前两点由两端相较于直线 $`d(1-x)`$ 的位置直接得出。置 $`\xi=-\log x+a_0+R`$，则
```math
 R e^R=b_0 e^{\xi-a_0}\le d e^{\xi+d},
 \qquad
 [xH(\xi)]''=\frac{B''(\xi)(1+R)^2-1-B'(\xi)}x .
```
若 $`\xi\le1`$ 则 $`R\lt.38`$；若 $`\xi\le1.5`$ 则 $`R\lt.53`$。因此第一段 $`K(1+R)^2\lt K(1+.38)^2\lt1`$；在 $`1\le\xi\le1.5`$，$`K(1+R)^2\lt K(1+.53)^2\lt1+.29\le1+B'(\xi)`$。此后 $`B''\le(1+B')/4`$ 且 $`1+R\lt1.86\lt2`$。故该弦所需的凹性全程成立；一阶导数连续，必要时在 $`x=0`$ 作连续延拓。与 (4) 合用，按所引原文式 (5) 得法向条件
```math
 \int_S(G-g)\le\sum_{j\ne i}\widehat q_j\int_S H(-\log L_j).
 \qquad (N)
```
这里 $`g`$ 恢复为自身面上的实际法向导数，$`L_j`$ 用本页的 $`c,d`$。这一步不依赖实际变量个数，任意合并行仍可用同一套价格。

## 5. 第一层切向：旧格也有一份退费

用 [paths.md §2](paths.md) 式 (6) 的面导数。新线高 $`r\in(0,1]`$，$`t=-\log r`$。在高度 $`0\lt x\lt r`$，旧线高 $`h=h(y)`$，$`B_x=\{y:h(y)\gt x\}`$，$`\beta=|B_x|,\ \xi=\delta(B_x)/\beta`$，取
```math
 T=-\log\beta+\xi,\qquad m=B'(T),\qquad E(t)=e^t-1-t .
```
$`r=0`$ 时没有新贡献。新线用 $`E(t)`$ 代替实际补差后，留下的额度为
```math
 R_{\mathrm{new}}=E(t)-A(t-T)+B(T-t)\ge
 \begin{cases}
 B(T)-mt+t^2/2,&t\le T,\\
 B(T),&t\ge T .
 \end{cases}\qquad (5)
```
第一行由凸性，第二行用 $`E(t)-E(t-T)\ge E(T)\ge B(T)`$。

**旧格未用的额度。** 原文式 (7) 给旧线正坡在每个 $`x\lt r`$ 上预留
$`\int_{B_x}(1/h-1)\,dy`$，而总预算用 $`\int_0^1\int_{B_x}(1/h-1)\,dy\,dx\le1-\int_0^1\beta\,dx`$。代入面导数后，除 (5) 外还剩
```math
 \int_0^r(\beta-1-\log\beta+\dot\delta_x)\,dx+\int_r^1\beta\,dx,
 \qquad\dot\delta_x\ge0 .
```
这里还未付旧线的负坡。保留最后一项并写成
```math
 \int_r^1\beta(x)\,dx=\int_0^r\int_{B_x}(h/r-1)_+\,dy\,dx .
```
在旧线取负坡的点，原正坡的 $`1/h-1`$ **完全没有使用**，故连同上式可付
```math
 1/h-1+(h/r-1)_+\ge 2/\sqrt r-2\ge t .
```
前一步在 $`h\ge r`$ 用算术几何平均，在 $`h\lt r`$ 用 $`1/h\ge1/r`$。旧负坡的自变量至多为 $`T`$，乘数至多 $`1+\xi`$；原文的旧点平均按 $`dy/\beta`$ 计算。故扣过这笔额度后，旧点附加费用在每一层至多
```math
 \big[(1+\xi)m-\beta t\big]_+ .
```
确切地说，负坡格在平均前可以减 $`\beta t`$，其他格已经由正坡预算覆盖；乘负坡格的比例后不超过正部。这一步没有假定整层都处于负坡。

若正部为零，(5) 左侧本身非负即足够。否则对 $`t\le T`$ 使用
$`(m-\beta)t-t^2/2\le(m-\beta)_+^2/2`$，对 $`t\ge T`$ 用 (5) 第二行，只须
```math
 \boxed{(1+\xi)m+\tfrac12(m-\beta)_+^2-B(T)\le\beta-1-\log\beta.}\qquad (6)
```
相较于 [seven-rebate.md 式 (2)](seven-rebate.md)，二次项中的 $`m`$ 换成了 $`(m-\beta)_+`$。左侧对 $`\xi`$ 的导数为 $`[1+\xi+(m-\beta)_+]B''(T)\ge0`$，故可把 $`\xi`$ 换成 $`\min\{c,(1-\beta)/(6\beta)\}`$。

* $`\beta\le.05`$：直接用未退费的上界 $`(1+c)Q\lt\log20-.95`$。
* $`\beta\ge.98`$：令 $`s=1-\beta`$，有 $`T\le(7/6)s/(1-s)\lt1`$，$`m\le.35T^2\lt\beta`$，故 $`(1+\xi)m\le s^2/2\le\beta-1-\log\beta`$。
* 中段用 (6)。$`\beta-1-\log\beta+B(T)`$ 取每片右端下界，$`(1+\xi)m+(m-\beta)_+^2/2`$ 取左端上界。974 个闭区间上右减左均大于 $`10^{-6}`$。

所以切向导数贡献不超过 2。正向 $`0\le A'\le(e^u-1)_+`$，不需要 $`A'\le1`$。合用 (N) 之后 [paths.md §3](paths.md) 的合并归纳给出该文式 (5)。

## 6. 冻结标签下的边际落差

沿用 [seven-next-normal.md §4](seven-next-normal.md) 的嵌套背景比较，记
```math
 z=\log(\ell_Y/\ell_X),\qquad r=e^{-z},\qquad
 U=1.86,\qquad V=1+(U-1)r,\qquad T=z+U-V .
```
对每个旧格，若旧附加斜率为 $`m`$、新附加斜率至少为 $`h\in[0,m]`$，则连同线性部分，平均前的差额至多 $`Um-z-rVh`$。旧自变量非负时 $`h=m`$ 可取，故用 $`1.1(U-rV)-z`$。旧自变量负时有 $`m\le Q,\ h=(m-KT)_+`$ 可取，对 $`m`$ 取上端得
```math
 D_Q(z)=UQ-z-rV(Q-KT)_+ .
```
两式均凹：$`T'=V,\ T''=1-V\le0`$，故 $`(Q-KT)_+`$ 和 $`rV`$ 均非负、非增、凸。第一式在 $`.75`$ 处的切线斜率为负，截距小于 $`.86`$。第二式在 $`.45,.95`$ 处小于 $`.86`$，且斜率分别为正、负，所以这两点以外都成立。

在 $`.45\le z\le.95`$ 上，$`m\le j`$ 时 $`Uj-z\lt.86`$。对 $`m\gt j`$，原负价自变量至少是
```math
 w(m)=\begin{cases}
 4\log(1+m),&m\le1,\\
 5\log(1+m)-c,&m\ge1.
 \end{cases}
```
因此可取 $`h=B'(w(m)-T)`$，包括新标签越过零点的情况。该 $`h`$ 对 $`m`$ 的 Lipschitz 常数至多 $`4K/(1+j)`$，因为 $`5/2\lt4/(1+j)`$。由 $`e^{-.45}4K/(1+j)\lt1`$，仍可把 $`m`$ 放大至 $`Q`$。于是：

* 若 $`.45\le z\le.90`$，则 $`t_a\le t_2-T\le4c`$，所以 $`h\ge\exp((t_2-T)/4)-1`$（平台段同样成立）。用此下界形成的上包络凹，在 $`.654`$ 处的切线在本段两端均小于 $`.859936`$。
* 若 $`.90\le z\le.95`$，则 $`1\lt t_2-T(.95)\lt t_a`$，故 $`h\ge j-K(t_a-t_2+T(.95))`$。用 $`z\ge.90`$ 和 $`rV`$ 在 $`.95`$ 的下界即得差额小于 $`.86`$。

对上述切线的有理比较用 $`(Um-z-rVh(T))'=-1+r(2V-1)h-rV^2h'`$。由 [nine-marginal.md §3](nine-marginal.md) 的配对论证，误差只计一次：
```math
 \mathcal H_H^*-\mathcal P(H)\ge
 \mathcal H_{H^\circ}^*-\mathcal P^\circ
 -.86\int\min(l,A_0v)\,dy,\qquad A_0=2c/d .
```
其中 $`v=\delta(I)/(2c)`$，纵线分母按原图冻结。此为局部比较，不是对全体形状的两层合计。

## 7. 复算

[verify_six_normal.py](verify_six_normal.py) 复用定向整数区间运算及闭区间二分。加密两次后法向长段 108 片，切向退费 3896 片，认证余量分别至少 $`.000309683713`$、$`.000008241890`$。几何归约及对偶推导由上文给出，不是脚本验证的对象。

~~~sh
python -B verify_six_normal.py
python -B verify_six_normal.py --refine 2
~~~
