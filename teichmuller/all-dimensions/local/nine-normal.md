# 9 维接触与 8 维至 6.42：法向、整环和负价预算

设 $`r=n-2`$。本页证明
```math
 \boxed{n=9,\quad 1<p\le R_9;\qquad n=8,\quad 1<p\le6.42}
```
两档的法向条件 (N)（含任意合并行）、环引理、第一层切向导数界与负补差的指数预算。这里不证明压底或两层合计，也不把 $`6.42`$ 当作 8 维的精确临界指数。

相对[上一档](ten-normal.md)，恢复 $`c=\log2,\ d=1/6`$，置 $`\theta=d/(c+d)`$，有 $`.19\lt\theta\lt.2`$。这次极小宽度段须用真正的矩形最小费，而不能只用对数界；短段凹性则要越过 $`p=6.25`$。所有十进小数均按有理数理解。

## 1. 同一份价格

截线 $`I`$ 的错位费和修正长度为
```math
 \delta(I)=\min_{\tau\ge0}\{c|I\setminus(0,\tau)|+d|(0,\tau)\setminus I|\},
 \qquad L(I)=|I|e^{-\delta(I)/|I|}.
```
空线的修正长度取零。令
```math
 M=.506,\qquad\kappa=.25,\qquad\lambda=4.80 .
```
因 $`\kappa M\lt1`$，下列对偶价格均有定义：
```math
 \begin{aligned}
 C_r(a)&=r[(1+a)\log(1+a)-a],\\
 E(a)&=\frac{\lambda}{\kappa^2}[(1-\kappa a)\log(1-\kappa a)+\kappa a],\\
 A(u)&=\max_{0\le a\le M}\{au-C_1(a)\},\\
 B(t)&=\max_{0\le a\le q}\{a(t-t_0)-E(a)\},\\
 H(t)&=t+B(t)\quad(t\ge0),\qquad \Psi(u)=1+u+A(u)-B(-u).
 \end{aligned}\qquad (1)
```

| $`n`$ | $`r`$ | $`q`$ | $`t_0`$ | 指数上界 |
|---:|---:|---:|---:|---:|
| 9 | 7 | $`(.505,.506)`$ | $`(.261,.262)`$ | $`R_9\lt6.410`$ |
| 8 | 6 | $`.506`$ | $`.24`$ | 给定 $`p\le6.42`$ |

第一行不能在区间内任取。令 $`v_*`$ 为 9 维在 $`p=R_9`$ 的矩形接触宽度，$`u_*=\log(2/v_*)`$，取
```math
 q=e^{u_*/7}-1,\qquad t_0=T_7(q),\qquad
 T_r(a)=(C_r(a)-E(a))/a\ (a>0),\qquad T_r(0)=0 .\qquad (2)
```
§§2–4 不预设接触点的位置，先用预备价排除长段，再确定真实参数。第二行不需要接触点。

$`A`$ 在负侧为零，在正侧取 $`e^u-1-u`$ 至 $`\log(1+M)`$ 后沿切线延伸。因此 $`0\le A'(u)\le\min\{M,(e^u-1)_+\}`$。由 $`E'(a)=-(\lambda/\kappa)\log(1-\kappa a)`$，置 $`w=\kappa(t-t_0)_+/\lambda`$，有
```math
 B'(t)=\min\{q,(1-e^{-w})/\kappa\},\qquad
 B(t)=\frac{\lambda}{\kappa^2}(w-1+e^{-w})\quad((1-e^{-w})/\kappa\le q).
```
达到斜率 $`q`$ 后 $`B`$ 沿切线延伸；在 $`t\le t_0`$ 时 $`B`$ 为零。两补差都一阶连续，各光滑段均有
```math
 \boxed{0\le B'\le.506,\qquad 0\le B''\le(1-.25B')/4.80.}\qquad (3)
```

## 2. 对偶费与整环

只要 $`q\le M`$ 且 $`T_r(a)\le t_0`$ 对所有 $`0\le a\le q`$ 成立，逐项比较 (1) 中的仿射函数就有
```math
 B(t)\le rA(t/r)\qquad(t\in\mathbb R).\qquad (4)
```
由 $`a^2 T_r'(a)=\int_0^a x[C_r''(x)-E''(x)]\,dx`$，
```math
 T'_r(a)=\int_0^1 s\left(\frac r{1+as}-\frac{\lambda}{1-\kappa as}\right)\,ds
```
递减。对数的有理界给
```math
 T'_7(.506)>.015,\qquad .261<T_7(.505)<T_7(.506)<.262 .
```
故第一行的 $`q`$ 定位后即有 (4)。定位之前先取 $`q=.506,\ t_0=.262`$ 的预备价，同样满足 (4)。

对第二行，若 $`0\le a\le.05`$，用 $`C_6''\le6,\ E''\ge\lambda`$ 得 $`T_6(a)\le(6-\lambda)a/2\lt.24`$。若 $`.05\le a\le.506`$，用 $`C_1(a)\ge a^2/[2(1+a)]`$ 得
```math
 T_6(a)=T_7(a)-C_1(a)/a\le.262-\frac{.05}{2(1+.05)}<.24 .
```
所以第二行也有 (4)。

于是[环引理](actual.md) §4 直接适用。设普通正步合计 $`X`$，返回固定面的步长为 $`s`$（内部环置零），负步为 $`-t_i`$。由 $`A`$ 凸非减且 $`A(0)=0`$ 得超可加性；再用 $`A'\le1`$ 及普通正步至多 $`r`$ 条，补零后取 Jensen：
```math
 \sum_i B(t_i)\le rA((X+s)/r)\le rA(X/r)+s
 \le\sum_{\rm 普通正步} A(u)+s .
```
返回边保留 $`2/L_i`$ 原价，支付 $`2(e^s-1)-s\ge s`$。

## 3. 末端线的长段

写 $`\gamma_p=1-1/p,\ h_p(v)=\gamma_p(1-v)[1-(1-v)^p]/v`$。要证
```math
 h_p(v)\le H(t),\qquad
 t=-\log v+\min\{c,d(1-v)/v\},\quad 0<v\le1 .\qquad (5)
```
在 $`v\ge\theta`$ 时 $`t=-\log v+d(1-v)/v\le\log(2+2c/d)\lt2.34`$。有
```math
 \frac{1-\exp[-\kappa(2.34-.24)/\lambda]}{\kappa}<.505,
```
故此段不触斜率帽。两档及预备价共用 $`P=6.42,\ b=.262`$。只要 $`p\le P,\ t_0\le b`$，即有
```math
 h_p(v)\le h_P(v),\qquad
 B(t)\ge Q(t)=\frac{\lambda}{\kappa^2}(y-1+e^{-y}),\qquad y=\kappa(t-b)_+/\lambda .
```
当 $`1/2\le v\lt1`$，用 $`-v\log v/(1-v)\ge\log2`$ 和 $`\gamma_P\lt\log2+d`$ 得 $`h_P(v)\lt t`$；$`v=1`$ 时 (5) 取等。

对 $`\theta\le v\le1/2`$，令
```math
 g(v)=v[t+Q(t)]-\gamma_P(1-v)[1-(1-v)^P] .
```
把 $`t=-\log v+d(1-v)/v`$ 和 $`Q`$ 延伸至 $`[.19,.5]`$，仅用于插值。$`g`$ 一阶连续，在光滑段
```math
 g''(v)=\frac{Q''(t)(1+d/v)^2-1-Q'(t)}v
        +(P^2-1)(1-v)^{P-1}
 <(6.42^2-1)\cdot.81^5<15 ,
```
因为 $`1+d/v\lt2,\ 4/\lambda\lt1,\ Q''\le1/\lambda,\ Q'\ge0`$。在各节点 $`v=j/100,\ 19\le j\le50`$ 用
```math
 \underline t=10^{-10}\left\lfloor10^{10}
 \left(\sum_{i=1}^{64}(1-v)^i/i+d(1-v)/v\right)\right\rfloor
```
代替 $`t`$，再把 $`Q(\underline t)`$ 的指数换成 13 阶 Taylor 下界，均有 $`g\gt.0008`$。因 $`g-15v^2/2`$ 凹，端点弦给整个区间
```math
 g>.0008-\frac{15}{8\cdot100^2}=\frac{49}{80000}>0 .\qquad (6)
```

**排除长段上的矩形接触。** 置 $`u=\log(2/v), F(u)=7(e^{u/7}-1)`$。当 $`v\ge\theta\gt2^{1-7}`$，9 维的[矩形最小费](../../high-limit/rect-limit.md)就是 $`F(u)`$。取 §2 的预备价，由 $`u\ge t`$ 得
```math
 F(u)\ge t+7A(t/7)\ge t+B(t)\ge h_P(v).
```
$`v\lt1`$ 时末步严格，$`v=1`$ 时 $`u\gt0=t`$ 故首步严格。这一步未使用接触点位置。

## 4. 短段的凹性及接触

当 $`0\lt v\le\theta`$，$`t=u=\log(2/v)\gt\log10\gt2.3`$。令 $`x=1-v,\ f_p(u)=h_p(2e^{-u})`$，有
```math
 f_p'(u)=\gamma_p[(1-x^p)/v-px^p].
```
括号在 $`p=1`$ 等于 $`v`$，对 $`p`$ 的导数为 $`x^p[(1/v+p)(-\log x)-1]\gt0`$，故 $`f_p'`$ 随 $`p`$ 增加。

**跨过 6.25。** 对 $`6.4\le p\le6.42`$ 和全部 $`u\ge\log10`$，
```math
 \frac{f_p''(u)}{\gamma_p}
 =\frac{1-x^p}{v}-p x^{p-1}(1+pv)
 \le\frac p2[1-x^{p-1}(1+2pv)]\le0 .
```
第一步用 $`\int_x^1 s^{p-1}ds`$ 的梯形上界。第二步因 $`(1-v)^{p-1}(1+2pv)`$ 的导数符号为 $`p+1-2p^2v`$，在 $`[0,1/5]`$ 只须看两端。左端值为 1；右端由 $`p-1\lt5+1/2`$ 和 $`.89^2\lt.8`$ 得下界 $`(4/5)^5\cdot.89(1+2\cdot6.4/5)\gt1`$。更低指数只用 $`h_p`$ 随 $`p`$ 增加。

**9 维。** 令 $`G_p=F-f_p`$，则在上述范围 $`G_p''\ge e^{u/7}/7\ge1/7`$。当 $`1/64\le v\le\theta`$，$`G_p`$ 正是矩形最小费减去损失。若 $`v\lt1/64`$，仅用 $`7\log2`$ 已不足以盖住 $`p-1`$；改用[矩形最小费公式 (4)](../../high-limit/rect-limit.md) 第一支：
```math
 8[(4/v)^{1/8}-1]-1>8(2-1)-1=7>5.42\ge h_p(v) .
```

取 $`P_-=6.409,\ P_+=6.410,\ u_0=\log(2/.114),\ u_1=\log(2/.1142)`$。由有理幂比较得
```math
 \begin{gathered}
 G_{P_-}(u_0)>.00013,\quad |G'_{P_-}(u_0)|<.0008,\quad G_{P_+}(u_0)<-.00032,\\
 G'_{P_+}(u_0)>.00037,\qquad G'_{P_-}(u_1)<-.0011 .
 \end{gathered}\qquad (7)
```
由二阶导数下界，$`G_{P_-}`$ 在整个 $`u\ge\log10`$ 上至少为
$`G_{P_-}(u_0)-7G_{P_-}'(u_0)^2/2\gt.00013-7(.0008)^2/2\gt0`$。
结合 §3、极小宽度段和 (7) 的负见证，有 $`P_-\lt R_9\lt P_+`$。阈值接触必在短段的 $`F`$ 分支内部，且严格凸性保证唯一。由 $`G'_p`$ 随 $`p`$ 递减和 (7) 第二行得 $`.114\lt v_*\lt.1142`$。再用
```math
 (1+.505)^7<2/.1142<2/.114<(1+.506)^7
```
即得 §1 的 $`q`$ 区间，进而由 §2 得 $`t_0`$ 区间及 (4)。

令 $`R=R_9`$。在 $`u_*`$，$`f_R`$ 与 $`F`$ 的值和导数相同。由凹性、(2) 及 (1) 中 $`a=q`$ 这一支，
```math
 f_p(u)\le f_R(u)\le (1+q)u-C_7(q)
 =u+q(u-t_0)-E(q)\le H(u) .
```
故一条公切线支付完整短段。实际上 $`u_*-t_0-E'(q)=qT'_7(q)\gt0`$，即接触时已在 $`B`$ 的直线段上。

**8 维。** 取 $`P=6.42,\ q=M=.506,\ t_0=.24`$。有
```math
 H(u)\ge(1+q)u-qt_0-E(q)>(1+q)u-.764 .
```
在 $`u_c=\log(2/.1135)`$，级数及有理幂核验给
```math
 2.869<u_c<2.90,\qquad f_P(u_c)<3.552,\qquad 1.505<f'_P(u_c)<1+q .
```
对全部 $`u\ge\log(2/\theta)`$，由凹性得
```math
 \begin{aligned}
 f_p(u)&\le f_P(u_c)+f'_P(u_c)(u-u_c)\\
 &\le3.552+(1+q)(u-2.869)+.001\cdot.60\\
 &<(1+q)u-.764<H(u).
 \end{aligned}
```
当 $`u\lt u_c`$ 时换斜率只损失 $`.001(u_c-u)\lt.001\cdot.60`$。这完成两档的 (5)。

## 5. 不规则线、切向导数及指数预算

**不规则线与法向。** 沿用 [actual.md §3](actual.md) 的边际及两端弦归约。最优前缀为空或整段时直接用 (5)；内部前缀时，记该文连接两端的仿射错位费为 $`a_0x+b_0`$，则 $`0\le b_0/x\le c+d`$。置 $`\xi=-\log x+a_0+b_0/x`$。因为 $`1+c+d\lt2`$、$`4/\lambda\lt1`$，由 (3) 得
```math
 [xH(\xi)]''=\frac{B''(\xi)(1+b_0/x)^2-1-B'(\xi)}x
 \le (4/\lambda-1)/x<0
```
在各光滑段成立。一阶导数连续，端点弦有效；结合该文式 (5) 得
```math
 \boxed{\int_S(G-g)\le\sum_{j\ne i}\widehat q_j\int_S H(-\log L_j).}\qquad (N)
```
其中 $`g`$ 恢复为实际行在自身面上的法向导数。这一步不依赖实际行的变量个数，故对任意合并行同样成立。

**第一层切向导数。** [paths.md §2](paths.md) 式 (6)–(7) 的正向补差保持原估计。沿用[第一层余量](lower.md) §2，令
```math
 \xi(\beta)=\min\{c,d(1-\beta)/\beta\},\quad Z(\beta)=-\log\beta+\xi(\beta),
 \quad S(t)=\min\left\{M,\frac{1-e^{-\kappa(t-.24)_+/\lambda}}{\kappa}\right\}.
```
旧线高度不超过 1，比较空集和整段得 $`\delta_x/\beta\le\xi(\beta)`$，故旧线负侧斜率的自变量不超过 $`Z(\beta)`$。由 $`B'\le S`$ 及 $`S`$ 非减，只须证
```math
 (1+\xi(\beta))S(Z(\beta))\le\beta-1-\log\beta\qquad(0<\beta\le1).\qquad (8)
```
$`\beta\ge.85`$ 时 $`Z\le-\log(.85)+3d/17\lt.24`$，左端为零。$`\beta\le.1`$ 时右端至少为 $`3c-1\gt(1+c)M`$。中间按 $`[j/40,(j+1)/40]`$，$`j=4,\ldots,33`$ 分 30 片，左式取左端，右式取右端，负指数用 13 阶下界，逐片右减左均大于 $`.004`$。故旧线负侧的附加斜率可支付，切向导数贡献仍至多为 2。

**大高度指数预算。** 由 $`B'\le\min\{M,(t-.24)_+/\lambda\}`$ 及 $`.24+\lambda M/2\gt1`$，
```math
 B(t)\le D_0(t)=\int_0^t\min\{M,(x-.24)_+/\lambda\}\,dx
 \le M(t-1+e^{-t})\qquad(t\ge0).\qquad (9)
```
后一式在 $`t\le.24`$ 显然；在 $`t\ge.24+\lambda M`$ 用 $`D_0(t)=M[t-.24-\lambda M/2]`$。中段右减左的导数为 $`M(1-e^{-t})-(t-.24)/\lambda`$，它凹，左端正、右端负，故原差的最小值在端点。

## 6. 复算

[verify_nine_normal.py](verify_nine_normal.py) 只用标准库，复用 [15 维脚本](verify_fifteen_normal.py) 的有理幂、正指数与交错对数界及 [13 维脚本](verify_thirteen_normal.py) 的负指数下界和正项对数级数。默认对 (6) 两档共同认证 31 个闭区间，加密两次为 124 个。(8) 另用 30 个闭区间。脚本不依赖数值求出的接触点，不验证几何归约、压底或两层合计。

~~~sh
python -B verify_nine_normal.py
python -B verify_nine_normal.py --refine 2
~~~
