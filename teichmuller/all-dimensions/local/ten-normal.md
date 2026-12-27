# 10 维接触与 9 维至 6.21：法向、整环及两项负价预算

设 $`r=n-2`$。本页证明
```math
 \boxed{n=10,\quad 1<p\le R_{10};\qquad
        n=9,\quad 1<p\le6.21}
```
两档均有法向条件 (N)（含任意合并行）、环引理、第一层切向导数界及负补差的指数预算。这里不证明冻结标签压底或两层合计，也不把 9 维的 $`6.21`$ 当作其精确临界指数。

相较于 [11 维法向证明](eleven-normal.md)，本页改用 $`d=.173`$ 和变曲率价格。要特别处理两处：不规则线的弦不能统一用 $`4\sup B''\lt1`$；支付切向导数时也不把负侧的指数斜率直接换成线性上界。全部十进小数均为精确有理数。

## 1. 价格

取 $`c=\log2,\ d=.173,\ \theta=d/(c+d)`$，有 $`.19\lt\theta\lt.2`$。错位费、修正长度定义为
```math
 \delta(I)=\min_{\tau\ge0}\{c|I\setminus(0,\tau)|+d|(0,\tau)\setminus I|\},
 \qquad L(I)=|I|e^{-\delta(I)/|I|}.
```
空线的修正长度为零。取
```math
 M=.431,\qquad \kappa=1.58,\qquad\lambda=3.125 .
```
因 $`\kappa M\lt1`$，下式的对数均有定义：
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
| 10 | 8 | $`(.430,.431)`$ | $`(.599,.600)`$ | $`R_{10}\lt6.209`$ |
| 9 | 7 | $`.431`$ | $`.58`$ | 给定 $`p\le6.21`$ |

第一行不能在区间内任取。令 $`v_*`$ 为 10 维在 $`p=R_{10}`$ 的矩形接触宽度，$`u_*=\log(2/v_*)`$，取
```math
 q=e^{u_*/8}-1,\qquad t_0=T_8(q),\qquad
 T_r(a)=(C_r(a)-E(a))/a\ (a>0),\qquad T_r(0)=0 .\qquad (2)
```
下文先用预备价定位这个接触点，再确定第一行的真实参数；第二行不需要接触点。

$`A`$ 在负侧取零，正侧取 $`e^u-1-u`$ 到 $`\log(1+M)`$ 后沿切线延伸，故 $`0\le A'(u)\le\min\{M,(e^u-1)_+\}`$。由 $`E'(a)=-(\lambda/\kappa)\log(1-\kappa a)`$，置 $`w=\kappa(t-t_0)_+/\lambda`$，有
```math
 B'(t)=\min\{q,(1-e^{-w})/\kappa\},\qquad
 B(t)=\frac{\lambda}{\kappa^2}(w-1+e^{-w})\quad((1-e^{-w})/\kappa\le q).
```
达到斜率 $`q`$ 后 $`B`$ 沿切线延伸。两补差均一阶连续，$`B`$ 在 $`t\le t_0`$ 时为零。在光滑段上有
```math
 \boxed{0\le B'\le M,\qquad 0\le B''\le(1-\kappa B')/\lambda.}\qquad (3)
```

## 2. 对偶费与环

若 $`q\le M`$ 且 $`T_r(a)\le t_0`$ 对所有 $`0\le a\le q`$ 成立，把 (1) 各条仿射函数逐项比较就有
```math
 B(t)\le rA(t/r)\qquad(t\in\mathbb R).\qquad (4)
```
由 $`a^2 T_r'(a)=\int_0^a x[C_r''(x)-E''(x)]\,dx`$，
```math
 T'_r(a)=\int_0^1 s\left(\frac r{1+as}-\frac{\lambda}{1-\kappa as}\right)\,ds
```
递减。用对数级数直接验证
```math
 T'_8(.431)>.017,\qquad
 .599<T_8(.430)<T_8(.431)<.600 .
```
故 §1 第一行的 $`q`$ 定位后即有 (4)。定位之前先用 $`q=.431,\ t_0=.600`$ 作预备价，也满足 (4)。

第二行若 $`0\le a\le.05`$，用 $`C_7''\le7,\ E''\ge\lambda`$ 得 $`T_7(a)\le(7-\lambda)a/2\lt.58`$。若 $`.05\le a\le.431`$，由 $`C_1(a)\ge a^2/[2(1+a)]`$ 得
```math
 T_7(a)=T_8(a)-C_1(a)/a\le.600-\frac{.05}{2(1+.05)}<.58 .
```
所以第二行有 (4)。

由此可沿用[环引理](actual.md) §4。设普通正步合计 $`X`$，返回固定面的步长为 $`s`$（内部环置零），负步为 $`-t_i`$。由 $`A`$ 凸非减且 $`A(0)=0`$ 得超可加性；再由 $`A'\le1`$ 及普通正步至多 $`r`$ 个，补零后用 Jensen：
```math
 \sum_i B(t_i)\le rA((X+s)/r)\le rA(X/r)+s
 \le\sum_{\rm 普通正步} A(u)+s .
```
返回边保留 $`2/L_i`$ 原价，支付 $`2(e^s-1)-s\ge s`$。

## 3. 末端线的长段

写 $`\gamma_p=1-1/p,\ h_p(v)=\gamma_p(1-v)[1-(1-v)^p]/v`$。目标是
```math
 h_p(v)\le H(t),\qquad t=-\log v+\min\{c,d(1-v)/v\},\quad 0<v\le1 .\qquad (5)
```
对 $`v\ge\theta`$，$`t=-\log v+d(1-v)/v\le\log(2+2c/d)\lt2.31`$。由
```math
 \frac{1-\exp[-\kappa(2.31-.58)/\lambda]}{\kappa}<.430
```
知长段不触斜率帽。对两档及预备价统一取 $`P=6.21,\ b=.600`$。只要 $`p\le P,\ t_0\le b`$，即有
```math
 h_p(v)\le h_P(v),\qquad
 B(t)\ge Q(t)=\frac{\lambda}{\kappa^2}(y-1+e^{-y}),\qquad y=\kappa(t-b)_+/\lambda .
```
当 $`1/2\le v\lt1`$，由 $`-v\log v/(1-v)\ge\log2`$ 和 $`\gamma_P\lt\log2+d`$ 得 $`h_P(v)\lt t`$；$`v=1`$ 时 (5) 取等。

对 $`\theta\le v\le1/2`$，令
```math
 g(v)=v[t+Q(t)]-\gamma_P(1-v)[1-(1-v)^P] .
```
将 $`t=-\log v+d(1-v)/v`$ 和 $`Q`$ 延伸至 $`[.19,.5]`$，仅用于插值。$`g`$ 一阶连续，在各光滑段
```math
 g''(v)=\frac{Q''(t)(1+d/v)^2-1-Q'(t)}v
        +(P^2-1)(1-v)^{P-1}
 \le\frac{4/\lambda-1}{.19}+(6.21^2-1)\cdot.81^5<15 ,
```
因为 $`1+d/v\lt2,\ 4/\lambda\gt1,\ Q''\le1/\lambda,\ Q'\ge0`$。在各节点 $`v=j/200,\ 38\le j\le100`$ 用
```math
 \underline t=10^{-10}\left\lfloor10^{10}
 \left(\sum_{i=1}^{64}(1-v)^i/i+d(1-v)/v\right)\right\rfloor
```
代替 $`t`$，再把 $`Q(\underline t)`$ 的指数换成 13 阶 Taylor 下界，均有 $`g\gt.00012`$。因 $`g-15v^2/2`$ 凹，端点弦给整个区间
```math
 g>.00012-\frac{15}{8\cdot200^2}=\frac{117}{1600000}>0 .\qquad (6)
```

**排除长段上的矩形接触。** 令 $`u=\log(2/v), F(u)=8(e^{u/8}-1)`$。当 $`v\ge\theta\gt2^{1-8}`$ 时，10 维[矩形最小费](../../high-limit/rect-limit.md)正是 $`F(u)`$。取 §2 的预备价，因 $`u\ge t`$，
```math
 F(u)\ge t+8A(t/8)\ge t+B(t)\ge h_P(v).
```
$`v\lt1`$ 时末步严格，$`v=1`$ 时 $`u\gt0=t`$ 故首步严格。这里没有依赖接触点的位置。

## 4. 短段的公切线

在 $`0\lt v\le\theta`$ 时 $`t=u=\log(2/v)\gt\log10\gt2.3`$。写 $`x=1-v,\ f_p(u)=h_p(2e^{-u})`$，有
```math
 f_p'(u)=\gamma_p[(1-x^p)/v-px^p].
```
括号在 $`p=1`$ 等于 $`v`$，对 $`p`$ 的导数为 $`x^p[(1/v+p)(-\log x)-1]\gt0`$，故 $`f_p'`$ 随 $`p`$ 增加。对 $`6\le p\le6.21`$ 仍可用 [11 维证明 §4](eleven-normal.md) 的四次根界：对 $`u\ge\log10`$，
```math
 \frac{f_p''(u)}{\gamma_p}
 =\frac{1-x^p}{v}-p x^{p-1}(1+pv)
 \le\frac p2[1-x^{p-1}(1+2pv)]\le0 .
```
第一步用 $`\int_x^1s^{p-1}\,ds`$ 的梯形上界。第二步因 $`(1-v)^{p-1}(1+2pv)`$ 的导数符号为 $`p+1-2p^2v`$，在 $`[0,1/5]`$ 只须看两端。左端为 1；右端由 $`p-1\lt5+1/4`$ 及 $`.94^4\lt.8`$ 得到下界 $`(4/5)^5\cdot.94(1+12/5)\gt1`$。对更低指数只用 $`h_p`$ 随 $`p`$ 增加。

**10 维。** 令 $`G_p=F-f_p`$，则在上述范围 $`G_p''\ge e^{u/8}/8\ge1/8`$。当 $`2^{1-8}\le v\le\theta`$，$`G_p`$ 正是矩形最小费减去损失。若 $`v\lt2^{1-8}`$，则不以 $`F`$ 代替真实最小费；该费严格大于 $`\log(2/v)\gt8\log2\gt5.21\ge h_p(v)`$。

取 $`P_-=6.208,\ P_+=6.209,\ u_0=\log(2/.1138),\ u_1=\log(2/.1142)`$，由有理幂比较得
```math
 \begin{gathered}
 G_{P_-}(u_0)>.00023,\quad |G'_{P_-}(u_0)|<.0014,\quad G_{P_+}(u_0)<-.00024,\\
 G'_{P_+}(u_0)>.0009,\qquad G'_{P_-}(u_1)<-.0022 .
 \end{gathered}\qquad (7)
```
由二阶导数下界，$`G_{P_-}`$ 在整个 $`u\ge\log10`$ 上至少为
$`G_{P_-}(u_0)-8G_{P_-}'(u_0)^2/2\gt.00023-8(.0014)^2/2\gt0`$。
结合 §3、极小宽度段和 (7) 的负见证，有 $`P_-\lt R_{10}\lt P_+`$。阈值接触必在短段的 $`F`$ 分支内部，且严格凸性保证唯一。由 $`G_p'`$ 随 $`p`$ 递减和 (7) 第二行得 $`.1138\lt v_*\lt.1142`$。再用
```math
 (1+.430)^8<2/.1142<2/.1138<(1+.431)^8
```
得 §1 的 $`q`$ 区间，进而由 §2 得 $`t_0`$ 区间及 (4)。

令 $`R=R_{10}`$。在接触点 $`u_*`$，$`f_R`$ 与 $`F`$ 的值和导数相同。故由凹性、(2) 及 (1) 中 $`a=q`$ 这一支，
```math
 f_p(u)\le f_R(u)\le(1+q)u-C_8(q)=u+q(u-t_0)-E(q)\le H(u).
```
这条公切线支付完整短段。实际上 $`u_*-t_0-E'(q)=qT'_8(q)\gt0`$，即接触时已在 $`B`$ 的直线段上。

**9 维。** 取 $`P=6.21,\ q=M=.431,\ t_0=.58`$。有
```math
 H(u)\ge(1+q)u-qt_0-E(q)>(1+q)u-.647.
```
在 $`u_c=\log(2/.1138)`$，级数及有理幂核验给
```math
 2.866<u_c<2.90,\qquad f_P(u_c)<3.448,\qquad 1.430<f_P'(u_c)<1+q .
```
对全部 $`u\ge\log(2/\theta)`$，由凹性得
```math
 \begin{aligned}
 f_p(u)&\le f_P(u_c)+f_P'(u_c)(u-u_c)\\
 &\le3.448+(1+q)(u-2.866)+.001\cdot.60\\
 &<(1+q)u-.647<H(u).
 \end{aligned}
```
当 $`u\lt u_c`$ 时换斜率只损失 $`.001(u_c-u)\lt.001\cdot.60`$。这完成两档的 (5)。

## 5. 不规则线：用自变量区分两种弦界

沿用 [actual.md §3](actual.md) 的 $`P(I)`$、最优前缀和法向边际。该文式 (5) 不依赖 $`c,d`$；仍须证明 $`P(I)\le|I|H(-\log L(I))`$。最优前缀为空或整段时直接用本页 (5)。其余情形令 $`u,w`$ 为前缀外、内的占据比例，比较空集和全集得 $`u\le\theta\le w`$。若 $`u=w`$ 直接用 (5)，否则把连接 $`(u,cu),(w,d(1-w))`$ 的仿射错位费写作 $`a_0x+b_0`$。对于 $`x\in[u,w],\ x\gt0`$ 有
```math
 0\le b_0=\frac{u[(c+d)w-d]}{w-u}\le d,\qquad
 b_0/x\le c+d .
```
第一式的上界由 $`(c+d)u\le d`$ 得到；第二式在 $`u=0`$ 时显然，否则用 $`b_0/u\le c/(1-u)\le c+d`$。

置 $`\xi=-\log x+a_0+b_0/x`$。因仿射错位费非负，$`\xi\ge-\log x`$。在光滑段
```math
 [xH(\xi)]''=\frac{B''(\xi)(1+b_0/x)^2-1-B'(\xi)}x .
```
现在 $`4/\lambda\gt1`$，不能对所有 $`x`$ 一律用 $`1+b_0/x\lt2`$。分别估计：

* $`\xi\le1`$ 时 $`x\ge e^{-1}`$，故 $`(1+b_0/x)^2\le(1+de)^2\lt(1+3d)^2\lt\lambda`$，而 $`B''\le1/\lambda`$。
* $`\xi\ge1`$ 时设 $`w_0=\kappa(1-.600)/\lambda`$。因 $`1-e^{-w_0}\ge w_0/(1+w_0)`$，有 $`B'(\xi)\ge\min\{.430,w_0/[\kappa(1+w_0)]\}\gt.1`$。此时 $`B''\le(1-.1\kappa)/\lambda\lt.27`$，且 $`.27(1+c+d)^2\lt.27\cdot1.867^2\lt1`$。

两段均得二阶导数严格负。一阶导数连续，需要时在 $`x=0`$ 用连续延拓值 0。故端点弦有效，两端均由 (5) 控制。代入原法向边际得
```math
 \boxed{\int_S(G-g)\le\sum_{j\ne i}\widehat q_j\int_S H(-\log L_j).}\qquad (N)
```
此处 $`g`$ 恢复为自身面上实际行的法向导数。推导不使用实际行的变量个数，故在任意合并行上仍成立。

## 6. 第一层切向导数及负补差预算

**切向导数。** [paths.md §2](paths.md) 式 (6)–(7) 保留正向补差的估计。沿用[第一层余量](lower.md) §2，令
```math
 \xi(\beta)=\min\{c,d(1-\beta)/\beta\},\qquad Z(\beta)=-\log\beta+\xi(\beta),
 \qquad S(t)=\min\left\{M,\frac{1-e^{-\kappa(t-.58)_+/\lambda}}{\kappa}\right\}.
```
旧线高度不超过 1，比较空集和整段得 $`\delta_x/\beta\le\xi(\beta)`$，负侧斜率的自变量不超过 $`Z(\beta)`$。因 $`B'\le S`$ 且 $`S`$ 非减，只需证
```math
 (1+\xi(\beta))S(Z(\beta))\le\beta-1-\log\beta\qquad(0<\beta\le1).\qquad (8)
```
当 $`\beta\ge.8`$ 时 $`Z\le-\log(.8)+d/4\lt.58`$，左端为零；当 $`\beta\le.1`$ 时右端至少为 $`3c-1\gt(1+c)M`$。中间按 $`[j/20,(j+1)/20]`$，$`j=2,\ldots,15`$ 分 14 片。左式取左端，右式取右端，负指数用 13 阶下界，逐片右减左均大于 $`.013`$。故旧线负侧的附加斜率可支付，切向导数贡献仍至多为 2。

**大高度指数预算。** 此处只需 $`B'\le\min\{M,(t-.58)_+/\lambda\}`$。因 $`.58+\lambda M/2\gt1`$，有
```math
 B(t)\le D_0(t)=\int_0^t\min\{M,(x-.58)_+/\lambda\}\,dx
 \le M(t-1+e^{-t})\qquad(t\ge0).\qquad (9)
```
后一式在 $`t\le.58`$ 显然，在 $`t\ge.58+\lambda M`$ 用 $`D_0(t)=M[t-.58-\lambda M/2]`$。中段右减左的导数为 $`M(1-e^{-t})-(t-.58)/\lambda`$，它凹，左端正、右端负，故原差的最小值在端点。

## 7. 复算

[verify_ten_normal.py](verify_ten_normal.py) 只用标准库，复用 [15 维脚本](verify_fifteen_normal.py) 的有理幂、正指数及交错对数界和 [13 维脚本](verify_thirteen_normal.py) 的负指数下界及正项对数级数。默认对 (6) 两档共同认证 62 个闭区间，加密两次为 248 个。(8) 另用 14 个闭区间。脚本不依赖数值求出的接触点，不验证几何归约、压底或两层合计。

~~~sh
python -B verify_ten_normal.py
python -B verify_ten_normal.py --refine 2
~~~
