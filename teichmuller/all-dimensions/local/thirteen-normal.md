# 曲率随斜率下降：13、14 维法向与环，12 维保到 5.87

令 $`r=n-2`$。本页覆盖
```math
 \boxed{n=13,14,\quad 1<p\le R_n;\qquad n=12,\quad 1<p\le5.87 .}
```
证明同一份报价满足法向条件 (N)、任意合并行的 (N)、环引理、冻结标签的超模性、第一层切向导数界及负补差的指数预算。这里不单独证明两层合计。

**这里改变了错位费。** 取 $`c=\log2,\ d=.173,\ \theta=d/(c+d)`$。对于截线 $`I`$，
```math
 \delta(I)=\min_{\tau\ge0}\{c|I\setminus(0,\tau)|+d|(0,\tau)\setminus I|\},
 \qquad L(I)=|I|e^{-\delta(I)/|I|}.
```
空线仍取零。因为 $`.6931\lt c\lt.6932`$，有 $`d/(2c)\lt1/8,\ .19\lt\theta\lt.2`$。本页小数均为精确有理数。

## 1. 从超模性反推负补差

取
```math
 M=.301,\qquad L_0=1.867,\qquad \kappa=2L_0-1=2.734,\quad
 \lambda_0=L_0^2 .
```
注意 $`1+c+d\lt L_0`$，$`\kappa M\lt1`$。超模估计需要同一自变量下的 $`\lambda_0 B''+\kappa B'\le1`$，而不是分别取两项的最大值再相加。于是按下式选对偶费用：
```math
 \begin{aligned}
 C_r(a)&=r[(1+a)\log(1+a)-a],\\
 E_\lambda(a)&=\frac{\lambda}{\kappa^2}
 [(1-\kappa a)\log(1-\kappa a)+\kappa a],\\
 A(u)&=\max_{0\le a\le M}\{au-C_1(a)\},\\
 B(t)&=\max_{0\le a\le q}\{a(t-t_0)-E_\lambda(a)\},\\
 H(t)&=t+B(t)\quad(t\ge0),\qquad
 \Psi(u)=1+u+A(u)-B(-u).
 \end{aligned}\qquad (1)
```
$`\lambda`$ 是此处的曲率参数，不是两层费用中的分配比例。所用三档为：

| $`r`$ | $`\lambda`$ | $`q`$ 的区间或定值 | $`t_0`$ 的区间或定值 | 本页所用指数上界 |
|---:|---:|---:|---:|---:|
| 11 | $`\lambda_0`$ | $`(.298,.2986)`$ | $`(.710,.711)`$ | $`R_{13}\lt5.857`$ |
| 12 | $`4.2`$ | $`(.270,.271)`$ | $`(.685,.686)`$ | $`R_{14}\lt5.783`$ |
| 10 | $`\lambda_0`$ | $`.298`$ | $`.68`$ | 给定 $`p\le5.87`$ |

前两行不能在区间内任取。令 $`v_r`$ 为 $`p=R_{r+2}`$ 的矩形接触宽度，$`u_r=\log(2/v_r)`$，取
```math
 q=e^{u_r/r}-1,\qquad t_0=T_r(q),\qquad
 T_r(a)=\frac{C_r(a)-E_\lambda(a)}a\quad(a>0),\quad T_r(0)=0.\qquad (2)
```
接触点唯一性和真实参数的包围见 §§2–4，不把近似接触点代入报价。第三档不需要接触点。

$`A`$ 在负侧为零，正侧为 $`e^u-1-u`$ 到 $`\log(1+M)`$ 后转切线，故 $`0\le A'\le\min\{M,(e^u-1)_+\}`$。负补差方面，
```math
 E'_\lambda(a)=-\frac{\lambda}{\kappa}\log(1-\kappa a),\qquad
 E''_\lambda(a)=\frac{\lambda}{1-\kappa a}.
```
因而 $`A,B`$ 一阶连续，$`B=0`$ 于 $`t\le t_0`$。置 $`w=\kappa(t-t_0)_+/\lambda`$，有
```math
 B'(t)=\min\{q,(1-e^{-w})/\kappa\},
 \qquad B(t)=\frac{\lambda}{\kappa^2}(w-1+e^{-w})
 \quad\bigl((1-e^{-w})/\kappa\le q\bigr).
```
第一式对所有 $`t`$ 成立，第二式仅到达到斜率 $`q`$ 时为止；此后 $`B`$ 沿切线延伸。在各光滑段
```math
 \boxed{\quad B''\ge0,\qquad
 \lambda_0B''+\kappa B'\le1,\qquad
 0\le B'\le\min\{M,.287(t-.68)_+\}.\quad}\qquad (3)
```
中间一式在曲线段用 $`\lambda B''=1-\kappa B'`$，末式用 $`1/\lambda_0\lt.287`$。

## 2. 环账需要的对偶比较

只要 $`q\le M`$ 且 $`T_r(a)\le t_0`$ 对 $`0\le a\le q`$ 成立，(1) 即给出
```math
 B(t)\le rA(t/r)\qquad(t\in\mathbb R).\qquad (4)
```
对于 $`r=11,12`$ 的两档，
```math
 T'_r(a)=\int_0^1 s\left(\frac{r}{1+as}
                   -\frac{\lambda}{1-\kappa as}\right)\,ds .
```
积分式由 $`a^2T'_r(a)=\int_0^a x[C''_r(x)-E''_\lambda(x)]\,dx`$ 得到。故 $`T'_r`$ 递减。记表中 $`q,t_0`$ 的区间分别为 $`(q_-,q_+),(b_-,b_+)`$。逐档有
```math
 T'_r(q_+)=\frac{r\log(1+q_+)+(\lambda/\kappa)\log(1-\kappa q_+)-T_r(q_+)}{q_+}>.008,
 \qquad b_-<T_r(q_-)<T_r(q_+)<b_+ .\qquad (5)
```
因此只要确定 $`q`$ 的区间，便有 (4) 和 $`t_0`$ 的区间。**定位之前**可用 $`q=q_+,\ t_0=b_+`$ 作预备价，它也满足 (4)。

对于 $`r=10`$，若 $`a\le.19`$，由 $`C_{10}''\le10,\ E''_{\lambda_0}\ge\lambda_0`$ 得
$`T_{10}(a)\le(5-\lambda_0/2)a\lt.68`$。若 $`.19\le a\le.298`$，因 $`r=11`$ 档用同一 $`\lambda_0`$，有
```math
 T_{10}(a)=T_{11}(a)-C_1(a)/a
 \le.711-\frac{.19}{2(1+.19)}<.68 .
```
这里用 $`C_1(a)\ge a^2/[2(1+a)]`$。故三档均有 (4)。

## 3. 长末端线

记 $`\gamma_p=1-1/p,\ h_p(v)=\gamma_p(1-v)[1-(1-v)^p]/v`$。目标为
```math
 h_p(v)\le H(t),\qquad
 t=-\log v+\min\{c,d(1-v)/v\}\quad(0<v\le1).\qquad (6)
```
若 $`v\ge\theta`$，则 $`t=-\log v+d(1-v)/v\le\log(2+2c/d)\lt2.31`$。未截断的斜率至多
```math
 [1-e^{-\kappa(2.31-.68)/\lambda_0}]/\kappa<.27\le q.
```
因此在整个长线段可直接使用 §1 的指数式。对 $`r=10,11`$ 取 $`(P,b)=(5.87,.711)`$，对 $`r=12`$ 取 $`(P,b)=(5.783,.686)`$。只要 $`p\le P,\ t_0\le b`$ 就有
```math
 h_p(v)\le h_P(v),\qquad B(t)\ge Q(t):=\frac{\lambda}{\kappa^2}(y-1+e^{-y}),
 \qquad y=\kappa(t-b)_+/\lambda .
```
当 $`1/2\le v\lt1`$，用 $`-v\log v/(1-v)\ge\log2`$（左侧递增）和 $`\gamma_P\lt\log2+d`$ 得 $`h_P(v)\lt t`$。在 $`v=1`$，(6) 取等。

当 $`\theta\le v\le1/2`$，令
```math
 g(v)=v[t+Q(t)]-\gamma_P(1-v)[1-(1-v)^P] .
```
将 $`t=-\log v+d(1-v)/v`$ 及此处的 $`Q`$ 延伸至 $`[.19,.5]`$；不要求在延伸部分上 $`Q`$ 仍控制 $`B`$。函数 $`g`$ 一阶连续，在各光滑段
```math
 g''(v)=\frac{Q''(t)(1+d/v)^2-1-Q'(t)}v
          +(P^2-1)(1-v)^{P-1}
 \le\frac{4\cdot.287-1}{.19}+(5.87^2-1)\cdot.81^4<16 .
```
此处 $`1+d/v\lt2,\ Q''\le1/\lambda_0\lt.287,\ Q'\ge0`$。因此 $`g-16v^2/2`$ 凹。在 $`v=j/100,\ 19\le j\le50`$ 的各节点，先用
```math
 \underline t=10^{-10}\left\lfloor10^{10}
 \left(\sum_{i=1}^{64}(1-v)^i/i+d(1-v)/v\right)\right\rfloor
```
代替 $`t`$，再将 $`Q(\underline t)`$ 中的 $`e^{-y}`$ 换成 13 阶 Taylor 下界。两档仍有 $`g\gt.0004`$，故由端点弦得全区间
```math
 g>.0004-\frac{16}{8\cdot100^2}=1/5000>0 .\qquad (7)
```

**同时排除长线上的矩形接触。** 令 $`u=\log(2/v)`$，$`F_r(u)=r(e^{u/r}-1)`$。对 $`r=11,12,\ v\ge\theta`$，有 $`v\gt2^{1-r}`$，故[矩形最小费用](../../high-limit/rect-limit.md)为 $`F_r(u)`$。取 §2 的预备价，因 $`u\ge t`$，
```math
 F_r(u)\ge t+rA(t/r)\ge t+B(t)\ge h_P(v).
```
在 $`v\lt1`$ 上由上述余量严格，在 $`v=1`$ 因 $`u\gt0=t`$ 也严格。这一步不依赖待定位的接触点。

## 4. 短末端线：严格定位矩形接触并取公切线

现在 $`0\lt v\le\theta`$，$`t=u=\log(2/v)\gt\log10\gt2.3`$。沿用 [fifteen-normal.md §4](fifteen-normal.md) 的写法，$`x=1-v,\ f_p(u)=h_p(2e^{-u})`$，
```math
 f'_p(u)=\gamma_p[(1-x^p)/v-px^p].
```
括号为正且随 $`p`$ 增加（其对 $`p`$ 的导数为 $`x^p[(1/v+p)(-\log x)-1]\gt0`$），故 $`f'_p`$ 随 $`p`$ 增加。

对 $`5.78\le p\le5.87`$，$`f_p`$ 在整个 $`u\ge\log10`$ 上凹。事实上
```math
 \frac{f_p''(u)}{\gamma_p}
 =\frac{1-x^p}{v}-p x^{p-1}(1+pv)
 \le\frac p2[1-x^{p-1}(1+2pv)]\le0 .
```
第一步用凸函数 $`s^{p-1}`$ 在 $`[x,1]`$ 上的梯形上界。第二步因 $`(1-v)^{p-1}(1+2pv)`$ 导数符号为 $`p+1-2p^2v`$，在 $`[0,1/5]`$ 只须比较两端。左端为 1，右端至少 $`(4/5)^5(1+2\cdot5.78/5)\gt1`$。更低指数只用 $`h_p`$ 对 $`p`$ 的单调性。

**先看 $`r=11,12`$。** 令 $`G_p(u)=F_r(u)-f_p(u)`$，则 $`G_p''\ge e^{u/r}/r\ge1/r`$。当 $`2^{1-r}\le v\le\theta`$ 时，$`G_p`$ 是矩形最小费减去损失。若 $`v\lt2^{1-r}`$，不把 $`F_r`$ 当作真实最小费；此时后者严格大于 $`\log(2/v)\gt r\log2\gt4.87\ge h_p(v)`$。

两组比较指数取
```math
 (P_-,P_+)=
 \begin{cases}
 (5.855,5.857)&r=11,\\
 (5.782,5.783)&r=12.
 \end{cases}
```
记 $`u_0=\log(2/.113),\ u_1=\log(2/.1135)`$。两组均有以下有理幂证书：
```math
 \begin{gathered}
 G_{P_-}(u_0)>.00019,\quad |G_{P_-}'(u_0)|<.003,\quad G_{P_+}(u_0)<-.0003,\\
 G_{P_+}'(u_0)>.0006,\qquad G_{P_-}'(u_1)<-.0012 .
 \end{gathered}\qquad (8)
```
由二阶导数下界 $`G_{P_-}`$ 在整段至少为
$`G_{P_-}(u_0)-rG_{P_-}'(u_0)^2/2\gt.00019-r(.003)^2/2\gt0`$。结合 §3、极小宽度段和负见证，得 $`P_-\lt R_{r+2}\lt P_+`$。因此阈值接触一定发生在短线的 $`F_r`$ 分支内部，且严格凸性保证唯一。因 $`G'_p`$ 随 $`p`$ 递减，(8) 第二行给出
```math
 .113<v_r<.1135,\qquad
 (2/.1135)^{1/r}-1<q<(2/.113)^{1/r}-1.
```
按整数幂比较即得 §1 的 $`q`$ 区间，进而由 (5) 得 $`t_0`$ 区间。

令 $`R=R_{r+2}`$。在 $`u_r`$，$`f_R`$ 与 $`F_r`$ 的值和导数相等。故利用凹性、(2) 和 (1) 中 $`a=q`$ 这一支，
```math
 f_p(u)\le f_R(u)\le (1+q)u-C_r(q)
 =u+q(u-t_0)-E_\lambda(q)\le H(u).
```
这就证明了 (6)。实际有 $`u_r-t_0-E'_\lambda(q)=qT_r'(q)\gt0`$，即接触处已经落在 $`B`$ 的直线段上。

**$`r=10`$，取 $`P=5.87`$。** 由 $`q=.298,\ t_0=.68`$，
```math
 H(u)\ge(1+q)u-qt_0-E_{\lambda_0}(q)>(1+q)u-.437 .
```
取 $`u_c=\log(2/.1125)`$，有
```math
 2.8779<u_c<2.90,\qquad f_P(u_c)<3.2967,\qquad
 1.297<f_P'(u_c)<1+q .
```
因此在 $`u\ge\log(2/\theta)\gt\log10`$ 上，
```math
 \begin{aligned}
 f_p(u)&\le f_P(u_c)+f_P'(u_c)(u-u_c)\\
 &\le3.2967+(1+q)(u-2.8779)+.001\cdot.60\\
 &<(1+q)u-.437<H(u).
 \end{aligned}
```
其中 $`u\lt u_c`$ 时换斜率最多损失 $`.001(u_c-u)\lt.001\cdot.60`$。这完成第三档的 (6)，不声称 $`5.87`$ 是 $`R_{12}`$。

## 5. 法向 (N)、环和超模性

**不规则线。** [actual.md §3](actual.md) 的式 (5) 不依赖本页选取的 $`c,d`$。对于将 $`P(I)`$ 化为末端线弦的步骤，最优比较前缀若为零或全长，直接用 (6)。内点时，令 $`u,w`$ 为该前缀外、内的占据比例，仍由比较空集、全集得到 $`u\le\theta\le w`$。若 $`u=w`$ 直接用 (6)，否则连接 $`(u,cu),(w,d(1-w))`$ 写成 $`a_0x+b_0`$。若 $`u=0`$ 则 $`b_0=0`$，否则
```math
 0\le b_0/u=\frac{(c+d)w-d}{w-u}\le c/(1-u)\le c+d.
```
置 $`\xi=-\log x+a_0+b_0/x`$。利用 $`1+c+d\lt L_0`$ 和 (3)，
```math
 [xH(\xi)]''=\frac{B''(\xi)(1+b_0/x)^2-1-B'(\xi)}x\le0 .
```
一阶导数连续，故端点弦有效；按原文式 (5) 对任意行及其任意合并行都得到
```math
 \boxed{\int_S(G-g)\le\sum_{j\ne i}\widehat q_j\int_S H(-\log L_j).}\qquad (N)
```
这里 $`g`$ 恢复为实际行在自身面上的法向导数。

**环。** [原环引理](actual.md) §4 由 (4)、$`A`$ 凸非减、$`A(0)=0,\ A'\le1`$ 得出。若普通正步合计 $`X`$、回到固定面的步长为 $`s`$（内部环取零）、负步为 $`-t_i`$，则
```math
 \sum_i B(t_i)\le rA((X+s)/r)\le rA(X/r)+s
 \le\sum_{\rm 普通正步}A(u)+s .
```
首步用超可加性，末步用普通正步至多 $`r`$ 个，补零后取 Jensen。返回边保留 $`2/L_i`$ 原价，支付 $`2(e^s-1)-s\ge s`$。

**冻结标签超模性。** 沿用 [shorter.md §2](shorter.md) 的记号，$`\ell`$ 为横向总长、$`R`$ 为修正长度的对数。新的 $`c,d`$ 仍给
```math
 0<\ell R_a\le1+c+d<L_0,\qquad
 \ell^2 R_{ab}=1-\ell R_a-\ell R_b>-\kappa .
```
在该文式 (3) 中，把所有 $`\Psi'`$ 先取成 1，得 $`1/\ell`$。前两项的附加部分非负；和式则**逐个标签**估计。在 $`z=R-d_j`$ 处，
```math
 \Psi''(z)R_aR_b+(\Psi'(z)-1)R_{ab}
 \ge-\frac{\lambda_0(-\Psi''(z))_++\kappa(\Psi'(z)-1)}{\ell^2}
 \ge-\frac1{\ell^2}.
```
$`z\ge0`$ 用 $`A`$ 凸和 $`\kappa M\lt1`$，$`z\lt0`$ 用 (3)。求和的总权重为 $`\ell`$，故 $`F_{ab}\ge0`$。这正是联合使用曲率和斜率之处。$`\Psi'`$ 连续，最右前缀切换、并交、冻结标签压底和可测逼近沿用原证。

## 6. 负侧的两项预算

**第一层切向导数。** [paths.md §2](paths.md) 式 (6)–(7) 中，$`0\le\dot\delta_x\le c`$ 和正向补差估计仍成立，只需核实旧线上的负向附加斜率。令
```math
 \xi(\beta)=\min\{c,d(1-\beta)/\beta\},\qquad Z(\beta)=-\log\beta+\xi(\beta).
```
比较空集、整段即有 $`\delta_x/\beta\le\xi(\beta)`$。旧线高度不超过 1，附加斜率的自变量不超过 $`Z(\beta)`$。沿用[第一层余量](lower.md) §2 并用 (3)，只需
```math
 (1+\xi(\beta))\min\{M,.287(Z(\beta)-.68)_+\}
 \le\beta-1-\log\beta \qquad(0<\beta\le1).\qquad (9)
```
当 $`\beta\ge.6`$，$`Z(\beta)\le-\log(.6)+2d/3\lt.68`$，左端为零。当 $`\beta\le.1`$，右端至少 $`3c-1\gt(1+c)M`$。中间按 $`[j/20,(j+1)/20]`$，$`j=2,\ldots,11`$ 分十片，左式取左端、右式取右端，逐片右减左仍大于 $`.025`$。这付清旧线的负侧附加斜率，故切向导数贡献仍至多为 2。

**大高度的指数预算。** 由 (3)，取 $`K_0=.287,\ s_0=.68`$，
```math
 B(t)\le D_0(t)=\int_0^t\min\{M,K_0(x-s_0)_+\}\,dx
 \le M(t-1+e^{-t})\qquad(t\ge0).\qquad (10)
```
后一式在 $`t\le s_0`$ 显然。在 $`t\ge s_0+M/K_0`$ 用
$`D_0(t)=M[t-s_0-M/(2K_0)]`$ 及 $`s_0+M/(2K_0)\gt1`$。中段右减左的导数为 $`M(1-e^{-t})-K_0(t-s_0)`$，它凹，左端正、右端负，故原差的最小值在两端。

## 7. 复算

[verify_thirteen_normal.py](verify_thirteen_normal.py) 使用标准库并从[前档脚本](verify_fifteen_normal.py)复用有理幂和级数函数，不调用前档的参数证书。$`(1-v)^p`$ 与 $`(2/v)^{1/r}`$ 均用整数幂夹在相邻的 $`10^{-10}`$ 网格点之间。$`\log(1+a)`$ 用交错级数到 16 和 17 次，$`-\log(1-x)`$ 用前 100 项及几何尾界，正指数用 20 阶级数及几何尾界。负指数的 13 阶下界由 Taylor 余项符号给出。(7) 的连续证明默认每组 31 段，加密两次为 124 段；(9) 的十个闭区间无需加密。

~~~sh
python -B verify_thirteen_normal.py
python -B verify_thirteen_normal.py --refine 2
~~~

脚本不依赖数值求出的接触点，也不是对引用的几何引理做形式化证明。
