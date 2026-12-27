# 十二维的法向与环；十一维保到 6

令 $`r=n-2,\ c=\log2,\ d=1/6,\ \theta=d/(c+d)`$。本页证明
```math
 \boxed{n=12,\quad 1<p\le R_{12};\qquad n=11,\quad 1<p\le6}
```
时同一规则给出的价格满足法向 (N)、任意合并行的 (N)、环引理、第一层切向导数界及负补差的指数预算。这里的 $`d`$ 恢复为 $`1/6`$。**不主张[任意冻结标签超模](twelve-barrier.md)，也不单独证明两层合计。**

## 1. 价格及两个截点

沿用 [thirteen-normal.md](thirteen-normal.md) 的对偶形式，改为
```math
 M=.334,\qquad \kappa=1.25,\qquad \lambda=5.8,
```
```math
 \begin{aligned}
 C_r(a)&=r[(1+a)\log(1+a)-a],\\
 E(a)&=\frac{\lambda}{\kappa^2}
 [(1-\kappa a)\log(1-\kappa a)+\kappa a],\\
 A(u)&=\max_{0\le a\le M}\{au-C_1(a)\},\\
 B(t)&=\max_{0\le a\le q}\{a(t-t_0)-E(a)\},\\
 H(t)&=t+B(t)\quad(t\ge0),\qquad
 \Psi(u)=1+u+A(u)-B(-u).
 \end{aligned}\qquad (1)
```
所有十进常数均为有理数。正补差 $`A`$ 在负侧取零，在 $`[0,\log(1+M)]`$ 取 $`e^u-1-u`$，之后沿切线延伸。负补差 $`B`$ 的两档如下：

* $`r=10`$：在 $`p=R_{12}`$ 的矩形接触点 $`v_{10}`$ 取 $`u_{10}=\log(2/v_{10})`$，设
  ```math
  q=e^{u_{10}/10}-1,\qquad t_0=T_{10}(q),\qquad
  T_r(a)=[C_r(a)-E(a)]/a,\quad T_r(0)=0 .
  ```
  下文证明 $`.332\lt q\lt.333,\ .368\lt t_0\lt.369`$。区间仅用于估计，不在区间中任选参数。
* $`r=9`$：直接取 $`q=M,\ t_0=.25`$，无需估算接触点。

令 $`w=\kappa(t-t_0)_+/\lambda`$。由 $`E'(a)=-(\lambda/\kappa)\log(1-\kappa a)`$，有
```math
 B'(t)=\min\{q,(1-e^{-w})/\kappa\},\qquad
 B(t)=\frac{\lambda}{\kappa^2}(w-1+e^{-w})
 \quad\bigl((1-e^{-w})/\kappa\le q\bigr).
```
第一式全局成立，第二式到斜率达到 $`q`$ 为止，此后沿切线延伸。两种补差均凸且一阶连续。因 $`\kappa M\lt1,\ 1/\lambda\lt.173`$，在光滑段
```math
 \boxed{\quad
 0\le A'(u)\le\min\{M,(e^u-1)_+\},\quad
 0\le B'(t)\le\min\{M,.173(t-.25)_+\},\quad
 0\le B''\le\frac{1-1.25B'}{5.8}.
 \quad}\qquad (2)
```
最后一项在弯曲段取等；两端直线段有 $`B''=0`$。

## 2. 对偶费用与环上界

欲得
```math
 B(t)\le rA(t/r)\qquad(t\in\mathbb R),\qquad (3)
```
由 (1) 只须 $`q\le M,\ T_r(a)\le t_0`$ 对所有 $`a\in[0,q]`$ 成立。因为
```math
 T_r'(a)=\int_0^1 s\left(\frac r{1+as}-\frac{\lambda}{1-\kappa as}\right)\,ds,
```
$`T'_r`$ 在整个 $`[0,M]`$ 递减，故 $`T_r`$ 凹。以下均为严格区间界：
```math
 \begin{aligned}
 T'_{10}(.333)&>.024,\quad .368<T_{10}(.332)<T_{10}(.333)<.369,\\
 T_9(.28)&<.229,\quad -.021<T'_9(.28)<0 .
 \end{aligned}\qquad (4)
```
第一行使 $`T_{10}`$ 在实际斜率区间前递增；一旦定位 $`q`$，就有 (3)。在定位之前，可取 $`q=.333,\ t_0=.369`$ 为**预备价**，此时也有 (3)。

第二行不能照搬第一行的单调论证。改取凹函数的上切线：
```math
 T_9(a)\le T_9(.28)+(a-.28)T'_9(.28)<.229+.28\cdot.021<.25.
```
故 (3)对十一维特档同样成立。

## 3. 长末端线

记 $`\gamma_p=1-1/p,\ h_p(v)=\gamma_p(1-v)[1-(1-v)^p]/v`$，目标为
```math
 h_p(v)\le H(t),\qquad
 t=-\log v+\min\{c,d(1-v)/v\}\quad(0<v\le1).\qquad (5)
```
若 $`v\ge\theta`$，则 $`t=-\log v+d(1-v)/v\le\log(2+12c)\lt2.34`$。未截断的斜率至多
```math
 [1-e^{-\kappa(2.34-.25)/\lambda}]/\kappa<.332\le q.
```
因此在整段可直接用 §1 的指数式。对 $`r=10`$ 取 $`(P,b)=(5.947,.369)`$，对 $`r=9`$ 取 $`(P,b)=(6,.25)`$。若 $`p\le P,\ t_0\le b`$ 则
```math
 h_p(v)\le h_P(v),\qquad B(t)\ge Q(t):=\frac{\lambda}{\kappa^2}(y-1+e^{-y}),
 \qquad y=\kappa(t-b)_+/\lambda .
```
当 $`1/2\le v\lt1`$，用 $`-v\log v/(1-v)\ge\log2`$（左侧递增）和 $`\gamma_P\le5/6\lt\log2+d`$ 得 $`h_P(v)\lt t`$。在 $`v=1`$，(5) 取等。

当 $`\theta\le v\le1/2`$，置
```math
 g(v)=v[t+Q(t)]-\gamma_P(1-v)[1-(1-v)^P] .
```
把上述 $`t`$ 的 $`d`$ 分支与 $`Q`$ 延伸至 $`[.19,.5]`$，包含所需区间。$`g`$ 一阶连续，光滑段内
```math
 g''(v)=\frac{Q''(t)(1+d/v)^2-1-Q'(t)}v
          +(P^2-1)(1-v)^{P-1}\le 35\cdot.81^4<16 ,
```
因为 $`1+d/v\lt2,\ Q''\le1/\lambda\lt.173,\ Q'\ge0`$。故 $`g-16v^2/2`$ 凹。在 $`v=j/100,\ 19\le j\le50`$ 的各节点，先用
```math
 \underline t=10^{-10}\left\lfloor10^{10}
 \left(\sum_{i=1}^{64}(1-v)^i/i+d(1-v)/v\right)\right\rfloor
```
代替 $`t`$，再将 $`Q(\underline t)`$ 中的 $`e^{-y}`$ 换成 13 阶 Taylor 下界。两档仍有 $`g\gt.0009`$，故由端点弦得全区间
```math
 g>.0009-\frac{16}{8\cdot100^2}=7/10000>0 .\qquad (6)
```

**同时排除十二维长线接触。** 记 $`u(v)=\log(2/v)`$，$`F(u)=10(e^{u/10}-1)`$。若 $`v\ge\theta`$，有 $`v\gt2^{-9}`$，故[矩形最小费用](../../high-limit/rect-limit.md)为 $`F(u)`$。取 §2 的预备价，由 $`u\ge t`$，
```math
 F(u)\ge t+10A(t/10)\ge t+B(t)\ge h_{5.947}(v).
```
在 $`v\lt1`$ 上由上述余量严格，在 $`v=1`$ 因 $`u\gt0=t`$ 也严格。这一步没有先假设接触点的位置。

## 4. 短末端线与十二维矩形接触

现在 $`0\lt v\le\theta`$，$`t=u=\log(2/v)\gt\log10\gt2.3`$。记 $`x=1-v,\ f_p(u)=h_p(2e^{-u})`$，则
```math
 f'_p(u)=\gamma_p[(1-x^p)/v-px^p].
```
括号为正且随 $`p`$ 增加：其对 $`p`$ 的导数为 $`x^p[(1/v+p)(-\log x)-1]\gt0`$，在 $`p=1`$ 时括号为 $`v`$。故 $`f'_p`$ 随 $`p`$ 增加。

对 $`5.946\le p\le6`$，$`f_p`$ 在整个 $`u\ge\log10`$ 上凹。事实上
```math
 \frac{f_p''(u)}{\gamma_p}
 =\frac{1-x^p}{v}-p x^{p-1}(1+pv)
 \le\frac p2[1-x^{p-1}(1+2pv)]\le0 .
```
第一步用凸函数 $`s^{p-1}`$ 在 $`[x,1]`$ 上的梯形上界。第二步因 $`(1-v)^{p-1}(1+2pv)`$ 导数符号为 $`p+1-2p^2v`$，故在 $`[0,1/5]`$ 只须比较两端。左端为 1，右端至少 $`(4/5)^5(1+2\cdot5.946/5)\gt1`$。更低指数只用 $`h_p`$ 随 $`p`$ 增加。

**十二维。** 令 $`G_p(u)=F(u)-f_p(u)`$，则在上述凹性范围内 $`G_p''\ge e^{u/10}/10\ge1/10`$。当 $`2^{-9}\le v\le\theta`$ 时，$`G_p`$ 正是矩形最小费减去损失。若 $`v\lt2^{-9}`$，不把 $`F`$ 当作真实最小费；此时后者严格大于 $`\log(2/v)\gt10\log2\gt5\ge h_p(v)`$。

置 $`P_-=5.946,\ P_+=5.947,\ u_0=u(.1135)`$。有理幂证书给出
```math
 \begin{gathered}
 G_{P_-}(u_0)>.000075,\quad |G_{P_-}'(u_0)|<.0002,\quad G_{P_+}(u_0)<-.0004,\\
 G_{P_+}'(u(.113))>.004,\qquad G_{P_-}'(u(.1137))<-.0014 .
 \end{gathered}\qquad (7)
```
由二阶导数下界，$`G_{P_-}`$ 在整段至少为
$`G_{P_-}(u_0)-5G_{P_-}'(u_0)^2\gt.000075-5(.0002)^2\gt0`$。结合 §3、极小宽度段和负见证，得 $`5.946\lt R_{12}\lt5.947`$。阈值接触必在短线的 $`F`$ 分支内部，严格凸性保证唯一。因 $`G'_p`$ 随 $`p`$ 递减，(7) 第二行给出
```math
 .113<v_{10}<.1137,\qquad .332<(2/.1137)^{1/10}-1<q<(2/.113)^{1/10}-1<.333.
```
因而 (4) 给出了 $`t_0`$ 的区间，(3) 成立。

令 $`R=R_{12}`$。在 $`u_{10}`$，$`f_R`$ 与 $`F`$ 的值和导数相等。由凹性、$`t_0=T_{10}(q)`$ 和 (1) 中 $`a=q`$ 这一支，
```math
 f_p(u)\le f_R(u)\le(1+q)u-C_{10}(q)
 =u+q(u-t_0)-E(q)\le H(u).
```
这证明了十二维的 (5)。实际有 $`u_{10}-t_0-E'(q)=qT_{10}'(q)\gt0`$，即接触处已落在 $`B`$ 的直线段上。

**十一维。** 由 $`q=M,\ t_0=.25`$，
```math
 H(u)\ge(1+M)u-Mt_0-E(M)>(1+M)u-.465 .
```
选 $`u_c=\log(2/.111)`$，有
```math
 2.891<u_c<2.90,\qquad f_6(u_c)<3.38,\qquad
 1.333<f_6'(u_c)<1+M .
```
因此在 $`u\ge\log(2/\theta)\gt\log10`$ 上，
```math
 \begin{aligned}
 f_p(u)&\le f_6(u_c)+f_6'(u_c)(u-u_c)\\
 &\le3.38+(1+M)(u-2.891)+.001\cdot.60\\
 &<(1+M)u-.465<H(u).
 \end{aligned}
```
其中 $`u\lt u_c`$ 时换斜率最多损失 $`.001(u_c-u)\lt.001\cdot.60`$。这完成十一维的 (5)，不声称 $`6`$ 是 $`R_{11}`$。

## 5. 法向与环

[原法向证明](actual.md) §3 的前缀错位费、$`L(I)=|I|\exp[-\delta(I)/|I|]`$ 及法向边际均不变。该文式 (5) 的右侧只须以 $`|I|H(-\log L(I))`$ 上界每根线的 $`P(I)`$。最优前缀为空或全长时直接用本页 (5)；其余情形仍作原文的两端弦归约。设弦上的仿射错位费为 $`a_0 x+b_0`$，则 $`0\le b_0/x\le c+d`$。置 $`\xi=-\log x+a_0+b_0/x`$，由 $`1+c+d\lt2`$ 和 (2) 有
```math
 [xH(\xi)]''=\frac{B''(\xi)(1+b_0/x)^2-1-B'(\xi)}x
 \le(4\cdot.173-1)/x<0 .
```
一阶导数连续，弦的两端由本页 (5) 控制，所以对实际行和任意合并行都得到
```math
 \boxed{\int_S(G-g)\le\sum_{j\ne i}\widehat q_j\int_S H(-\log L_j).}\qquad (N)
```
这里 $`g`$ 恢复为实际行在自身面上的法向导数。

[原环引理](actual.md) §4 由 (3)、$`A`$ 凸非减、$`A(0)=0,\ A'\le1`$ 得出。若普通正步合计 $`X`$、回到固定面的步长为 $`s`$（内部环取零）、负步为 $`-t_i`$，则
```math
 \sum_i B(t_i)\le rA((X+s)/r)\le rA(X/r)+s
 \le\sum_{\rm 普通正步}A(u)+s .
```
首步用超可加性，末步用普通正步至多 $`r`$ 个，补零后取 Jensen。返回边保留 $`2/L_i`$ 原价，支付 $`2(e^s-1)-s\ge s`$。

## 6. 负侧的两项预算

**第一层切向导数。** [paths.md §2](paths.md) 式 (6)–(7) 的原价和正向补差估计只需 $`0\le A'\le(e^u-1)_+`$。令
```math
 \xi(\beta)=\min\{c,d(1-\beta)/\beta\},\qquad Z(\beta)=-\log\beta+\xi(\beta).
```
比较空集、整段即有 $`\delta_x/\beta\le\xi(\beta)`$。旧线高度不超过 1，附加斜率的自变量不超过 $`Z(\beta)`$。沿用[第一层余量](lower.md) §2 并用 (2)，只需
```math
 (1+\xi(\beta))\min\{M,.173(Z(\beta)-.25)_+\}
 \le\beta-1-\log\beta\qquad(0<\beta\le1).\qquad (8)
```
当 $`\beta\ge.85`$，$`Z(\beta)\le-\log(.85)+3d/17\lt.25`$，左端为零。当 $`\beta\le.1`$，右端至少 $`3c-1\gt(1+c)M`$。中间按 $`[j/20,(j+1)/20]`$，$`j=2,\ldots,16`$ 分十五片，左式取左端、右式取右端，逐片右减左仍大于 $`.0045`$。故旧线的负侧附加斜率能由余量支付，切向导数贡献仍至多为 2。

**指数预算。** 由 (2)，取 $`K_0=.173,\ s_0=.25`$，
```math
 B(t)\le D_0(t)=\int_0^t\min\{M,K_0(x-s_0)_+\}\,dx
 \le M(t-1+e^{-t})\qquad(t\ge0).\qquad (9)
```
后一式在 $`t\le s_0`$ 显然。在 $`t\ge s_0+M/K_0`$ 用
$`D_0(t)=M[t-s_0-M/(2K_0)]`$ 及 $`s_0+M/(2K_0)\gt1`$。中段右减左的导数为 $`M(1-e^{-t})-K_0(t-s_0)`$，它凹，左端正、右端负，故原差的最小值在两端。

## 7. 复算

[verify_twelve_normal.py](verify_twelve_normal.py) 使用 Python 标准库，从 [verify_fifteen_normal.py](verify_fifteen_normal.py) 和 [verify_thirteen_normal.py](verify_thirteen_normal.py) 复用有理幂与级数函数，不调用旧档的参数证书。$`(1-v)^p`$ 与 $`(2/v)^{1/10}`$ 均用整数幂夹在相邻的 $`10^{-10}`$ 网格点之间。$`\log(1+a)`$ 用交错级数到 16 和 17 次，$`-\log(1-x)`$ 用前 100 项及几何尾界，正指数用 20 阶级数及几何尾界，负指数的 13 阶下界由 Taylor 余项符号给出。(6) 默认每组覆盖 31 段，加密两次为 124 段；(8) 的十五个闭区间无需加密。

~~~sh
python -B verify_twelve_normal.py
python -B verify_twelve_normal.py --refine 2
~~~

脚本不依赖数值求出的接触点，不检查压缩步骤或两层总预算。
