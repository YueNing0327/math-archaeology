# 跨方向支付缺口：任意长环的原位置报价到 3.68

**结论。** 在任意有限维的正象限中取有界网格并 $`S`$，体积 $`V`$。用[原位置报价](../../binary-transfer/rank-chain.md)的两份投影和原角度核，不用额外端点补贴。可以取
```math
P=3.68
```
使任何有向环 $`C`$ 都满足
```math
\boxed{\qquad
\sum_{i\to j\in C}(M_{ij}-\tau_p T_{ij})\ \ge\ |C| V,\qquad
\tau_p=\min\!\left(1,\frac{P-1}{p-1}\right),\quad p>1 .
\qquad} \qquad (1)
```
更一般地，两边可按任意非负平衡流加权。特别地 $`1\lt p\le P`$ 时可全额扣去每条边的角度费，故对更小的折扣核、或其中若干条边只收投影不扣角度，也都成立。无须任何轴的实际截线或投影为初始段。

这里改进的是**内部环这份特定报价的通用保证**。[本线分配](README.md)不让坏线用到邻线占据点上的主余量，原系数只能到 $`p=2`$。下面在一张二维截片内用好坏两类行的差异转账，允许跨线。它也把[原对数估计](../../recursive-transfer/discount.md)在 $`p\ge P`$ 时的角度系数 $`1/(p-1)`$ 提到 $`(P-1)/(p-1)`$。这不是改进[真实权表的任意维几何下界](../../wall-prices/README.md)：那里用不同的实墙费用和错位费，已经超过 $`5.011`$。这里没有证明 $`P`$ 是 (1) 全额扣费的最佳门槛，也未解决 $`p=R_5`$ 时的任意四环。

**读法。** §§1–5 先用两个固定单价证明 $`P=3.0766489963305487\ldots`$ 的版本，解释空点与占据点怎样跨方向配对。§§6–8 保留好坏行的真实比例，按一根线的整笔剩余需求计费，将同一单边式提高到 $`P=3.68`$。第二版只需第一版的对数展开、四角比较与积分恒等式，不依赖第一版的数值常数。

## 1. 一条边的有向差额

一条 $`i`$ 线记为 $`I_i`$，其占据长为 $`\ell_i`$；非空线的底集为 $`D_i`$，非空且不是单个初始段的称坏线，底集为 $`E_i`$。忽略零测差异。沿 $`j`$ 轴对每根底线 $`D`$ 取
```math
B(D)=\int_D y\,dy+\frac{|D|^2}2
=\int_D \big(y+|D\cap(y,\infty)|\big)\,dy .
```
对其余坐标积分的结果记为 $`\mathcal B_j`$，令
```math
\begin{aligned}
M_{ij}&=\mathcal B_j(D_i)+\mathcal B_j(E_i),\\
T_{ij}&=\int K_p^{x_i}(I_j)\,dx_{\widehat j},\\
K_p^x(I)&=\int_{(0,x)\setminus I}
\omega_p\!\left(\frac{|I\cap(u,x)|}{x}\right)\,du,\qquad
\omega_p(v)=(1-1/p)[1-(1-v)^p].
\end{aligned}
```

取 $`a`$ 为 $`(0.73,0.74)`$ 内满足下式的根，其他常数为
```math
\frac{a^2}{1-a}-a+\log(1-a)=0,\qquad
\lambda=1-a,\quad k=\frac{a^2}{\lambda},\quad P=1+k,\quad
H=-a\log a-\lambda\log\lambda .
\qquad (2)
```
对数均为自然对数。常数验算在 §5。取不对称的错位费与底积分
```math
\delta(I)=\inf_{t\ge0}
\big\{\lambda |(0,t)\setminus I|+H|I\setminus(0,t)|\big\},
\qquad \Delta_i=\int\delta(I_i)\,dx_{\widehat i}.
```
空线和好线的错位费为零。要证的单边式是
```math
\boxed{\quad M_{ij}-\tau_p T_{ij}
\ge V+\int_S\log(\ell_j/\ell_i)+\Delta_i-\Delta_j .\quad} \qquad (3)
```
因此一个方向支付的错位费恰好由它的出边收回。将 (3) 按流量相加，线长对数和错位费都由流量平衡抵消，得到 (1)。下面证明 (3)。

## 2. 空点按先后分账

令 $`s=|I|\gt0`$，$`d(y)=|(0,y)\setminus I|`$。有
```math
 \tau_p K_p^x(I)
 \le a\int_I\log(1+d(y)/s)\,dy+\delta(I).
\qquad (4)
```
空线作零。事实上 $`\omega_p(v)`$ 随 $`p`$ 非减，而 $`\omega_p(v)/(p-1)=[1-(1-v)^p]/p`$ 随 $`p`$ 非增，后者由凹函数过原点的割线斜率可知（$`v=1`$ 直接验）。故 $`\tau_p\omega_p\le\omega_P`$，只证 $`p=P`$。所有一维费用等比例缩放，故可取 $`x=1`$，不截掉 $`I`$ 在 1 以后的部分。

由[对数展开](../../recursive-transfer/discount.md)或直接交换积分，
```math
\int_I\log(1+d(y)/s)\,dy
=\int_{u>0,\ u\notin I}\frac{|I\cap(u,\infty)|}{u+|I\cap(u,\infty)|}\,du .
```
只保留 $`u\lt1`$，将分子及分母里的右侧占据长换为 $`v=|I\cap(u,1)|`$，所得分式只减小。故扣除 $`a`$ 倍对数后，每个空点的剩余索取至多为
```math
\omega_P(v)-\frac{av}{u+v}.
```
任取阈值 $`t\ge0`$。

* **$`u\lt t`$。** 因 $`u+v\le1`$，差额至多 $`\max_{0\le v\le1}[\omega_P(v)-av]\le\lambda`$。最后一步见 §5。
* **$`t\lt u\lt1`$。** 只须考虑 $`t\lt1`$，令 $`q=|I\cap(t,1)|`$。因 $`v\le q`$ 且 $`\omega_P(v)\le kv`$，差额至多 $`q[k-a/(u+v)]_+`$。这里
  $`u+v=t+q+|(t,u)\setminus I|`$。故按空点长度积分，变量 $`u+v`$ 恰好从 $`t+q`$ 走到 $`1`$，总数至多
  ```math
    q\int_0^1 [k-a/r]_+\,dr
    =q[k-a-a\log(k/a)]=qH .
  ```
  最后用 $`k-a=-\log\lambda`$ 和 $`k/a=a/\lambda`$。这不超过 $`H|I\setminus(0,t)|`$。

取 $`t`$ 的下确界即得 (4)。注意右侧全线长度 $`s`$ 和全线错位费均未换成截进 $`(0,x)`$ 后的数据。

## 3. 平面内的好坏行配对

固定除 $`i,j`$ 外的所有坐标，在 $`(x_i,x_j)=(x,y)`$ 平面上令 $`I_y`$ 为 $`i`$ 行，$`f(y)=|I_y|`$。记非空行底集 $`D`$、坏行底集 $`E`$、好行底集 $`G=D\setminus E`$，$`L=|D|\gt0`$，$`b=|E|/L`$。列长 $`\beta(x)=|\{y:x\in I_y\}|`$。下面的支付式是
```math
\int_E\delta(I_y)\,dy
\ \le\ \lambda\int \beta(x)\log\!\frac L{\beta(x)}\,dx
 +C_b\int_E f(y)\,dy,\qquad
C_b=\max\{bH,\ H+\lambda\log b\}.
\qquad (5)
```
零列按零计。$`b=0`$ 时取 $`C_0=0`$；$`b=1`$ 用 $`\delta(I_y)\le H f(y)`$ 即可。

以下 $`0\lt b\lt1`$。记 $`c=\min(H,\lambda\log(1/b)/(1-b))`$。在固定 $`x`$ 处令
```math
u=\frac{|\{y\in E:x\in I_y\}|}{L},\qquad
v=\frac{|\{y\in G:x\in I_y\}|}{L},\qquad u+v=\beta(x)/L .
```
有逐点不等式
```math
\lambda (u+v)\log\frac1{u+v}
\ \ge\ \lambda(b-u)v+c\,u(1-b-v).
\qquad (6)
```
左减右关于每个变量分别凹，故只需查矩形 $`[0,b]\times[0,1-b]`$ 的四角。在 $`(0,0),(b,1-b)`$ 两边同为零；在 $`(0,1-b)`$ 用 $`-\log(1-b)\ge b`$；在 $`(b,0)`$ 用 $`c(1-b)\le\lambda\log(1/b)`$。

将 (6) 乘 $`L`$ 再对 $`x`$ 积分，右侧为
```math
\frac1L\int_E\int_G
\big[\lambda |I_z\setminus I_y|+c|I_y\setminus I_z|\big]\,dz\,dy .
```
每个 $`I_z`$ 是初始段，故方括号至少为 $`\delta(I_y)-(H-c)f(y)`$。因此列对数这笔收入至少为
```math
(1-b)\int_E\big[\delta(I_y)-(H-c)f(y)\big]\,dy .
```
余下的 $`b\delta(I_y)`$ 按 $`bH f(y)`$ 计。未付系数恰是
```math
bH+(1-b)(H-c)=H-(1-b)c=\max\{bH,\ H+\lambda\log b\}.
\qquad (7)
```
这证明了 (5)。这里保留 $`bH`$ 一支是必要的：当配对给出的后段单价超过 $`H`$ 时，超出的部分只乘在差集上，不能按整根行长回收。

## 4. 剩余收入与第二墙恰好够用

在同一张平面中对 $`y\in D`$ 置 $`R=R(y)=y+|D\cap(y,\infty)|\ge L`$，有 $`B(D)=\int_D R`$，且 $`B(E)\ge\int_E bL`$。每根坏行都满足
```math
R+bL\ \ge\
 f\left[1+\log\frac{R^a L^\lambda}{f}+ C_b\right] .
\qquad (8)
```
实际上，若 $`C_b=H+\lambda\log b`$，加权算术几何平均给
```math
 R+bL=a\frac R a+\lambda\frac{bL}\lambda
 \ge e^H R^a (bL)^\lambda .
```
若 $`C_b=bH`$，对 $`0\le b\le1`$ 有
```math
\log(R/L+b)-a\log(R/L)\ge bH .
```
这是因为左边关于 $`b`$ 凹，在 $`b=0`$ 时为 $`\lambda\log(R/L)\ge0`$，在 $`b=1`$ 时正是上一式。两支都给 $`R+bL\ge e^{C_b} R^a L^\lambda`$，再用 $`r\ge1+\log r`$ 得 (8)。好行无需 $`C_b`$，由 $`R\ge R^a L^\lambda`$ 同样得到无 $`bL`$、无 $`C_b`$ 的 (8)。

逐行积分并沿用 (5)、(7)，记平片为 $`U`$，可得
```math
\begin{aligned}
B(D)+B(E)
&\ge |U|+\int_U\log(R/f)
   -\lambda\int_U\log(R/L)+C_b\int_E f\\
&\ge |U|+\int_U\log(\beta/f)
    +a\int_U\log(R/\beta)+\int_E\delta(I_y)\,dy .
\end{aligned}
\qquad (9)
```
第二行只用 $`\int \beta\log(L/\beta)=\int_U\log(L/\beta)`$ 再整理，没有重复使用坏行底集。对每个固定 $`x`$，实际列 $`I=\{y:(x,y)\in U\}`$ 包含于 $`D`$，所以
$`R(y)\ge y+|I\cap(y,\infty)|=\beta(x)+|(0,y)\setminus I|`$。由 (4)，(9) 中 $`a`$ 倍的对数积分加上**列**错位费，足以支付 $`\tau_p\int K^x_p(I)\,dx`$。代回并对其余坐标积分，行错位费为 $`\Delta_i`$，列错位费为 $`\Delta_j`$，得到 (3)。

## 5. 常数与复算

令 $`g(a)=a^2/(1-a)-a+\log(1-a)`$，则 $`g'(a)=(1-a)^{-2}-(1-a)^{-1}-2`$ 在 $`a\gt1/2`$ 为正。根的区间见下。$`\omega_P(v)-av`$ 的最大点满足 $`1-v=(a/k)^{1/k}=:z`$。代回，最大值不超过 $`\lambda`$ 等价于 $`akz\le1`$。实际上 $`k\lt2.11`$，$`a/k=\lambda/a\lt27/73`$，所以 $`z\lt0.63`$，且 $`0.74\cdot 2.11\cdot0.63\lt1`$。

下段只用有理数检查这些界；将 $`-\log(1-a)`$ 写成 $`2\sum_{j\ge0}t^{2j+1}/(2j+1)`$，$`t=a/(2-a)`$，尾项用等比级数上界。

~~~python
from fractions import Fraction as F

def bounds(a):
    t = a / (2-a)
    partial = 2*sum(t**(2*j+1)/(2*j+1) for j in range(48))
    remainder = 2*t**97/(97*(1-t*t))
    upper = a*a/(1-a)-a-partial
    return upper-remainder, upper

lo, hi = F("0.73784181156495964395"), F("0.73784181156495964396")
assert bounds(lo)[1] < 0 < bounds(hi)[0]
assert (F("3.0766489963305486999") < 1+lo*lo/(1-lo)
        < 1+hi*hi/(1-hi) < F("3.0766489963305487002"))
assert F(27,73)**100 < F(63,100)**211
assert F(211,100)*F(74,100)*F(63,100) < 1
~~~

**为何这样取常数。** 在 §2 的尾段估计和 §4 的加权算术几何平均之间，所用的标量条件是 $`k-a-a\log(k/a)\le H`$。对固定 $`k\gt1`$，右减左关于 $`a`$ 的导数为 $`\log(k(1-a)/a^2)`$，严格递减。极大点 $`k=a^2/(1-a)`$ 与取等条件联立即为 (2)。这只解释这组充分条件的选择，不排除换成更精细的角度估计或配对后继续提高。

## 6. 提高到 3.68：用一整条线的剩余需求作错位费

**从这里起改用第二套参数**，不用 (2) 和 (7)：
```math
P=\frac{92}{25}=3.68,\qquad k=P-1,\qquad
a=\frac{637}{1000},\qquad \lambda=1-a.
```
设 $`h(t)=-t\log t-(1-t)\log(1-t)`$，端点按连续延拓，$`H=h(\lambda)`$。定义
```math
\begin{aligned}
J(I)&=\int_I\log(1+d(y)/|I|)\,dy,\qquad d(y)=|(0,y)\setminus I|,\\
\delta(I)&=\sup_{x>0}\,[K_P^x(I)-aJ(I)]_+ .
\end{aligned}
```
空线仍取零。此定义不含相邻坐标或好坏行比例，故同一方向的 $`\Delta_i`$ 在不同的边上仍是同一笔费用。网格并只有有限种截线，底积分没有可测性问题。好线的费用为零；新定义直接给出 (4)，因为仍有 $`\tau_p\omega_p\le\omega_P`$。

仍在 §3 的一张平面中令 $`b=|E|/L`$。这次取
```math
C_b=\inf_{r\ge1}\{\log(r+b)-a\log r\}.
```
因此 (8) 对新 $`C_b`$ **直接成立**：取 $`r=R/L`$，得 $`R+bL\ge e^{C_b}R^aL^\lambda`$。当 $`0\lt b\lt1`$，定义
```math
\nu_b=\lambda\,\frac{1-b}{b}\log\frac1{1-b},
\qquad \mu_b=\lambda\log\frac1b .
```
**单线目标。** 对每个 $`t\ge0`$ 同时有
```math
\boxed{\quad
\delta(I)\le C_b|I|+\nu_b|(0,t)\setminus I|+\mu_b|I\setminus(0,t)| .
\quad} \qquad (10)
```
另外对所有线均有 $`\delta(I)\le H|I|`$。两式在 §7 证明。

先说明为何足够。在 (6) 中将右侧改为
```math
\frac{\nu_b}{1-b}(b-u)v+\frac{\mu_b}{1-b}u(1-b-v).
```
四角都恰好相等，分别凹的证明不变。乘 $`L`$ 后积分，右侧正是
```math
\int_E\frac1{|G|}\int_G
\left[\nu_b|I_z\setminus I_y|+\mu_b|I_y\setminus I_z|\right]dz\,dy .
```
对每一对好坏行，将好行 $`I_z`$ 取作 (10) 中的初始段。立刻得到 (5) 的不等式，尾系数换为新的 $`C_b`$。端点 $`b=0`$ 无需配对；$`b=1`$ 用 $`\delta(I)\le H|I|`$ 和 $`C_1\ge H`$，后者由加权算术几何平均。于是 (9)、(3)、(1) 原样成立。

## 7. 在整根线上，阈值前的空长只看两端

只需要以下两个标量条件，§8 验证：
```math
\begin{aligned}
\omega_P(v)-av&\le\lambda &&(0\le v\le1),\\
(1-s)\omega_P(v)-av\log(1/s)&\le s\,h(\lambda v/s)
   &&(0\le v\le s\le1,\ s>0).
\end{aligned} \qquad (11)
```
先记下两个可用下界。若 $`0\lt b\le1`$，则对所有 $`0\le z\le1`$，
```math
C_b\ge h(\lambda z)+\lambda z\log b,\qquad C_b\ge bH . \qquad (12)
```
第一式：用权重 $`1-\lambda z,\lambda z`$ 作算术几何平均，
$`r+b\ge e^{h(\lambda z)}r^{1-\lambda z}b^{\lambda z}`$，再用 $`r\ge1`$。零权重取极限。第二式由 $`\log(r+b)-a\log r`$ 关于 $`b`$ 凹，比较 $`b=0,1`$ 两端，后一端用第一式取 $`z=1`$。

证明 (10) 时先固定角度尺度 $`x`$，把所有长度（包括 $`t`$）除以 $`x`$，即令 $`x=1`$。令 $`s=|I\cap(0,1)|`$，只需看 $`0\lt s\lt1`$。右边各项均非负，证明时可将 $`I`$ 截到 $`(0,1)`$、将 $`t`$ 降到 $`\min(t,1)`$，这些操作只会减小右边。左边原线的 $`J`$ 按 §2 的空点展开也不小于截短后的 $`J`$。

把 $`(0,1)`$ 中的空点按从左到右的累计空长 $`w\in(0,1-s)`$ 编号，记该空点右侧至 1 的占据长为 $`v(w)`$。有 $`v`$ 非增，$`0\le v\le s`$，空点坐标加 $`v`$ 正是 $`s+w`$。扣除对数后
```math
K_P^1(I)-aJ(I)
\le\int_0^{1-s}\left[\omega_P(v(w))-\frac{a v(w)}{s+w}\right]dw .
```
令 $`d=|(0,t)\setminus I|`$，$`q=|I\cap(t,1)|`$。将空点按 $`w\lt d`$ 和 $`w\gt d`$ 分成两段，$`v`$ 的段平均分别为 $`u,v`$，有 $`s\ge u\ge q\ge v\ge0`$。某段为空时，前段的平均约定为 $`s`$，后段的平均约定为 0。每段内对 $`\omega_P`$ 用凹性，对 $`v(w)`$ 与 $`1/(s+w)`$ 用同向单调函数的乘积平均不小于平均的乘积。于是再扣掉 $`\nu_b d+\mu_b q`$ 后，上界为
```math
\begin{aligned}
Q(d)={}&d\omega_P(u)+(1-s-d)\omega_P(v)\\
 &-au\log\frac{s+d}{s}+av\log(s+d)-\nu_b d-\mu_b v .
\end{aligned} \qquad (13)
```
最后一项是用 $`q\ge v`$ 放宽。固定 $`s,u,v`$ 后，唯一非仿射项是 $`-a(u-v)\log(s+d)`$，所以 $`Q`$ 关于 $`d`$ 凸。两个端点不需要对应真实形状。

* $`d=0`$：由 (11) 第二式，$`Q(0)\le s h(\lambda v/s)-\mu_b v\le s C_b`$，最后在 (12) 中取 $`z=v/s`$。
* $`d=1-s`$：令 $`Z=(1-s)\omega_P(u)-au\log(1/s)`$。由 (11) 第二式和 $`h`$ 在 $`[0,\lambda]`$ 上非减，$`Z\le sH`$。又 $`\log(1/s)\ge 1-s`$，故由第一式 $`Z\le\lambda(1-s)`$。按比例 $`b,1-b`$ 合成，
  ```math
  Z\le bsH+(1-b)\lambda(1-s)\le s C_b+\nu_b(1-s),
  ```
  其中 $`-\log(1-b)\ge b`$。代入 (13)，得 $`Q(1-s)\le s C_b`$。

故 (10) 的右边足付任意尺度的剩余需求，复原长度、取正部和上确界即可。另一个不带 $`b`$ 的界 $`\delta(I)\le H|I|`$ 更直接：全体空点作为一段，以 $`v`$ 的全段平均代入 (11) 第二式即可。这也处理了全是坏行的平片。

## 8. 3.68 的一维有理证书

(11) 第一式仍等价于 $`ka(a/k)^{1/k}\le1`$，取 67 次幂成为有理比较。第二式在 $`v=0`$ 时显然；其余令 $`z=v/s`$。由 $`-(1-t)\log(1-t)`$ 在 $`[0,1]`$ 上凹且在 0 处取零，
```math
h(\lambda z)\ge z[H+\lambda\log(1/z)] .
```
所以把 (11) 第二式除以 $`v`$ 后，一个充分条件是
```math
(1-s)U(v)-(a-\lambda)\log(1/s)-\lambda\log(1/v)\le H,
\quad U(v)=\omega_P(v)/v,\quad 0<v\le s\le1 .
\qquad (14)
```
函数 $`U`$ 非增，$`U(0)=k`$ 按连续延拓。固定 $`v\in[b,c]`$，用 $`U(b)`$ 的有理上界 $`u`$，并将 $`-\lambda\log(1/v)`$ 放大为 $`-\lambda\log(1/c)`$。余下关于 $`s\in[b,1]`$ 的项是凹函数，最大点为 $`s=\max(b,(a-\lambda)/u)`$，因为 $`u\ge U(1)\gt a-\lambda`$。这就只需对 $`v`$ 一维细分。

下段 Python 脚本用整数二分给出 $`(1-b)^{92/25}`$ 的下界，取 $`-\log t`$ 时先把 $`t`$ 倍增到 $`[1/2,1]`$，再取正项级数的前七项作下界。$`H`$ 也只用下界。整个证书只在通过一个闭区间时才停止细分，不靠有限点插值。

~~~python
from fractions import Fraction as F
from functools import lru_cache

a=F(637,1000)
l=1-a
r=a-l
k=F(67,25)
assert (k*a)**67 * (a/k)**25 < 1

def short(t):
    z=(1-t)/(1+t)
    return 2*sum(z**(2*j+1)/(2*j+1) for j in range(7))
two=short(F(1,2))
@lru_cache(None)
def neglog(t):
    assert 0<t<=1
    j=0
    while t<F(1,2):
        t*=2
        j+=1
    return j*two+short(t)

H=a*neglog(a)+l*neglog(l)
@lru_cache(None)
def high(v):
    if not v: return k
    x=(1-v)**92
    n=1<<28
    bot,top=0,n
    while top-bot>1:
        mid=(top+bot)//2
        if mid**25*x.denominator <= x.numerator*n**25: bot=mid
        else: top=mid
    return k/(k+1)*(1-F(bot,n))/v
stack=[(F(0),F(1),0)]
count=depth=0
while stack:
    b,c,j=stack.pop()
    u=high(b)
    s=max(b,r/u)
    assert s<=1
    if (1-s)*u-r*neglog(s)-l*neglog(c)<=H:
        count+=1
        depth=max(depth,j)
        continue
    assert j<60
    m=(b+c)/2
    stack.extend(((b,m,j+1),(m,c,j+1)))
print(count,depth)
~~~

实跑输出为 `170 13`，分别是通过的闭区间数和最大二分深度。这是 (14) 的有理区间证明，不是对网格并逐一枚举，也不是最佳常数证明。
