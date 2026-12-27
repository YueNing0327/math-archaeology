# 一条纯投影边的四环：消去一根轴后的三维开链

**已证与未决。** 目标是[齐次行抽取后的式 (4)](homogeneous.md)，这里把环记成
$`a\to b\to c\to d\to a`$，纯投影边是 $`d\to a`$。以下证明一条三维开链不等式：法向角度可以在比截片上界更小的尺度读取，末轴可超出这两个尺度。它给出原四环的剩余量公式和几何充分条件。一般四环尚未证出。本篇的外空点折扣方法采纳了并行复核者的建议，具体连续常数由独立的[有理区间脚本](verify_transfer.py)验证。

## 1. 三维命题

取 $`1\lt p\le19/2`$，包括 $`p\le R_5`$。沿用[原核和两堵墙](../../cross-scale/min-coordinate.md)：
```math
\omega(v)=(1-1/p)[1-(1-v)^p],\qquad
K^x(I)=\int_{(0,x)\setminus I}\omega(|I\cap(u,x)|/x)\,du.
```
沿每根非空行和每根坏行的底集 $`D_i,E_i`$ 分别取
$`\mathcal B_j`$，其中一维价格为 $`B(J)=\int_J y\,dy+|J|^2/2`$。
记 $`B_{ij}=\mathcal B_j(D_i)+\mathcal B_j(E_i)`$，
$`A^*_{ij}=B_{ij}-\mathcal T^*_{ij}`$，$`\mathcal T^*_{ij}`$ 为固定 $`x_i`$ 时沿 $`j`$ 线取[折扣核](../../binary-transfer/rank-chain.md) $`K_*^{x_i}`$ 后的底积分。

对任意 $`0\lt x\le T`$，令 $`U`$ 是三维有界网格并，坐标范围
```math
0<b,c\le T,\qquad 0<d<\infty.
```
$`V=|U|`$，沿真实 $`b`$ 线 $`I_b`$ 定义
$`q=b+|I_b\cap(b,\infty)|`$，沿真实 $`d`$ 线取 $`r=\ell_d`$。在 $`U`$ 上 $`0\lt q\le T`$，但 $`r`$ 没有这个限制。定义
```math
F_T(q,r)=\inf_{\ell>0}\left\{\frac q\ell+\frac{\max(T,\ell)}r\right\}
=\frac qT+\frac Tr-\left(\sqrt{q/T}-\sqrt{T/r}\right)_+^2 .
```
直接分 $`\ell\le T`$ 和 $`\ell\ge T`$ 最小化即得。则
```math
\boxed{\displaystyle
\int_U F_T(q,\ell_d)+A^*_{bc}+B_{cd}
\ \ge\ 4V+\int K^x(I_b)\,dc\,dd .}\qquad (1)
```
只按 $`T`$ 缩放，故以下 $`T=1`$，$`x`$ 允许是任意 $`(0,1]`$ 中的值。三维中的最后一项是 $`B_{cd}`$，并未扣 $`\mathcal T_{cd}`$；回四维时此项的角度另结算。可以将 $`x`$ 随 $`c,d`$ 变化，只须在整根 $`b`$ 线上固定。

## 2. 末段额外付清 $`\max(1/2,\sqrt{\ell_c})`$ 比例的角度

固定 $`b`$，在 $`c,d`$ 平面上令 $`I_d`$ 为从底坐标 $`d`$ 读出的实际 $`c`$ 线，用 $`r_d=|I_d|`$ 表示其长（这里下标是底坐标，$`r_d=\ell_c`$）。令 $`D,E`$ 为这些 $`c`$ 线的非空、坏线底集，$`L=|D|,\ m=|E|`$。记所有 $`c`$ 线的并为 $`J`$，即非空 $`d`$ 线底集，$`P=|J|`$，$`u=\sqrt P\le1`$。空片略过。设 $`g`$ 为所有好 $`c`$ 线的最长长度，没有时取零，$`t=P-g`$。于是 $`J`$ 包含 $`(0,g)`$。

先证明每根坏行都有
```math
K^b(I_d)\le\gamma(P-r_d)+(1-P)\omega(t),\qquad\gamma=1-1/p .\qquad (2)
```
$`J`$ 内空点直接按 $`\gamma`$ 收费。$`J`$ 外空点只可能在 $`g`$ 后。令 $`e=|I_d\cap(g,b)|`$（$`b\le g`$ 时外费为零）。这些空点在 $`(0,b)`$ 中的长度至多 $`\min(1-P,b-g-e)`$，单价至多 $`\omega(e/b)`$。当 $`b\le1-P+g+e`$ 时，$`(b-g-e)\omega(e/b)`$ 非减，因为 $`\omega`$ 凹且过原点；当 $`b`$ 更大时改用 $`(1-P)\omega(e/b)`$，它非增。故外费不超过 $`(1-P)\omega(e/(1-t+e))\le(1-P)\omega(t)`$，末步因 $`e\le t`$，零分母的空费单独取零。

置 $`\lambda(r)=\max(1/2,\sqrt r)`$。以下证明平面上的
```math
\int F_1(q,\ell_d)+B(D)+B(E)
\ \ge\ \int q +2\int_D\sqrt{r_d}\,dd+
         \int_E\lambda(r_d)\,K^b(I_d)\,dd .\qquad (3)
```
无底集的积分都对当前平面的占据点。在 $`F_1`$ 中，$`1/\ell_d`$ 的积分恰是 $`P`$；负修正项因 $`q\le1`$、$`\ell_d\le L`$、面积不超 $`LP`$，至多 $`(\sqrt L-1)_+^2 P`$。主投影与第二堵墙至少有 $`L^2+m^2`$。所以扣去 $`\int q+2\int_D\sqrt{r_d}`$ 后的可用数至少为
```math
(L-u)^2+m^2+2\int_D(u-\sqrt{r_d})\,dd
-(\sqrt L-1)_+^2 P .
```
(2) 中第一项乘 $`\lambda(r_d)`$ 只在坏行上支付，由对应的 $`2(u-\sqrt{r_d})\ge(P-r_d)/u`$ 足付。好行的 $`r_d\le g`$。置 $`L_0=\min(L,1)`$，$`z=t/u^2`$，余数至少为
```math
 (L_0-u)^2+m^2+2(L-m)u(1-\sqrt{1-z}) .
```
确实 $`L\gt1`$ 时 $`(L-u)^2-(1-u)^2\ge(L-1)^2\ge(\sqrt L-1)^2 P`$。如 $`m\ge1`$，单是 $`m^2`$ 已经足付其余每根坏行不超过 1 的索取。否则 $`m\le L_0`$，把 $`L-m`$ 放小成 $`L_0-m`$，再把 $`z`$ 放小成 $`Z=\min(z,1/2)`$。对 $`L_0`$ 配方、再对 $`m`$ 用算术几何平均，由 $`2v-v^2=Z`$，$`v=1-\sqrt{1-Z}`$，以上不小于
```math
 m^2-2muv+u^2 Z\ge mu\,G(z),\qquad
 G(z)=2\sqrt Z-2(1-\sqrt{1-Z}).
```
所以只需
```math
\max(1/2,u)(1-u^2)\omega(u^2z)\le uG(z).\qquad (4)
```

当 $`z\le1/2`$，由[标量有理界](../../binary-transfer/triangle.md) §5 有
$`\omega(t)\le(p-1)t/(1+(p-1)t/2)\le\sqrt{17t/4}`$。
又 $`\max(1/2,u)(1-u^2)\le1/2`$，而
$`G(z)/\sqrt z\ge4-2\sqrt2\gt\sqrt{17}/4`$，得 (4)。当 $`z\ge1/2`$，$`G(z)=2\sqrt2-2`$。若 $`u\le1/2`$，用
$`(1-u^2)\omega(u^2)\le(13/8)u`$，故左端不超 $`13u/16`$。若 $`u\ge1/2`$，则 $`(1-u^2)\omega(u^2)\le 9\cdot11^{-11/10}\lt7/10`$，这是将 $`p`$ 提到 10 后函数的驻点上界。两种均得 (4)。因此 (3) 成立；可用折扣核替换原核。

## 3. 第一条线的角度减去位置收益

对 $`I\subset[0,1]`$，$`s=|I|`$，$`d_I(y)=|(0,y)\setminus I|`$，写
```math
J_x(I)=K^x(I)-\int_I d_I(y)\,dy,\qquad
F(s)=3(2s^2)^{1/3}-4s+s^2 .
```
则
```math
J_x(I)\le\min\{F(s)-s/25,\,12/25,\,(3/5)(1-s)\}\qquad(0<x\le1).\qquad (5)
```
初段行则 $`J_x=0`$。注意不是把 $`K^x`$ 直接换成 $`K^1`$。

先取 $`H(s)=\max_{0\le z\le s}(\omega(z)-z)`$。有
```math
(1-s)H(s)\le \min\{F(s)-s/25,12/25,(3/5)(1-s)\}.\qquad (6)
```
所需的三个一元比较是
```math
\omega(z)-z\le3/5,\quad (1-z)(\omega(z)-z)\le12/25,\quad
z\left(\frac{76}{25}+\frac{(1-z)\omega(z)}z\right)^3\le54\quad(0<z\le1/4)
```
（前两个在整个单位区间）。前两条直接给出对应的 (6)。第三条等价于 $`(1-z)(\omega(z)-z)\le F(z)-z/25`$。令 $`w=(2/s)^{1/3}`$，则
$`F'(s)-1/25=2w-101/25+4/w^3`$，其在正半轴上的最小值为 $`(8/3)6^{1/4}-101/25\gt0`$。因此 $`F(s)-s/25`$ 全段递增，且 $`F(1/4)-1/100\gt12/25`$，(6) 成立。

[核验器](verify_transfer.py)将 $`p`$ 放大到 $`19/2`$，在分母 32768 的有理闭区间上，用
$`\sqrt{1-z}\ge1-z/2-z^2/8-z^3/16-5z^4/16`$ 得到右端 $`\omega`$ 的上界（将其余负系数集中到四次项）。最后一个比较中 $`(1-z)\omega(z)/z`$ 非增，因 $`\omega`$ 凹并过原点；用左端的上界，零处用 $`17/2`$。同一脚本也验证了 (4) 的 $`(1-z)\omega(z)\le(13/8)\sqrt z`$。这是连续覆盖。

再看 $`x\lt1`$，令 $`v=|I\cap(0,x)|/x`$、$`e=s-xv`$。对 $`(0,x)`$ 内空点，记右侧到 $`x`$ 的占据长为 $`xz`$，$`0\le z\le v`$。由 Fubini，这一空点已从位置收益中给出了 $`xz+e`$。故
```math
J_x(I)\le x(1-v)[H(v)+(1-x)v-e] .
```
用 (6) 中的 $`3/5`$，因 $`(1-x)v-e\le(1-x-e)v`$ 且 $`xv(1-v)\le1/4`$，立即得 $`J_x\le(3/5)(1-s)`$。舍去 $`-e`$ 再用 $`12/25`$，得 $`J_x\le x[12/25+(1-x)/4]\le12/25`$。最后
```math
F(xv)-xF(v)-x(1-x)v(1-v)
=3(2v^2)^{1/3}(x^{2/3}-x)-x(1-x)v\ge0
```
由 $`x^{-1/3}-1\ge(1-x)/3`$ 即得。因 $`xv\le s`$ 且 $`F(s)-s/25`$ 非减，(5) 成立。

## 4. 中间平面的好坏行合计

将 (3) 对 $`b`$ 积分。再将 (1) 中剩余项目按固定 $`d`$ 的 $`b,c`$ 平面相加。在这个平面重新用 $`D,E`$ 表示非空、坏 $`b`$ 行的底集，$`L=|D|\le1`$，$`m=|E|`$。非空行 $`I`$ 长 $`s`$，真实 $`c`$ 列 $`A_b`$ 长 $`\beta`$。用 $`\int_I q=s^2+\int_I d_I`$，只须证明
```math
 \int_D [4s-s^2+J_x(I)]\,dc
 + \int_0^1 (1-\lambda(\beta))K_*^b(A_b)\,db
 \le B(D)+B(E)+2\int_0^1\sqrt\beta\,db .\qquad (7)
```

$`L=0`$ 略去。柱内角度分两类空点。对 $`u\in D`$，设 $`r=|A_b\cap(0,b)|`$。若 $`r/b\le\beta/L`$，用总内空长 $`L-\beta`$；否则整笔 $`K^b\le r h_p(r/b)\le\beta h_p(\beta/L)`$，其中 $`h_p(z)=(1-z)\omega(z)/z`$ 非增。因此内空费不超过 $`(L-\beta)\omega(\beta/L)`$。

令 $`z=\beta/L`$，置
```math
C_L(z)=\frac{2\sqrt z}{(1+\sqrt z)\sqrt L}-(1-\sqrt{Lz})\omega(z).
```
则
```math
2\sqrt\beta-2\beta/\sqrt L-(1-\sqrt\beta)(L-\beta)\omega(z)
=(L-\beta)C_L(z).
```
$`C_L(z)\ge0`$：其对 $`\sqrt L`$ 的导数非正，因为 $`2\sqrt z/(1+\sqrt z)\ge\sqrt z\,\omega(z)`$。在 $`L=1`$，所需为 $`(1-z)\omega(z)\le2\sqrt z`$。用 (4) 前的有理上界，令 $`v=\sqrt z`$，化为 $`(p-1)(v-v^2-v^3)\le2`$，由 $`v-v^2-v^3\le5/27`$ 成立。若 $`z\ge3/5`$，甚至 $`C_L(z)\ge3/5`$，因为 $`\sqrt z\gt3/4`$ 且 $`2(3/4)/(1+3/4)-1/4\gt3/5`$。

### 4.1 投影外空点：两种收费

外空点只需支付一半核，因为 $`\lambda\ge1/2`$。扣除
$`B(D)-L^2`$ 和 $`B(E)-m^2`$ 后采用以下两种上界：

* $`L\ge1/2`$：余下至多 $`(9/10-L)_+^2/4`$。按[长投影逐空点法](../../recursive-transfer/rank-first.md) §2，对 $`u\notin D`$ 取 $`r=|D\cap(u,1)|,\,v=u+r`$。沿全部 $`b`$ 的原核支出至多
```math
\int_u^v\omega(1-u/b)\,db+\int_v^1\omega(r/b)\,db
\le r+(\gamma-v)[1-(1-r/v)^p].
```
第一段直接积分，第二段用非增。取一半后，每个空点已有的主投影位移 $`r`$ 足付第一项；$`dv=du`$ 在外空点上把它们依次送到 $`[L,1]`$。因 $`\gamma\lt9/10`$，得所述二次上界。
* $`L\le1/2`$：按[折扣核逐行法](../../binary-transfer/rank-chain.md) §§5、8.2，对每根好行最多再收 $`s/5`$，每根坏行最多再收 $`7s/200`$。具体地，设 $`g_D(c)=|(0,c)\setminus D|`$。外空点总费在沿行积分后每行至多
```math
\frac{g_D(c)}2 J_c(I),\qquad
J_c(I)=\int_{I\cap[c,1]}\frac{\omega(1-c/b)}{b-c}\,db.
```
两笔位移的本行收入至少为 $`g_D(c)(1+\mathbf1_E(c))`$。令
$`\mathcal H(t)=\int_0^t\omega(u/(1+u))\,du/u`$。
有 $`\mathcal H(t)\le12/5+(2/5)t`$ 和 $`\mathcal H(t)\le4+(7/100)t`$。
好行 $`s\gt c`$ 时 $`J_c=\mathcal H(s/c-1)`$（否则为零），坏行 $`J_c\le\mathcal H(s/c)`$，因为被积函数非增。用 $`g_D(c)\le c`$ 即得。这两条切线由[前缀引理 §5](../../recursive-transfer/prefix.md)中凹上界
```math
\mathcal H(t)\le \frac{17}{19}\left[\log(1+t)+\sum_{j=1}^8
\frac{1-v^j}{j}+\frac{1-v^8}{16}\right],\qquad v=\frac1{1+t},
```
分别在 $`t=12/5,13`$ 处求得。[脚本](verify_transfer.py)用 $`\log(1+t)=2\,\mathrm{artanh}(t/(2+t))`$ 前 64 项加几何尾界作有理上界。

这两种步骤只在 $`L\lt1/2`$ 且 $`D`$ 非初段时才需要折扣核；若每张短投影本来就是初段，(1) 中的 $`A^*_{bc}`$ 可直接换成 $`A_{bc}`$。

### 4.2 按投影长结算

记 $`G(s)=(4-2/\sqrt L)s-s^2`$。上节两种结算的好坏行附加斜率依次记作 $`e_g,e_b`$，单独的外空损失为 $`A`$。即
```math
(e_g,e_b,A)=
\begin{cases}
(1/5,7/200,0),& L<1/2,\\
(0,0,(9/10-L)_+^2/4),&L\ge1/2.
\end{cases}
```
由 $`\lambda(\beta)\ge\sqrt\beta`$，仅需证明
```math
\int_D [G(s)+J_x(I)+e_{\mathrm{type}}s]\,dc+A
\le L^2+m^2+\int_0^1(L-\beta) C_L(\beta/L)\,db .\qquad (8)
```

**$`L\le1/4`$。** 好行索取至多 $`a=(21/10-1/\sqrt L)_+^2\le1/100`$。坏行由 (5) 有
```math
G+J_x+7s/200\le3(2s^2)^{1/3}-2s/\sqrt L-s/200\le2L-s/200
```
用算术几何平均。$`L\le11/50`$ 时 $`a=0`$，故 $`2Lm\le L^2+m^2`$ 已足。否则可将坏行上界统一降为 $`2L-1/5000`$：$`s\ge1/25`$ 直接得到；$`s\lt1/25`$ 用 $`G\le0`$、$`K^x(I)\le(p-1)s`$ 得到。故 $`L^2+m^2`$ 减两类行的索取不小于
```math
 (L-m)^2-(L-m)/100+m/5000
 \ \ge\ L/5000-(1/100+1/5000)^2/4>0 .
```

**$`1/4\le L\le9/10`$。** 写 $`z_0=\sqrt L`$，
```math
g(z)=(2+e_g/2-1/z)_+^2,\qquad t(z)=2+e_b/2-1/z,
```
```math
j(z)=\min\{12/25+t(z)_+^2,\ 3/5+(t(z)-3/10)_+^2\}.
```
好行至多收 $`g(z_0)`$，坏行由 (5) 分别配方得至多 $`j(z_0)`$，所以充分条件是
```math
 L^2-L g(z_0)\ge (j(z_0)-g(z_0))_+^2/4 + A .
```
在闭小区间 $`x\le z_0\le y`$，用 $`x^4-y^2g(y)`$ 为左端下界，$`(j(y)-g(x))_+^2/4+A(x^2)`$ 为右端上界，其中 $`A`$ 按当前分支向两边延长。[有理脚本](verify_transfer.py)在两支 $`[0.5,0.708]`$ 和 $`[0.707,0.949]`$ 上分别以 29、130 个闭区间覆盖。所得条件直接由配方证明 (8)，此处不用列余量。

**$`9/10\le L\le1`$。** 此时 $`L-G(s)\ge(3/5)(1-s)^2`$。展开后配方，只须
$`L-3+2/\sqrt L\ge(5/2)(1/\sqrt L-1)^2`$，即 $`L+2\sqrt L\ge5/2`$。如 $`m\ge3/20`$，每一坏行超出 $`L`$ 至多 $`(3/5)[(1-s)-(1-s)^2]\le3/20`$，故 $`m^2`$ 足付。

余下 $`m\le3/20`$。将坏行索取 $`J_x\le(3/5)(1-s)`$ 严格按每个空点 $`3/5`$ 分摊，这是对整行上界的分配，并非逐空点的原核比较。对 $`\beta/L\ge3/5`$ 的列，$`C_L`$ 已付全部空长。其余列上，好行的空长至少
$`(2/5)L-m\ge17/100`$。每条好行 $`I=(0,s)`$ 的余额至少
$`(3/5)(1-s)^2=\int_s^1(6/5)(1-b)\,db`$。故剩下的索取总数至多
```math
\int_0^1 [(3/5)m-(6/5)(17/100)(1-b)]_+\,db
\le \frac{(3/5)^2m^2}{2(6/5)(17/100)}\le m^2 .
```
至此 (8)、(7)、(1) 全部得证。

## 5. 回到实际四环

固定 $`a`$，取 $`U=S_a`$。在原集合各占据点记
```math
R_a=a+|\{a'>a:(a',b,c)\in D_d\}|,\qquad
R_b=b+|\{b'>b:(b',c,d)\in D_a\}|.
```
主投影 $`\mathcal B_a(D_d)+\mathcal B_b(D_a)`$ 等于
$`\int_S(R_a/\ell_d+R_b/\ell_a)`$。所以若每个 $`a`$ 上可选可测尺度 $`T=T(a)`$ 使 $`a,b,c\le T`$ 对该截片几乎处处成立，按 (1) 及 $`K_*^a\le K^a`$ 有
```math
\begin{aligned}
B_{da}+A^*_{ab}+A^*_{bc}+A^*_{cd}-4|S|
\ \ge\ &
\mathcal B_a(E_d)+\mathcal B_b(E_a)-\mathcal T^*_{cd}\\
&+\int_S\left[\frac{R_a}{\ell_d}+\frac{R_b}{\ell_a}
  -F_{T(a)}(q,\ell_d)\right].
\end{aligned}\qquad (9)
```
因为 $`\ell_a\le R_a`$、$`q\le R_b`$，若另有 $`R_a\ge T(a)`$，则方括号逐点非负。若 $`E_d`$ 的第二堵墙可付清 $`\mathcal T^*_{cd}`$，例如 $`c\kappa_p\le a`$ 或每根坏 $`d`$ 线的 $`a`$ 加右侧坏 $`d`$ 线长度至少为 $`c\kappa_p`$（$`\kappa_p=\max_{v}(1-v)\omega(v)`$），整环通过。特别可取 $`a\ge\max(b,c)`$ 时 $`T(a)=a`$，末轴 $`d`$ 无须不超过 $`a`$。更一般地，方括号可降为 $`-(T(a)-R_a)_+/\ell_d`$，不必有逐点非负。

**不能**在 $`a`$ 较小时擅自当 $`R_a\ge T`$。全四环还须处理 (9) 的两项联合补缺；(1) 是比原四环多要求一份统一尺度的开链引理，不是无条件四环结论。
