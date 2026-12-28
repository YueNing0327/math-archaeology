# 穿过原点的临界权重：最左粒子留下的对数修正

记 $`\eta_n`$ 为 $`U_n(\eta_n)=0`$ 的唯一解，见[穿越顺序](ring-edge-harmonic.md)。在[双尺度稿](ring-edge-double.md)的框架下，令 $`\ell_n=\log(3n)`$，这里证明
```math
 \boxed{\displaystyle
 \eta_n=3n-1-\frac1{2\ell_n}
       +\frac{3\rho_2(0)}{(3\ell_n/2)^{4/3}}
       +O\!\left(\frac{\log\ell_n}{\ell_n^2}\right).} \qquad (1)
```
其中
```math
 \rho_2(0)=\frac{2^{1/3}\sqrt3}{2\pi}
 \frac{-\mathrm{Ai}'(0)}{\mathrm{Ai}(0)}
 \approx 0.25319682,\qquad
 3\rho_2(0)(2/3)^{4/3}\approx0.44237560 .
```
近似值只解释系数大小，不参与证明。用[零点复核脚本](verify_ring_airy.py)的初始斜率区间和正根二分，第四项系数落在 $`[0.44237559605391,0.44237559605392]`$。常数项 $`-1`$ 来自粒子处的半点计数和微分方程里一个小的系数差。两个对数修正却都来自最左边的粒子。特别地，$`\eta_n`$ 最终从 $`3n-1`$ 的下方逼近这条直线；这里没有断言误差单调。

**后续加强。** [欧拉常数定标](ring-edge-euler.md)与[完整的线性响应](ring-edge-response.md)给出更小的余项。[第一版的竖线积分复算](verify_ring_edge_log.py)只对应本文的局部近似，不是完整响应。

## 1. 保留最左边的那一项

以下令 $`\eta=\eta_n\to\infty`$，在[加权前沿](ring-edge-family.md)的绝对坐标下取
```math
 \begin{gathered}
 x_j=\eta^{-2/3}U_j(\eta),\quad x_n=0,\quad A=-x_1,\quad
 d_j=x_{j+1}-x_j,\quad c=2-1/\eta,\quad h=\eta^{-3/4},\\
 H(z)=\eta^{-1/3}L(\eta^{2/3}z),\quad
 a_j(z)=(z-x_j)^{-1},\quad D(z)=\sum_{j\ge1}(a_j(z)-a_{j+1}(z))^2,\\
 u_c(z)=\mathrm{Ai}(e^{-\mathrm i\pi/3}z/c^{2/3}),\qquad
 F_c=-c\,u_c'/u_c,\qquad \rho_c(x)=-\Im F_c(x)/\pi.
 \end{gathered}
```
这里 $`L`$ 是[运动稿 §1](ring-edge-motion.md)中绝对坐标下的对数导数。下文简写 $`F=F_c`$。由[相位稿 (4)](ring-edge-phase.md)换元，两个方程是
```math
 H^2-cH'=-z+\eta^{-1}\big[(z+A)^{-2}+D(z)\big],
 \qquad F^2-cF'=-z . \qquad (2)
```
第一式的 $`(z+A)^{-2}`$ 来自展开相邻差的平方时，最左一项只出现一次。若直接把整个方括号当作小误差，会丢掉 (1) 的两个对数项。

记 $`N_\eta(x)=\#\{j:x_j\le x\}`$，$`M_c(x)=\int_{-\infty}^x\rho_c(v)\,dv`$。以下引用[双尺度稿 (6)–(9)](ring-edge-double.md)：

* 在 $`|x|\le K(\log\eta)^{2/3}`$ 上，$`N_\eta(x)=\eta M_c(x)+O_K(\log\eta)`$，其中 $`K`$ 任意固定。还用 $`M_c(-T)\asymp\exp(-4T^{3/2}/(3c))`$（$`T`$ 大），以及 $`M_c(0)=c/6`$。
* $`A^{3/2}=(3c/4)\log\eta+O(\log\log\eta)`$，$`d_1=O(A^{-1/2})`$，故 $`A\to+\infty`$。
* 在高度 $`h`$ 和 $`2h`$ 组合的平滑计数 $`J_h(0)`$ 上，令 $`B(t)=\eta[H(\mathrm i t)-F(\mathrm i t)]`$，有
  ```math
   \begin{aligned}
   J_h(0)&=n-\tfrac12+O(\eta^{-1/4}\sqrt{\log\eta}),\\
   J_h(0)&=\eta c/6+O(\eta h^2)
    +\frac1\pi\Re\left(2\int_h^\infty B(t)\,dt
                          -\int_{2h}^\infty B(t)\,dt\right).
   \end{aligned} \qquad (3)
  ```

下面只需精算 (3) 里的积分。特别注意这里是**实部、正号**：计数用负的虚部，但路径是沿虚轴向下走。

## 2. 沿虚轴反向积分

对 $`z`$ 取上半平面，令 $`S(z)=\sqrt{-z}`$，选虚部为负的支。$`H,F`$ 的虚部都为负，且 $`F`$ 延拓到实轴并有 $`\Im F(0)\lt0`$。先列出将用的统一界：
```math
 \begin{aligned}
 -\Im F(\mathrm i t)&\gtrsim \sqrt{1+t},\qquad
 |F'(\mathrm i t)|\lesssim(1+t)^{-1/2}\quad(t>0),\\
 |F(\mathrm i t)-S(\mathrm i t)|&\lesssim t^{-1},\qquad
 |F'(\mathrm i t)-S'(\mathrm i t)|\lesssim t^{-2}\quad(t\ge1).
 \end{aligned} \qquad (4)
```
事实上，半平面的施瓦茨引理给 $`|F'(z)|\le-\Im F(z)/\Im z`$（把源点和像点分别用分式变换送到单位盘的 0 即得）。由 (2) 和 $`|F+S|\ge-\Im F`$，有 $`|F-S|\le c/\Im z`$。柯西估计给导数差，且 $`-\Im S(\mathrm i t)=\sqrt{t/2}`$。剩下的有界区间用 $`1\le c\le2`$ 上的连续性与严格符号。同理由原始的相邻乘积公式，
$`|H^2-S^2|\le(2+\eta^{-1})(-\Im H)/\Im z`$，故 $`|H-S|\le(2+\eta^{-1})/\Im z`$。

置 $`R_0(t)=(A+\mathrm i t)^{-2}`$，$`q(t)=\mathrm i[H(\mathrm i t)+F(\mathrm i t)]/c`$。$`H',F'`$ 的撇号对复坐标 $`z`$，$`B',R_0'`$ 对实变量 $`t`$。由 (2) 相减，
```math
 B'=qB-\frac{\mathrm i}{c}\big[R_0+D(\mathrm i t)\big],\qquad
 \Re q(t)\ge c_0\sqrt{1+t} \qquad (5)
```
有固定 $`c_0\gt0`$。若 $`Y'=qY+f`$ 且 $`Y`$ 在无穷远至多多项式增长，则乘积分因子后从无穷远向下积分得
```math
 |Y(t)|\le\int_t^\infty
   \exp\!\left(-c_0\int_t^s\sqrt{1+v}\,dv\right)|f(s)|\,ds .
```
再对 $`t`$ 积分并交换非负积分的顺序，有
```math
 \int_h^\infty |Y(t)|\,dt\lesssim
 \int_h^\infty \omega(s)|f(s)|\,ds,\qquad
 \omega(s)=\min\{s,(1+s)^{-1/2}\}. \qquad (6)
```
因为指数里的积分至少为 $`\tfrac23(s-t)\sqrt{1+s}`$。上述终端条件对每个固定 $`\eta`$ 的 $`B`$ 成立，无需先对 $`\eta`$ 一致。由
```math
 |D(\mathrm i t)|\le
 \left(\sum_j |a_j(\mathrm i t)-a_{j+1}(\mathrm i t)|\right)^2
 \le\left(\int_{-\infty}^\infty\frac{du}{t^2+u^2}\right)^2
 =\frac{\pi^2}{t^2},
```
在 (5) 用单次积分还得到 $`|B(t)|\lesssim 1/t`$，常数与 $`\eta`$ 无关。

## 3. 所有相邻差合起来，贡献仍比最左一项小

取 $`T_0^{3/2}=(3c/8)\log\eta`$，故 $`T_0\asymp A`$。由 §1 的粗计数，区间 $`[-T_0-1,-T_0]`$ 中至少有常数乘 $`\sqrt\eta`$ 个粒子。确实，$`M_c(-T_0)\asymp\eta^{-1/2}`$，而 $`M_c(-T_0-1)=o(\eta^{-1/2})`$。在 $`[-2,-1]`$ 中则至少有常数乘 $`\eta`$ 个粒子，因为该段极限密度有统一正下界。

由[运动稿 §3](ring-edge-motion.md)已知 $`d_j`$ 随 $`j`$ 递减。一个长度为 1 的区间有 $`m`$ 个粒子，内部至少有一段间隙不超过 $`1/(m-1)`$，故其右侧所有间隙也不超过此值。于是
```math
 d_j\lesssim
 \begin{cases}
 A^{-1/2},&x_j<-T_0,\\
 \eta^{-1/2},&-T_0\le x_j<-1,\\
 \eta^{-1},&x_j\ge-1.
 \end{cases}
```
第一种用 $`d_1`$ 的上界。前两种的右端 $`x_{j+1}`$ 分别不超过 $`-T_0/2`$ 和 $`-1/2`$，这里取 $`\eta`$ 充分大。逐段用柯西不等式，
```math
 |a_j(\mathrm i t)-a_{j+1}(\mathrm i t)|^2
 \le d_j\int_{x_j}^{x_{j+1}}\frac{du}{(t^2+u^2)^2}.
```
因间隙内部不交，而 $`\int_b^\infty(t^2+u^2)^{-2}\,du\lesssim(t+b)^{-3}`$ 对 $`b\ge0`$ 成立，得到
```math
 |D(\mathrm i t)|\lesssim
 \frac{A^{-1/2}}{(A+t)^3}
 +\frac{\eta^{-1/2}}{(1+t)^3}
 +\frac1{\eta t^3}. \qquad (7)
```
所以
```math
 \int_h^\infty\omega(t)|D(\mathrm i t)|\,dt
 \lesssim A^{-3}+\eta^{-1/2}+(\eta h)^{-1}. \qquad (8)
```
第一项用 $`\omega(t)\le t^{-1/2}`$ 后按 $`t=A v`$ 缩放；第三项在小 $`t`$ 处用 $`\omega(t)\le t`$。这一步只用了粗计数和间隙单调性，未要求逐点展开 $`D`$。

## 4. 对最左一项作线性响应

取
```math
 B_1(t)=-R_0(t) F'(\mathrm i t).
```
若右端扰动是常数，(2) 中把 $`z`$ 平移就能吸收它；$`-F'`$ 正是该平移的一阶响应。这里 $`R_0`$ 随 $`t`$ 缓慢变化，必须另算导数代价。对 (2) 求导得 $`cF''=2FF'+1`$，所以
```math
 B_1'=\frac{2\mathrm i F(\mathrm i t)}c\, B_1
       -\frac{\mathrm i}c R_0-R_0'F'(\mathrm i t).
```
故 (5) 减去此式后，$`Y=B-B_1`$ 满足 $`Y'=qY+f`$，其中
```math
 f=-\frac{\mathrm i}c D(\mathrm i t)
       +R_0'F'(\mathrm i t)
       +\frac{\mathrm i}{c\eta} B B_1 .
```
由 (4) 和 $`|B(t)|\lesssim1/t`$，后两项的模之和至多为常数乘
```math
 (1+t)^{-1/2}
 \left[\frac1{(A+t)^3}+\frac1{\eta t(A+t)^2}\right].
```
乘上 $`\omega(t)`$ 后，第一项积分为 $`O(A^{-3}\log A)`$，对数来自 $`1\lt t\lt A`$ 上的 $`O(A^{-3}/t)`$；第二项积分为 $`O(\eta^{-1}A^{-2})`$，因为 $`\omega(t)/[t\sqrt{1+t}]`$ 可积。由 (6)、(8)，
```math
 \int_h^\infty|B-B_1|\,dt
 \lesssim A^{-3}\log A+\eta^{-1/2}+(\eta h)^{-1}
 =O(A^{-3}\log A). \qquad (9)
```
而 $`\int_0^{2h}|B_1|\,dt=O(h/A^2)`$。所以 (3) 中积分的组合等于 $`\int_0^\infty B_1(t)\,dt+O(A^{-3}\log A)`$，这里没有直接把穿过极点的 $`B`$ 积到高度 0。

## 5. 两个不同尺度的积分

将 $`F'=S'+(F'-S')`$ 代入 $`B_1`$。平方根部分的主贡献来自 $`t`$ 与 $`A`$ 同阶的位置。因 $`S'(z)=-1/(2\sqrt{-z})`$，
```math
 \begin{aligned}
 \frac1\pi\Re\int_0^\infty -R_0(t)S'(\mathrm i t)\,dt
 &=\frac1{2\pi A^{3/2}}\Re\left[
 e^{\mathrm i\pi/4}\int_0^\infty \frac{v^{-1/2}}{(1+\mathrm i v)^2}\,dv\right]\\
 &=\frac1{4A^{3/2}} . \qquad (10)
 \end{aligned}
```
括号内恰为从 0 沿正虚轴积分 $`w^{-1/2}(1+w)^{-2}\,dw`$。将路径转回正实轴，内外两条圆弧都消失；再令 $`w=u^2`$，积分为 $`\int_0^\infty 2(1+u^2)^{-2}\,du=\pi/2`$。

另一部分由靠近原点的场决定。记 $`G=F-S`$，由 (4) 以及 $`F`$ 在 0 附近正则，
```math
 |G'(\mathrm i t)|\lesssim
 \begin{cases}t^{-1/2},&0<t\le1,\\ t^{-2},&t\ge1 .\end{cases}
```
用 $`|R_0(t)-A^{-2}|\lesssim\min(t A^{-3},A^{-2})`$，在 $`1,A`$ 两处分段，知把此部分的 $`R_0`$ 换成 $`A^{-2}`$ 只损失 $`O(A^{-3}\log A)`$。又 $`G(\mathrm i t)\to0`$，$`G(0)=F(0)`$，故
```math
 \int_0^\infty G'(\mathrm i t)\,dt=\mathrm i F(0),\qquad
 -\frac1{\pi A^2}\Re\int_0^\infty G'(\mathrm i t)\,dt
 =-\frac{\rho_c(0)}{A^2}. \qquad (11)
```
不能在 (10) 中也把 $`R_0`$ 直接换成常数，因为 $`S'`$ 的尾部不可积。

## 6. 回到穿越编号

把 (9)–(11) 代回 (3)。两种平滑误差 $`\eta h^2`$ 和 $`\eta^{-1/4}\sqrt{\log\eta}`$ 都是 $`o(A^{-3})`$。因此
```math
 n-\tfrac12
 =\frac{\eta}{3}-\frac16+\frac1{4A^{3/2}}-\frac{\rho_c(0)}{A^2}
    +O(A^{-3}\log A), \qquad (12)
```
其中 $`-1/6`$ 是 $`\eta c/6`$ 中 $`c=2-1/\eta`$ 的贡献。先由此得到 $`\eta=3n-1+O(1/\log\eta)`$，因而 $`\log\eta=\ell_n+O(1/n)`$。再由 §1，
```math
 A^{3/2}=\tfrac32\ell_n+O(\log\ell_n),\qquad
 \rho_c(0)=\rho_2(0)+O(1/n).
```
后式直接由 $`\rho_c(0)\propto c^{1/3}`$ 得到。把 $`A^{3/2}`$ 换成 $`\tfrac32\ell_n`$ 在 $`A^{-3/2}`$ 项中引入 $`O(\ell_n^{-2}\log\ell_n)`$，在 $`A^{-2}`$ 项中只引入 $`O(\ell_n^{-7/3}\log\ell_n)`$。将 (12) 解回 $`\eta=\eta_n`$，即得 (1)。

这是一条关于无限前沿上穿越权重的渐近式。它不提供给定小 $`n`$ 的显式误差界，也没有同时改变原始有限粒子数和权重。需要有限尺寸的严格判定时，另见[第一处穿越的有理证书](ring-edge-crossing.md)。
