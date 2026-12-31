# 首修正严格向下：不需要知道两个谱多项式的系数

在[圆周拼接定理](Gluing.md)的记号下，

```math
                   \boxed{A'(0)<0.}
```

换言之，可对齐至 $`n+2`$ 次的半径 $`R_n`$ 充分远处严格大于 $`n^2/\kappa^2`$，两者之差趋向一个**严格正**的常数。并非每个 $`R`$ 的上整都会因此减少一档。

本证明用 $`a=\kappa`$ 满足 $`8\le a^2<\pi^2`$。下端用[手验下界](Lower.md) $`\kappa^2>13\pi^2/16`$，上端用[手验上界](Coarse.md)。也可改用[第五辑 §2 的旧下界](../../05/kappa/README.md) $`\kappa>25\pi/27`$（旧证含有理核验，非必要依赖）。下文不需要重求 $`\kappa`$ 或定位任一枚接触点。

## 1. 把目标拆成两个无穷远读数

沿用[全交替篇](Alternation.md)：

```math
 \begin{gathered}
 b=7/2,\quad B=u-b,\quad F=p_\kappa-25/2,\quad
 q=7u-u^2,\quad e=p_\kappa-q,\quad U=B-F=(u-3)^2-e,\\
 P_5=u(u-1)^2(u-2)^2,\qquad P=P_5(u-3)^2,\quad
 j=\prod_{i\ge1}(1-u/\xi_i),\quad K=1/j,\quad J=J_0j.
 \end{gathered}
```

这里 $`J_0<0`$，$`F(\xi_i)=(-1)^iB(\xi_i)`$，且由[位置篇 §1](Location.md)，
$`\xi_1>4+9/16,\ \xi_i>4+i^2/4`$。置

```math
 N=BF'-F=JW,\quad W=au^7+w_6u^6+\cdots,\quad
 Z=-aJ_0,\quad T_0=b+12+w_6/a,\quad s=c_1/a .
```

在无穷远，$`F(z^2)/B(z^2)=-\cos(2az+c_1/z+O(z^{-3}))`$。令 $`y=y_*\in(0,1)`$ 为唯一归一折线取等位置，设

```math
 \tau=\frac{j(y+1)P(y+1)}{j(y)P(y)},\qquad
 \zeta=y-\frac{\tau}{1-\tau}.
```

由[拼接篇 (13)–(14)](Gluing.md)，

```math
               -A'(0)=\frac a6 (T_0-s+\zeta).                     \tag{1}
```

关键是对 $`T_0`$ 和 $`s`$ **使用同一个留数分母** $`jP`$。

写 $`f=e/(jP)`$，下标数字表示取值。由[全交替篇 §5.1](Alternation.md)，

```math
 f(u)=(u-v)G(u),\qquad 0<v<y,
```

其中 $`G`$ 是互异倒因子 $`(\xi_i-u)^{-1}`$ 的子积的正线性组合的局部极限（在该篇 $`M`$ 上补回第一枚倒因子）。故 $`G>0`$ 递增，$`G'_0\le S G_0`$，其中
$`S=\sum_i1/\xi_i<\int_0^\infty(4+t^2/4)^{-1}dt=\pi/2`$。折线取等 $`e(y+1)=e(y)`$ 给出

```math
       0<\tau=\frac{(y-v)G(y)}{(y+1-v)G(y+1)}
                     \le \frac{y-v}{y+1-v},\qquad \zeta\ge v .        \tag{2}
```

## 2. 第一个读数及其正权

设 $`h=K[0,1,1,2,2]`$，$`D(u)=K[0,1,1,2,2,u]`$，方括号为差商。用[全交替篇 (1)](Alternation.md) 得

```math
       f=D-L,\qquad L(u)=\sum_{i\ {\rm 奇}}\frac{l_i}{\xi_i-u},
       \qquad l_i=\frac{2B(\xi_i)}{|j'(\xi_i)|P(\xi_i)}>0
                          \quad(i\ge1).
```

直接展开

```math
 \frac{N}{jP}=-\frac{(u-4)K}{(u-3)P_5}
           +Bf'+\left[B\left(\frac{P'}P+\frac{j'}j\right)-1\right]f .
```

此式及其除以 $`u`$ 的式，左端都是有理函数。取 $`0,1,2,3`$ 的总留数，分别等于无穷远的 $`1/u`$ 项系数。右端第一项分别给出 $`-h+D(3)`$、$`-D(0)+(D(3)-D(0))/3`$，因为 $`(u-4)/(u-3)=1-1/(u-3)`$。其余项用 $`P'/P=1/u+2\sum_{r=1}^3(u-r)^{-1}`$。代入 $`f=D-L`$ 整理得

```math
 \begin{aligned}
 Z(T_0-b)&=h-L(3)+b f_0+5 f_1+3 f_2,\\
 Z&=\sum_{i\ {\rm 奇}}\frac{l_i}{\xi_i}
                 \left(1-\frac1{\xi_i-3}\right)+5 f_1+\tfrac32 f_2\\
 &\hspace{12mm}+7 f'_0-\left[b(11/3+S)-4/3\right]f_0 .
 \end{aligned}                                                     \tag{3}
```

由 $`f'_0\ge (1-vS)G_0`$，第二式末行至少是
$`[7+v(23/2-7S/2)]G_0`$。又 $`f_1,f_2>0`$，故

```math
                   Z>7G_0,\qquad \zeta Z+b f_0>0 .                  \tag{4}
```

## 3. 第二个读数：同型、同首相位，但不必匹配七数据

取[手验上界 §5](Coarse.md)的球核，频率换成实际的 $`a`$。记

```math
 A_*(w)=10395\,(-t^{-1}d/dt)^5(\sin t/t),\qquad t=a\sqrt w .
```

这是 $`w`$ 的整函数。构造

```math
 U_c(u)=\frac{2a^{12}}{10395^2}P(u)A_*(u-1/4)^2,\qquad
 p_c=u+9-U_c,\qquad s_c=30/a^2-1/4\le b .
```

球核展开的前两项为 $`t^6 A_*/10395=-\cos t+(15/t)\sin t+O(t^{-2}e^{|\Im t|})`$。因此在 $`u=z^2`$ 的无穷远，

```math
 \frac{p_c-25/2}{B}=-\cos(2az+as_c/z)+O(|z|^{-2}e^{2a|\Im z|}) .
```

在 $`2az`$ 的半格方形边界上，$`J(z^2)=z^{-11}(\sin(2az)+O(|z|^{-1}e^{2a|\Im z|}))`$，由 $`N=JW`$ 亦可直接读出。相减得到

```math
        \frac{p_\kappa-p_c}{jP}
                    =\frac{Z(s_c-s)}u+O(|u|^{-3/2}).
```

在 $`u`$ 平面取留数（拉回 $`z`$ 方形时两侧同乘 2）。因 $`U_c`$ 被 $`P`$ 整除，局部主部来自 $`-K/P_5`$，总和 $`-h`$。尾接触的留数由上下侧区分，写 $`\theta=U_c/(2B)`$，得到

```math
   Z(s_c-s)=-h+
       \sum_{i\ {\rm 奇}}l_i(1-\theta(\xi_i))
           +\sum_{i\ {\rm 偶}}l_i\theta(\xi_i).                    \tag{5}
```

尾和确实绝对收敛：$`l_i=O(1)`$，而在接触处 $`2a\sqrt{\xi_i}`$ 距对应整倍 $`\pi`$ 为 $`O(1/\sqrt{\xi_i})`$，比较余弦在极值处只产生 $`O(1/\xi_i)`$ 误差。

这一步刻意没有令 $`p_c`$ 匹配七数据。正是由此留下的 $`-h`$ 消去 (3) 的 $`h`$。相加后有

```math
 \begin{aligned}
 Z(T_0-s+\zeta)
    &=(b-s_c)Z+\zeta Z+b f_0+5f_1+3f_2\\
    &\quad+\sum_{i\ {\rm 奇}}l_i
             \left(\frac{\xi_i-4}{\xi_i-3}-\theta(\xi_i)\right)
              +\sum_{i\ {\rm 偶}}l_i\theta(\xi_i).
 \end{aligned}                                                     \tag{6}
```

第一行由 (4) 严格正。余下只需一个与实际接触位置无关的包络。

## 4. 全尾包络

证明在 $`u\ge4+9/16`$，

```math
                  0\le\theta(u)<\frac{u-4}{u-3}.                    \tag{7}
```

记 $`x=1/u,\ X=16/73,\ z=x/(a^2(1-x/4))\le2/69<3/100`$。由球核实轴上正弦余弦的系数平方和（[手验上界 §5](Coarse.md)），

```math
 \begin{aligned}
 \frac{u-3}{u-4}\theta(u)
   &\le L_*(x)\frac{R(z)}{(1-x/4)^6},\\
 L_*(x)&=\frac{(1-3x)^3(1-x)^2(1-2x)^2}{(1-4x)(1-7x/2)},\\
 R(z)&=1+15z+315z^2+6300z^3+99225z^4+893025z^5 .
 \end{aligned}
```

用 $`z\le3/100`$ 得 $`R(z)\le1+15z+625z^2\le e^{24z}`$；后一式取指数的三次截断，差为 $`z(9-337z+2304z^2)\ge0`$。所以

```math
   \log R(z)-6\log(1-x/4)
               \le \frac{(9/2)x}{1-x/4}<5x .
```

另一方面 $`\log L_*(x)/x`$ 在 $`[0,X]`$（零处按极限）凸。因为 $`n\ge3`$ 时

```math
         4^n+(7/2)^n-3^{n+1}-2-2^{n+1}>0
```

（从 $`n=3`$ 起两边分别比较三倍），故二次及以上 Taylor 系数全正。两端值都小于 $`-5`$：零处是 $`-15/2`$，另一端用

```math
       L_*(X)=\frac{25^3\,57^2\,41^2}{9\cdot17\cdot73^5}<3/10,
       \qquad e^{5X}<e^{11/10}<10/3 .
```

这就给出 (7)。代入 (6)、(1)，证毕。

## 5. 还能留下一个显式正量

由 §1 的子积表示，$`jG`$ 在 $`[0,4]`$ 正且不增。对 $`v<t<1`$，相邻行约束给出

```math
       1\le \frac{e(t+1)}{e(t)}
           \le\frac{t(t+1)(t+1-v)}{(3-t)^2(t-v)} .
```

即 $`v\ge 8t(1-t)/(9-7t)`$，它在 $`0<t\le v`$ 也显然成立。右端写成 $`8/[9/t+2/(1-t)]`$，取上确界得

```math
                          v\ge v_*=\frac8{(3+\sqrt2)^2}.
```

再由 (2) 及 $`G`$ 递增，

```math
        \zeta Z+b f_0+5f_1+3f_2
                 \ge vZ+(11-23v/2)G_0\ \ge\ v_* Z .
```

最后一步在 $`v\le22/23`$ 直接成立；否则用 $`Z>7G_0`$ 和 $`11-23v/2>-1/2`$。于是由 (6) 的奇数项严格正及[拼接篇 §6](Gluing.md)，

```math
 \boxed{\displaystyle
  \lim_{n\to\infty}\left(R_n-\frac{n^2}{a^2}\right)
      =-\frac{2A'(0)}a>
       \frac13\left(\frac{15}{4}-\frac{30}{a^2}
                      +\frac8{(3+\sqrt2)^2}\right)
       \ge\frac8{3(3+\sqrt2)^2}.}
```

## 6. 真正少一阶的半径有多长？

负号只说明连续阈值下移。现在只看**已经取整的答案**。设 $`\operatorname{len}`$ 表示实轴上的长度，

```math
 E=\{R:\ d_*(R)<2+\lceil\kappa\sqrt R\rceil\}.
```

存在 $`R_0`$，使得 $`R\ge R_0`$ 时要么两者相等，要么恰差一阶。更精确地，对任意 $`Y\ge X\ge R_0`$，

```math
 \boxed{\quad
 \operatorname{len}(E\cap[X,Y])=
  -2A'(0)(\sqrt Y-\sqrt X)+O(1).
 \quad}                                                        \tag{8}
```

误差不依赖两个端点。故从 $`R_0`$ 一直量到 $`Y`$，省一阶的半径总长度趋于无穷，但所占比例趋于零。系数严格为正，且由 §5 大于 $`8\kappa/[3(3+\sqrt2)^2]`$。

这其实是普遍的取整比较律。设 $`U,V`$ 在零附近实解析，常数项同为 $`a>0`$，且

```math
 U(z)-V(z)=c z^m+O(z^{m+1}),\qquad m\in\mathbb Z_{\ge1}.
```

记 $`\phi_U(R)=\sqrt R\,U(1/R)`$，$`D_U(R)=\lceil\phi_U(R)\rceil`$，同样定义 $`\phi_V,D_V`$。则对充分大的 $`X`$ 和**任意** $`Y\ge X`$，

```math
 \boxed{\quad
 \int_X^Y(D_U-D_V)\,dR
    =c\int_X^Y R^{1/2-m}\,dR+O(X^{1-m}).
 \quad}                                                        \tag{9}
```

当 $`c\ne0`$，充分远处两值之差只能是零或 $`\operatorname{sgn}c`$。故取绝对值正好就量出两个阶梯答案不同的半径集合长度。取 $`U=\kappa`$、$`V=A`$、$`m=1`$ 即得 (8)。

**证明。** 分别给两次取整估计误差，会丢掉几乎全部信息。先把两条曲线的高度对齐。令

```math
 T(R)=\phi_V^{-1}(\phi_U(R))=R\,b(1/R).
```

两条曲线在远处严格递增，因为导数都是 $`a/(2\sqrt R)+O(R^{-3/2})`$。在 $`z=0,b=1`$ 附近解

```math
                  \sqrt b\,V(z/b)=U(z).
```

左侧对 $`b`$ 的偏导在此为 $`a/2`$，所以 $`b`$ 解析，且

```math
           T(R)=R+\frac{2c}a R^{1-m}+O(R^{-m}).
```

这是收敛展开。因而 $`T'(R)-1=O(R^{-m})`$；在 $`m=1`$ 时，首个改变量是常数，故实际上为 $`O(R^{-2})`$。这个额外的幂次正好免去了对数损失。

令 $`g(R)=D_V(R)-\phi_V(R)`$。两次取整误差之差恰是 $`g(T(R))-g(R)`$。只用 $`|g|\le1`$，在第一项中换元就得

```math
 \begin{aligned}
 \left|\int_X^Y\big(g(T(R))-g(R)\big)\,dR\right|
 &\le |T(X)-X|+|T(Y)-Y|\\
 &\quad+\int_X^Y|T'(R)-1|\,dR\\
 &=O(X^{1-m}).
 \end{aligned}
```

右边前两项来自端点，最后一项来自换元的密度；不要求 $`g`$ 连续。未取整的差是 $`cR^{1/2-m}+O(R^{-1/2-m})`$，余项一直积到无穷也只有 $`O(X^{1/2-m})`$。合并即得 (9)。$`\square`$

## 7. 用阶梯之间的差读回解析系数

若 $`A(z)=\sum_{j\ge0}a_jz^j`$，已知 $`a_0=\kappa`$ 和前 $`m-1`$ 个修正，写 $`B(z)=\sum_{j<m}a_jz^j`$。由 (9)，

```math
 \boxed{\quad
 \frac{\displaystyle\int_X^{2X}
       \big[d_*(R)-2-D_B(R)\big]\,dR}
      {\displaystyle\int_X^{2X}R^{1/2-m}\,dR}
      =a_m+O(X^{-1/2}).
 \quad}                                                        \tag{10}
```

分母是正常数乘 $`X^{3/2-m}`$。每一步必须把已读出的精确系数放回 $`B`$，不是从 (8) 的有界误差中硬取下一项。这与[系数递推](Jets.md)从临界数据正向求系数相反：这里仅凭连续半径上的阶梯差就能识别整个解析展开。若连首项也未知，先取 $`d_*(R)/\sqrt R`$ 的极限即可。

还有一个不必逐项求系数的判别。仍设 $`U,V`$ 的共同常数项 $`a>0`$，并把 $`R_0`$ 取得充分大，则对任意正整数 $`k`$，

```math
 \boxed{\quad
 U-V=O(z^{k+1})
 \quad\Longleftrightarrow\quad
 \int_{R_0}^{\infty} R^{k-3/2}|D_U-D_V|\,dR<\infty .
 \quad}                                                        \tag{11}
```

确实，若首个不同的系数在 $`m`$ 阶，将 (9) 用于 $`[X,2X]`$，其中不同答案的长度与 $`X^{3/2-m}`$ 同阶。带上权后这段积分与 $`X^{k-m}`$ 同阶。相邻倍长区间的积分之和恰在 $`m>k`$ 时收敛。两解析函数完全相同时显然也成立。

**只给整数半径则未必能读回。** 例如取 $`U(z)=1-cz`$，任意 $`0<c\le1/2`$ 都有 $`D_U(N)=\lceil\sqrt N\rceil`$，对每个正整数 $`N`$ 成立。平方数处向下移动不足一；非平方数处，

```math
 \sqrt N-\lfloor\sqrt N\rfloor
   \ge \frac1{\sqrt N+\lfloor\sqrt N\rfloor}
   >\frac1{2\sqrt N}.
```

所以连首个修正系数都能被整数取样完全遮住。这个例子说的是一般的取整比较律，不是断言实际的 $`\kappa`$ 必然出现同样的遮蔽。
