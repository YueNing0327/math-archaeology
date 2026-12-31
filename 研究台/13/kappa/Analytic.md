# κ 附近的真实双侧分支：同一张势同时托住一段折线

[全交替与唯一取等](Alternation.md) · [形状定理](Shape.md) · [统一可行余量](Stability.md)

这次不从前面的临界段出发。直接由 $`\kappa`$ 处的结构，证明**实际统一余量 $`\sigma(\alpha)`$ 在 $`\kappa`$ 的双侧实解析，且每个邻近型的最优势唯一、随型解析变化**。这比两侧线性估计更强；它还给出了非零导数的局部公式。

写 $`a=\kappa,\ m=25/2,\ B(u)=u-7/2,\ F=p_\kappa-m,\ d=\mathcal DF`$。七数据映射 $`\mathcal D`$ 取 $`0,1,2,3`$ 的值及 $`1,2,3`$ 的一阶导数。记 $`\mathcal K_\alpha`$ 为 $`|G(z^2)|\le C(1+|z|^2)e^{2\alpha|\operatorname{Im}z|}`$ 且 $`|G(u)|\le B(u)`$（$`u\ge4`$）的实整函数类。令

```math
    T_y(p)=\frac{p(y+1)-p(y)+2y-6}{y(y-1)^2(y-2)^2},
        \qquad P_7(u)=u(u-1)^2(u-2)^2(u-3)^2 ,
```

当 $`\mathcal D(p-m)=d`$ 时，在 $`0,1,2`$ 取可去值；$`\ell_y`$ 是在保持七数据的方向上的线性部分。$`J`$ 是 [Terminal](Terminal.md) 的首项归一核，$`J(0)<0,\ j=J/J(0)`$。由 [Alternation](Alternation.md)，临界归一折线恰在 $`y_*\in(0,3)`$ 取等，且为非退化极小值；4 严格在尾带内，开尾部接触全为二次、从下侧开始交替，全部对偶权严格正。

令 $`I_6`$ 为七数据的六次插值，定义

```math
     \Lambda(H)=\ell_{y_*}\big(H-j I_6(H/j)\big),\qquad
     h=\Lambda(F)>0,\qquad \beta=2\ell_{y_*}(JP_7)>0 .               \tag{1}
```

正性来自 [Shape §7](Shape.md) 与 [Intrinsic (14)](Intrinsic.md)：$`\Lambda`$ 为单条归一折线取权 1 的临界见证，且 $`\Lambda(Ju^7)=\ell_{y_*}(JP_7)>0`$。

**定理。** 在 $`a`$ 的一个开邻域内，[Stability (11)](Stability.md) 的 $`\sigma`$ 和 [Alternation §4](Alternation.md) 的单变量读数 $`\mathcal L_1`$ 都实解析，且

```math
           \mathcal L_1'(a)=\beta,\qquad
           \boxed{\displaystyle \sigma'(a)=\frac{\beta}{1+h}.}        \tag{2}
```

在该邻域内，每一个 $`\sigma(\alpha)`$ 对应的最优势都唯一；作为整函数随 $`\alpha`$ 在任意复紧集连同固定阶导数实解析。这里 $`\sigma`$ 是七数据精确、局部行按 $`M_\pm`$ 归一、全尾按 $`B`$ 归一的共同余量，不是随意选取的外层目标值。

## 1. 一次移走全部尾节点

先允许尾带内势的七数据从 $`d`$ 移到附近的任意 $`d'`$，仅求开尾部的全交替延拓。写 $`\epsilon_i=(-1)^i`$，节点为 $`\xi_i`$。记 $`t=(\alpha/a)^2`$。用固定型变量

```math
           Y(v)=t\,G(4+(v-4)/t)
```

表示新势，则要求 $`Y`$ 的型参数为 $`a`$，目标尾带变为 $`B(v)+(t-1)/2`$。在 $`t=1,\ d'=d`$ 时 $`Y=F`$。

取 $`b=(b_i)\in\ell^\infty`$ 和次数至多 6 的多项式 $`P`$，置

```math
 H(u)=J(u)\left[P(u)+
       \sum_i\frac{b_i}{J'(\xi_i)}
                 \frac{(u/\xi_i)^7}{u-\xi_i}\right].                 \tag{3}
```

有 $`H(\xi_i)=b_i`$，奇点均可去。由于 $`\xi_i\asymp i^2,\ |J'(\xi_i)|\asymp\xi_i^{-6}`$，级数在避开节点的紧集绝对局部一致收敛。还有统一界

```math
     |H(z^2)|\le C(\|P\|+\|b\|_\infty)(1+|z|)
                              e^{2a|\operatorname{Im}z|}.           \tag{4}
```

事实上在 $`z`$ 平面避开 $`\pm\sqrt{\xi_i}`$ 的固定小圆盘，各对中心有一致间隔。令 $`R=|z|`$ 大，有

```math
        \sum_i \frac1{\xi_i|z^2-\xi_i|}=O(R^{-2}).
```

对 $`\xi_i<R^2/2`$ 或 $`>2R^2`$ 直接求和；其余 $`O(R)`$ 项各为 $`O(R^{-3})`$，因为两因子 $`z\pm\sqrt{\xi_i}`$ 一个至少有固定正下界，另一个至少为 $`R`$。结合 $`J(z^2)=O(R^{-11}e^{2a|\operatorname{Im}z|})`$ 得 (4)，再以最大模原理补回小圆盘。系数范数 $`\|P\|`$ 任取固定范数。

取位移 $`s=(s_i)\in\ell^\infty`$，令 $`Y=F+H`$。解下列方程：

```math
 \begin{aligned}
 Y(\xi_i+s_i)&=\epsilon_i[B(\xi_i+s_i)+(t-1)/2],\\
 Y'(\xi_i+s_i)&=\epsilon_i,\\
 \mathcal D\,[t^{-1}Y(4+t(u-4))]&=d'.
 \end{aligned}                                                       \tag{5}
```

前两行指**左右相减以后**取值于 $`\ell^\infty`$。由 (4) 在实轴 $`H'=O(1),\ H''=O(u^{-1/2})`$，带有同一参数范数因子；同理 $`F''=O(1)`$。这些界在各 $`\xi_i`$ 的固定半径复圆盘也成立：对 $`z\mapsto H(z^2),F(z^2)`$ 在 $`\sqrt{\xi_i}`$ 附近用单位圆 Cauchy 估计再换回 $`u`$。因 $`F'(\xi_i)=\epsilon_i`$、$`H(\xi_i)=b_i`$，(5) 的差在小位移球内一致有界，幂级数由上述复圆盘给出共同收敛半径，故为 Banach 空间解析映射。

基点对 $`(b,P,s)`$ 的线性化为

```math
       (b_i),\qquad (H'(\xi_i)+F''(\xi_i)s_i),\qquad \mathcal DH .
```

这是有界同构：先定 $`b`$，再由七数据定 $`P`$（局部 $`J`$ 非零），最后除以 $`F''(\xi_i)`$。有限初段接触非退化；远端由 $`g'^2=A(1-g^2),\ A\sim a^2/u`$ 得 $`F''(\xi_i)=-\epsilon_i B(\xi_i)A(\xi_i)`$，绝对值趋于 $`a^2`$。故逆一致有界。解析隐函数定理给出 $`Y,s`$，从而得到整函数

```math
                  G_{\alpha,d'}(u)=t^{-1}Y(4+t(u-4)).               \tag{6}
```

**全尾确实可行。** 在充分远的实轴，取每个原相位整倍 $`\pi`$ 周围同样小的固定相位邻域。其内
$`F''=-a^2g+o(1)`$，故 $`\epsilon_i F''`$ 一致严格负；其余区域 $`|g|`$ 一致小于 1。由 (4)，小扰动在邻域内保持这一曲率符号，且与另一侧有间隙；移后节点仍在对应邻域内，由 (5) 即整个邻域可行，且只有该点取等。其余区域仍严格。有限初段同理由二次接触、端点严格和紧性处理。因此 (6) 在 $`\mathcal K_\alpha`$ 中，所有开尾接触仍按原顺序、交替且二次，位置为

```math
                 \zeta_i=4+(\xi_i+s_i-4)/t .
```

## 2. 一整段折线共用同一张最大化势

令 $`\widehat j(u)=\prod_i(1-u/\zeta_i)`$。这里不能仅凭一个解析延拓就认定对偶权继续非负；还需检验移后核。写

```math
      t\zeta_i=\xi_i+\Delta_i,\qquad
      \Delta_i=s_i+4(t-1).
```

在 $`|\operatorname{Re}z|,|\operatorname{Im}z|\le(n+1/2)\pi/(2\alpha)`$ 的半格方形边界，

```math
  \frac{\widehat j(z^2)}{j(tz^2)}
        =\left(\prod_i\frac{\xi_i}{\xi_i+\Delta_i}\right)
          \prod_i\left(1+\frac{\Delta_i}{\xi_i-tz^2}\right)
```

的模一致上下正有界。事实上 $`\sqrt{\xi_i}=\pi(i+5)/(2a)+O(1/i)`$，故该边界对充分大 $`n`$ 远离原半格缩放后的节点，
$`\sum_i|\xi_i-tz^2|^{-1}=O(\log(n+1)/n)`$：中段按离对应边框的下标差加一作调和求和，两端直接用平方增长。类似地

```math
 \frac{\widehat j'(\zeta_i)}{t j'(\xi_i)}
     =\left(\prod_k\frac{\xi_k}{\xi_k+\Delta_k}\right)
       \prod_{k\ne i}\left(1+\frac{\Delta_k-\Delta_i}{\xi_k-\xi_i}\right)
```

的模一致上下正有界，因为 $`\sum_{k\ne i}|\xi_k-\xi_i|^{-1}=O(\log(i+1)/i)`$。有限初段由小扰动保留。因此 [Terminal §5](Terminal.md) 的留数公式对 $`\widehat j`$ 照样成立，偏移仍为 5。

对 $`y`$ 接近 $`y_*`$，令

```math
       \widehat\Lambda_y(H)=
                   \ell_y\big(H-\widehat j I_6(H/\widehat j)\big).
```

它消去 $`\widehat j`$ 乘次数至多 6 的多项式。由 [Alternation §3](Alternation.md)，基点的首节点符号

```math
       (\xi_1-3)\ell_{y_*}\left(\frac{j P_7}{\xi_1-u}\right)<0.
```

小扰动后首节点与核在紧集上连续变化，且 $`\widehat jP_7`$ 始终有七个齐次数据，故即使 $`y_*`$ 是可去点，该严格符号仍在。再用 [Shape (15)](Shape.md) 的删两因子单调性（对任何折线 $`y`$ 成立，不需它预先取等），符号在全部移后节点上仍严格负。交替从下侧开始，故全部尾权严格正。

由此 $`\widehat\Lambda_y`$ 在 $`\mathcal K_\alpha`$ 上由 (6) 取到最大值，且由双零计数唯一。更具体地，对任何同样七数据 $`d'`$ 的 $`G\in\mathcal K_\alpha`$，有

```math
         \ell_y(G-G_{\alpha,d'})\le0 ,
```

等号只在两势相同。这一结论对 $`(\alpha,d',y)`$ 的一个**直积邻域**同时有效。它不是分别对每条折线假定存在不同的局部最大化势。

## 3. 由一条解析方程恢复真实余量

让 $`r`$ 表示计划保留的共同余量，取

```math
        p_{\alpha,r}=m+(1-r)G_{\alpha,d/(1-r)} .
```

这张势有真实七数据，且刚好适配半宽 $`(1-r)B`$ 的尾带。$`T_y(p_{\alpha,r})`$ 在 $`(\alpha,r,y)=(a,0,y_*)`$ 附近联合解析：分母的被迫零因子对全部参数都能除尽。由非退化极小和隐函数定理，其临界位置 $`y(\alpha,r)`$ 唯一、实解析。记

```math
                  M(\alpha,r)=T_{y(\alpha,r)}(p_{\alpha,r}).
```

该值就是局部两个图闭包上全部归一余量的最小值。理由是：基点除了这个位置，其余归一条件均严格，在小邻域外由紧性有正间隙。正向折线在该点两侧的横向余量斜率严格向内；确实 $`1<p'(y_*)<9`$ 及 $`S'(y_*)=0`$ 给出 $`-1<p'(y_*+1)<7`$。故小邻域内

```math
       S_+(p_{\alpha,r};x,y)\ge
                S_+(p_{\alpha,r};y+1,y)+c|x-y-1|,\qquad c>0 .
```

除以 $`M_+=y(y-1)^2(y-2)^2+|x-y-1|`$，右边归一后至少是 $`T_y(p_{\alpha,r})`$ 与 $`c`$ 中较小者。图闭包处同样成立，故最小值仍在折线上。

对固定邻近参数，由 §2 任何势在相同七数据与尾带限制下，都不能在 $`y(\alpha,r)`$ 这条折线超过当前势。因此 [Stability (11)](Stability.md) 的原可行性在此邻域**等价于**

```math
                            M(\alpha,r)\ge r .                       \tag{7}
```

等号时原势唯一。同理，固定 $`r=0`$ 时 $`\mathcal L_1(\alpha)=M(\alpha,0)`$：内层逐点最大值至少是当前势的值，并在最小位置取到它。下一节将证 $`M_r(a,0)=-h<0`$，故 $`M(\alpha,r)=r`$ 有唯一实解析解。由 (7) 与原可行性随余量 $`r`$ 单调，该解就是 $`\sigma(\alpha)`$，并非某个未排除旁支的局部根。

## 4. 两个速度只用基点局部数据

先固定 $`d'=d`$，在 $`t=1`$ 求导，用点表示该导数。(5) 第一行在接触处的节点位移项相消，给 $`\dot Y(\xi_i)=\epsilon_i/2`$。由于 $`F'(\xi_i)=\epsilon_i`$，

```math
          \dot Y-F'/2=JP_6,\qquad \deg P_6\le6 .
```

确实左边除以 $`J`$ 后为整函数，分子在 $`z^2`$ 变量满足 (4) 同一增长界（$`F'`$ 在无穷处用相位展开求导）；商在半格边界为 $`O(|z|^{12})`$，由最大模原理和 Cauchy 估计即得。由 (6) 换回原自变量，

```math
   \partial_t p_{\alpha,0}|_{t=1}
      =\dot Y-F+(u-4)F'=BF'-F+JP_6=J(W+P_6).
```

七个齐次数据迫使 $`W+P_6`$ 被 $`P_7`$ 整除，又 $`W`$ 恰为七次、首项系数 $`a`$，故

```math
                      \partial_\alpha p_{a,0}=2JP_7 .                \tag{8}
```

再固定型 $`\alpha=a`$，令 $`d'=d/(1-r)`$ 变化。(5) 给 $`\partial_r G_{a,d/(1-r)}|_{r=0}`$ 在原全部开尾节点为零，同一整商论证表明它是 $`j`$ 乘六次以下或六次多项式。七数据是 $`d`$，所以

```math
             \partial_r p_{a,0}=-F+j I_6(F/j).                     \tag{9}
```

临界位置本身的一阶移动不进入极小值速度。故由 (1)、(8)、(9) 直接得
$`M_\alpha(a,0)=\beta,\ M_r(a,0)=-h`$。对 $`M(\alpha,\sigma(\alpha))=\sigma(\alpha)`$ 求导即得 (2)。

同样，真实最优势相对于型参数的速度是

```math
        2JP_7+\frac{\beta}{1+h}\big[-F+j I_6(F/j)\big].
```

这些量既不用对无穷列逐项作数值差分，也不要求先知道 $`\kappa`$ 左侧较远处经历过哪些换形。尚未由此确定的是实际谱系数的显式值及这条解析邻域的最大宽度。
