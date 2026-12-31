# 额外消矩数决定右侧接触阶；固定泛函左侧平切一律二次

> 后续[形状定理](Shape.md)证明本题 $`k_{\min}=k_{\max}=0`$，故定理二的真实两侧都是线性阶。本文先不调用这一强化，证明一般的接触阶和稳定性工具。

[固定局部对偶问题](Intrinsic.md) · [终点双证书](Terminal.md)

上一文得到外层的统一幂次分离，但没有给出接触阶。这里从已经给定的一张内层证书直接读出一个整数 $`k`$。它决定固定泛函在这点**两侧**的真实接触阶；左右并不相同。再回到原问题，取全部临界对偶见证中最大的这个整数，就决定 $`\kappa`$ 右侧外层的真实阶。还可由同一个证书控制临界势在近可行扰动下的局部偏差。

不沿型参数跟踪节点，不假设换形的次序，也不假设邻近证书的整数偏移保持不变。

## 1. 结论和内在指标

沿用 [Intrinsic](Intrinsic.md) 的记号。$`B(u)=u-7/2,\ x=u-4`$。$`\mathcal K_a`$ 是实整函数 $`F`$ 的集合，满足

```math
     |F(z^2)|\le C_F(1+|z|^2)e^{2a|\operatorname{Im}z|},
     \qquad |F(u)|\le B(u)\quad(u\ge4).
```

固定 $`a>0`$ 和一个支撑于 $`[0,4]`$ 的有限点评价及导数泛函 $`\Lambda`$，排除纯端点评价 $`\alpha\delta_4`$。令
$`h(a)=\max_{G\in\mathcal K_a}\Lambda(G)`$，$`F`$ 为唯一最优势。记

```math
 g=F/B,\quad N=BF'-F=WJ,\quad B^2-F^2=RJ^2,\quad
 A=\frac{W^2}{B^2R},\quad g'^2=A(1-g^2).
```

$`W,R`$ 的次数为 $`c+2,2c+3`$，首项系数为 $`a,1`$。$`J`$ 的全部零点为开尾部接触 $`\xi_i>4`$，各一重。令 $`\epsilon_i=g(\xi_i)`$，$`\alpha=\Lambda(J)/J(4)`$，$`\Lambda^\circ=\Lambda-\alpha\delta_4`$。已知

```math
    \Lambda^\circ(H)=\sum_i\nu_i\epsilon_i H(\xi_i),\qquad
    \nu_i\ge0,\qquad \alpha F(4)=|\alpha|/2                          \tag{1}
```

对型 $`2a`$ 的整个线性空间 $`\mathcal H_a`$ 成立。取**额外消矩数**

```math
    k=\min\{j\ge0:\ \Lambda^\circ(Ju^{c+2+j})\ne0\},\qquad
    D=\Lambda^\circ(Ju^{c+2+k}).                                     \tag{2}
```

这是有限局部指标。事实上

```math
   \mathcal B(v)=\Lambda^\circ_u[J(u)/(u-v)]
                =-D v^{-c-3-k}+O(v^{-c-4-k})
```

为非零有理函数，且 $`\nu_i=-R(\xi_i)\mathcal B(\xi_i)/W(\xi_i)`$ 对充分大的 $`i`$ 成立。故

```math
    D>0,\qquad \nu_i\sim (D/a)\xi_i^{-2-k},\qquad
    k\le r_{\Lambda^\circ}-c-3-s .                                  \tag{3}
```

最后用的是 [Terminal §3](Terminal.md) 的符号变号数：分母次数为 $`r_{\Lambda^\circ}`$，分子至少有 $`s`$ 重实零，$`s`$ 为相邻开尾接触同侧的对数。$`r`$ 一律只算合并后支撑点的最高求导阶加一之和。

**定理一（固定泛函）。** 当 $`\delta\downarrow0`$，

```math
 \begin{aligned}
    h(a+\delta)-h(a)&\asymp \delta^{2k+1},\\
    h(a)-h(a-\delta)&\asymp
       \begin{cases}
          \delta,&k=0,\\
          \delta^2,&k\ge1 .
       \end{cases}
 \end{aligned}                                                       \tag{4}
```

且对任意固定复紧集 $`E`$、非负整数 $`j`$，有统一的局部稳定性

```math
      \|G-F\|_{C^j(E)}\le C_{E,j}\sqrt{h(a)-\Lambda(G)}
                              \qquad(G\in\mathcal K_a).               \tag{5}
```

这里范数取各阶复导数在 $`E`$ 上的上确界。常数可依赖固定证书。$`k=0`$ 时 (4) 的两边甚至都等价于 $`2D\delta`$，由 [Intrinsic (14)](Intrinsic.md) 即得。下面的右侧构造也覆盖 $`k=0`$，以便用于外层。

## 2. 一处端点修正

控制接触阶时必须顾及 4 处可能的单侧非切触，以及有限个退化开尾接触。下述修正之后，两者都不必另分情形。

存在实多项式 $`P`$，$`\deg P\le c+1`$（可取零），使

```math
  L=F'+PJ,\qquad Z=N+\tfrac12PJ
```

满足

```math
 \begin{split}
  &L(\xi_i)=\epsilon_i,\qquad
       L(4)=g(4)\ \text{若 4 接触},\\
  &|L-g|+|Z|/B\le C(1+x)^{1/2}\sqrt{1-g^2}\quad(x\ge0),\\
  &\Lambda(L)=|\alpha|+\sum_i\nu_i,\qquad \Lambda(Z)=aD\quad(k=0).
 \end{split}                                                        \tag{6}
```

先看 $`A`$ 在 4 无极点的情形。若 4 接触则至少二阶。取 $`P=0`$，由 $`F'-g=Bg'`$ 和 $`A=O((1+x)^{-1})`$ 即得所需估计。有极点时必为单极点，且 4 接触。把所有开尾部 $`2\ell`$ 阶接触各取因子 $`(u-\xi_i)^{\ell-1}`$，只需有限个 $`\ell>1`$ 处。它们的平方整除 $`R`$，故乘积次数至多 $`c+1`$；取其常数倍 $`P`$ 使 $`L(4)=g(4)`$，这是可能的，因为 $`J(4)\ne0`$。于是 4 附近 $`L-g=O(x)`$，而 $`\sqrt{1-g^2}\asymp\sqrt x`$。离开 4，$`|PJ|/(B\sqrt{1-g^2})=|P|/\sqrt R`$ 在可去点按极限计，有界；在无穷处由 $`\deg P\le c+1,\ \deg R=2c+3`$ 更有 $`|P|/\sqrt R=O(u^{-1/2})`$。$`|F'-g|/(B\sqrt{1-g^2})=\sqrt A`$ 也有相应界。由此得 (6) 第二行。

这里 $`Z/B=F'-g+PJ/(2B)`$ 在 4 为接触时也消去常数项，因为 $`B(4)=1/2`$；在其余区域同样受控。由 $`F'\in\mathcal H_a`$ 及 $`PJ\in\mathcal H_a`$，(1) 立即算出 $`\Lambda(L)`$。若 $`\alpha\ne0`$ 则 $`Z(4)=0`$，而 $`\Lambda^\circ(PJ)=0`$；故 $`k=0`$ 时 $`\Lambda(Z)=\Lambda^\circ(N)=aD`$。特意取常数 $`1/2`$ 而非 $`B`$，是为了不增加 $`P`$ 的次数。

## 3. 右侧：多消一阶矩，就多两阶平坦性

### 3.1 上界：在较低型里作插值

令 $`G\in\mathcal K_{a+\delta}`$，$`n=2k+2`$。对标量 $`t`$ 考察

```math
      G_t(u)=G(4+t^2 x).
```

$`t_j=1-j\delta/a`$（$`1\le j\le n`$）在充分小的 $`\delta`$ 时均为正，且 $`t_j(a+\delta)\le a`$。故 $`\mathcal H_a`$ 中的恒等式 (1) 可用于

```math
     I=\sum_{j=1}^n(-1)^{j+1}\binom nj G_{t_j}.
```

这是将 $`t\mapsto G_t`$ 在这些点的插值多项式取到 $`t=1`$。令 $`E=G-I`$。由 [Intrinsic (3)](Intrinsic.md) 在复紧集上的一致界和 $`n`$ 阶差分余项，$`\Lambda^\circ(E)=O(\delta^n)`$，$`E(4)=0`$。在开尾节点有更合适的两档界

```math
        |E(\xi_i)|\le C B(\xi_i)\min(1,(\delta\sqrt{\xi_i})^n).
```

第一档直接用尾带。第二档对 $`z\mapsto G(4+z^2)`$ 在实轴用单位圆 Cauchy 估计，其 $`n`$ 阶导数为 $`O(1+z^2)`$；换成 $`t`$ 求导带来 $`(\xi_i-4)^{n/2}`$。将 (1) 用于 $`I`$ 并加回余项，用 $`G`$ 本身的尾带得

```math
 \begin{aligned}
    \Lambda(G)-h(a)
       &\le |\Lambda^\circ(E)|+\sum_i\nu_i|E(\xi_i)|\\
       &\le C\left[\delta^n+\sum_{i\ge1}i^{-2k-2}\min(1,(\delta i)^n)\right]
        \le C'\delta^{2k+1}.
 \end{aligned}
```

最后在 $`i=1/\delta`$ 分开即可。选用比目标阶高一阶的差分避免了临界对数损失。

### 3.2 下界：沿相位的横向扰动

令 $`T=Z`$ 若 $`k=0`$；若 $`k\ge1`$，令 $`T=x^kN`$。由 (6)、$`A`$ 在 4 至多单极、无穷处 $`A\sim a^2/u`$，得

```math
      |T|/B\le C(1+x)^{k+1/2}\sqrt{1-g^2}\quad(x\ge0),\qquad
      \Lambda(T)=aD>0.                                               \tag{7}
```

后一个等式在 $`k\ge1`$ 时用 $`x^k`$ 消掉端点贡献，再用 $`x^kW`$ 的首项与消矩。取

```math
 \begin{aligned}
 s_\delta&=\operatorname{sinc}^{2k+2}\!\left(
                    \frac{\delta\sqrt{x}}{k+1}\right),\\
 Y_\delta&=\delta^{2k+2}(1+x)^{k+1}s_\delta,\\
 G_\delta&=(1-\rho Y_\delta)F+\tau\delta^{2k+1}s_\delta T .
 \end{aligned}
```

在实尾部 $`0\le Y_\delta\le C`$，并有

```math
       \delta^{4k+2}(1+x)^{2k+1}s_\delta^2\le C Y_\delta
```

（约掉公共因子后只要 $`\delta^{2k}(1+x)^k s_\delta`$ 有界）。因此利用 (7) 及二维 Cauchy 不等式

```math
   |G_\delta/B|^2\le (1-\rho Y_\delta)^2+C\tau^2Y_\delta\le1
```

只须先取固定小 $`\rho>0`$，再取固定更小的 $`\tau>0`$。$`T(z^2)`$ 在无穷处至多为 $`O((1+|z|)^{2k+3} e^{2a|\operatorname{Im}z|})`$，来自 (7) 的实轴界以外还可直接用 $`N=WJ`$ 和 [Intrinsic (7)](Intrinsic.md) 的复渐近式。sinc 的幂吸收额外增长，所以 $`G_\delta\in\mathcal K_{a+\delta}`$。在任意固定紧集连同局部导数，

```math
      G_\delta=F+\tau\delta^{2k+1}T+O(\delta^{2k+2}).                \tag{8}
```

代入 $`\Lambda`$ 并用 (7)，得匹配下界。特别地，这个扰动从同一张 $`F`$ 出发，对所有满足 $`\widetilde\Lambda(T)>0`$ 的邻近泛函都有正的一阶有效项；**不必**知道这些邻近泛函自己的最优势。

## 4. 从取等的唯一性到平方根稳定性

证明 (5)。令 $`G\in\mathcal K_a,\ H=G-F,\ D_G=h(a)-\Lambda(G)`$。由 (1) 对每个正权点

```math
      0\le d_i=B(\xi_i)-\epsilon_iG(\xi_i)=|H(\xi_i)|
                  \le D_G/\nu_i .
```

还需要一阶导数的控制。由 (3) 型的正规族估计（这里指 [Intrinsic (3)](Intrinsic.md)），在实轴远端 $`G'(u)=O(\sqrt u),\ G''(u)=O(1)`$ 一致成立：将 $`G(4+z^2)`$ 的前两阶导数界换回 $`u`$ 即可。令 $`D_i(u)=B(u)-\epsilon_iG(u)\ge0`$。取共同常数 $`M>0`$ 使远端 $`|D_i''|\le M`$，在 $`\xi_i`$ 向 $`-D_i'(\xi_i)/M`$ 位移；充分大的 $`i`$ 时整段仍在远端。Taylor 上界和非负性给 $`|D_i'(\xi_i)|^2\le2M d_i`$。由于 $`F'(\xi_i)=\epsilon_i`$，并且 $`d_i^2\le 2B(\xi_i)d_i`$，(3) 给出

```math
     |H(\xi_i)|+|H'(\xi_i)|
            \le C(1+i)^{3+k}\sqrt{D_G}\qquad(i\ \text{充分大}).       \tag{9}
```

**双节点插值。** 固定一个含所需紧集于内部的闭圆盘 $`K`$，取 $`i_0`$ 足够大，使 (9) 成立且余下节点均离 $`K`$ 至少 1。写

```math
     J_*(u)=\frac{J(u)}{\prod_{i<i_0}(u-\xi_i)},\qquad
     S(u)=\operatorname{sinc}^{2m_0}(\beta\sqrt u).
```

先取整数 $`m_0`$ 充分大，再令 $`\beta>0`$ 足够小，保证 $`S`$ 在 $`K`$ 无零且 $`2m_0\beta<2a`$。对 $`v\in K`$ 考察

```math
                  \frac{H(u)S(u)}{(u-v)J_*(u)^2}.                    \tag{10}
```

拉回 $`u=z^2`$，连同 $`du=2z\,dz`$，在 [Terminal §5](Terminal.md) 的半格正方形上积分。由 [Intrinsic (7)](Intrinsic.md)，分母的 $`J_*^2`$ 贡献指数 $`4a`$，分子只用掉 $`2a+2m_0\beta`$，实轴方向多余的固定幂次由 $`2m_0`$ 抵消。故边界积分趋零。每个 $`u`$ 平面的留数拉回后总贡献乘 2。除 $`v`$ 处留数 $`H(v)S(v)/J_*(v)^2`$ 外，其余各项为

```math
 \frac{(HS)'(\xi_i)-
       \left[(\xi_i-v)^{-1}+J_*''(\xi_i)/J_*'(\xi_i)\right](HS)(\xi_i)}
      {(\xi_i-v)\,J_*'(\xi_i)^2}\quad(i\ge i_0).
```

由 $`J'(\xi_i)=-\epsilon_i W(\xi_i)/R(\xi_i)`$ 在远端成立，$`1/J_*'(\xi_i)`$ 至多按固定幂增长；$`J_*''(\xi_i)`$ 由 Cauchy 估计也如此。而 $`|S(\xi_i)|+|S'(\xi_i)|=O(\xi_i^{-m_0})`$，故增大预选的 $`m_0`$ 即可由 (9) 使整个留数和一致受 $`C_K\sqrt{D_G}`$ 控制。圆盘内 $`S`$ 不为零，得到 $`H`$ 的一致估计，再用 Cauchy 公式即证 (5)。这里利用了值和导数两个数据；只靠尾权最终严格正的定性结论不够。

## 5. 左侧为何不会比二次更平

### 5.1 由同一张势制造横穿见证

定义新的局部泛函

```math
                \Gamma(H)=\Lambda^\circ(u^k H).
```

不能直接在 (1) 中塞进 $`u^k H`$，因为它可能已经超出允许的多项式增长。但 $`\Gamma(Ju^j)=0`$ 对 $`0\le j\le c+1`$ 成立，且

```math
     \Gamma_u\!\left(\frac{J(u)}{u-v}\right)=v^k\mathcal B(v)
```

由 $`(u^k-v^k)/(u-v)`$ 的低次项全被消掉得到。故 [Intrinsic §3](Intrinsic.md) 的反向证书给出同一个 $`F`$ 为 $`\Gamma`$ 的最优势，端点系数为零，开尾权为 $`\xi_i^k\nu_i`$。$`\Gamma`$ 非端点例外，因为 $`\Gamma(J)=0`$ 而 $`\Gamma(Ju^{c+2})=D>0`$。由该文导数公式

```math
                  h_\Gamma'(a)=2D>0.
```

若 $`G\in\mathcal K_{a-\delta}`$，则 $`\Gamma(F-G)\ge h_\Gamma(a)-h_\Gamma(a-\delta)\ge D\delta`$。另一方面 (5) 控制任一固定局部泛函，故

```math
       D\delta\le C\sqrt{h(a)-\Lambda(G)} .
```

这就给出至少二次分离。注意 $`\Gamma`$ 不必是原问题的合法局部行组合，它只用来测量同一张内层势的型损失。

### 5.2 幅度修正的降型

令 $`t=(1-\delta/a)^2`$，$`y=4+t(u-4)`$，取 §2 的 $`L`$，写

```math
      G_0(u)=t^{-1}\big[F(y)-\tfrac12(1-t)L(y)\big] .
```

它属于 $`\mathcal H_{a-\delta}`$。由 $`B(y)=tB(u)+(1-t)/2`$，

```math
       \frac{G_0(u)}{B(u)}
           =g(y)-\frac{1-t}{2tB(u)}[L(y)-g(y)] .
```

由 (6)，括号除以 $`B(u)`$ 后至多为 $`C\sqrt{1-g(y)^2}`$，故 $`|G_0/B|\le\sqrt{1+C'(1-t)^2}`$。用这个常数除 $`G_0`$ 得 $`G\in\mathcal K_{a-\delta}`$。在局部展开一次，用 (6) 的 $`\Lambda(L)`$ 及 [Intrinsic (15)](Intrinsic.md)，有

```math
 \begin{aligned}
   \Lambda(G)
   &=h(a)+(1-t)\left[h(a)-\Lambda((u-4)F')-\tfrac12\Lambda(L)\right]
        +O((1-t)^2)\\
   &=h(a)-\tfrac a2(1-t)h'(a)+O((1-t)^2).
 \end{aligned}
```

若 $`k\ge1`$，则 $`h'(a)=0`$，所以左侧亏损至多二次，与前一节吻合。定理一得证。例如 [Intrinsic §5.3](Intrinsic.md) 的四点差商有 $`k=1`$，其平切是真正的**左二次、右三次**，并非解析函数的普通三阶穿越。

## 6. 真正的原问题：统一可行余量

现在固定原问题七数据，令 $`q=7u-u^2,\ m=25/2`$，$`\mathcal D`$ 取 $`0,1,2,3`$ 的值及 $`1,2,3`$ 的一阶导数，$`d=\mathcal D(q-m)`$。仍用 [Intrinsic §4](Intrinsic.md) 的紧空间 $`X`$，其元素对应 $`[0,4]^2`$ 上正反行的归一余量 $`T_z=S_\pm/M_\pm`$，含被迫点处的方向极限。定义**有符号的统一可行余量** $`\sigma(a)`$ 为下列条件容许的最大 $`\varepsilon`$：

```math
 \begin{cases}
  G\in\mathcal H_a,\qquad \mathcal DG=d,\\
  T_z(m+G)\ge\varepsilon\quad(z\in X),\\
  |G(u)|\le(1-\varepsilon)B(u)\quad(u\ge4).
 \end{cases}                                                        \tag{11}
```

负值表示必须放松约束，正值表示整条尾带和所有局部行可以**同时**严格留余量。七数据不放松。这一定义直接作用于原势，不是用某个外层目标函数的数值代替实际余量。

取 [Intrinsic (12)](Intrinsic.md) 在 $`\kappa`$ 处的全部最大化者。每个给出同一张 $`F=p_\kappa-m`$，但可能有不同的额外消矩数。令其中最小、最大者为 $`k_{\min},k_{\max}`$。

**定理二（临界右阶）。** 有 $`0\le k_{\min}\le k_{\max}\le46`$。原问题的余量、未压秩和压秩的两个外层目标满足

```math
   \sigma(\kappa+\delta)
     \asymp-\Delta(\kappa+\delta)
     \asymp-\Delta_{54}(\kappa+\delta)
     \asymp\delta^{2k_{\max}+1}.                                    \tag{12}
```

左侧有

```math
          c_1\delta^2\le -\sigma(\kappa-\delta)\le C_1\delta           \tag{13}
```

其中 $`c_1,C_1>0`$；$`\Delta,\Delta_{54}`$ 在左边也有同样的正值夹界。若 $`k_{\min}=0`$，左侧三个量的绝对值都恰为线性阶；若 $`k_{\min}\ge1`$，则全为 $`o(\delta)`$。后一情形不在这里推断外层恰为二次。也没有预设 $`k_{\min},k_{\max}`$ 的实际数值。

### 6.1 原余量的完整对偶，及为何临界时重新变成有限维

设 $`\Pi G`$ 为次数至多 6 的七数据插值，写

```math
     b_z+L_z(G)=T_z(q+G-\Pi G).
```

当 $`\mathcal DG=d`$ 时，右边就是真实归一余量。把外层参数暂时扩大：取 $`X`$ 上任意有限正测度 $`\mu`$ 和 $`\lambda\in\mathbb R^7`$，令

```math
 \begin{aligned}
  &\theta=(\mu,\lambda),\qquad \mu(X)+\|\lambda\|_1=1,\\
  &\Lambda_\theta=\int_X L_z\,d\mu(z)+\lambda\cdot\mathcal D,\qquad
   C_\theta=\lambda\cdot d-\int_X b_z\,d\mu(z),\\
  &h_\theta(a)=\max_{H\in\mathcal K_a}\Lambda_\theta(H).
 \end{aligned}
```

这些参数按测度弱拓扑组成紧集。一般 $`\Lambda_\theta`$ 未必是有限点泛函，先**不**对它用定理一。由 [Intrinsic §1、§4](Intrinsic.md) 同一正规族和缩放逼近，$`h_\theta(a)`$ 联合连续；理由是若势在局部 $`C^2`$ 收敛，则对应的整个图上函数一致收敛，再与弱收敛测度配对即可。$`h_\theta(a)+\mu(X)`$ 总为正，因为 $`\mu=0`$ 时七数据的非零组合在 $`\mathcal K_a`$ 上可以取正值。

有精确恒等式

```math
       \boxed{\displaystyle
       \sigma(a)=\min_\theta
       \frac{h_\theta(a)-C_\theta}{h_\theta(a)+\mu(X)}.}              \tag{14}
```

事实上，对固定 $`\varepsilon<1`$，取 $`G`$ 遍历 $`(1-\varepsilon)\mathcal K_a`$，其像

```math
   \big((b_z+L_z(G)-\varepsilon)_{z\in X},\ \mathcal DG-d\big)
                       \subset C(X)\times\mathbb R^7
```

为紧凸集。(11) 可行恰当此集与 $`C(X)_+\times\{0\}`$ 相交。若不交，强分离给一对上述 $`(\mu,\lambda)`$，使该泛函在像集上的最大值严格负；反向亦然。故可行恰当每个 $`\theta`$ 都有 $`(1-\varepsilon)h_\theta(a)-C_\theta-\varepsilon\mu(X)\ge0`$。这给出 (14)，且取 $`\mu=0,\ \lambda\cdot d>0`$ 即知右端严格小于 1，不涉及负半径的形式问题。

在 $`a=\kappa`$，原临界势使所有分子非负，而 [Intrinsic §4](Intrinsic.md) 已给出取零的有限见证。对任何分子为零的 $`\theta`$，必有

```math
    h_\theta(\kappa)=\Lambda_\theta(F)=C_\theta,\qquad
    \int_X T_z(p_\kappa)\,d\mu(z)=0.                                \tag{15}
```

因此 $`\mu`$ 只支撑在归一取等处。普通取等行只有有限个，被迫点方向取等只给 [Terminal §2](Terminal.md) 的有限个取等导数条件的非负组合。于是 $`\Lambda_\theta`$ **在这里自动是有限点泛函**，且非纯端点评价（用局部严格且在 4 处严格的 $`q_0`$ 代入，如 [Intrinsic §4.2](Intrinsic.md)）。按 [Terminal §4](Terminal.md) 的商空间稀疏化及七乘子调整，可只留 47 个非负乘子，重新归一后 $`\Lambda_\theta`$ 仅差正比例；$`C_\theta`$ 由 (15) 同比例变化。故它的 $`k`$ 不变，三种外层在临界处给出的 $`k`$ 集合完全相同。

更具体地，临界时 $`r_{\Lambda^\circ}\le54`$：原局部维数预算已含端点 4 的值，减去 $`\alpha\delta_4`$ 不增这一预算。由 (3) 以及[第七辑偏移附录](../../07/kappa/Offset.md) 的 $`c+s\ge5`$，即得 $`k\le46`$。

### 6.2 为什么不能只对固定泛函求阶后直接取最小

随 $`\delta`$ 改变的最小化者可能迁移；固定泛函的渐近常数不先验一致。这里要用 (8) 中的**同一张试验势同时服务于邻近泛函**。

在临界右侧，取 $`k=k_{\max}`$ 的一个固定见证，(4) 给 $`h_\theta(\kappa+\delta)-C_\theta\le C\delta^{2k_{\max}+1}`$。反向，对每个临界见证 $`\theta_0`$，取其 $`k`$ 和对应 (8) 的试验势 $`G_\delta`$。对所有 $`\theta`$，无论是否临界，都有 $`\Lambda_\theta(F)\ge C_\theta`$。因此

```math
   h_\theta(\kappa+\delta)-C_\theta
       \ge \tau\delta^{2k+1}\Lambda_\theta(T)+O(\delta^{2k+2}).
```

这是对任一固定 $`\theta_0`$ 一致于整个参数集的余项，因为 $`\Lambda_\theta`$ 对局部 $`C^2`$ 的作用范数一致有界。又 $`\Lambda_{\theta_0}(T)>0`$，故在它的某邻域中下界至少为 $`c\delta^{2k+1}\ge c\delta^{2k_{\max}+1}`$。临界参数集紧，取有限子覆盖即可。其余闭集在 $`\kappa`$ 处已有一致正间隙，型增加时 $`h_\theta`$ 不减。由 (14) 分母在邻域中一致上下有界，得到 (12)；两种有限外层同证。

左侧，固定任一临界见证可由 (4) 得到 (13) 的二次下界，有 $`k=0`$ 见证时则为线性。反向，§5.2 的降型试验势 $`G`$ 仅取决于 $`F`$ 而非 $`\theta`$，且局部 $`G=F+O(\delta)`$，故
$`h_\theta(\kappa-\delta)-C_\theta\ge -C\delta`$ 一致成立。

若全部临界见证都有 $`k\ge1`$，写该试验势 $`G=F+\delta V+O(\delta^2)`$，其中

```math
             V=\frac2\kappa\big[F-(u-4)F'-L/2\big].
```

对每个临界 $`\theta`$，§5.2 的一阶计算给 $`\Lambda_\theta(V)=0`$。而 $`\kappa-\delta`$ 处的极值参数随 $`\delta\downarrow0`$ 的任何聚点都在临界集内，故沿这些参数 $`\Lambda_\theta(V)=o(1)`$。用 $`\Lambda_\theta(F)\ge C_\theta`$ 便得 $`o(\delta)`$ 的结论。此处没有把固定见证的二次上界直接换成随参数迁移的一致二次上界。定理二得证。

## 7. 近可行势本身有多稳定

还可以不要求七数据精确。设 $`G\in\mathcal H_a`$，$`\varepsilon\ge0`$ 充分小，满足

```math
    \|\mathcal DG-d\|_\infty\le\varepsilon,\quad
    b_z+L_z(G)\ge-\varepsilon\quad(z\in X),\quad
    |G|\le(1+\varepsilon)B\quad(u\ge4).
```

这里七数据若不精确，局部必须用投影后的余量来解释。令 $`\delta_+=(a-\kappa)_+`$，则对 $`a`$ 在 $`\kappa`$ 的固定小邻域内、任意复紧集 $`E`$ 和固定非负整数 $`j`$，

```math
     \|G-(p_\kappa-m)\|_{C^j(E)}
                 \le C_{E,j}\sqrt{\varepsilon+\delta_+}.              \tag{16}
```

若 $`a<\kappa`$，还必有 $`\kappa-a\le C\sqrt{\varepsilon}`$；若 $`k_{\min}=0`$ 则为 $`\kappa-a\le C\varepsilon`$。

确实，取任一固定临界见证 $`\Lambda`$，由归一化 $`\Lambda(G)\ge C_\theta-\varepsilon=h_\Lambda(\kappa)-\varepsilon`$。先除 $`1+\varepsilon`$，若 $`a>\kappa`$ 再把变量换为 $`4+(\kappa/a)^2(u-4)`$，所得 $`\widetilde G\in\mathcal K_\kappa`$，由正规族估计它和原 $`G`$ 在固定紧集各阶导数相差 $`O(\varepsilon+\delta_+)`$。故对偶亏损也是这个量级的上界，(5) 给出 (16)。若 $`a<\kappa`$，缩幅后的势已在 $`\mathcal K_a`$，因此 (4) 的左侧下界给型的限制，有线性见证时只选该见证即可。

---

这里的左右阶是双侧常数比较意义的真实量级，不是解析延拓的阶数。一般判据不要求先判出真实临界参数；对本题，后续[形状定理](Shape.md)进一步排除了临界平切。
