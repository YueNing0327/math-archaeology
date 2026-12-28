# 不缩区间：各条较窄带分别可解，就能选同一条开带核

[第四轮的频带检验](bands.md) · [第四轮的极限检验](limits.md) · [本轮的端点传播](endpoint_propagation.md)

举个例子：目标只给在 $`[1,2]`$ 上。假如半宽 $`0.9,0.99,0.999,\ldots`$ 时各能找到核，哪怕它们彼此很不相像，范数也没有共同上限，仍能选出**一条**半宽 1 的开带核，在**整个 $`[1,2]`$** 上实现该目标。不需要先把目标给到 $`[0.999,2.001]`$，也不要求两端的导数另有估计。

关键不是把原来的解直接取极限，而是允许给下一条解加一条输出为零的核，先让它靠近上一条解。这样的校正要在稍窄的带上衡量，但不用付出区间长度。下面给出证明。这是本线从加托伸缩和继续推出的结果，不是原文或整理者的结论。

## 1　结论及其对第四轮的影响

固定 $`I=[l,r]\subset(0,\infty)`$，$`l<r`$，实连续目标 $`h`$，并记

```math
 (T\varphi)(x)=\sum_{n\ge1}\frac{\varphi(nx)}{n!}.
```

下列命题等价：

1. 同一条核在 $`|\operatorname{Im}z|<1`$ 全纯、每条更窄闭带上有界、实轴实值，且 $`T\varphi=h`$ 于 $`I`$。
2. 对每个 $`0<d<1`$，在半宽 $`d`$ 的开带中有满足相应子带有界条件的核，在同一个 $`I`$ 上实现 $`h`$。可以随 $`d`$ 换核。
3. 对每个 $`0<d<1`$，存在 $`C_d<\infty`$，使任意有限实点质量组合 $`\mu`$（支于 $`I`$）满足

```math
 \left|\int h\,d\mu\right|\le C_d\sum_{k\in\mathbb Z}e^{-d|k|}A_k(\mu),
```

其中 $`A_k`$ 按[频带关联式 (1)](bands.md)定义。
4. 对每个 $`0<d<1`$，沿任一固定的嵌套加密网格 $`\mathcal P_m`$（互异点，并集在 $`I`$ 中稠密），有

```math
 \sup_m h_{\mathcal P_m}^{\mathsf T}G_d[\mathcal P_m]^{-1}h_{\mathcal P_m}<\infty,\qquad
 G_d(x,y)=\sum_{n,j\ge1}\frac{4d}{n!j![4d^2+(nx-jy)^2]}.
```

带宽只需取趋于 1 的递增列。第 1 条可另要求两条自然边界。这里仍不主张各层**预先指定的数值预算**能同时维持；只保证存在一列可能不同的预算。特别地，第 3 条足以推出[频带关联式 (4)](bands.md)的联合包络存在，但不是把求和与下确界交换。

**等价起点。** 沿用[极限检验 §1](limits.md)的实对偶

```math
 X_d=L^2(e^{2d|\xi|}d\xi),\qquad Y_d=L^2(e^{-2d|\xi|}d\xi),\qquad
 [f,D]=\int f(\xi)\overline{D(\xi)}\,d\xi .
```

均限于 $`v(-\xi)=\overline{v(\xi)}`$ 的实子空间，因而配对为实。复试探函数可直接复线性延拓。置

```math
 U_x(\xi)=\sum_{n\ge1}e^{-in\xi x}/n!,\quad
 \varphi_f(z)=\int e^{i\xi z}f(\xi)\,d\xi,\quad
 V_d=\overline{\operatorname{span}_{\mathbb R}\{U_x:x\in I\}}^{\,Y_d},\quad
 N_d=\{f\in X_d:T\varphi_f=0\text{ 于 }I\}.
```

有 $`T\varphi_f(x)=[f,U_x]`$，$`N_d`$ 与 $`V_d`$ 互为零化子。

第 2、3 条等价已见[频带关联 §6](bands.md)。第 2 条等价于对每个 $`d<1`$ 有 $`f_d\in X_d`$ 实现 $`h`$：先取比 $`d`$ 稍宽的解，再按[关联矩阵 §3](gram.md)替换为平方可积频谱。该节按半宽 1 书写；对半宽 $`b>d`$，在 $`I/b`$ 上用 $`\varphi(bz)`$，替换后缩回即得。反向用 Cauchy–Schwarz。$`G_d`$ 恰是这些响应在 $`Y_d`$ 的 Gram 核，故单层的 Hilbert 对偶或最小范数插值给出第 4 条。自然边界可按[关联矩阵末段的零输出扰动](gram.md)补上。

于是只剩下怎样选到同一份频谱。

## 2　拼合真正需要的稠密性

要证明的是带有任意小余量的闭包关系：

```math
 \boxed{\quad 0<\alpha<\gamma<\beta<1
 \quad\Longrightarrow\quad V_\beta\cap Y_\alpha\subset V_\gamma .\quad} \tag{1}
```

它的意思是：一个由测点组合在 $`Y_\beta`$ 中逼近的信号，若自身恰落在较强的 $`Y_\alpha`$ 中，便能换一列测点组合在中间的 $`Y_\gamma`$ 中逼近。没有预设原来的逼近列在 $`Y_\alpha`$ 中有界。

先看 (1) 如何收口。在 $`X_\alpha`$ 中，$`N_\beta`$ 的零化子是 $`Y_\alpha\cap V_\beta`$，因为 $`Y_\alpha\subset Y_\beta`$，配对不变。由 (1) 和双零化子，得到

```math
 N_\gamma\subset\overline{N_\beta}^{\,X_\alpha}.                  \tag{2}
```

取 $`0<d_0<d_1<\cdots\uparrow1`$。已有 $`f_j\in X_{d_j}`$ 实现 $`h`$，任取下一层解 $`g\in X_{d_{j+1}}`$。则 $`f_j-g\in N_{d_j}`$，用 (2) 取 $`q\in N_{d_{j+1}}`$，使

```math
 f_{j+1}=g+q,\qquad \|f_{j+1}-f_j\|_{X_{d_{j-1}}}<2^{-j}.
```

每层每次都是整个闭区间的精确解。尾列在各固定 $`X_{d_k}`$ 里均为柯西列，极限由包含映射相容，给出同一个 $`f\in\bigcap_{d<1}X_d`$。各位置的配对连续，故 $`T\varphi_f=h`$。

这还说明[极限检验 §4](limits.md)的闭包过程**至多一次后继就稳定**：对任意 $`\alpha<\beta<1`$，

```math
 Y_\alpha\cap V_\beta=Y_\alpha\cap\bigcup_{d<1}V_d .
```

右向包含显然，反向把更大层和 $`\alpha`$ 之间插入 $`\beta`$ 用 (1)。这不是声称原来的 $`V_\alpha`$ 本身已经稳定。对无预算的可实现性，若失败，必有某一固定层的初始能量已无界；无需更深的取极限才能发现矛盾。

后文证明 (1)。其余只用第三轮已有的倾斜试探估计和本轮的端点传播。技术核心有两个：给**极限本身**恢复较小的频率增长率，以及证明输出为零的核在端点两侧还有足够的衰减。

## 3　把极限解释成对数坐标下的检验

固定 $`D\in V_\beta\cap Y_\alpha`$，取实有限点质量组合 $`\mu_j`$，使

```math
 D_j=\int U_x\,d\mu_j(x)\longrightarrow D\quad\text{于 }Y_\beta .
```

写 $`A=\log l,\ B=\log r,\ s(t)=\sqrt{|t|\log(e+|t|)}`$。有 $`s(t)=o(|t|^{2/3})`$，$`|s(t)-s(v)|\le s(t-v)`$。记

```math
 M_j(\zeta)=\int x^\zeta d\mu_j(x).
```

由[倾斜校正 §3 式 (2)、§4 式 (5) 及 §7](tilted.md)，

```math
 |M_j(\sigma+it)|\le C\exp\{C s(t)+C|\sigma|\}.                 \tag{3}
```

确实，取该文任一固定正斜率、充分大的常数和半宽 $`\beta`$；其 Hilbert 检验范数 $`E`$ 仅与 $`\|D_j\|_{Y_\beta}`$ 相差固定因子。这里不用锐常数。取正规子列，使 $`M_j`$ 在复紧集上一致趋于整函数 $`M`$。以下只需这一条子列。

对每个紧支 $`4/3`$ 阶 Gevrey 函数 $`H`$，用 $`\widehat H(t)=\int e^{-ity}H(y)\,dy`$，定义

```math
 \Lambda(H)=\lim_j\int H(\log x)d\mu_j(x)
     =\frac1{2\pi}\int \widehat H(t) M(it)\,dt .                 \tag{4}
```

由 (3) 和窗的 $`\exp(-c|t|^{3/4})`$ 衰减成立。只要 $`H`$ 在 $`[A,B]`$ 上为零，这个值就为零；特别地，局部定义在该段邻域的同类函数可乘任一等于 1 的固定窗再用 (4)。$`\Lambda(e^{\zeta y})=M(\zeta)`$。本文没有假设 $`\Lambda`$ 是有限测度。

给定 $`a>0`$，置 $`z(t)=t-ia s(t)`$，$`\zeta(t)=iz(t)`$，同样有

```math
 \Lambda(H)=\frac1{2\pi}\int \widehat H(z(t))M(\zeta(t))z'(t)\,dt . \tag{5}
```

移路时 $`\widehat H(v+iw)`$ 的模至多 $`C\exp(C|w|-c|v|^{3/4})`$，由固定复邻域上估计解析因子 $`e^{wy}`$ 后分部积分；配合 (3) 即可。$`|z'(t)|\le C(1+\mathbf1_{0<|t|<1}|t|^{-1/2})`$，在原点可积。

另一方面，对紧频谱试探 $`f`$，$`\varphi_f`$ 和 $`T\varphi_f`$ 都是整函数，后一条由阶乘尾直接得出。故有

```math
 |\Lambda((T\varphi_f)(e^y))|
 =\left|\int f(\xi)\overline{D(\xi)}\,d\xi\right|
 \le \|f\|_{X_\alpha}\|D\|_{Y_\alpha}.                          \tag{6}
```

中间等号先用 $`D_j\to D`$ 于 $`Y_\beta`$，因 $`f\in X_\beta`$；右边是对**极限**使用较强范数。正是这里能用 $`\alpha`$，而不必在 $`\mu_j`$ 上先假定同层界。

## 4　从弱层极限恢复强层的倾斜增长

记

```math
 a=a_\alpha=\sqrt{\frac{\alpha(e^{-A}-e^{-B})}{2(B-A)}},
 \quad c=c_\alpha=aA+a+\frac{\alpha e^{-A}}{2a}
                  =aB+a+\frac{\alpha e^{-B}}{2a},
 \qquad p(a)=a\log(2a)-a .
```

特别地 $`c-ay>0`$ 于 $`[A,B]`$。要证对每个 $`\delta>0`$，

```math
 |M(a s(t)+it)|\le C_\delta\,e^{(c+\delta)s(t)}.                \tag{7}
```

常数可依赖本次极限。这里不能直接把前篇的有限测度估计套给 $`D`$：它是否能在较强的带宽内用有限测点逼近，恰是所求。

### 4.1　借一个移动峰，避免假设已知锐界

反设有 $`|t|\to\infty`$ 使 $`|M(\zeta(t))|\ge e^{(c+\delta)s(t)}`$。取 $`\tau`$ 为

```math
 |M(\zeta(v))|\,e^{-|v-t|^{2/3}}
```

的最大点，由 (3) 确实达到。记 $`R=|\tau|`$，$`s=s(\tau)`$（带自变量时仍表示原函数），$`W=|M(\zeta(\tau))|`$。由
$`|\tau-t|^{2/3}\le C(1+s(\tau)+s(t))`$ 知 $`\tau/t\to1`$，所以

```math
 W\ge e^{(c+\delta/2)s},\qquad
 |M(\zeta(v))|\le W\,e^{|v-\tau|^{2/3}} .                        \tag{8}
```

第二式由最大性和 $`2/3`$ 次幂的次可加性。即便 $`c<0`$ 也能这样做。

在圆盘 $`|\zeta-(as+i\tau)|\le\varepsilon s`$，若 $`\psi`$ 在 $`[A,B]`$ 的固定邻域有统一 $`4/3`$ 阶导数界，则

```math
 |\Lambda(\psi(y)e^{\zeta y})|
 \le C_\psi W\,\exp\{C\varepsilon s+o(s)\}.                      \tag{9}
```

给 $`\psi`$ 乘固定紧支窗后使用 (5)。写 $`\zeta=\sigma+i\nu`$，被积式除去 $`W|z'(v)|`$ 的上界为

```math
 C_\psi\exp\{C|\sigma-a s(v)|-c_\psi|v-\nu|^{3/4}
                   +|v-\tau|^{2/3}\}.
```

用 $`|\sigma-a s(v)|\le\varepsilon s+a s(\nu-\tau)+a s(v-\nu)`$，并利用 $`s(\varepsilon s)+(\varepsilon s)^{2/3}=o(s)`$，即得 (9)。对每个固定窗族，小量一致；$`\varepsilon`$ 可以在固定窗族之后再取小。这里的 $`2/3`$ 严格介于 $`1/2`$ 和 $`3/4`$ 之间，既足以抓住峰，又不会吃掉窗的衰减。

### 4.2　同点乘积与空间截断

设 $`b=R/s`$，$`G(\zeta)=\sum_{n\ge1}(n/b)^\zeta/n!`$。按[倾斜校正 §4 式 (7)–(8)](tilted.md)的乘子估计，在上述盘内有同一点 $`\zeta=\sigma+i\nu`$ 使

```math
 |M(\zeta)G(\zeta)|\ge W\exp\{[p(a)-O(\varepsilon)-o(1)]s\}.     \tag{10}
```

为明确适用性，重述这一步的量：由 $`u=n/b`$ 的主指数 $`a\log u-u/2`$ 在 $`2a`$ 取唯一峰，圆盘上 $`\log|G|\le[p(a)+O(\varepsilon)+o(1)]s`$。把竖直直径上的最大项相位去掉，在长度 $`\varepsilon s/8`$ 的中心段用三角窗平均，其他邻项的相对贡献 $`O((b/(\varepsilon s))^2)=o(1)`$，远尾用阶乘比。因此离盘心不超过 $`\varepsilon s/16`$ 处有 $`\log|G|\ge[p(a)-o(1)]s`$。对 $`\log|M/W|`$ 用大盘中心值 0 和 (9)，其上界减实际值的面积平均不超过 $`O(\varepsilon s)+o(s)`$。在以上 $`G`$ 好点为中心、半径 $`\varepsilon s/4`$ 的小盘平均至多再乘 16；对 $`\log|G|`$ 直接用小盘面积均值。两个损失之和在某点不超过平均，给出 (10)。

取小的固定 $`\theta>0`$，令 $`\chi`$ 为正半轴上的紧支 $`4/3`$ 阶窗，在

```math
 A+\log(2a)-2\theta\le\log v\le B+\log(2a)+2\theta
```

上为 1，支集至多再向两边各延长 $`\theta`$。设 $`H(v)=\chi(v)v^\zeta`$，负半轴延零。因 $`\psi(y)=1-\chi(ue^y)`$ 在固定邻域内对 $`u>0`$ 有统一 Gevrey 界，且 $`|\log(u/(2a))|\le\theta`$ 时它在 $`[A,B]`$ 上为零，由 (9) 及上述峰外的严格损失，

```math
 \left|\sum_n\frac{\Lambda(H((n/b)e^y))}{n!}-M(\zeta)G(\zeta)\right|
 \le C_\theta W\exp\{[p(a)-\kappa_\theta+O(\varepsilon)+o(1)]s\}, \tag{11}
```

其中 $`\kappa_\theta>0`$，取 $`\varepsilon`$ 足够小。左端含 $`H`$ 的和对固定 $`R`$ 实际只有有限项非零。

### 4.3　改成能在强层直接试探的函数

照[倾斜校正 §5、§7](tilted.md)，将 $`\chi`$ 分成有限小窗 $`\chi_k`$，各支于 $`[v_k^-,v_k^+]`$，$`v_k^+/v_k^-\le e^\theta`$。对 $`H_k(v)=\chi_k(v)v^\zeta`$，用 $`4/3`$ 阶低通窗把 $`\widehat H_k`$ 从 $`(1+\theta)R/v_k^-`$ 到 $`(1+2\theta)R/v_k^-`$ 之间逐渐截零，负频同样处理。记逆变换为 $`J_k`$，取

```math
 \varphi_f(x)=\sum_k J_k(x/b).
```

这是紧频谱试探。由 $`\|\widehat H_k\|_\infty\le C_\theta(v_k^+)^\sigma`$ 及缩放后的频率支撑，

```math
 \log\|f\|_{X_\alpha}\le[p(a)+c+O(\theta+\varepsilon)+o(1)]s .    \tag{12}
```

因为每片只须支付 $`\sigma\log v_k^++\alpha(1+2\theta)s/v_k^-`$ 和 $`O_\theta(\log R)`$；$`a\log v+\alpha/v`$ 在 $`v=2a e^y,\ A\le y\le B`$ 的最大值正是 $`p(a)+c`$。

这里的频率截断误差要对 $`\Lambda`$ 而不是有限测度估计。对全部 $`u>0`$ 一致有

```math
 \big|\Lambda\big((J_k-H_k)(ue^y)\big)\big|
 \le C_\theta e^{-c_\theta R^{3/4}} .                            \tag{13}
```

只需 (3) 的粗估计，细节如下。

- 在截去的频率区，$`w=v-(\nu/\xi)\log v`$ 的换元导数统一远离零，因为 $`|\nu|/R\to1`$。由[倾斜校正式 (11)](tilted.md)的非驻相估计，$`|\widehat H_k(\xi)|\le C_\theta e^{C_\theta s-c_\theta|\xi|^{3/4}}`$。而 (4) 给 $`|\Lambda(e^{i\omega e^y})|\le C e^{C s(\omega)}`$：乘固定截断窗，在对数频率 $`|v|\le C(1+|\omega|)`$ 直接取模，其余按相同的非驻相换元估计。此估计对 $`\mu_j`$ 也统一成立，故当 $`u`$ 有固定上界时，可先在有限测度上作 Fourier 反演，再支配过极限，得 (13)。
- $`u`$ 超过足够大的固定常数时，在固定 $`y`$ 窗上 $`ue^y`$ 距 $`H_k`$ 的支集至少为常数乘 $`u`$。低通核的空间衰减给 $`|J_k(ue^y)|\le C_\theta R e^{C_\theta s-c_\theta(Ru)^{3/4}}`$。代入 (4) 时，$`|v|\le C_\theta'Ru`$ 的频率仍被这个衰减控制；更大的 $`|v|`$ 用 $`J_k`$ 的带限表示，对局部化的 $`e^{i\xi u e^y}`$ 一致作上述非驻相估计，得到 $`C_\theta R e^{C_\theta s-c_\theta'|v|^{3/4}}`$，同样压过 (3)。

以上可取 $`C_\theta`$ 等随固定极限而变。把 (13) 按 $`1/n!`$ 相加合法：可以先对 $`\mu_j`$ 作这两条统一估计后支配过极限。由 (8)，即使 $`W`$ 指数小，(13) 对 (10) 也可忽略。

先选 $`\theta`$，再选 $`\varepsilon`$，使 (11) 指数严格低于 (10)，且 (10)、(12) 的总主指数损失小于 $`\delta/4`$。由 (6) 和 (10)–(13)，

```math
 W\le C(1+\|D\|_{Y_\alpha})\exp\{[c+\delta/4+o(1)]s\},
```

与 (8) 矛盾。这就证明了 (7)，没有把强层有界性从 $`D`$ 偷渡到近似列。

## 5　零输出核的两端，恰好多出严格余量

任取 $`f\in N_\gamma`$，记

```math
 g(y)=(T\varphi_f)(e^y),\qquad g=0\quad\text{于 }[A,B].
```

在 $`Y=A,B`$ 两个端点，分别取足够小的双侧邻域，取紧支 $`4/3`$ 阶窗 $`\psi_Y`$，在该端点附近为 1，支于所取邻域，两窗不交。写 $`H_Y=\psi_Y g`$。这样

```math
 \operatorname{supp}H_A\subset(-\infty,A],\qquad
 \operatorname{supp}H_B\subset[B,\infty),\qquad
 H_A+H_B=g\ \text{在 }[A,B]\text{ 的一个邻域上}.
```

这里用本轮的[端点传播定理](endpoint_propagation.md)，仅需其内部恒零的情形。对 $`Y=A,B`$，在对数坐标有

```math
 \inf_{J\ni Y}
 \limsup_{k\to\infty}
 \left(\frac{\sup_{y\in J}|g^{(k)}(y)|}{k!M_k}\right)^{1/k}
 \le \frac{2}{(c_\gamma-a_\gamma Y)^2},\qquad
 M_k=\sum_{n\ge1}n^k/n!.
 \tag{14}
```

下确界取双侧邻域。该文半宽 1 的版本用到此处时，对 $`\varphi_f(\gamma z)`$ 取区间 $`[A-\log\gamma,B-\log\gamma]`$（对数坐标），输出为 $`g(y+\log\gamma)`$，得到的直线在移后的端点正是 $`c_\gamma-a_\gamma Y`$。若用有界开带版本，也可先把 $`\gamma`$ 换成 $`\alpha`$ 与 $`\gamma`$ 之间的任一常数。

因 $`a_d,c_d`$ 都随 $`\sqrt d`$ 成比例，$`c_\gamma-a_\gamma Y>c_\alpha-a_\alpha Y>0`$。由 (14) 可把两窗取得足够小，使某个共同 $`\eta>0`$ 满足

```math
 |\widehat H_Y(t-ia s(t))|\le C e^{-(c+\eta)s(t)}
 \qquad (Y=A,B).                                                 \tag{15}
```

具体说，在端点的小窗选导数增长率的严格上界 $`L_Y`$，使 $`\sqrt{2/L_Y}>c-aY`$，乘 $`4/3`$ 阶窗不增增长率。按[倾斜校正 §3](tilted.md)分部积分得到实频上的 $`e^{-b_Y s(t)}`$ 界，其中 $`c-aY<b_Y<\sqrt{2/L_Y}`$。要到斜路，再乘一个在支集上为 1 的稍大窗和 $`e^{-a s(t)y}`$。若稍大窗支集在 $`Y`$ 的 $`\epsilon`$ 邻域内，该乘子的 Fourier 变换至多 $`C_\epsilon e^{-a(Y-2\epsilon)s(t)-c_\epsilon|v|^{3/4}}`$。卷积并用 $`s(t-v)\ge s(t)-s(v)`$，再把 $`\epsilon`$ 取得充分小，即得 (15)。选择时可先固定严格增长余量，随后只缩小支集。

这一段不能仅用对整个实轴的粗导数界代替。(15) 的严格余量来自核的输出在区间内恒零，且原核比检验所需的 $`\alpha`$ 略宽。

## 6　先让配对有意义，再让两端各自向外磨平

取任意非负积分为 1 的 $`4/3`$ 阶窗 $`\omega_\epsilon`$，支于 $`[-\epsilon,\epsilon]`$，不必对称。写

```math
 H^{[\epsilon]}(y)=\int\omega_\epsilon(u)H(y+u)\,du .
```

虽 $`H_A,H_B`$ 本身未必在 (4) 的试验类中，但 $`H_Y^{[\epsilon]}`$ 是紧支 $`4/3`$ 阶函数。由 (5)，

```math
 \Lambda(H_Y^{[\epsilon]})
  =\frac1{2\pi}\int \widehat H_Y(z(t)) M(\zeta(t)) z'(t)
               \left(\int \omega_\epsilon(u)e^{iz(t)u}\,du\right)dt .
 \tag{16}
```

括号模至多 $`e^{a\epsilon s(t)}`$，逐点趋于 1。用 (7) 取 $`\delta<\eta/3`$，再取 $`a\epsilon<\eta/3`$，由 (15) 可支配过极限。**两端分别有极限，并分别与磨平方向无关。**

于是对左端 $`H_A`$，特别取窗支于 $`[0,\epsilon]`$：在 $`[A,B]`$ 上总有 $`y+u\ge A`$，故左端磨平后在全段为零。右端 $`H_B`$ 则特取窗支于 $`[-\epsilon,0]`$。两个极限都只能为零。因此对同一列任意这样的窗，

```math
 \lim_{\epsilon\downarrow0}\Lambda\big((H_A+H_B)^{[\epsilon]}\big)=0.
 \tag{17}
```

**为何这个极限就是要消掉的配对？** 这是最后一处需要区分强、弱层的地方，不能直接以 $`f\in X_\gamma`$ 去测试 $`D_j\to D`$ 于 $`Y_\beta`$。令

```math
 D_{j,\epsilon}(\xi)=\int \omega_\epsilon(u)D_j(e^u\xi)\,du,\qquad
 D_\epsilon(\xi)=\int \omega_\epsilon(u)D(e^u\xi)\,du .
```

固定 $`\epsilon`$ 时，$`D_{j,\epsilon}`$ 是把 $`\mu_j`$ 的对数推前与 $`\omega_\epsilon`$ 卷积后的测点响应。由 (3) 和 $`\widehat\omega_\epsilon`$ 的 $`e^{-c_\epsilon|t|^{3/4}}`$ 衰减，这些卷积的密度一致有界：直接用 Fourier 反演，原对数推前的 Fourier 变换是 $`M_j(-it)`$。支集在固定的 $`[A-\epsilon,B+\epsilon]`$，所以总变差一致有界，进而 $`\|D_{j,\epsilon}\|_\infty\le C_\epsilon`$。另一方面 $`D_j\to D`$ 于局部 $`L^2`$，经有界伸缩平均后仍局部 $`L^2`$ 收敛至 $`D_\epsilon`$。由统一无穷范数界控制尾部，

```math
 D_{j,\epsilon}\longrightarrow D_\epsilon\quad\text{于 }Y_\gamma .
```

当 $`\epsilon`$ 足够小，$`H_A+H_B=g`$ 覆盖全部移后的测点，故先对每个有限测度换序，再令 $`j\to\infty`$，得

```math
 \Lambda\big((H_A+H_B)^{[\epsilon]}\big)
 =\lim_j [f,D_{j,\epsilon}]=[f,D_\epsilon].
```

最后，由 $`D\in Y_\alpha`$ 且 $`\gamma>\alpha`$，有 $`D_\epsilon\to D`$ 于 $`Y_\gamma`$。事实上，$`|u|\le\epsilon`$ 且 $`\gamma e^{-\epsilon}\ge\alpha`$ 时

```math
 \int |D(e^u\xi)|^2e^{-2\gamma|\xi|}\,d\xi
 =e^{-u}\int |D(v)|^2 e^{-2\gamma e^{-u}|v|}dv
 \le e^\epsilon\|D\|_{Y_\alpha}^2 .
```

先在连续紧支函数上用伸缩连续性，再稠密逼近即可。由 (17) 得 $`[f,D]=0`$。这对每个 $`f\in N_\gamma`$ 成立，故 $`D\in V_\gamma`$，即 (1)。由 §2 证明了原闭区间上的拼合。

**与原内区间做法的差别。** 这里也用到会越过端点的磨平，但只把它当作识别极限配对的中间步骤。靠端点传播和极限峰估计，两个外侧部分分别有方向无关的极限，才可对它们选相反方向，逐个消掉。始终没有给目标 $`h`$ 补任何区间外的值。
