# 逼近双钟锐界，究竟要多少条记录？

[双钟对偶](Duality.md) · [稳定性](SeedStability.md) · [第十二辑的共用钟](../12/Race.md)

固定输出数 $`n\ge2`$、正概率向量 $`p`$ 和内点参数 $`s>0`$。只限制记录 $`C`$ 的取值数，不限制独立随机种子的大小。每条记录有自己的概率和条件输出律，**不要求记录等权**。本篇用自然对数。

记 $`G_i=-\log E_i-\gamma`$ 为独立的中心化 Gumbel 变量，其中 $`E_i`$ 是独立单位指数变量、$`\gamma=\mathbb E[-\log E_i]`$。写

```math
 \Psi(y)=\log\sum_{i=1}^n e^{y_i},\qquad
 F_p(t)=\min_{u_n=0}\left\{\mathbb E\Psi(u+tG)-p\cdot u-H(p)\right\}.
```

取 $`t=s`$ 的最优向量 $`z`$，令

```math
 d=F'_p(s),\qquad M=H(p)+F_p(s)-sd .
```

对一份联合律 $`(C,X)`$，$`H^*`$ 是在所有 $`Z\perp C`$、$`X=f(C,Z)`$ 保持该联合律的表示中，$`H(X\mid Z)`$ 的最小值。我们要在**边际和信息量都精确不变**时逼近双钟上界 $`M`$：

```math
 \Delta_m=M-\sup\{H^*: |\operatorname{supp} C|\le m,\quad
                   P_X=p,\quad H(X\mid C)=d\}.
```

等价地固定 $`I(C;X)=H(p)-d`$。

**有限记录定理。** 对充分大的 $`m`$，存在只依赖 $`n,p,s`$ 的正常数使

```math
 \boxed{\qquad \Delta_m\asymp m^{-n/(n-1)}.\qquad} \tag{1}
```

恰好 $`m`$ 条正质量记录也一样。上界的常数和起算门槛甚至只需依赖 $`n`$。二元输出还有首项常数。写 $`z=(u,0)`$、$`\psi(x)=\log(1+e^x)`$，令 $`h_{u,s}`$ 为 $`u+s(G_1-G_2)`$ 的密度，则

```math
 \boxed{\quad
 \lim_{m\to\infty}m^2\Delta_m
 =\frac1{24}\left(\int_{\mathbb R}
        [h_{u,s}(x)\psi''(x)]^{1/3}\,dx\right)^3 .
 \quad} \tag{2}
```

核心不在于某一个共用钟编码器的输出分布近不近。还要防止**其他**编码器付得更少。为此直接使用 $`H^*`$ 的对偶：用至多 $`m`$ 个平移的最大值函数，加权拼出对数和指数函数的下逼近。混合导数能看出每一个平移点；反过来，适当倾斜格点求积，可以同时照顾最大值函数所有折面。

## 1. 精确的单边逼近问题

设记录的正质量为 $`\rho_c`$，相应条件律为 $`r_c`$。由[稳定性篇](SeedStability.md)的有限对偶，有

```math
 H^*=\sup_a\sum_c\rho_c\,a_c\cdot r_c,\qquad
 W(y):=\sum_c\rho_c\max_i(a_{ci}+y_i)\ \le\ \Psi(y)
                    \quad(\text{所有 }y\in\mathbb R^n).       \tag{3}
```

为方便独立阅读，种子可以合并为它选出的确定映射 $`f:c\mapsto i`$，对映射的混合权重作线性规划，目标是平均 $`H(f(C))`$，约束为每行混合得到 $`r_c`$。其对偶要求对每个 $`f`$ 有

```math
 \sum_c\rho_c a_{c,f(c)}\le H(f(C)).
```

最后用 $`H(q)=\inf_y[\Psi(y)-q\cdot y]`$，对各行分别最大化即得 (3)。

记

```math
 \mathcal L_W(v,t)=\mathbb E W(v+tG)-p\cdot v-td,
 \qquad v_n=0,\quad t>0.
```

由 $`\mathbb E\max_i(b_i+G_i)=\Psi(b)`$（指数钟取最小值），

```math
 \mathcal L_W(v,t)
 =\sum_c\rho_c\,t\Psi((a_c+v)/t)-p\cdot v-td .
```

于是任意满足边际及熵约束的表都有

```math
 \sum_c\rho_c\,a_c\cdot r_c\le\mathcal L_W(z,s)
 =M-\mathbb E[\Psi-W](z+sG).                               \tag{4}
```

首步是 $`t\Psi(b/t)\ge b\cdot r+tH(r)`$。这给下界：只要对所有 (3) 的 $`W`$ 控制右端的平均缺口就够了。

**反向校准。** 若已造出 (3) 的 $`W_m`$，且 $`0\le\Psi-W_m\le\varepsilon_m\to0`$ 一致成立，则

```math
 \Delta_m\le\varepsilon_m                                   \tag{5}
```

对所有充分大的 $`m`$ 成立。这里没有预先把记录律调到正确边际。证明是先在 $`(z,s)`$ 附近的固定小闭球内极小化 $`\mathcal L_{W_m}`$。$`\mathcal L_\Psi`$ 在中心梯度为零，且严格凸：方向 $`(b,\sigma)`$ 的二阶导是 $`b_i+\sigma G_i`$ 在正权重 $`\operatorname{softmax}(v+tG)`$ 下的方差再取期望，只在零方向消失（$`b_n=0`$）。这里 $`\operatorname{softmax}(x)_i=e^{x_i-\Psi(x)}`$。微分由 Gumbel 的有限二阶矩保证；固定 $`t`$ 时最优 $`v`$ 存在，因为 $`p`$ 全正且 $`\max_i v_i-p\cdot v`$ 在该规范下的次水平集有界。严格凸性和对 $`v`$ 的正定 Hessian 也保证了上面 $`F'_p`$ 的用法。

因此球面有严格正价差。由一致逼近，极小点 $`(v_m,t_m)`$ 最终在球内并趋向 $`(z,s)`$。取

```math
 r_c=\operatorname{softmax}((a_c+v_m)/t_m).
```

对 $`v`$、$`t`$ 的驻点方程分别是 $`\sum_c\rho_c r_c=p`$ 和 $`\sum_c\rho_c H(r_c)=d`$；最后一维边际由归一化补回。此时

```math
 H^*\ \ge\ \sum_c\rho_c a_c\cdot r_c
 =\mathcal L_{W_m}(v_m,t_m)
 \ \ge\ M-\mathbb E[\Psi-W_m](v_m+t_mG).                     \tag{6}
```

这证明 (5)。若记录不足 $`m`$ 条，可拆分任一正质量行并复制其 $`a_c,r_c`$；(6) 仍原样成立。实际上复制同律行不改 $`H^*`$：共用原映射给一边，复制原对偶系数给另一边。

**不依赖内点距离的校准。** 若可把行数放大到 $`(n+1)m`$，则只要 $`0\le\Psi-W_m\le\varepsilon_m`$，就有 $`\Delta_{(n+1)m}\le\varepsilon_m`$，不需要误差已经小于球面的价差。保持本次构造的 $`\rho_c,a_c`$，只优化概率向量 $`r_c`$。有

```math
 \max_{\sum_c\rho_c r_c=p,\ \sum_c\rho_c H(r_c)\ge d}
       \sum_c\rho_c a_c\cdot r_c
 =\inf_{v_n=0,\ t\ge0}\mathcal L_{W_m}(v,t)
 \ge M-\varepsilon_m .
```

其中 $`t=0`$ 按连续延拓。为核对等号，把三项加权和（边际、熵、目标）的取值集在后两坐标向下延伸。所得集合因熵凹而凸，因原取值集紧而闭。设左边为 $`A`$，可行性由全取 $`r_c=p`$ 保证。用超平面严格分离该集合与 $`(p,d,A+\xi)`$，$`\xi>0`$。后两个系数非负，末系数须为正，因为 $`(p,d,A)`$ 在集合内。归一为 $`(v,t,1)`$，$`v`$ 可整体平移。逐行最大化 $`(a_c+v)\cdot r_c+tH(r_c)`$ 就得到右边所用的函数，其值小于 $`A+\xi`$；另一个方向由弱对偶立即得到。

若取到的熵为 $`d'>d`$，每行保留 $`d/d'`$ 的质量，剩下的部分按 $`r_c`$ 分成至多 $`n`$ 条确定输出行。各新行都复制原 $`a_c`$，所以边际、目标值和对偶函数 $`W_m`$ 不变，条件熵恰为 $`d`$。这证明统一版本。后面求二元首项常数时仍用不放大行数的 (6)。

## 2. 下界：每一个空盒都欠一笔钱

记 $`k=n-1`$，取商坐标 $`x_i=y_i-y_n`$。写

```math
 \psi(x)=\log(1+\textstyle\sum_{i\le k}e^{x_i}),\qquad
 K(x)=\max(0,x_1,\ldots,x_k),\qquad
 w(x)=W(x,0)=b+\sum_c\rho_c K(x+\alpha_c),
```

其中 $`\alpha_{ci}=a_{ci}-a_{cn}`$，$`b=\sum_c\rho_c a_{cn}`$。于是 $`\Psi(y)-W(y)=\psi(x)-w(x)`$。令

```math
 D_i=\partial_{x_i}\ (i\le k),\qquad
 D_n=-\sum_{i\le k}\partial_{x_i},\qquad
 \mathscr D=(-1)^k D_1\cdots D_n .
```

分布意义下，

```math
 \mathscr D K=\delta_0,\qquad
 \mathscr D\psi(x)=\frac{k!\,e^{\sum_i x_i}}{(1+\sum_i e^{x_i})^{k+1}}>0 .
                                                                    \tag{7}
```

这是因为 $`D_nK=\mathbf1_{\{x_i\le0\ \forall i\}}-1`$ 几乎处处，而 $`D_n\psi=(1+\sum e^{x_i})^{-1}-1`$。因此 $`\mathscr D w`$ 只有至多 $`m`$ 个原子，哪怕 $`w`$ 有很多个线性区域。

在固定单位立方体中，每边均分为 $`\lceil(2m)^{1/k}\rceil`$ 段。至少一半小盒内部不含原子。对每个这样的盒，边长记作 $`\ell`$，把一枚固定的非负非零光滑试验函数缩进其内部，不改高度，记为 $`\phi`$。由 (7) 和分部积分，

```math
 c\ell^k\le\langle\mathscr D(\psi-w),\phi\rangle
 \le C\ell^{-n}\int_{\text{盒}}(\psi-w).
```

最后一步用到单边性。将空盒相加得到 $`\int_{\text{立方体}}(\psi-w)\gtrsim m^{-n/k}`$。而 $`z_i+s(G_i-G_n)`$ 组成的向量在此立方体上密度有正下界，故由 (4) 得 (1) 的下界。该证明不要求各 $`\rho_c`$ 大小相当。

## 3. 上界：一套能同时避开所有折面的格点

下面构造恰好同阶的下逼近。先给出求积的两个关键细节，特别说明为什么没有额外的对数因子。

### 3.1 一个固定的倾斜方向就够了

在 $`\mathbb R^k`$ 上令 $`L_i(\xi)=\xi_i`$（$`i\le k`$）、$`L_n(\xi)=-\sum_i\xi_i`$。存在固定正交矩阵 $`B`$，使

```math
 \sum_{h\in\mathbb Z^k\setminus\{0\}}
       \prod_{i=1}^n |L_i(Bh)|^{-1}<\infty .                  \tag{8}
```

事实上按旋转不变概率选一次 $`B`$，几乎必然成立。取 $`k/n<\eta<1`$。在单位球面，$`\prod_i |L_i(\theta)|^{-\eta}`$ 可积：任意 $`k`$ 个形式独立，故每点同时消失的至多 $`k-1`$ 个，且这些形式限制到球面后可作局部坐标的一部分（梯度都正交于该点，彼此独立）。每个奇性只需积分 $`|t|^{-\eta}`$。$`k=1`$ 时直接取 $`B=1`$。因此 (8) 每项的 $`\eta`$ 次方之和的期望是常数乘 $`\sum_{h\ne0}\|h\|^{-n\eta}<\infty`$；原级数也几乎必然收敛。固定其中一套 $`B`$，后面所有规模共用。这个选向与编码种子无关，不需要逐方向试验。

### 3.2 最大值的局部傅里叶估计

设 $`b_j`$ 是支撑在 $`j+[-1,1]^k`$ 的光滑函数，至 $`n`$ 阶的所有偏导连同函数本身均以 $`M_j`$ 为界。取

```math
 g(a)=b_j(a)[K(x+a)-K(x)]\quad\text{或}\quad g(a)=b_j(a).
```

以 $`e^{-2\pi i\,\xi\cdot a}`$ 为傅里叶核，有一致于 $`x`$ 的界

```math
 |\widehat g(\xi)|
 \le C M_j(1+\|j\|_\infty)
       \prod_{i=1}^n(1+|L_i(\xi)|)^{-1}.                      \tag{9}
```

要点是任取 $`\{D_i\}_{i=1}^n`$ 的一个非空子集、每个方向微分一次，所得 $`K`$ 的分布导数都是在任意边长 2 的立方体内总变差一致有界的测度。含 $`D_n`$ 时直接微分 (7) 后的指示函数即可。不含 $`D_n`$ 时，对非空 $`I\subseteq\{1,\ldots,k\}`$，用

```math
 K(a)=\int_0^\infty(1-\prod_i\mathbf1_{a_i\le t})\,dt
```

得到导数，差一个符号就是

```math
 \int_0^\infty \prod_{i\in I}\delta_t(da_i)
                  \prod_{i\notin I}\big(\mathbf1_{a_i\le t}\,da_i\big)\,dt .
```

在上述立方体内，因 $`I`$ 非空，积分变量 $`t`$ 只走至多 2 的长度。零阶用 $`|K(x+a)-K(x)|\le\|a\|_\infty`$。故乘积法则给出 $`g`$ 在每个方向子集下的总变差界。傅里叶变换后将各子集的界相加，即得 (9)。

对任意 $`R\ge1`$，(8)、(9) 给出

```math
 \left|R^{-k}\sum_{h\in\mathbb Z^k}g(Bh/R)-\int g(a)\,da\right|
 \le C_B M_j(1+\|j\|_\infty) R^{-n}.                         \tag{10}
```

确实，左侧不取绝对值时等于 $`\sum_{h\ne0}\widehat g(RBh)`$。将 $`R^{-k}g(B\,\cdot/R)`$ 在单位立方体上周期化，傅里叶系数正是 $`\widehat g(RBh)`$；由 (8)、(9) 绝对可和，故傅里叶级数还原这个连续周期函数，在原点取值即可。这里不需要把有折面的 $`K`$ 当成光滑函数。

### 3.3 处理无界尾部，并把求积点变成真实记录

令 $`a_i=G'_i-G'_n`$，其中 $`G'`$ 为另一组独立同律时钟。其密度为

```math
 f(a)=\frac{k!\,e^{-\sum a_i}}{(1+\sum e^{-a_i})^{k+1}},
 \qquad \psi(x)=\int K(x+a) f(a)\,da .                       \tag{11}
```

第一式可条件于 $`E'_n`$：给定其值 $`t`$，联合分布函数为 $`\exp(-t\sum e^{-a_i})`$，对 $`t`$ 平均再求导。第二式用 $`\mathbb EG'_n=0`$ 和最大值公式。$`f(a)\le k! e^{-\|a\|_\infty}`$，因为将 $`-a_i`$ 和 0 都减去其中最大者，所得各项和不超过负的极差；固定阶偏导都以常数倍 $`f`$ 为界，直接微分即可。

取非负光滑单位分解 $`\sum_{j\in\mathbb Z^k}\chi_j=1`$，每项支撑在 $`j+[-1,1]^k`$（平移同一光滑鼓包再除以总和）。在 (10) 中用 $`b_j=f\chi_j`$，可取 $`M_j=C e^{-\|j\|_\infty}`$。给定 $`R`$，令

```math
 R_j=R e^{-\|j\|_\infty/(2n)} .
```

仅在 $`R_j\ge1`$ 时取点 $`a=Bh/R_j`$，赋原始质量 $`R_j^{-k} b_j(a)`$，删掉零质量。每片至多 $`(2\sqrt k+1)^k R_j^k`$ 个点（拉回整数格后，各坐标跨度至多 $`2\sqrt k R_j`$），合计至多 $`A_k R^k`$ 个，其中

```math
 A_k=(2\sqrt k+1)^k\sum_{j\in\mathbb Z^k}e^{-k\|j\|_\infty/(2n)}.
```

对 $`R_j<1`$ 的片完全省略，误差仍满足 (10) 的右端，因为 $`R_j^{-n}>1`$。加总所有片，误差为

```math
 O\!\left(\sum_j (1+\|j\|_\infty)e^{-\|j\|_\infty} R_j^{-n}\right)
 =O(R^{-n}).
```

故原始质量总和为 $`1+O(R^{-n})`$，而 $`K(x+a)-K(x)`$ 对所有 $`x`$ 的积分都逼近到 $`O(R^{-n})`$。真积分绝对值至多 $`\int\|a\|_\infty f(a)\,da`$，故把原始质量归一为 $`\rho_c`$ 仍保留这一阶。加回 $`K(x)`$ 便得到

```math
 \sup_x\big|\psi(x)-\sum_c\rho_c K(x+\alpha_c)\big|\le C R^{-n},
```

其中 $`\alpha_c`$ 是求积点。将整个近似向下平移 $`C R^{-n}`$，即在 (3) 取 $`a_c=(\alpha_c,0)-C R^{-n}\mathbf1`$，就有 $`0\le\Psi-W\le 2C R^{-n}`$。平移不影响校准时的条件律，实际造表不必计算这个误差常数。取 $`R=(m/((n+1)A_k))^{1/k}`$，再用 §1 的统一校准，记录数至多 $`m`$，这就证明了 (1) 的一致上界。

## 4. 二元输出：连首项系数也能钉住

此时

```math
 h_{u,s}(x)=\frac1s\frac{e^{-(x-u)/s}}{(1+e^{-(x-u)/s})^2},
 \qquad \psi''(x)=\frac{e^{-x}}{(1+e^{-x})^2}.
```

写 $`h=h_{u,s}`$，$`g=(h\psi'')^{1/3}`$。$`g`$ 严格正且可积。

**下界。** $`w`$ 最多有 $`m`$ 个折点。在 $`[-T,T]`$ 上先取固定的有限分割，再补入全部折点。任一所得区间 $`I`$ 上 $`w`$ 仿射，$`\psi-w\ge0`$。绕中点用二阶下界，线性项积分为零，所以

```math
 \int_I h(\psi-w)\ge\frac1{24}\min_I h\ \min_I\psi''\ |I|^3 .
```

把右侧各项的立方根相加后再立方，除以区间数的平方，就得到其和的下界。用原固定分割每段的最小值，区间数至多 $`m+O(1)`$。先取 $`m\to\infty`$，再细化固定分割、放开 $`T`$，最后由 (4) 得到 (2) 的下界。

**上界。** 固定 $`T>1`$、$`0<\delta<1`$。以 $`\psi`$ 的若干条切线和两条极限线 $`0,x`$ 的最大值作 $`w_m`$。这是斜率从 0 增至 1 的分段线性凸函数，左端为零，因此恰能写成 $`\sum_c\rho_c(x+\alpha_c)_+`$，其中 $`\rho_c`$ 是斜率跳量，$`-\alpha_c`$ 是折点。取有限切线至多 $`m-1`$ 条就够。

在 $`[-T,T]`$ 上分成 $`N=\lfloor(1-\delta)(m-1)\rfloor`$ 个 $`g`$ 积分相等的区间，每段中点取切线。每段长度 $`O_{T,\delta}(m^{-1})`$。由二阶展开及 $`g`$ 在此处有正下界，

```math
 \int_{-T}^T h(\psi-w_m)
 \le (1+o(1))\,\frac{(\int_{-T}^T g)^3}{24N^2}.
```

确实，单段用它自己的切线时首项为中点 $`h\psi''`$ 乘段长三次方再除以 24，使用全部切线只会更好。

在两端 $`T+j\le|x|\le T+j+1`$（$`j\ge0`$ 整数），每侧各取
$`N_j=\lfloor c\delta(m-1)e^{-j/4}\rfloor`$ 条切线，取在等分段中点。$`c>0`$ 固定得足够小，使两侧总数不超过 $`\delta(m-1)`$。每段的二阶导至多 $`e^{-T-j}`$；当 $`N_j=0`$ 时用极限线，误差也至多 $`e^{-T-j}`$。故在全部尾部

```math
 0\le\psi-w_m\le C\,\frac{e^{-T-j}}{(1+N_j)^2}
        \le C'\delta^{-2}e^{-T}m^{-2}.
```

连同中段，得到全局一致误差 $`O_{T,\delta}(m^{-2})`$。

最后应用 (6)。因校准点 $`(u_m,s_m)\to(u,s)`$，相应 logistic 密度在 $`L^1`$ 下收敛，故将误差积分中的密度从 $`h`$ 改为 $`h_{u_m,s_m}`$ 只改变 $`o_{T,\delta}(m^{-2})`$。这一步保证了精确边际、精确条件熵不会破坏首项。于是

```math
 \limsup_m m^2\Delta_m\le
 \frac{(\int_{-T}^T g)^3}{24(1-\delta)^2}+C'\delta^{-2}e^{-T}.
```

先令 $`T\to\infty`$，再令 $`\delta\downarrow0`$，即得 (2)。

结论的两侧匹配只对固定的内点 $`p,s`$ 和固定 $`n`$ 作保证；只有上界宣称对 $`p,s`$ 一致。高维部分给出了无对数损失的最优阶，未求其最佳首项常数。
