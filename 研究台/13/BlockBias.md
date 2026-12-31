# 多元补全的第一次跳变：长块恰好等于一格

[一格的跳变](Jump.md) · [二值的奇偶门槛](Parity.md) · [公共补全](Completion.md)

每个位置有 $`m\ge3`$ 种可能标号，独立地以概率 $`p\in(0,1)`$ 亮起，亮起时给出一个独立均匀标号。必须补齐全部空位，不改已经亮起的值。只要还有一个空位，整串坐标的模 $`m`$ 和在均匀补全时就仍然均匀。因此可以特别照顾一个和数，把整批问题化为一个位置的竞争者。

**对每个固定的 $`m,p`$，所有充分长的块上，这个竞争者给出的就是准确门槛。** 它甚至给出首次跳变附近的整段最优价格。反方向上，只要全亮概率充分接近一，对任意块长也有精确归约。允许比较的对手是任意联合方案，不要求事先只看坐标和。

## 1. 定理

记 $`C`$ 为部分记录，$`X`$ 为完整输出，取自然对数。设

```math
 \begin{aligned}
 r&=p^N,\qquad a=1-r,\qquad c=(1-p)/p,\qquad s=1-\theta,\\
 P_N(\theta)&=\min\{H(X)-s H(X\mid C)\},\\
 B_N(\theta)&=N[p+\theta(1-p)]\log m .
 \end{aligned}
```

这里 $`r`$ 是全亮概率，$`B_N`$ 是独立均匀补全的价格。定义

```math
 \omega_z=\left(\frac{1+(m-1)z}m,\frac{1-z}m,\ldots,\frac{1-z}m\right),
 \qquad D(z)=\log m-H(\omega_z).
```

**整块归约定理。** 给定 $`T\ge1`$，存在只依赖 $`m,T`$ 的常数 $`K_{m,T}`$。若 $`N\ge2`$ 且

```math
 Nc\ge K_{m,T}, \tag{1}
```

则对 $`0\le\theta\le Tr`$ 同时有

```math
 \boxed{\qquad B_N(\theta)-P_N(\theta)
     =\max_{0\le z\le1}\{D(az)-s aD(z)\}.\qquad} \tag{2}
```

常数可取到保证 $`Tr<1`$。由于 $`Nc\ge N\log(1+c)=\log(1/r)`$，只要全亮概率低于一个与块长无关的正阈值，(1) 就自动成立。$`N=1`$ 时 (2) 在 $`0\le\theta\le1`$ 直接由[一格篇](Jump.md)得到，不需 (1)。其公式对 $`s=0,1`$ 按连续性延拓；$`s=1`$ 时，$`z>0`$ 给出 $`D(az)<aD(z)`$，所以在一格的标量问题中也只有均匀解。

**另一端的归约。** 对任意固定 $`0<c_1<c_2<\infty`$，若 $`a=1-r`$ 充分小（只依赖 $`m,c_1,c_2`$），则在 $`c_1a\le s\le c_2 a`$ 上，(2) 同样精确，最优方案也有下述同一结构。这一端的证明在 §6。

于是记

```math
 s_*=\max_{0<z\le1}\frac{D(az)}{aD(z)},\qquad
 \theta_*=1-s_* .
```

由一格篇 $`0<\theta_*<r`$，正的最大点 $`z_*`$ 唯一。在 (1) 下：

- $`0\le\theta<\theta_*`$ 时只有均匀补全最优；
- $`\theta=\theta_*`$ 时它和下述 $`z=z_*`$ 的偏置方案同时最优；
- $`\theta_*<\theta\le Tr`$ 时只剩偏置方案，幅度为 (2) 中的唯一正最大点。再往上，均匀方案也不可能恢复最优，因为在临界处与它打平的偏置方案斜率严格更小。

当 $`a`$ 充分小时，首次失优也恰在同一个 $`\theta_*`$。事实上 $`D(z)/z^2`$ 在 $`[0,1]`$ 上连续延拓后有正的上下界，故 $`s_*/a`$ 一致落在某个固定正紧区间内部。取上述 $`c_1,c_2`$ 包住这个区间即可。离开这一窗口后，临界处的比较仍决定均匀方案是否最优：每一方案相对均匀的节省都随 $`\theta`$ 非减，因为均匀方案已经把条件熵用到最大。条件熵同样大的方案只能是均匀方案本身。

**全部偏置方案。** 取一个完整字的集合 $`E`$，要求在每条坐标线上恰有一个字属于 $`E`$。这里坐标线是固定其他 $`N-1`$ 位、只让一位变化的 $`m`$ 个字。举例可取
$`E=\{x:\sum_i x_i=0\bmod m\}`$，不要求 $`m`$ 是素数幂。若有空位，就将名单中每个字的均匀概率乘以

```math
 f(x)=1-z+m z\,\mathbf1_E(x). \tag{3}
```

有任一空位即能沿这条坐标线验证归一。全亮时原样输出。所有真子集上的无条件边际仍然均匀。因此跳变一开始就涉及整串，不能由单个位置的偏好解释。

## 2. 先分开全亮与未全亮

记 $`U`$ 为全部 $`m^N`$ 个字的均匀律，下文 $`\mathbb E`$ 不带下标时按 $`U`$ 平均。用 $`I`$ 表示**空位集**，其概率 $`\pi_I=r c^{|I|}`$。记 $`P_I`$ 为对 $`I`$ 内坐标取均匀平均的算子，$`P_i=P_{\{i\}}`$。给定空位集 $`I`$，输出相对于 $`U`$ 的密度记作 $`f_I`$。合法条件律与满足以下约束的密度一一对应：

```math
 P_I f_I=1,\qquad f_I\ge0.
```

因为保留的坐标必须联合均匀，而在每个已知取值下，可按 $`m^{-|I|} f_I(x)`$ 给补全分配概率。特别地 $`f_\varnothing=1`$。

写 $`\mu_I=\pi_I/a`$（$`I\ne\varnothing`$），$`f=\sum_{I\ne\varnothing}\mu_I f_I`$，则总体输出密度为 $`r+af`$。记 $`\phi(u)=u\log u-u+1`$，$`\psi(u)=u-1-\log u`$，前者在零点连续取值，后者在零点取正无穷。给定空位集时的条件熵损失为 $`\mathbb E\phi(f_I)`$。令

```math
 K=\sum_{I\ne\varnothing}\mu_I D(f_I U\Vert f U),\qquad Z=a/r=(1+c)^N-1 .
```

将这些相对熵以 $`f`$ 为中间律分解，得任意方案相对均匀的节省恰为

```math
 s r\,[\mathbb E F(f)-ZK],
 \qquad
 F(u)=\frac{\phi(r+a u)-s a\phi(u)}{s r}. \tag{4}
```

第二笔不能丢掉。把每个相对熵投影到空位以外的坐标，得到

```math
 D(f_I U\Vert f U)\ge\mathbb E\psi(P_I f),
 \qquad
 J_l=\underset{|I|=l}{\operatorname{avg}}\ \mathbb E\psi(P_I f).
 \tag{5}
```

这里 $`P_I f\ge\mu_I>0`$，且 $`J_l`$ 随 $`l`$ 不增，因再平均不会增加凸函数的平均值。特别地

```math
 ZK\ge\sum_{l=1}^N\binom Nl c^l J_l .
```

令

```math
 M=\max_{\substack{u_1,\ldots,u_m\ge0\\\sum u_i=m}}
       \frac1m\sum_i F(u_i).
```

这个量非负，因为 $`F(1)=0`$。一格问题的最优节省就是 $`srM`$，且由[一格篇 §2–3](Jump.md)，它等于 (2) 右端。用 (3) 令每个非空 $`I`$ 都取相同的 $`f_I=f`$，即能达到 $`srM`$。余下问题是：不同空位集各自选用不同的密度，会不会更好？

## 3. 一条坐标线上的不等式

下面证明存在 $`r_0>0`$，使 $`0<r\le r_0,\ 0\le\theta\le Tr`$ 时，对以上任意可行的密度族都有

```math
 \boxed{\qquad
 \mathbb E F(f)\le M+C_{m,T}[J_1+\lambda J_2+\lambda^2 J_3+\lambda K],
 \qquad \lambda=\mathbb E_\mu |I|=\frac{N(1-p)}a .
 \qquad} \tag{6}
```

若 $`N=2`$，约定 $`J_3=0`$。最重要的是常数不依赖块长。证明中 $`C`$ 表示只依赖 $`m,T`$ 的常数，允许改变。

先有两个初等估计。取 $`Tr_0<1/2`$，则

```math
 F(u)\le 2T\phi(u)-\psi(r+au),\qquad
 F'(u)=\frac a{sr}\left[\log(1+r(1/u-1))+\theta\log u\right].
```

第一式用 $`a\phi(u)+r\phi(1)-\phi(r+au)\ge r\psi(r+au)`$，即在均值处减去切线后，只保留来自 $`1`$ 的非负余量。第二式说明，在任意固定的正紧区间内，$`F'`$ 和 $`F''`$ 都一致有界。

取一个小的固定 $`\eta>0`$，令 $`b(u)`$ 为先将 $`u`$ 截到 $`[\eta,2m]`$ 再求 $`F'`$ 的值。对任意一条含 $`m`$ 个数的线，用横线表示算术平均，设 $`v=\overline u`$。适当选小 $`\eta,r_0`$ 后，有固定 $`\kappa>0`$ 使

```math
 \begin{aligned}
 \overline{F(u)}\le{}&
 M+(v-1)\overline{b(u)}-\kappa\operatorname{Var}(b(u))\\
 &+C\psi(v)+C\overline{u\log u\,\mathbf1_{\{u>2m\}}}.
 \end{aligned} \tag{7}
```

**验证。** 先看 $`v`$ 充分接近一。每项都在 $`[0,2m]`$ 内，若有一项小于 $`\eta`$，由第一估计中 $`\psi(r+au)`$ 在零附近趋于无穷，可以先取 $`\eta`$ 小、$`r_0\le\eta`$，使整条线的 $`\overline{F(u)}\le-1`$。固定截断后 $`b`$ 一致有界，只需缩小 $`|v-1|`$ 的允许范围及 $`\kappa`$ 即得 (7)。

若每项都至少为 $`\eta`$，将各项改为

```math
 \widetilde u=u+1-v+\epsilon\big(b(u)-\overline{b(u)}\big)
```

使其均值成为一。固定充分小的 $`\epsilon>0`$ 和 $`|v-1|`$ 的上界，保证所有新数在 $`[\eta/2,3m]`$ 内。由 $`M\ge\overline{F(\widetilde u)}`$ 及 Taylor 下界，

```math
 M\ge\overline{F(u)}+(1-v)\overline{b(u)}
     +\epsilon\operatorname{Var}(b(u))
     -C\big[(v-1)^2+\epsilon^2\operatorname{Var}(b(u))\big].
```

这给出 (7)，因为 $`\psi(v)`$ 在一附近控制 $`(v-1)^2`$。最后，若 $`v`$ 离开上述邻域，$`\psi(v)`$ 控制 $`1+v`$，再用 $`F\le2T\phi`$ 和 $`b`$ 有界即可。

保留负的方差项，是为了抵扣下一节线均值偏离一时产生的线性项。若先把它丢掉，只能得到带有加法误差的近似门槛。

## 4. 从线到块：逐个消去线性项

记 $`b=b(f)`$，

```math
 V_i=\mathbb E(b-P_i b)^2,\qquad \overline V=N^{-1}\sum_i V_i .
```

在各坐标的所有线上应用 (7)，再按坐标平均。先处理大值尾部。对 $`l=1,2`$ 有

```math
 \mathbb E[f\,\mathbf1_{\{f>2m^l\}}]\le C J_l.
```

事实上，对任一大小为 $`l`$ 的 $`I`$，若 $`f(x)>2m^l`$，必有 $`P_I f(x)>2`$。故可将事件放宽为 $`P_I f>2`$，此时先将 $`f`$ 换为 $`P_I f`$，再用 $`\psi(v)\ge c_0 v`$（$`v>2`$，$`c_0>0`$ 固定）。

但 $`f\log f`$ 比 $`f`$ 还多了一个对数。为控制它，给定 $`f(x)>0`$，令 $`\nu_x(I)=\mu_I f_I(x)/f(x)`$。这正是已知未全亮且输出为 $`x`$ 时空位集的条件律，且 $`\mathbb E[f D(\nu_x\Vert\mu)]=K`$。由 $`f_I\le m^{|I|}`$，

```math
 \log f(x)=\mathbb E_{\nu_x}\log f_I(x)-D(\nu_x\Vert\mu)
 \le\log m\,[D(\nu_x\Vert\mu)+\log\mathbb E_\mu e^{|I|}].
```

末步对 $`\mu`$ 乘 $`e^{|I|}`$ 再归一，用相对熵非负。二项式公式给出
$`\log\mathbb E_\mu e^{|I|}\le (e-1)N(1-p)-\log a\le C\lambda`$，因为 $`a\ge1/2,\ \lambda\ge1`$。在 $`2m<f\le 2m^2`$ 只需用有界对数，在 $`f>2m^2`$ 才用此估计，因此

```math
 \mathbb E[f\log f\,\mathbf1_{\{f>2m\}}]\le C(J_1+\lambda J_2+K).
```

还需控制

```math
 \frac1N\sum_i\mathbb E[(P_i b)(P_i f-1)] .
```

独立抽取一条均匀随机的坐标次序及一个与 $`\mu`$ 下的 $`|I|`$ 同律的空位数 $`L`$。记开头 $`l`$ 个坐标的集合为 $`I_l`$，写 $`b_l=P_{I_l}b,\ g_l=P_{I_l} f`$。上述量就是对次序平均的 $`\mathbb E[b_1(g_1-1)]`$。由于逐层都是条件平均，

```math
 \mathbb E[b_1(g_1-1)]
 =\sum_{l=1}^{L-1}\mathbb E[(b_l-b_{l+1})(g_l-1)]
   +\mathbb E[b_L(g_L-1)]. \tag{8}
```

若新添坐标为 $`i`$，则 $`\mathbb E(b_l-b_{l+1})^2\le V_i`$，因为 $`b_l-b_{l+1}=P_{I_l}(b-P_i b)`$。

对任意均值一的非负 $`g`$ 和一致有界的 $`H`$，

```math
 |\mathbb E[H(g-1)]|\le C\left[
   (\mathbb E H^2)^{1/2}(\mathbb E\psi(g))^{1/2}+\mathbb E\psi(g)\right].
```

只须在 $`g\le2`$ 上用平方控制及 Cauchy 不等式，在其余处用 $`\psi(g)\ge c_0 g`$。代入 (8) 的求和部分，对坐标次序与 $`L`$ 平均，得到上界

```math
 C\sum_{l=1}^{N-1}\Pr(L>l)
       \big[\sqrt{\overline V J_l}+J_l\big]
 \le\frac\kappa2\overline V+C(J_1+\lambda^2J_3).
```

最后一步把 $`l=1,2`$ 用 $`J_1`$ 控制，把 $`l\ge3`$ 用 $`J_3`$ 控制，并用 $`\sum_{l\ge1}\Pr(L>l)\le\lambda`$。

**为什么停在随机的空位数？** 因为 $`I_L`$ 恰按 $`\mu`$ 分布。用 $`P_I f_I=1`$ 与 $`\sum_I\mu_I f_I=f`$ 两次消去，(8) 末项的平均恰等于

```math
 \sum_I\mu_I\mathbb E[(P_I b)(P_I f-1)]
 =\sum_I\mu_I\mathbb E[(P_I b-b)(f-f_I)] . \tag{9}
```

置 $`H_I=P_I b-b`$，$`K_I=D(f_I U\Vert f U)`$。用
$`\mathbb E(\sqrt{f_I}-\sqrt f)^2\le K_I`$，将密度差拆成平方根的和与差，得到

```math
 |\mathbb E[H_I(f-f_I)]|
 \le C\left[\sqrt{K_I\,\mathbb E(f H_I^2)}+K_I\right].
```

这里用了 $`|H_I|`$ 一致有界，平方根估计由 $`-\log x\ge2(1-\sqrt x)`$ 得到。又

```math
 \mathbb E(f H_I^2)\le 2m\,\mathbb E H_I^2+C J_1,\qquad
 \mathbb E H_I^2\le\sum_{i\in I} V_i .
```

第一式用本节开头的尾界，第二式用沿 $`I`$ 逐位平均的正交差平方和。故 (9) 的绝对值至多为

```math
 C[\sqrt{K(\lambda\overline V+J_1)}+K]
 \le\frac\kappa2\overline V+C(\lambda K+J_1).
```

两次用掉的 $`\kappa\overline V/2`$ 正好由 (7) 的负项抵消。连同尾部和 $`C\psi(v)`$ 即得 (6)。

## 5. 付出这些偏差的代价，及全部等号

置 $`H=Nc`$，则 $`\lambda\le2H`$。由 (5)，

```math
 J_l\le(l/H)^l ZK\quad(1\le l\le\min(3,N)),\qquad
 Z\ge\binom N2c^2\ge H^2/4 .
```

这里用 $`\binom Nl\ge(N/l)^l`$。于是由 (4) 与 (6)，任一方案的节省至多为

```math
 sr\,[M+(C'_{m,T}/H-1)ZK] .
```

只须将 (1) 中的常数取得充分大，就使括号中 $`ZK`$ 的系数严格为负；且 $`r=(1+c)^{-N}\le1/(1+H)`$ 同时保证 $`r\le r_0`$。这就证明了 (2)。

若取等，必有 $`K=0`$，即每个非空 $`I`$ 都须满足 $`f_I=f`$。这时每条坐标线上的 $`f`$ 都均值为一，$`\mathbb E F(f)\le M`$ 可以直接在线上使用，每一条线都须是单位置的最优分布。

在跳变点，单位置最优线有两种：全部为一，或一个高值、其余 $`m-1`$ 个值相同且低于一。一条非均匀线没有值等于一，故与它有交点的其他线也都不能均匀。沿逐个改变坐标的路径传播，整张表只能全均匀或每条线都非均匀。后者的高值位置就组成 (3) 中的 $`E`$。跳变前后也由同一个单位置判据得到上文的全部等号。

## 6. 全亮概率接近一时，从仅缺一位的记录出发

这时 §5 中用来支付各项偏差的系数反而很小。改用另一条路：**先看恰有一个空位的所有分配，它们之间若有分歧，强凸性已经会收费。**

本节固定 $`c_1\le s/a\le c_2`$，令 $`a`$ 充分小，常数与 $`N`$ 无关。写

```math
 G(x)=\frac{\phi(r+a x)}{sa},\qquad
 W(x)=G(x)-\phi(x),\qquad
 M_0=\max_{\overline x=1,\ x_i\ge0}\overline{W(x)} ,
```

最后一个平均在 $`m`$ 项上作。把方案的节省除以 $`sa`$ 后，得到

```math
 \mathbb E G(f)-\sum_I\mu_I\mathbb E\phi(f_I). \tag{10}
```

要证它至多为 $`M_0`$。注意 $`G(1)=G'(1)=0`$，且
$`G''(x)=a/[s(r+a x)]`$ 在非负半轴有统一上界，在 $`[0,m]`$ 上还有统一正下界。

简记 $`u_i=f_{\{i\}}`$，$`u=N^{-1}\sum_i u_i`$。每个 $`u_i`$ 都在 $`[0,m]`$ 内且 $`P_i u_i=1`$。定义

```math
 V_0=\frac1N\sum_i\mathbb E(u_i-u)^2,\qquad
 L_0=M_0-\frac1N\sum_i\mathbb E W(u_i)\ge0 .
```

由 $`G`$ 在此区间的强凸性，

```math
 \mathbb E G(u)-\frac1N\sum_i\mathbb E\phi(u_i)
 \le M_0-L_0-c_0 V_0 \tag{11}
```

其中 $`c_0>0`$。

### 单线缺口同时控制小坐标与梯度

取充分小的固定 $`\eta>0`$，置 $`\widehat x=\max(x,\eta)`$，$`b(x)=G'(x)-\log\widehat x`$。有

```math
 \Pr_U\{u<\eta\}
 +\frac1N\sum_i\mathbb E\left[(b(u)-P_i b(u))^2\right]
 \le C(L_0+V_0). \tag{12}
```

先说明任一均值为一的 $`m`$ 项向量若有一项小于 $`2\eta`$，其平均 $`W`$ 离 $`M_0`$ 有一致正隙。否则由紧性，可取一列向量趋于含零项的最大点。参数 $`s/a`$ 也取收敛子列；在 $`a\to0`$ 时 $`G`$ 一致趋于 $`(x-1)^2/(2\lim(s/a))`$，在 $`a`$ 有正极限时照常连续。无论哪种极限，从某个正项挪微量到零项，$`-\phi`$ 在零处的正无穷右导数都使目标严格增加。矛盾。

在其余线上 $`b=W'`$。将各项沿 $`b-\overline b`$ 移动统一的小正步长，仍非负且均值不变。与 (7) 相同的 Taylor 估计表明，线内 $`b`$ 的方差至多是该线缺口的常数倍。含小坐标的线上用 $`b`$ 有界及刚证的正隙，也有同一结论。因此

```math
 \frac1N\sum_i\left[\Pr_U(u_i<2\eta)
    +\mathbb E\big(b(u_i)-P_i b(u_i)\big)^2\right]\le C L_0 .
```

用 $`b`$ 在 $`[0,m]`$ 上一致 Lipschitz，以及当 $`u<\eta\le u_i/2`$ 时 $`|u_i-u|\ge\eta`$，即得 (12)。

### 多空位带来的扰动为什么不能抵消 (11)？

下文 $`\sum'`$ 表示只对 $`|I|\ge2`$ 求和，$`l=|I|`$。关键是

```math
 \sum_I'\mu_I\,l m^l\le C_m a. \tag{13}
```

事实上，令 $`v=N(1-p)\le-\log r=O(a)`$。未条件化时的第 $`l`$ 项概率至多为 $`v^l/l!`$，从 $`l=2`$ 起乘 $`l m^l`$ 求和为 $`O_m(v^2)`$，再除以 $`a`$ 即可。这同时控制了大空位集上可能很高的密度。

写 $`D_I=f_I-u`$，
$`R=\sum'_I \mu_I m^{-l}\mathbb E D_I^2`$。由于单空位的条件平均恰为 $`u`$，有 $`f-u=\sum'_I\mu_I D_I`$。由 Cauchy 不等式及 (13)，

```math
 \mathbb E(f-u)^2\le C_m a R.
```

对 $`G(f)`$ 在 $`u`$ 处作 Taylor 上界。对 $`\phi(f_I)`$ 则在 $`\widehat u`$ 处用 $`\phi''(x)=1/x\ge m^{-l}`$（$`0<x\le m^l`$）得到下界。具体地，点态有

```math
 \phi(f_I)-\frac1N\sum_i\phi(u_i)
 \ge (\log\widehat u)D_I+\frac{D_I^2}{4m^l}
      -C\left[\frac1N\sum_i(u_i-u)^2+\mathbf1_{\{u<\eta\}}\right].
```

这是因为 $`\phi(v)`$ 相对其在 $`\widehat u`$ 处切线的余量至多为 $`(v-\widehat u)^2/\widehat u`$（用 $`\log x\le x-1`$），而 $`(f_I-\widehat u)^2\ge D_I^2/2-(u-\widehat u)^2`$。结合 (11)–(13)，(10) 至多为

```math
 M_0-L_0-c_0 V_0-\tfrac14 R+C a(R+L_0+V_0)
       +\sum_I'\mu_I\mathbb E[b(u)D_I]. \tag{14}
```

最后一项必须作**带符号**的处理。在每个 $`I`$ 中均匀选 $`i\in I`$，以下求和包含这次平均。由 $`P_I u_i=P_I f_I=1`$，以及给定 $`l`$ 后选出的 $`i`$ 在全部坐标上均匀，有

```math
 \sum_I'\mu_I\mathbb E[b(u)D_I]
 =\sum_I'\mu_I\mathbb E[(b(u)-P_I b(u))(f_I-u_i)] .
```

右边的第二因子拆成 $`D_I`$ 和 $`u-u_i`$。以 $`m^l`$ 和 $`m^{-l}`$ 作权，前者用平方不等式，后者同样处理，得到右侧绝对值至多

```math
 \tfrac18 R+C a V_0+C\sum_I'\mu_I m^l\mathbb E(b(u)-P_I b(u))^2
 \le \tfrac18 R+C a(L_0+V_0).
```

末步用沿 $`I`$ 的正交差平方和界、(12) 及 (13)。代回 (14)，只要 $`a`$ 充分小，(10) 即不超过 $`M_0`$，且取等必有 $`L_0=V_0=R=0`$。这使每份 $`f_I`$（$`I\ne\varnothing`$）都等于同一个 $`u`$，且 $`u`$ 在每条坐标线上都达到单位置最优。反向仍由 (3) 达到，全部等号结构也由 §5 的连通性论证给出。

**结论的范围。** 固定 $`m,p`$ 时，(1) 对所有充分大的 $`N`$ 成立。更一般地，对固定 $`m`$，只要全亮概率充分靠近零或一，都能确定首次切换，邻域不依赖 $`N`$。这里没有断言中间的全亮概率也一定具有同一门槛。

若让字母表一起增长，[双校验篇](DoubleParity.md)给出了不同的最早切换机制和全局两项渐近式。
