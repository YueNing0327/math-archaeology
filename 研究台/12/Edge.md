# 在 $`\log k`$ 的两侧：左边看拉丁方，右边精确分成两层

[总论](README.md) · [预算与稳定性](Gap.md) · [二阶系数的解析解](Latin.md) · [左侧精确式](Left.md)

用自然对数，$`h_2(v)=-v\log v-(1-v)\log(1-v)`$，端点按连续值定义。$`X,Y,Z`$ 取值有限，$`Y,Z`$ 独立且熵都为 $`h`$，从 $`X`$ 与 $`Y,Z`$ 之一能确定另一个。记

```math
 \delta=H(X)-h,\qquad D(h)=\inf\delta,\qquad K=\log k.
```

固定正整数 $`k`$，令 $`\varepsilon\downarrow0`$。有两种不同的局部规律：

* **左边**（$`k\ge2`$）：

```math
 D(K-\varepsilon)=\varepsilon-2\Lambda_k\varepsilon^2+
 O_k(\varepsilon^{5/2}).
 \tag{1}
```

这里的系数已由[拉丁方定理](Latin.md)给出，完整左侧公式见[精确左邻域](Left.md)。其中 $`\Lambda_k`$ 是 $`[k]`$ 上所有拉丁方 $`L`$、三组实读数 $`x,y,z`$ 的

```math
 \left(\frac1{k^2}\sum_{i,j}x_i y_j z_{L(i,j)}\right)^2
```

的最大值，每组读数在均匀分布下均值为零、方差为一。事实上，充分靠近 $`K`$ 时左侧恰可限制为 $`k`$ 阶拉丁方，任何额外行列均严格吃亏。
* **右边**（包括 $`k=1`$）：令 $`0<\tau<1/2`$ 满足 $`h_2(\tau)=\varepsilon`$。对所有充分小的 $`\varepsilon>0`$，有**精确等式**

```math
 \boxed{D(K+\varepsilon)=h_2(2\tau(1-\tau))-\varepsilon.} \tag{2}
```

特别地，右侧为 $`\varepsilon-(2\log 2+o(1))\varepsilon/\log(1/\varepsilon)`$。不仅最优值可达，最优分布也必有两层结构，见 §6。

直观上，左边可在原来的 $`k`$ 行、$`k`$ 列内部轻微偏置；右边必须增加新行与新列。右边的难点在于排除比主尾层还稀薄的例外行，不能只对固定字母表作极限。

## 1. 把近优分布压成一个拉丁核心

[前篇](Gap.md)给出 $`\operatorname{dist}(h,\log\mathbb N_{>0})/24\le D(h)\le\operatorname{dist}(h,\log\mathbb N_{>0})`$ 及

```math
 \mathbb E\log\cosh\big((-\log p_Y(Y)-h)/2\big)\le\delta ,
```

$`Z`$ 也一样。下文只须考虑 $`\delta\le\varepsilon`$；两侧均有满足此界的显式候选。所有估计仅依赖 $`k`$，不依赖字母表大小。置 $`M=\log(1/\varepsilon)`$。

把 $`Y,Z`$ 的正概率值作为行列。每格 $`(i,j)`$ 的 $`X`$ 可能颜色与同行或同列其他格的可能颜色不交。按条件分布独立地为每格预抽一个颜色，得到确定性着色；每次抽取都保留可解码性。由熵的凹性，至少有一种确定性着色的 $`H(X)`$ 不增。故求下界只需证明每种确定性着色的下界。以下先处理满足相应竞争上界的确定性着色，其余自动出局；等号分类均在删去零概率值、允许重命名后讨论。

取充分小的固定 $`b=b_k>0`$，把 $`|-\log p_Y(i)-K|\le b`$ 的行叫核行，其余叫尾行。设尾指示量为 $`I`$，质量 $`t=\Pr(I=1)`$；列对应 $`J,u`$。在核外，$`1-\log p_Y(i)`$ 由上式的 $`\log\cosh`$ 乘固定常数控制；在核内，$`\log\cosh`$ 控制相应偏差的平方，每个核行有固定正的质量下界。因此核行恰有 $`k`$ 个，各质量 $`1/k+O(\sqrt\varepsilon)`$：核外总质量趋零，核内每个质量趋于 $`1/k`$。核列同理。记 $`H_Y^i=H(Y\mid I=i)`$，$`H_Z^j=H(Z\mid J=j)`$，零概率事件上的条件量乘其概率时按零计。由尾上的自信息界，

```math
 t\log(1/t)+tH_Y^1=O(\varepsilon),\qquad
 t,u=O(\varepsilon/M).
 \tag{3}
```

后式也用到先有 $`t,u=O(\varepsilon)`$。写 $`d_Y=K-H_Y^0=O(\varepsilon)`$，$`d_Z`$ 同理；这是均匀分布附近的二阶 Taylor 界。拆开行熵得

```math
 A_Y:=h_2(t)+t(H_Y^1-K)=h-K+(1-t)d_Y,
 \qquad A_Y\ge t(\log(1/t)-K).
 \tag{4}
```

记 $`H_{ij}=H(X\mid I=i,J=j)`$。核方阵中每色最多出现 $`k`$ 次。在均匀核输入下，若有颜色的格数 $`m`$ 严格介于 $`0`$ 与 $`k`$ 之间，则输出熵超出 $`K`$ 至少 $`k^{-2}\log(k/(k-1))`$：每色对超额的贡献是 $`(m/k^2)\log(k/m)`$。$`k=1`$ 无此情形。实际核输入趋于均匀，核颜色总数至多 $`k^2`$，故若有这种缺色，$`H(X)\ge(1-t)(1-u)H_{00}`$ 将与 $`H(X)\le K+2\varepsilon`$ 矛盾。因此核方阵是拉丁方，用满恰好 $`k`$ 种核色。两个单尾块均不能用任何核色。

## 2. 核心的二阶相互作用

写归一化核行、列分布为 $`(1+\alpha_i)/k,(1+\beta_j)/k`$，两向量均中心化。以均匀平均定义范数 $`\|\cdot\|_2`$。核输出在颜色 $`s`$ 上的概率为 $`(1+\gamma_s)/k`$，其中

```math
 \gamma_s=\frac1k\sum_{L(i,j)=s}\alpha_i\beta_j.
```

一次项因拉丁性质完全消失。令 $`d_X=K-H_{00}`$，则

```math
 d_Y=\tfrac12\|\alpha\|_2^2+O(\|\alpha\|_2^3),\quad
 d_Z=\tfrac12\|\beta\|_2^2+O(\|\beta\|_2^3),\quad
 d_X=\tfrac12\|\gamma\|_2^2+O(\|\gamma\|_2^3).
```

$`\gamma`$ 中心化，对它取单位读数的最大内积可知 $`\|\gamma\|_2^2\le\Lambda_k\|\alpha\|_2^2\|\beta\|_2^2`$。因而

```math
 d_X\ll_k d_Yd_Z,\qquad d_X\le2\Lambda_k d_Yd_Z+O_k(\varepsilon^{5/2}).
 \tag{5}
```

第一式对 $`k=1`$ 也成立，此时三个亏损全零。

## 3. 共用的尾块账目与左侧证明

设

```math
 c=(1-t)(1-u),\qquad s=t+u-2tu,\qquad v=tu,
 \qquad a_Y=t(H_{10}-H_Y^1),\quad f_Y=t(H_Y^1-K)_+.
```

列侧 $`a_Z,f_Z`$ 交换行列定义。下述条件熵不等式在正概率块上使用，零概率块只使用乘以块概率后的界。单尾块按一侧条件化后仍为另一侧的单射，故 $`H_{10}\ge\max(H_Y^1,K-d_Z)`$，$`H_{01}`$ 同理；双尾 $`H_{11}\ge\max(H_Y^1,H_Z^1)`$。特别地 $`a_Y,a_Z\ge0`$。写 $`\mathcal C=H(I,J\mid X)`$，这是颜色未能告知的块标签熵。由链式法则和 (4) 有精确账目

```math
 \begin{aligned}
 H(X)={}&K+A_Y+A_Z-cd_X+(1-u)a_Y+(1-t)a_Z\\
 &+v(K+H_{11}-H_Y^1-H_Z^1)-\mathcal C .
 \end{aligned} \tag{6}
```

第二行的双尾项不小于 $`-u f_Y-t f_Z`$。若先告知是否双尾，因核与单尾用色不交，只在单尾还可能混淆方向。所以

```math
 \mathcal C\le h_2(v)+s\log 2.
```

(3) 给出 $`h_2(v)+u f_Y+t f_Z=O(\varepsilon^2/M)`$。

在左边 $`H(X)\le K`$，由 (4) 有 $`d_Y\ge\varepsilon`$，$`d_Y-\varepsilon=A_Y+t d_Y\ll A_Y`$，列侧同理。为保住二次项，不能直接丢掉 $`A_Y+A_Z`$。注意

```math
 u f_Y+t f_Z\le u(A_Y+tK)+t(A_Z+uK),\qquad
 h_2(v)\le v[1+\log(1/t)+\log(1/u)].
```

按 (4)，$`t\ll A_Y/M,\ t\log(1/t)\ll A_Y`$，列侧同理，所以上面两项和 $`s\log2`$ 合计至多 $`(A_Y+A_Z)/2`$（充分小的 $`\varepsilon`$ 之下；零尾取极限）。由 (6) 得 $`H(X)\ge K-d_X+(A_Y+A_Z)/2`$。

**去尾可以严格变好。** 只保留核心拉丁方，将归一化行列偏差缩为 $`\rho\alpha,\sigma\beta`$，$`0<\rho,\sigma\le1`$，使熵亏损都恰为 $`\varepsilon`$。这是可行的：沿任意小中心化向量 $`b`$，偏差 $`x b`$ 对应的熵亏损在 $`0\le x\le1`$ 的导数为

```math
 k^{-1}\sum_i b_i\log(1+xb_i)\asymp x\|b\|_2^2 .
```

积分知 $`(1-\rho)d_Y\ll d_Y-\varepsilon\ll A_Y`$，列侧同理。新输出偏差恰为 $`\rho\sigma\gamma`$，由同一导数界和 (5)，输出熵亏损减少至多

```math
 O_k((1-\rho\sigma)d_Yd_Z)=O_k(\varepsilon(A_Y+A_Z)).
```

于是只要原来有尾，新的输出熵就严格较低。故小 $`\varepsilon`$ 时左侧恰可限制到无尾拉丁方，且最大输出亏损可达（固定阶、紧集）。令 $`d_Y=d_Z=\varepsilon`$ 代入 (5) 即得 (1) 的下界。

反向，取达到 $`\Lambda_k`$ 的拉丁方与读数 $`x,y,z`$，无尾，令 $`\alpha=\rho x,\ \beta=\sigma y`$。由均匀点处熵亏损的二阶展开，可分别选正的 $`\rho,\sigma=\sqrt{2\varepsilon}+O(\varepsilon)`$，使两侧熵恰为 $`K-\varepsilon`$。此时 $`\|\gamma\|_2^2=\Lambda_k\rho^2\sigma^2`$，由 (5) 前的 Taylor 式给出匹配上界。左侧得证。

## 4. 右边：精确的块混淆上界

取 $`Y,Z`$ 各自为均匀的 $`\mathbb Z/k\mathbb Z`$ 符号加独立的 $`\operatorname{Bernoulli}(\tau)`$ 层标志，四个分量全独立。令 $`X`$ 为两坐标分别模 $`k`$ 和模 2 相加。此时

```math
 H(X)=K+h_2(s_0),\qquad s_0=2\tau(1-\tau).
```

这是 (2) 的上界；$`h_2(s_0)\le2\varepsilon`$。以下只须考虑 $`H(X)\le K+h_2(s_0)`$ 的竞争者。由 $`\tau\sim\varepsilon/M`$，有 $`t,u=O(\tau)`$。

令 $`q=\Pr(I=J=1,\ X\text{ 不是核色})`$，并设

```math
 F(b,x)=(b+x)h_2\big(x/(b+x)\big),\qquad F(0,0)=0 .
```

先判双尾与否，再判单尾方向。判双尾时只看颜色是否核色，剩余熵不小于看完整颜色时的剩余熵，因此

```math
 \begin{aligned}
 \mathcal C&\le s\log2+F(c,v-q)+F(s,q)=g(t,u)+\Delta,\\
 g(t,u)&=s\log2+F(c,v),\quad
 \Delta=F(c,v-q)-F(c,v)+F(s,q).
 \end{aligned} \tag{7}
```

其中 $`g(\tau,\tau)=2\varepsilon-h_2(s_0)`$，正是两个独立同分布的层标志在只知道它们模 2 和后的剩余熵。由 $`F(c,\cdot)`$ 的凹性和 $`F(s,q)\le q\log(e(s+q)/q)`$，

```math
 \Delta\le q\log(Csv/q)\le C' sv .
 \tag{8}
```

这里用 $`F_x(c,v)=\log((c+v)/v)`$、$`c\to1`$ 和 $`q\le v\le s`$，$`q=0`$ 时右侧第一项定义为零。$`\Delta`$ 可以为负；仅有很少的双尾流向非核色时，它才可能给竞争者额外好处。

接下来保留所有可以抵扣这种好处的损失。令

```math
 j_Y=(\tau-t)_+,\qquad j_Z=(\tau-u)_+,\qquad
 B=d_Y+d_Z+a_Y+a_Z+j_Y+j_Z.
```

存在与竞争者无关的 $`b_0>0`$，使

```math
 H(X)-K-h_2(s_0)\ \ge\ b_0 B-\Delta. \tag{9}
```

**证明。** 先由 (4) 和 $`H_{10}\ge K-d_Z`$ 得

```math
 h_2(t)-\varepsilon\le d_Y+a_Y+t d_Z,\qquad
 (t-\tau)_+\le \frac{2}{M}(d_Y+a_Y+t d_Z).
```

第二式用 $`h_2'\ge M/2`$ 于 $`[\tau,O(\tau)]`$ 内。又由 $`h_2`$ 凹性，$`t\le\tau`$ 时有 $`h_2(t)\ge(t/\tau)\varepsilon`$，故

```math
 f_Y\le d_Y+(\varepsilon/\tau) j_Y. \tag{10}
```

列侧同理。直接求导得

```math
 \partial_t g=(1-2u)\left[\log2+\log\frac c{1-s}\right]+u\log(c/v).
```

在此范围内导数至少 $`(\log2)/2`$，而 $`t\ge\tau`$ 时至多一个固定常数，因为 $`u\log(1/u)+u\log(1/\tau)=o(1)`$。边界按连续性积分。因而

```math
 g(t,u)-g(\tau,\tau)
 \le O\!\left((d_Y+d_Z+a_Y+a_Z)/M\right)
 -\tfrac12(\log2)(j_Y+j_Z).
```

代入 (6)、(7)，两个 $`A`$ 项贡献 $`2\varepsilon+(1-t)d_Y+(1-u)d_Z`$。由 (5)，$`cd_X\ll\varepsilon(d_Y+d_Z)`$；由 (10)，$`u f_Y+t f_Z\ll\tau(d_Y+d_Z)+\varepsilon(j_Y+j_Z)`$。故可留下固定正比例的 $`B`$，证得 (9)。

(8)、(9) 已给出与候选上界至多 $`O(\tau^3)`$ 的差距。要证明精确性，还要排除微量双尾带来的额外混淆。

## 5. 每个尾层都被迫含有一个满色方阵

由 (8)、(9) 及竞争者假设，

```math
 0\le b_0B\le\Delta,\quad B=O(\tau^3),\quad
 t,u=\tau+O(\tau^3),\quad f_Y+f_Z=O(MB).
 \tag{11}
```

$`t,u`$ 的上偏差用 (9) 证明中的估计。又 $`t(K-H_Y^1)\le a_Y+t d_Z`$，所以 $`H_Y^1,H_{10}\to K`$，列侧同理。以下极限都对任意逼近 $`0`$ 的竞争者序列成立，不要求字母表有统一大小。

只看块 $`10`$，其中尾行与核列仍独立。设 $`P`$ 是该块颜色分布，给定尾行 $`i`$ 时的颜色分布记为 $`P_i`$。每个 $`P_i`$ 是核列分布在某 $`k`$ 色集上的重命名。块内两个互信息分别为

```math
 I(X;Y\mid 10)=H_{10}-(K-d_Z)\longrightarrow0,\qquad
 I(X;Z\mid 10)=H_{10}-H_Y^1\longrightarrow0 .
```

据第一个式子，$`\|P_i-P\|_{\rm TV}^2`$ 的尾行平均趋零。这里仅用相对熵至少为两倍总变差平方：合并为正差集合及其补，再对二元相对熵用二阶导数至少 4 即得。

故存在一行，其 $`k`$ 色集记为 $`S_Y`$，使 $`P`$ 趋近于该集合上的均匀分布。用色集不等于 $`S_Y`$ 的任何行都有至少 $`1/(2k)`$ 的条件质量落在集外，故这些例外行的条件总质量 $`\eta_Y\to0`$。由第二个互信息式，因核列各有固定正的概率下界，逐列的颜色分布也趋近于 $`S_Y`$ 上的均匀分布。固定任一列，$`S_Y`$ 中每色恰由一个尾行给出，且这些行在尾内各有概率 $`1/k+o(1)`$。它们不可能是例外行，故有 $`k`$ 个这样的主行。反过来每列至多容纳 $`k`$ 个用色集为 $`S_Y`$ 的行。因此这 $`k`$ 行在每列填满 $`S_Y`$，所有例外行在每列都完全避开 $`S_Y`$。

这个完全分离给出定量界：从颜色就能知道行是否例外，主行块内的熵至少是核列熵，故

```math
 H_{10}\ge h_2(\eta_Y)+(1-\eta_Y)(K-d_Z),\qquad
 t[h_2(\eta_Y)-K\eta_Y]\le a_Y+f_Y+t d_Z .
```

对块 $`01`$ 作同样论证，得到 $`k`$ 个主列与例外质量 $`\eta_Z`$。由 $`\eta_Y,\eta_Z\to0`$ 和 (11)，

```math
 \tau\,[h_2(\eta_Y)+h_2(\eta_Z)]\ll_k MB. \tag{12}
```

## 6. 最后一小块为何也不能获利

由 $`\Delta\ge0`$ 和 (8)，$`q\le Csv`$。每个主行、主列交点的无条件概率至少 $`v/(4k^2)`$。因 $`s\to0`$，这些交点不可能使用非核色。所以只有涉及例外行或例外列的双尾格，才可能贡献 $`q`$，即

```math
 q\le v(\eta_Y+\eta_Z).
```

再用 (8)，把其中的 $`s`$ 放宽为 1，将 $`C`$ 放大至至少 $`e`$。由 $`x\log(C/x)`$ 在 $`[0,1]`$ 递增及 $`\eta_Y+\eta_Z\to0`$，

```math
 \Delta\ll v[h_2(\eta_Y)+h_2(\eta_Z)]
 \ll_k \tau M B .
```

但 $`\tau M\to0`$，与 (11) 联立只能 $`B=0`$，继而 $`\Delta=0`$。故 (9) 与候选上界相等，(2) 得证。由 $`g(\tau,\tau)=s_0\log2+O(\tau^2\log(1/\tau))`$ 也立即得到文首的右侧渐近式。

**等号结构。** $`B=0`$ 强制两侧核均匀，$`t=u=\tau`$，例外质量为零。主行块中两个互信息均为零，所以尾行也恰在 $`k`$ 个符号上均匀；尾列同理。双尾全回核色。两单尾块都均匀使用 $`k`$ 种非核色，而且必须是同一个色集：否则颜色在单尾事件内透露方向，(7) 严格。于是恰有两层，四个 $`k\times k`$ 块分别为拉丁方，输出层按模 2 加法给出。反之这类着色都达到 (2)，无须四个拉丁方相同。

即使起初允许每格随机给色，最优时也不能真的随机。否则在 §1 的独立预抽中，有两种正概率着色只差一个正质量格的颜色，其输出分布不同。由熵严格凹性，混合熵严格高于各着色熵的平均，不能达到同一下界。
