# 临界价格的精确曲线：只需各紧标号的条件均值相同

[单次价格](Soft.md) · [规模换挡](Scale.md) · [一般正态公式](Gaussian.md) · [部分记录的公共补全](Completion.md)

把一份名单任务独立重复 $`N`$ 次，整批输出可以联合设计。如果已知记录后的随机性只按 $`\tau/\sqrt N`$ 收费，最低费用比纯互信息多多少？在下面的均衡条件下，答案由**一个正态分布和一条切线**给出。各标号下的条件方差不必相同。

## 1. 模型与结论

记录 $`C`$ 取有限多值，概率 $`w_c>0`$；每条记录有非空的有限标号名单 $`A_c`$。去掉从未允许的标号。对独立同分布的记录串 $`\mathbf C`$，输出串 $`\mathbf X`$ 须逐位置合法，但每个位置都可以依赖整串。用自然对数，记

```math
P_N(\theta)=\min\{I(\mathbf C;\mathbf X)+\theta H(\mathbf X\mid\mathbf C)\},
\qquad 0\le\theta\le1 .
```

先作一次单标号优化。取任一最优标号律 $`q`$，令

```math
 F=\min_q\sum_c w_c[-\log q(A_c)],\qquad
 s_c=q(A_c),\qquad \ell_c=-\log s_c .
```

因为 $`-\log`$ 严格凸，所有最优律给出同一个 $`s_c`$ 向量。定义

```math
 z_x=\sum_{c:x\in A_c}\frac{w_c}{s_c},\qquad
 T_x(c)=\frac{w_c\mathbf1_{\{x\in A_c\}}}{s_c z_x}.
```

从 $`q`$ 向标号 $`x`$ 上的点质量移动，单侧导数为 $`1-z_x`$，故 $`0<z_x\le1`$。称 $`z_x=1`$ 的标号为**紧标号**。由 $`\sum_x q_xz_x=1`$，$`q`$ 只用紧标号，且 $`\sum_xq_x T_x=w`$。

假定

```math
 \boxed{\quad \mathbb E_{T_x}\ell_C=F\quad\text{对每个紧标号 }x,\qquad
 V=\operatorname{Var}_w(\ell_C)>0.\quad} \tag{1}
```

这里包括可能没有被所选 $`q`$ 使用的紧标号。由全方差公式，每个最优 $`q`$ 都满足 $`\sum_x q_x\operatorname{Var}_{T_x}(\ell_C)=V`$，故这也是[重复篇](Product.md)中的 $`V`$。例如部分记录补全中，每处以概率 $`0<p<1`$ 给出均匀的 $`r`$ 元标号（$`r\ge2`$），否则留白。此时 $`q`$ 均匀；在每个 $`T_x`$ 下，$`\ell_C`$ 以概率 $`p`$ 为 $`\log r`$，否则为零，所以 $`F=p\log r,\ V=p(1-p)(\log r)^2`$。

**临界定理。** 若 $`\theta_N\sqrt N\to\tau\in(0,\infty)`$，则

```math
 \boxed{\quad P_N(\theta_N)-NF\longrightarrow
 \mathcal D_V(\tau)=\mathbb E[-\log h(G)],\qquad G\sim\mathcal N(0,V).\quad} \tag{2}
```

以 $`\varphi_V,\Phi_V`$ 表示该正态律的密度与分布函数。取唯一实根 $`a`$ 使 $`\varphi_V(a)/\Phi_V(a)=\tau`$，则

```math
 h(u)=
 \begin{cases}
 \Phi_V(a)e^{\tau(u-a)},&u\le a,\\
 \varphi_V(u)/\tau,&u\ge a .
 \end{cases} \tag{3}
```

这个答案还等于下列变分问题的最小值，约定 $`-\log 0=+\infty`$：

```math
 \min_{\nu}\ \mathbb E[-\log h_\nu(G)],\qquad
 h_\nu(u)=\int_{[u,\infty)}e^{-\tau(b-u)}\,\nu(db),
 \tag{4}
```

其中 $`\nu`$ 遍历实轴上的概率律。**唯一最优律**为

```math
 \boxed{\quad \nu_*(db)=
 \left(1+\frac b{\tau V}\right)\varphi_V(b)\mathbf1_{\{b\ge a\}}\,db.\quad} \tag{5}
```

这里 $`b`$ 的实际含义是：预先备下约 $`\exp(NF+b\sqrt N)`$ 个候选整词。只有记录的总价格不超过这笔预算时，才指望该组候选稳定地命中名单。

## 2. 一条切线同时给出最优律和下界证书

函数 $`\log\Phi_V`$ 的导数为 $`\varphi_V/\Phi_V`$，从正无穷严格降到零。事实上

```math
 u\Phi_V(u)+V\varphi_V(u)=\int_{-\infty}^u(u-x)\varphi_V(x)\,dx>0,
```

代入导数的求导式即得。特别地 $`a>-\tau V`$，故 (5) 的密度非负；积分为 $`1-\Phi_V(a)+\varphi_V(a)/\tau=1`$。将密度写成 $`\varphi_V-\varphi_V'/\tau`$ 后积分，恰有 $`h_{\nu_*}=h`$。

对任意预算点 $`b`$，直接积分给出

```math
 \mathbb E\!\left[\frac{\mathbf1_{\{G\le b\}}e^{-\tau(b-G)}}{h(G)}\right]
 =
 \begin{cases}
 \Phi_V(b)e^{\tau(a-b)}/\Phi_V(a),&b<a,\\
 1,&b\ge a .
 \end{cases} \tag{6}
```

第一行严格小于一，因为 $`\log\Phi_V`$ 在 $`a`$ 处的切线严格高于它在其他点的值。对 $`\nu`$ 平均，得 $`\mathbb E[h_\nu(G)/h(G)]\le1`$。由

```math
 -\log y\ \ge\ -\log h(u)+1-y/h(u)
 \tag{7}
```

即知 (4) 在 $`\nu_*`$ 处取最小。取等要求 $`h_\nu=h`$ 几乎处处；而 $`e^{-\tau u}h_\nu(u)`$ 是测度 $`e^{-\tau b}\nu(db)`$ 的左连续尾函数，故相等必处处成立，唯一确定 $`\nu`$。

下面直接把 (6) 用于任意有限先验，无须先假设最优先验的预算点有极限分布。

## 3. 任意联合方案都不能比曲线更便宜

简写 $`\theta=\theta_N,\ \varepsilon=1-\theta,\ \beta=1/\varepsilon`$，只看充分大的 $`N`$，有
$`\tau_N=(\beta-1)\sqrt N\to\tau`$。对输出整词的任意概率律 $`p`$，令

```math
 Q_p(\mathbf c)=-\frac1\beta\log\sum_{y\in A_{\mathbf c}}p_y^\beta,\qquad
 A_{\mathbf c}=\prod_{i=1}^N A_{c_i}.
```

则 $`P_N(\theta)=\min_p\mathbb E Q_p`$。这是因为目标等于 $`H(\mathbf X)-\varepsilon H(\mathbf X\mid\mathbf C)`$；将第一项写成最小交叉熵，固定 $`p`$ 后每条记录的最优条件律与合法位置上的 $`p_y^\beta`$ 成比例。特别有 $`P_1(0)=F`$。

记

```math
 L=\sum_i\ell_{C_i},\quad U=(L-NF)/\sqrt N,\quad
 b_y=\frac{-\log p_y-NF}{\sqrt N},\quad
 A_y=-\sum_i\log z_{y_i},\quad Q_y^{\,0}=\bigotimes_i T_{y_i}.
```

以下略掉 $`p_y=0`$ 的项。把 $`L`$ 从每条记录的价格里扣掉，得

```math
 Q_p-L=-\varepsilon\log S,\qquad
 S=\sum_{y\in A_{\mathbf C}}p_y e^L e^{-\tau_N(b_y-U)} .
 \tag{8}
```

在原记录律下，乘以 $`\mathbf1_{\{y\in A_{\mathbf C}\}}e^L`$，所得测度正是 $`e^{-A_y}Q_y^{\,0}`$。因而

```math
 W=e^L p(A_{\mathbf C}),\qquad
 \mathbb EW=\sum_y p_y e^{-A_y}\le1 .
```

由范数比较 $`Q_p-L\ge-\log W`$，所以无论事件 $`B`$ 怎样选，若其概率为 $`v`$，都有

```math
 \mathbb E[\mathbf1_B(Q_p-L)]\ge v\log v . \tag{9}
```

这来自条件 Jensen 不等式；$`v=0`$ 按零计。取 $`\theta=0`$ 及先验 $`q^{\otimes N}`$ 时 $`W=1`$，故 $`P_N(0)=NF`$。

**截去极少数记录。** 固定 $`R>0`$，保留事件 $`E_N`$：

```math
 |U|\le R,\quad
 \left|\frac1N\sum_i(\ell_{C_i}-F)^2-V\right|\le N^{-1/4},\quad
 U\le b_y+N^{-1/4}\ \text{对所有合法且 }p_y>0\text{ 的 }y .
```

中间条件由有界独立和的方差估计以概率趋于一成立。末项若失败，必有 $`W>e^{N^{1/4}}`$，故失败概率至多 $`e^{-N^{1/4}}`$。由中心极限定理 $`U\Rightarrow G`$，所以 $`\Pr(E_N^c)\to\Pr(|G|>R)`$。

**每个预算点都受同一证书控制。** 我们要证

```math
 \mathbb E[\mathbf1_{E_N} S/h(U)]\le1+o(1), \tag{10}
```

余项对任意先验一致。将 (8) 逐项换成 $`Q_y^{\,0}`$ 下的积分，每项在去掉因子 $`p_y`$ 后为

```math
 e^{-A_y}\mathbb E_{Q_y^{\,0}}\!
 \left[\mathbf1_{E_N}\frac{e^{-\tau_N(b_y-U)}}{h(U)}\right].
```

在该乘积律下 $`y`$ 必合法。保留区间内 $`1/h`$ 有界，指数因子至多 $`e^{\tau_N N^{-1/4}}`$。故 $`A_y>N^{1/4}`$ 的项一致趋零。否则，由标号集有限，非紧标号至多出现 $`O(N^{1/4})`$ 次。由 (1) 得

```math
 \mathbb E_{Q_y^{\,0}} U=O(N^{-1/4}),\qquad
 \operatorname{Var}_{Q_y^{\,0}} U
 =v_y+O(N^{-3/4}),\quad
 v_y=\frac1N\sum_i\mathbb E_{T_{y_i}}(\ell_C-F)^2 .
```

若 $`|v_y-V|>2N^{-1/4}`$，那么 $`Q_y^{\,0}(E_N)=O(N^{-1/2})`$，仍可丢掉。其余整词上，均值趋零、方差趋于 $`V>0`$，各项独立有界，故沿任意一列这样的整词，在 $`Q_y^{\,0}`$ 下也有 $`U\Rightarrow G`$。这正是保留经验二阶矩的用处：不用每个标号都给出相同的条件方差。

再取子列使 $`b_y`$ 在扩充实轴上收敛。若极限为正无穷，紧区间上的指数因子趋零；若为负无穷，保留事件最终为空。若趋于有限 $`b`$，只保留 $`|U|\le R,\ U\le b_y+N^{-1/4}`$ 两项限制，积分的上极限至多为 (6) 的左端，因为高斯律在截点无原子。因此每项均不超过 $`1+o(1)`$，且由子列论证知该估计一致。按 $`p_y`$ 平均即得 (10)。

由 (7)–(10)，记 $`v_R=\Pr(|G|>R)`$，得到

```math
 \liminf_N [P_N(\theta_N)-NF]\ge
 \mathbb E[\mathbf1_{\{|G|\le R\}}(-\log h(G)+1)]-1+v_R\log v_R.
```

令 $`R\to\infty`$ 即得所需下界。

## 4. 如何用有限份预算达到上界

我们先准备一份备用先验 $`p_0`$。给定事件 $`B`$，设 $`\Pr(B)=v`$，让生成 $`p_0`$ 的随机数与整对 $`(\mathbf C,\mathbf1_B)`$ 独立。则

```math
 \mathbb E[\mathbf1_B(Q_{p_0}-L)]
 \le v[C_0+2\log(1+C_0/v)] . \tag{11}
```

右端在 $`v=0`$ 处取零。常数 $`C_0`$ 只依赖系统和 $`\theta_N\sqrt N`$ 的上界。为使本篇独立，下述是[分箱引理](Scale.md)在此尺度的证明。

令 $`j=\lfloor U\rfloor`$，取该箱的价格上端 $`B_j=NF+(j+1)\sqrt N`$。在可能的箱号上，分配与 $`(1+|j|)^{-2}`$ 成比例的权 $`\rho_j`$。独立按 $`q^{\otimes N}`$ 抽一列整词。在抽取名次 $`1,2,\ldots`$ 上，给每个箱放一份成功率为 $`(1+e^{B_j})^{-1}`$ 的几何律，按 $`\rho_j`$ 混合，将同一整词的质量合并即得 $`p_0`$。它几乎必然命中全部有限名单。

固定记录后，每次命中概率为 $`e^{-L}`$。取前 $`m=\lceil e^{B_j-L}\rceil`$ 次命中，第 $`m`$ 次命中名次的期望不超过 $`2e^{B_j}`$。第 $`i`$ 个名次的箱内几何质量的负对数至多 $`B_j+\log 2+i e^{-B_j}`$。相同整词合并只会增大幂次范数；对这 $`m`$ 项用算术几何平均，负对数范数至多为负对数的平均减去 $`\varepsilon\log m`$。故给定记录后，平均价格不超过

```math
 L+\theta\sqrt N-\log\rho_j+\log2+2 .
```

由 $`\mathbb E|j|\le1+\sqrt V`$，在事件 $`B`$ 内再用对数凹性即得 (11)。

**有限混合。** 固定 $`R>0`$ 和步长 $`\eta>0`$。将 (5) 中的预算点 $`b`$ 截顶于 $`R`$，再向上取整到 $`\eta`$ 的网格并多加一步，得到有限个预算点 $`b_i`$ 和质量 $`\lambda_i>0`$。对每个 $`|u|\le R`$，原来 $`b\ge u`$ 的点都被送到某个 $`b_i\ge u+\eta`$，且 $`b_i\le b+2\eta`$。故

```math
 \sum_{i:b_i\ge u+\eta}\lambda_i e^{-\tau(b_i-u)}
 \ge e^{-2\tau\eta}h(u). \tag{12}
```

这样不仅避开了等号处的跳跃，还给每组命中数留下了统一余量。

第 $`i`$ 组独立按 $`q^{\otimes N}`$ 抽取 $`m_i=\lceil e^{NF+b_i\sqrt N}\rceil`$ 个整词，每次给质量 $`\lambda_i/m_i`$，重复整词合并，得到先验 $`p`$。因 $`V>0`$ 且 $`\ell\ge0`$，有 $`F>0`$。给定 $`|U|\le R`$ 的记录，第 $`i`$ 组的命中数 $`K_i`$ 均值为 $`m_i e^{-L}`$，若 $`b_i\ge U+\eta`$，均值至少 $`e^{\eta\sqrt N}`$。由二项方差界，除概率一致趋零的失手事件外，这些组都满足 $`K_i\ge(1-o(1))m_i e^{-L}`$。在未失手时，

```math
 \begin{aligned}
 S&\ge\sum_{i:b_i\ge U+\eta} K_i(\lambda_i e^L/m_i)^\beta\\
  &\ge(1-o(1))\sum_{i:b_i\ge U+\eta}
    \lambda_i^\beta e^{-(\beta-1)(\log m_i-L)}
   \ge(1-o(1))e^{-2\tau\eta}h(U).
 \end{aligned}
```

末步用 (12)、组数固定、$`\beta\to1`$ 及 $`\tau_N\to\tau`$。这一步只给出上界所需的方向：重复整词合并后的贡献可能更大。

最后用 $`(1-\xi)p+\xi p_0`$，其中 $`0<\xi<1`$ 固定，备用先验独立抽取。在成功事件上额外加价至多 $`-\log(1-\xi)`$；在区间外或失手时，用 (11) 再加每次 $`-\log\xi`$。对记录及抽取随机数取平均，便是某份确定先验所能达到的上界。先让 $`N\to\infty`$，再令 $`R\to\infty`$，后两类事件的费用上界趋零，故

```math
 \limsup_N[P_N(\theta_N)-NF]
 \le\mathbb E[-\log h(G)]+2\tau\eta-\log(1-\xi).
```

最后令 $`\eta,\xi\downarrow0`$，上界与下界相同。

**与向量公式核对。** 上面的证明不依赖[一般正态公式](Gaussian.md)。反过来，按该篇记号，条件 (1) 使 $`\ell`$ 在锥 $`\mathcal K`$ 上恒为零，且 $`\ell^\top S_q\ell=V`$。将每个正态核投影到 $`\ell`$，相对于 $`\mathcal N(0,V)`$ 的密度恰是 (4) 中单个 $`b`$ 的核。相对熵在投影下不增，故向量问题不可能更便宜。固定最优 $`q`$，取独立的位移 $`\mathcal N(0,B_q)`$ 和预算点 $`\nu_*`$，混合后的密度相对于原记录正态律就是 $`h\circ\ell`$，从而反向也取等。

## 5. 曲线两端

记 $`\varphi,\Phi`$ 为标准正态密度和分布函数，令

```math
 v=\tau\sqrt V,\qquad z=a/\sqrt V,\qquad P=\Phi(z),\qquad
 \varphi(z)=vP .
```

将 (3) 分段积分给出不含积分的答案

```math
 \boxed{\quad
 \mathcal D_V(\tau)=-\log P+v[zP+\varphi(z)]
       +\frac{z\varphi(z)+(1-z^2)(1-P)}2 .\quad} \tag{13}
```

因此除去尺度 $`\sqrt V`$，所有满足 (1) 的系统给出同一条曲线。

当 $`v\downarrow0`$ 时，$`z\to\infty`$，由 $`1-P\le\varphi(z)/z`$ 得

```math
 \mathcal D_V(\tau)\sim v\sqrt{2\log(1/v)} .
```

具体地，(13) 最后一项是标准正态 $`Z`$ 的 $`\tfrac12\mathbb E[(Z^2-z^2)\mathbf1_{\{Z\ge z\}}]`$，在 $`z>0`$ 时不超过 $`\mathbb E[Z(Z-z)\mathbf1_{\{Z\ge z\}}]=1-P`$。故总值为 $`vz+O(v/z)`$，而 $`z\sim\sqrt{2\log(1/v)}`$。

当 $`v\to\infty`$ 时有更精确的式子

```math
 \boxed{\quad
 \mathcal D_V(\tau)=\log(v\sqrt{2\pi e})
      +(1+o(1))\,\frac{e\,\varphi(v)}{v^5}.\quad} \tag{14}
```

为见此点，令 $`z=-u`$。用 $`\varphi_V(G)/\tau`$ 代替 (3) 的两段，平均负对数恰是首项。只在 $`Z\le -u`$ 的尾部需要纠正。条件在该事件上，$`D=-u-Z`$ 的前两矩分别是 $`v-u`$ 与 $`1-u(v-u)`$，而逐点修正为 $`(v-u)D-D^2/2`$。故总修正等于

```math
 P\left[(v-u)^2-\tfrac12\{1-u(v-u)\}\right].
```

对 $`\int_u^\infty\varphi(x)\,dx`$ 反复分部积分得
$`P/\varphi(u)=u^{-1}-u^{-3}+3u^{-5}-15u^{-7}+O(u^{-9})`$。
取倒数，$`v-u=u^{-1}-2u^{-3}+10u^{-5}+O(u^{-7})`$，故方括号为 $`u^{-4}+O(u^{-6})`$。又 $`P=\varphi(u)/v`$，$`v^2-u^2\to2`$，即得 (14)。

两端描述的是先取临界极限后得到的曲线，不把 (14) 的指数精度外推为有限 $`N`$ 的一致误差估计。
