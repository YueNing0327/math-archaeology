# 单价向零、名单变大：两种锐界如何接在一起？

[固定标号数](Window.md) · [固定单价](Frontier.md) · [全名次损失](Spread.md) · [构造](Precision.md)

让 $`n`$ 个标号对付越来越便宜的内部随机性。若先把单价降到零，[调和名单](Window.md)给出的最大节省约为 $`\log\log n-\gamma`$。若先允许任意多的标号，再让单价 $`\theta`$ 变小，[时钟边界](Frontier.md)则约为 $`\log(1/\theta)-\gamma`$。分界处能否干脆取两者较小值？

不能。相接处还有一笔常数量级的费用，而且它能反过来说明，**最难的名单有多长，连知道系统选中了哪个标号也几乎猜不出来**。

## 1. 一致换算式

记 $`L=\log n`$，$`I(t)=\int_0^1 e^{-t x}\,dx`$，

```math
 W_n(\theta)=\sup_{\#\text{标号}\le n}[M-P(\theta)] .
```

对 $`0<\theta\le1/2`$，$`n`$ 充分大，有绝对常数控制的误差

```math
 \boxed{\quad
 W_n(\theta)=\Lambda(1-\theta)+\log(1-n^{-\theta})
      +O\left(\frac{\theta}{n^\theta-1}\right).
 \quad} \tag{1}
```

所以，一直到 $`\theta=0`$，有

```math
 \boxed{\quad
 W_n(\theta)=\log L-\gamma+\log I(\theta L)
       +O\left(\theta^2+\frac1L\right).
 \quad} \tag{2}
```

这里取自然对数。锐边界的参数是 $`s=1-\theta`$，$`\Lambda(s)=\log\Gamma(1-s)-s\gamma`$。式 (2) 关心的是 $`n\to\infty,\ \theta\to0`$ 的任意联合极限。

特别地，若 $`\theta L\to1`$，两条旧近似的主值相同，但必须再加上 $`\log(1-e^{-1})`$。不是把两条曲线取交点就接好了。

**证明。** 由[首名界](Spread.md)，$`W_n\le\Lambda(s)+\log(1-n^{-\theta}+e^{-\Lambda(s)}n^{-\theta})`$。因 $`e^{-\Lambda(s)}=O(\theta)`$，这就是上界。

下界用[精度篇](Precision.md)的**同一个**构造，把其中的常数关于 $`\theta`$ 追到零。名单大小律的归一化常数恰为

```math
 Z_n=1-\frac{(s)_n}{s\,n!}
     =1-\prod_{j=2}^n(1-\theta/j)
     =1-n^{-\theta}(1+O(\theta)).
```

第一式由相邻两项 $`(s)_k/k!`$ 与 $`(s)_{k-1}/(k-1)!`$ 相减再求和得到。因 $`\theta/(n^\theta-1)\le1/L`$，这里 $`Z_n`$ 与 $`1-n^{-\theta}`$ 之比为 $`1+O(1/L)`$。

沿精度篇 §3，$`k a_k\le C\theta k^{s-1}`$，故 $`n b_1\le C\theta n^s/Z_n`$。另一方面 $`\ell_1\ge\log g(e^{-1/n})\ge\log(c\theta n^s)`$，这里及下文的 $`c,C`$ 为绝对正常数。对 $`2\le j<n`$，

```math
 n b_j\le C\theta n^s(j-1)^{-s}/Z_n,\qquad
 \log(n b_j)-\ell_j\le-\log Z_n+\log(j/(j-1)).
```

故[精度篇式 (3)](Precision.md)右端至多为
$`-\log Z_n+O(\theta n^{-\theta}/Z_n)`$，因为 $`\sum_{j\ge1} j^{-1-s}`$ 一致有界。这就证明 (1)。

用 $`\Gamma(\theta)=\Gamma(1+\theta)/\theta`$ 和 $`\Gamma'(1)=-\gamma`$，得
$`\Lambda(1-\theta)=-\log\theta-\gamma+O(\theta^2)`$。代入 (1) 即得 (2)。端点可由连续性取得，因为每个有限系统的单价变化率至多为 $`L`$，上确界同样如此。

## 2. 一个看得见的判据：名单长度和选中的标号近乎分离

接下来**不要求方案本身已是最优**。设每个 $`n`$ 给一套名单及一份合法随机方案 $`r_C`$，输出 $`X`$ 的边际为 $`p`$，$`d=H(X\mid C)`$。假定

```math
 M-[H(X)-s d]=W_n(\theta)-o(1).
 \tag{3}
```

先设 $`\theta L\to\tau\in[0,\infty)`$，记 $`\rho_\tau`$ 为 $`[0,1]`$ 上密度 $`e^{-\tau x}/I(\tau)`$ 的概率律。令

```math
 Y=\frac{-\log r_C(X)}L,\qquad
 Z=\frac{\log|A_C|}L .
```

则 $`\mathbb E|Y-Z|\to0`$，且对任一有界 Lipschitz 函数 $`f`$，有

```math
 \boxed{\quad
 \sum_x p_x\left|\mathbb E[f(Z)\mid X=x]-\int f\,d\rho_\tau\right|
       \longrightarrow0 .
 \quad} \tag{4}
```

因此也能将 $`Z`$ 换成 $`Y`$。这是一种**按输出分组后的弱收敛**。既不说各个极小概率标号都单独收敛，也不说离散名单长度与连续律的总变差会变小。

还必有

```math
 H(p)/L\to1,\quad I(C;X)-F\to0,\quad
 \frac dL\to m_\tau,\quad \frac F L\to1-m_\tau,
 \qquad m_\tau=\int x\,d\rho_\tau(x).
 \tag{5}
```

其中 $`F`$ 仍为原系统的最低互信息。

### 第一步：不必假定 $`p`$ 已经最优

先证 $`0<\tau<\infty`$。把 $`p`$ 代回[价格变分式](Soft.md)，令 $`\widetilde P_p`$ 为试价，$`\widetilde r_c`$ 为名单内按 $`p_x^{1/s}`$ 归一化的律。由逐记录的对数分账，

```math
 H(X)-s d-\widetilde P_p
   =s\,\mathbb E D(r_C\Vert\widetilde r_C)=o(1)
 \tag{6}
```

因为 $`H(X)-s d\ge\widetilde P_p\ge P(\theta)`$。故原联合律和试价方案的联合律在总变差下趋近。

用独立的单位指数钟 $`E_i`$ 实现试价方案，在名单上取 $`E_i/p_i^{1/s}`$ 最小的标号 $`\widetilde X`$，忽略零质量。记 $`R`$ 为 $`(E,\widetilde X)`$ 的律，以 $`Q_s`$ 表示将 $`P_E\otimes p`$ 乘 $`E_x^{-s}/\Gamma(1-s)`$ 的律。两者的标号边际未必相等，但仍有

```math
 \Lambda(s)-M+\widetilde P_p
  =H(\widetilde X\mid E)-M+D(R\Vert Q_s).
 \tag{7}
```

因为试价中用的是关于 $`p`$ 的交叉熵，展开相对熵正好抵消这项。第一项非负。

令 $`B`$ 为所选标号恰是**所有标号中**第一个到达的事件。设 $`a=R(B)`$、$`b=Q_s(B)`$。有

```math
 b=\left(\sum_i p_i^{1/s}\right)^s\ge n^{-\theta}.
```

在 $`B`$ 上，最早时刻乘总速率，在 $`R`$ 下是单位指数，在 $`Q_s`$ 下是形状 $`\theta`$、速率 1 的 Gamma 律：原时刻独立于最早者，而倾斜在首名处正好是最早时刻的 $`-s`$ 次幂乘常数。

于是记二点相对熵为 $`D_2`$，有

```math
 \begin{aligned}
 D(R\Vert Q_s)&\ge D_2(a\Vert b)+a\Lambda(s)\\
 &\quad +(1-a)D(R(\cdot\mid B^c)\Vert Q_s(\cdot\mid B^c)),\\
 D_2(a\Vert b)+a\Lambda(s)&=-\log(1-b+b e^{-\Lambda(s)})
     +D_2\left(a\ \middle\Vert\ \frac{b e^{-\Lambda(s)}}{1-b+b e^{-\Lambda(s)}}\right).
 \end{aligned}
 \tag{8}
```

只有一个正质量标号时 (3) 显然不成立，故略去退化情形；零质量的条件项按零处理。由 (1)、(3)、(6)–(8)，下界必须渐近用足。注意 $`b\ge n^{-\theta}\to e^{-\tau}<1`$，$`e^{-\Lambda(s)}\to0`$。故

```math
 b\to e^{-\tau},\quad a\to0,\quad
 \|R-Q_s(\cdot\mid B^c)\|_{\rm TV}\to0 .
 \tag{9}
```

最后一步用了相对熵控制总变差。由 Jensen，
$`-\log b\le\theta H(p)`$，所以 $`H(p)/L\to1`$。

### 第二步：首名以外的时钟是一份截尾律

在 $`Q_s`$ 下，标号 $`x`$ 按 $`p`$ 抽取，$`E_x`$ 是独立于标号的形状 $`\theta`$、速率 1 的 Gamma 读数，其余钟仍独立且未倾斜。记 $`V=-\log E_x/L`$。对 $`z>0`$，

```math
 Q_s(V>z)=\frac1{\Gamma(\theta)}
 \int_0^{e^{-Lz}}u^{\theta-1}e^{-u}\,du\longrightarrow e^{-\tau z}.
```

故 $`V`$ 趋于速率 $`\tau`$ 的指数律。

又 $`-\log p_x/L\to1`$ 依 $`p`$ 概率成立，因为 $`\Pr(-\log p_x>L+v)\le e^{-v}`$，同时 $`H(p)/L\to1`$。除去所选标号后的最早时刻给出

```math
 B^c=\left\{E_x>
 \frac{p_x^{1/s}}{\sum_i p_i^{1/s}-p_x^{1/s}}D\right\},
```

其中 $`D`$ 是独立于 $`x,E_x`$ 的单位指数变量。右边阈值的负对数除以 $`L`$ 依概率趋于 1。故 $`B^c`$ 与 $`\{V<1\}`$ 的对称差在 $`Q_s`$ 下概率趋零。后者与标号独立，而条件于 $`V<1`$ 的读数弱趋于 $`\rho_\tau`$。

因此 (9) 给出：在 $`R`$ 下，读数 $`V`$ 与标号的联合律，在总变差下趋近于 $`p`$ 乘一份弱收敛到 $`\rho_\tau`$ 的律。又在 $`R`$ 下 $`E_{\widetilde X}=\widetilde r_C(\widetilde X)T`$，$`T`$ 为单位指数，故把 $`V`$ 换成 $`-\log\widetilde r_C(\widetilde X)/L`$ 只带来 $`O(1/L)`$ 的平均绝对误差。对原律，(6) 又保证

```math
 \mathbb E\big|\log(r_C(X)/\widetilde r_C(X))\big|=o(1);
```

对数比的负部均值至多为两联合律的总变差，用 $`\log u\le u-1`$ 即得。依次作这些替换，(4) 对 $`Y`$ 成立。严谨地看，左边绝对值的加权和等于让每个标号各取一个绝对值不超过 1 的系数后求上确界；上述估计都不依赖这些系数。

### 第三步：从抽中的概率回到整张名单

$`\Pr(-\log r_C(X)>L+v)\le e^{-v}`$，故 $`Y`$ 一致可积，$`d/L\to m_\tau`$。由[零单价窗口](Window.md)，$`M-F\le\log L-\gamma+O(1/L)`$；从 (3) 减去这一式可得 $`0\le I(C;X)-F=O(1)`$。于是 $`F/L\to1-m_\tau`$。

现在用[同篇式 (2)](Window.md)更精细的上界。均值 $`1-m_\tau`$ 对应的是 $`\rho_\tau`$ 镜像后的密度，其微分熵为 $`\log I(\tau)+\tau m_\tau`$。因此

```math
 \begin{aligned}
 M-F
 &\le\log L-\gamma+\log I(\tau)+\tau m_\tau+o(1),\\
 M-F
 &=W_n(\theta)+[I(C;X)-F]+\theta d-o(1).
 \end{aligned}
```

比较即得 $`I(C;X)-F=o(1)`$，且第一行渐近取等。由[零单价窗口的反向结论](Window.md)，$`Z`$ 趋于 $`\rho_\tau`$。已有 $`\mathbb E(Y-Z)\to0`$；另一方面给定名单，
$`\Pr(-\log r_C(X)>\log|A_C|+v\mid C)\le e^{-v}`$，故 $`\mathbb E(Y-Z)_+\le1/L`$。于是 $`\mathbb E|Y-Z|\to0`$，证明 (4)、(5)。

### 第四步：正好免费的端点

当 $`\theta L\to0`$ 时，(3) 与 $`\theta=0`$ 下的条件等价。由 $`M-I(C;X)\le M-F`$ 和[零单价窗口](Window.md)得 $`I(C;X)-F=o(1)`$、$`F/L\to1/2`$，且 $`Z`$ 趋于均匀律。还要证明关于 $`X`$ 的分组结论，不能直接将 $`\tau=0`$ 代进一个概率趋零的条件事件。

对原方案另收单价 $`L^{-2}`$，(3) 仍成立。由 (7)–(8)，

```math
 e^{M-H(X)+s d}\le e^{\Lambda(s)}(1-b)+b
                 \le e^{\Lambda(s)}\theta H(p)+1
```

这里 $`s,\theta`$ 暂换成这份新价格。因左边与 $`e^{-\gamma}L`$ 等价，$`e^{\Lambda(s)}\theta\to e^{-\gamma}`$，故 $`H(p)/L\to1`$。于是 $`d/L\to1/2`$，第三步同样给出 $`\mathbb E|Y-Z|\to0`$。

最后固定任意小的 $`\epsilon>0`$，暂把单价改成 $`\epsilon/L`$。原方案与新最优值的差趋于

```math
 \log I(\epsilon)+\epsilon/2=O(\epsilon^2).
```

此时 $`-\log p_x/L\to1`$ 仍成立，而且 $`b\to e^{-\epsilon}`$：由
$`b^{1/s}=\mathbb E_p\exp[-(\theta/s)(-\log p_X)]`$
和有界收敛可得。故 (6)、(8) 中的非负余项之和至多 $`O(\epsilon^2)+o(1)`$。
用总变差界，$`a\le O(\epsilon)+o(1)`$，(9) 的总变差及 (6) 的两联合律距离也至多 $`O(\epsilon)+o(1)`$，这里 $`O`$ 的常数与小的 $`\epsilon`$ 无关。第二步对固定 $`\epsilon`$ 的截尾极限仍然成立。因此 (4) 对 $`Y`$ 的左端，以 $`\rho_\epsilon`$ 为目标取上极限至多为 $`O_f(\epsilon)`$。再令 $`\epsilon\downarrow0`$ 即可。这证明**完全免费时也无法从选中标号恢复名单的对数尺度**，强于只看全体名单的分布。

## 3. 当截尾逐渐远去

最后设 $`\theta\to0`$ 而 $`\theta L\to\infty`$。此时 (1) 意味着 (3) 中的方案满足

```math
 \Lambda(s)-[s d-H(X)+M]\longrightarrow0 .
```

在[锐边界篇式 (4)](Frontier.md)直接用原方案的时钟，得真实联合律与 $`Q_s`$ 的总变差趋于零，不必再截去首名。于是 (4) 若将 $`Z`$ 改成
$`-\theta\log r_C(X)`$，目标改成**整个单位指数分布**，仍然成立。证明与第二步相同，将 $`L`$ 替成 $`1/\theta`$ 即可。

而且 $`\theta d\to1`$。确实，对任意固定 $`r>0`$，将同一方案代入 $`r\theta`$ 的价格，得到

```math
 (1-r)\theta d\le W_n(r\theta)-W_n(\theta)+o(1)
                       =-\log r+o(1).
```

分别从两边令 $`r\to1`$ 即得。这一步没有把弱收敛自动升级成一阶矩收敛。

这一段不再把读数随便换成原名单长度。在有效标号之外，系统还可以提供大量区分度无关的名字。具体地，保留一套仅有 $`m=\lfloor\sqrt n\rfloor`$ 个标号、已符合 (3) 的方案，再将每个标号复制成 $`\lfloor n/m\rfloor`$ 个同样可用的名字，原方案只用第一份。合并复本不会增加确定输出熵，所以 $`M`$ 不变。因 $`\theta\log m\to\infty`$，由 (1) 知 $`W_m(\theta)-W_n(\theta)\to0`$，仍符合 (3)，但每张名单的 $`\theta\log|A_C|`$ 都趋于无穷。这解释了为什么两种尺度上的反向结论必须分开写。
