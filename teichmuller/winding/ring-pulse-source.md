# 第二临界支的两路读出：源先动，或由首点换元补上

[两种基础切法](ring-pulse-cuts.md) · [原始间隙变分](ring-ceiling-action.md) · [第二支的换元](ring-anchor-tail.md) · [逐字复核](verify_ring_pulse_source.py)

本页给出联合变分到第二临界列的接口。关键是**让两种变分用不同的末端读数**：源本身先动时留下权 2；只有基底先动时恰好读尽，留下首点换元而消去间隙源。以下只对最高权分量作证，不把读数复合当作一个导子。

## 1. 联合源和最高权校正

仍用对称核 $`K(y,y+h)=\log h+O(h^2)`$，一步代换 $`H=1+\sum_{j\ge1}x^{-j}U_j`$。另加一个累加坐标 $`Z`$：
```math
 HZ=Z+L(y,Hy),\qquad L(y,y+h)=\sum_{j\ge2}\lambda_j(y)h^j .
```
假设 $`L`$ 对两端对称。固定 Airy 的最高权源为
```math
 L(y,y+h)=V^{4/3}\big((1-\tau hV)^{-2/3}-1\big)^2,\qquad
 \tau=3/2,\quad V=(1-\tau y)^{-1}.
```
这就是 $`(V(y+h)^{2/3}-V(y)^{2/3})^2`$，参见[余切稿 (2)](ring-clock-flow.md)。记 $`\mathcal Z_n`$ 为时间词系数 $`U_{j_1}\cdots U_{j_s}Z`$ 的权 $`n`$ 有序和；$`\mathcal C_n`$ 为[首点有序和](ring-pulse-cuts.md)。两者只用末指标至少 2 的词。

以 $`\sigma=2/3`$，$`b_N`$ 为已剥去外部常数的第二临界列，物理初值 $`y=0,b=-1/4`$。有
```math
 [b_N]_N=\sigma^N(\mathcal Z_N-2\mathcal C_N)+
          \text{至少两个正权因子的乘积之和}. \qquad (1)
```
乘积的因子都是更低权的 $`\mathcal C_j,\mathcal Z_j`$，各 $`j\ge2`$。具体地，在[完整换元 (2)](ring-anchor-tail.md)只取最高权，权零级数中正的展开阶都会损失可用权重，故只需取常数。记 $`U=e'/(\sigma t)`$，则在最高权下
```math
 U=1-\sigma^{-1}\sum_{j\ge2}(\sigma tU)^j\mathcal C_j,\qquad
 \sum_{N\ge0}[b_N]_Nt^N
   =U^{4/3}\Big(1+\sum_{j\ge2}(\sigma tU)^j\mathcal Z_j\Big).
```
只出现一个正权因子时，第一式代入第二式产生 $`-(4/3)\sigma^{-1}=-2`$。不能未检查乘积就直接扔掉其余项。

## 2. 局部变分中哪个最先出现？

固定点坐标 $`y,b,Z`$，设对称的核与源变分为
```math
 \delta K=J=g(y)h^m+O(h^{m+1}),\qquad
 \delta L=I=i(y)h^m+O(h^{m+1}),\qquad m\ge2\text{ 偶}.
```
允许任一首系数为零。若 $`i`$ **作为局部函数**为零，则由两端对称性 $`I=O(h^{m+2})`$，不只是多一阶。以下不要求 $`K,L`$ 取上述 Airy 形式。

由[首点变分](ring-pulse-cuts.md)知 $`\delta Hy=m g h^{m+1}+O(h^{m+2})`$，$`\delta Hb=g'h^m+O(h^{m+1})`$。而
```math
 \delta HZ=I(y,Hy)+L_{y'}(y,Hy)\,\delta Hy .
```
后项因 $`L_{y'}=O(h)`$，最早到 $`m+2`$。因此 $`\delta U_j=0`$ 对 $`j\lt m`$ 成立，且
```math
 \delta U_m=g'\partial_b+i\partial_Z,\qquad
 U_1Z=0,\qquad U_2Z=\lambda_2(y).
```
若 $`i=0`$，则另有 $`(\delta U_{m+1})Z=0`$。

记残权 $`n=m+d`$，$`d\ge1`$。对算子词作一次变分，只需替换一个指标，故 $`\delta\mathcal Z_n`$ 深度至多 $`d+1`$。唯一可能达到该深度的时间词是
```math
 (1^d,m)\quad\longmapsto\quad i^{(d)}(y). \qquad (2)
```
若 $`i=0`$，不仅深度 $`d+1`$ 消失，**深度 $`d`$ 也消失**。因为若变分落在 $`m+1`$，其余全是 1，末指标只能是 $`m+1`$，该项刚已证明为零。若变分落在 $`m`$，还余一个 2 和若干个 1。末指标若是变分自身，仍为零；否则结尾只能是 2，这时 $`\delta U_m`$ 作用于 $`U_1^j U_2 Z=\lambda_2^{(j)}(y)`$，不含 $`b,Z`$，还是零。于是
```math
 i=0\quad\Longrightarrow\quad
 \mathrm{depth}(\delta\mathcal Z_{m+d})\le d-1. \qquad (3)
```
这里的上界直接数原始词的深度，不需要任何关系式。它没有把中间变分 $`g'\partial_b`$ 漏掉。

## 3. 每个残权怎样选切割？

设 $`m\ge2d+2,\ d\ge1`$，取 $`\mathcal T_{\boldsymbol k}=\partial_{k_d}\cdots\partial_{k_1}`$，$`k_j`$ 均为不小于 3 的奇数。记 $`\mathcal W_n=\mathcal Z_n-2\mathcal C_n`$。

**若 $`i\ne0`$，取 $`\sum(k_j-1)=m-2`$。** 余下权 2，必须至少留下一个 1。因此 $`d`$ 刀只可能读到深度 $`d+1`$，而 $`\delta\mathcal C_n`$ 至多 $`d`$ 重。按[单 1 切口规则](ring-pulse-cuts.md)，(2) 的字 $`1^{d+1}0^{m-1}`$ 每刀只从前面那串 1 的最后一位开始，符号为负，最后剩 $`10`$。故
```math
 \boxed{\mathcal T_{\boldsymbol k}\delta\mathcal W_{m+d}
       =(-1)^d i^{(d)}(y)\zeta^{\mathfrak m}(2).} \qquad (4)
```

**若 $`i=0,\ g\ne0`$，取 $`\sum(k_j-1)=m`$。** 此时恰好读尽。间隙项由 (3) 被消去，而[位置公式 (1)](ring-pulse-cuts.md)正好适用。故
```math
 \boxed{\mathcal T_{\boldsymbol k}\delta\mathcal W_{m+d}
       =2(-1)^d(k_d-1)g^{(d-1)}(y).} \qquad (5)
```
这一支放宽到 $`m\ge2d`$ 也成立。两种情况都可以把前 $`d-1`$ 刀取为 3。若 $`i`$ 或 $`g`$ 是非零常数乘 $`V^t`$，$`t\gt0`$，则在 $`y=0`$ 对应导数非零。若 $`d=0`$，则不切时 $`\delta\mathcal W_m=i(y)\zeta^{\mathfrak m}(m)`$；因此 $`i=0`$ 的保证区间必须从 $`d=1`$ 开始。

## 4. 外层切割与乘积的检查

设先切降权 $`w`$ 的 $`X`$，再切 $`k`$ 次降权 $`\omega`$ 的同一个李导子 $`Y`$，最后才取上述 $`d`$ 刀。目标权
```math
 N=w+k\omega+m+d.
```
先说明所需的**外层假设**；不在此假定任意切割都具有这种传播规律。采用联合状态 $`(K,L,y,b,Z)`$ 的向量场表示，对 $`\mathcal C,\mathcal Z`$ 的每一个剩余字，$`Y^jX`$ 读数由 $`X`$ 的初始变化随 $`Y`$ 的流向前推到 $`j`$ 阶得到。具体是先用 $`Y`$ 流动，再对初始 $`X`$ 变化求导，取 $`j`$ 阶导数而非除以阶乘的系数。假设：

* 到第 $`k`$ 阶为止，三个点坐标的推送变分都为零。流动中的核和源始终是上述对称形式。
* 对 $`0\le j\lt k`$，核与源的推送变分均为 $`O(h^{m+2})`$。第 $`k`$ 阶则满足 §2，给出 $`g,i`$。

这里 $`O(h^{m+2})`$ 是系数函数恒等消失，故也控制空间导数。$`k=0`$ 时第一项就是[逐余字插入式](ring-anchor-transfer.md)的点坐标消去，第二项只要求初始变分。非空剩余字作用到 $`Z`$ 后不再含 $`Z`$；但当有乘积时，也要处理空余字，故仍保留 $`Z`$ 点变分为零这一条件。

对单因子，取第 $`k`$ 阶时，若导数有一部分落在流动中的背景，而非初始变化的推送上，则所用推送阶次小于 $`k`$。由 §2 的一般次数界，两种局部源在残权 $`m+d`$ 上此时深度至多 $`d-1`$。这对所有背景均成立，故背景再求导不破坏此消失。剩下的是第 $`k`$ 阶推送直接代入未流动背景，所得正为 (4) 或 (5)。

对 (1) 的任一乘积，由 $`X`$ 的乘法法则只标记一个因子。设其余因子合计权重 $`j\ge2`$，它们分得 $`q`$ 次 $`Y`$ 及最后奇切割中的 $`s`$ 刀。若可能非零，必有
```math
 j-q\omega\ge3s.
```
被标记因子在奇切割前的余权是 $`m+d-(j-q\omega)`$，还要承受 $`d-s`$ 刀。

* 若 $`q\ge1`$，标记因子最多用到第 $`k-q\lt k`$ 阶推送。核与源变分从 $`m+2`$ 开始，故深度至多 $`d-1-(j-q\omega)\lt d-s`$。
* 若 $`q=0`$，即使按最宽的 $`m`$ 阶起步，深度也至多 $`d+1-j`$。若 $`s=0`$ 用 $`j\ge2`$；若 $`s\ge1`$ 用 $`j\ge3s`$，两者都得 $`d+1-j\lt d-s`$。

深度上界若非正，正权读数直接为零；余权为零时由点坐标条件消去，负权自动为零。因此**没有换元乘积能干扰这两种选择**，即使 $`i=0`$ 时改成了读尽全部权重。最后得到
```math
 \mathcal T_{\boldsymbol k}Y^kX[b_N]_N
 =\sigma^N
 \begin{cases}
 (-1)^d i^{(d)}(0)\zeta^{\mathfrak m}(2),&\text{用 (4)},\\
 2(-1)^d(k_d-1)g^{(d-1)}(0),&\text{用 (5)} .
 \end{cases}
```
非零时，证明的是 $`X[b_N]_N\ne0`$；后续复合只负责检测，不需要是导子。若改用前面给出的 $`d=0`$ 一项，乘积的排除仍按同样权重预算。

[脚本](verify_ring_pulse_source.py)在平坦核上直接展开一步与两端对称源的变分，分别检查非零源、晚两阶的源和背景变化；并枚举有限权切口及乘积分配。无穷范围由以上次数和权重论证保证。

~~~text
python -B verify_ring_pulse_source.py
python -B -O verify_ring_pulse_source.py
~~~
