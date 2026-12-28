# 下一阶从哪边来？每个充分大的奇数都能严格超过极限

把两种镜轴合起来，本页得到一个不挑余类的下界。沿用[锐极限](ring-sharp.md)的归一化积分数 $`R=D_A D_B/k^2`$，记
```math
 G_k=\max_{\# A=(k-1)/2}\log(16R).
```
最大化 $`R`$ 等价于最小化原来的离散分数 $`\mathcal S`$。

**定理。** 存在绝对常数 $`c\gt0`$，对每个奇数 $`k\ge33`$，
```math
 \boxed{\displaystyle G_k>\frac{11\pi^2}{12k^2}+\frac{c}{k\log k}.} \qquad (1)
```
于是离散赢家最终从上面趋于 $`1/16`$，而[两套二次参考词](ring-next-quadratic.md)最终从下面趋近。对 $`t\ge8k`$ 的真圆域，令
```math
 \mathcal D_k(t)=t-\tfrac12\log k+\log4-E_*(k,t).
```
由[主稿 §4](ring.md)的双向余项，有 $`\mathcal D_k(t)=G_k/2+O(te^{-t})`$，故充分大时 $`\mathcal D_k(t)\gtrsim1/(k\log k)`$，方向是**少花**误差。这里不声称 $`1/(k\log k)`$ 就是精确量级。

## 1. 两种镜轴，同一套内部变量

写 $`k=4h+2b+1`$，$`b\in\{0,1\}`$，$`m=2h+b`$。在 $`[-b,b]`$ 上取 $`\sigma_i=(-1)^{i+b}`$，其余位置关于 0 反射对称，且
```math
 \sigma_{2j+b-1}=s_j,\qquad \sigma_{2j+b}=-s_j,
 \qquad s_j\in\{-1,1\},\quad 1\le j\le h .
```
取使辅助能量 $`\langle V,DV\rangle`$ 最小的一个词，其中 $`\Delta^2 V=\sigma-1/k`$，$`D`$ 表示卷积核 $`\Delta^2 g`$，$`U=DV`$ 为减去均值的对数势。以下 $`\Delta^2`$ 是循环二阶差分，卷积及内积不除以环长。加常数无影响。

记 $`I_j=(i,i+1)`$，$`i=2j+b`$，$`0\le j\le h`$；$`\mu_j`$ 为 $`U`$ 在这两格上的平均。记 $`G`$ 为 $`s_1,\ldots,s_h`$ 中最长同值连续段的长度，不要与 $`G_k`$ 混淆。从[单格镜轴](ring-next-trials.md)及[三格镜轴](ring-next-center.md)得到两件事：
```math
 \mathrm{sgn}(\mu_j-\mu_{j-1})=s_j,\qquad
 \|U\|_\infty\le a-\tfrac32 w_1-\frac1{10^5(G+2)^2}, \qquad (2)
```
其中 $`a=\log(16/\pi),\ w_1=-\log\cos(\pi/k)`$。

补充第二式在三格镜轴下保留最后一项的细节。两种情形的内部转折都有 $`r=\min(2i,k-2i-2)`$，已经保留 $`w_r/40`$ 的余量。两端的余量直接够用。若 $`r\le50(G+2)`$，因 $`w_r\ge1/r^2`$，也已足够。否则比较单对差时，不能丢掉所有非例外系数
```math
 A_{jl}=w_{i-(2l+b-1)}-w_{i+(2l+b)} .
```
取 $`l=j+2,\ldots,j+G+2`$，它们都在 $`1,\ldots,h`$ 内，且至少有一个正号和一个负号。第一下标的绝对值在 $`[3,2G+3]`$，第二下标的循环距离至少为 $`r-2(G+2)\gt48(G+2)`$。因此 $`A_{jl}\gt1/[5(G+2)^2]`$，这里用 $`w_s\le7/s^2`$（$`2\le s\le m`$，由正弦下界和 $`-\log(1-y)\le y/(1-y)`$ 即得）。与全负、全正两个基准比较各多省至少一个 $`2A_{jl}`$，取半差后仍足够。这就把[单格稿 (10)](ring-next-trials.md)的余量带到了另一半奇数。

## 2. 任意连续区间的势和只长到对数级

对 $`\epsilon=\pm1`$，在 $`[0,h]`$ 选出使 $`\sum_{j=L}^R\epsilon\mu_j`$ 最大的区间，允许空集。若非空，左端不是 0 时由 (2) 得 $`s_L=\epsilon`$，右端不是 $`h`$ 时同理 $`s_{R+1}=-\epsilon`$：否则向外多取一格或向内少取一格会更好。允许零项，因相邻增量严格不为零，结论仍成立。

把这些存在的端点符号同时翻转。等价于对 $`V`$ 加 $`-2\epsilon`$ 乘下列集合 $`J`$ 的指示函数：

* 两个端点都存在时，取 $`[2L+b,2R+b+1]`$ 及其镜像。
* 仅右端符号存在时，取 $`[-(2R+b+1),2R+b+1]`$。
* 仅左端符号存在时，取从 $`2L+b`$ 正向绕到 $`k-(2L+b)`$ 的闭区间。

取二阶差分即可核实。由能量最小性，
```math
 \epsilon\sum_{i\in J} U_i\le\langle\mathbf1_J,D\mathbf1_J\rangle=O(\log k).
```
一个长 $`l`$ 区间的右端是 $`2(g_l-g_0)`$；两区间不交时交叉项非正。左端与 $`4\sum_{j=L}^R\epsilon\mu_j`$ 只在两个轴附近相差至多常数个有界项，分别来自中心格重复或漏算、以及远端两格重复。若两端都不存在，直接用全环总和为零即可。

故所有 $`\mu`$ 区间和都是 $`O(\log k)`$。拆成半环与至多常数个端点，由镜像对称，任意连续的 $`U`$ 区间和也为 $`O(\log k)`$。存在周期原函数 $`Z_{i+1}-Z_i=U_i`$ 满足 $`\|Z\|_\infty=O(\log k)`$。

## 3. 只在最长交替段上测，不必重建整圈二次原函数

由[局部极限稿 (2)–(3)](ring-limit.md)，有一个偶核 $`\beta_{k,n}`$ 满足
```math
 \sigma_i-1/k=-\sum_{n\in\mathbb Z}\beta_{k,n}U_{i-n},\qquad
 \sum_n\beta_{k,n}=0,\qquad
 |\beta_{k,n}|\le \frac{C}{1+n^2},
```
其中 $`C`$ 与 $`k`$ 无关。把 $`U`$ 按周期延拓。一个长 $`G`$ 的同值配对段里，有整整 $`2G`$ 格的符号纯交替。取偶数 $`l\asymp G`$ 使 $`3l\le2G`$（有界小 $`G`$ 无需讨论），令 $`B`$ 为长 $`l`$、总和 1 的均匀核。把 $`\psi=B*B*B`$ 平移到纯交替段内。它的交替和为零，故
```math
 \frac1k=\left|\sum_i\psi_i(\sigma_i-1/k)\right|
 \le \|Z\|_\infty\ \|\nabla(\beta_k*\psi)\|_1. \qquad (3)
```
此处 $`\nabla`$ 为单位步长的一阶差分，在环上求和。上式用偶性将卷积挪到测试函数，再分部求和一次。

因为 $`\|\nabla B\|_1=2/l`$，卷积给出 $`\|\nabla\psi\|_1\le2/l,\ \|\nabla^3\psi\|_1\le8/l^3`$。利用 $`\beta_k`$ 的偶性与零和，将两臂合在一起：
```math
 \begin{aligned}
 \|\nabla(\beta_k*\psi)\|_1
 &\le\sum_{n\ge1}|\beta_{k,n}|\,
       \|\Delta_n^2\nabla\psi\|_1\\
 &\le\sum_{n\ge1}\frac{C}{n^2}
      \min(8/l,8n^2/l^3)
 =O(l^{-2}).
 \end{aligned}
```
第二项界只需将步长 $`n`$ 的每次差分拆成 $`n`$ 次单位差分。把 §2 的上界代入 (3) 即得
```math
 \boxed{G=O(\sqrt{k\log k}).} \qquad (4)
```

最后，
```math
 \log(16R)=a-\tfrac12\mathrm{osc} U+
     \log\frac{\pi/k}{\sin(\pi/k)}.
```
用 (2)、(4) 和 $`w_1\ge(\pi/k)^2/2`$、$`\log(x/\sin x)\ge x^2/6`$，得 (1)，必要时调小 $`c`$ 以覆盖有限多个尺寸。

## 4. 对这批构造，幂指数能锁死

令 $`R_{\mathrm{en}}(k)`$ 是以上任一辅助能量最小词的分数。它也可以是对任一自由符号翻转或任意两异号自由符号交换（均同步反射）都稳定的词。进一步有
```math
 \boxed{\displaystyle
 \frac{c}{k\log k}\ \le\ \log(16R_{\mathrm{en}}(k))
 \ \le\ C'\frac{\log^2 k}{k}.} \qquad (5)
```
故这批词的正向修正为 $`k^{-1+o(1)}`$，不只是某个数值拟合指数。上界用到了[稀疏异常与双峰定理](ring-next-pair.md)；须先核实二次原函数的振幅。

具体地，取 $`V`$ 的均值为零。从 §2 的 $`Z`$ 到 $`V`$，在非零频率 $`x=j/k`$ 上的乘子为
```math
 \frac{(e^{2\pi\mathrm i x}-1)b_k(x)}{4\sin^2(\pi x)},
```
其中 $`b_k`$ 为[局部极限稿 §1](ring-limit.md)的逆乘子。该稿已证明它在闭区间端点取零且一、二阶单侧导数一致有界，故上式的模和总变差都一致有界；零频人为置零只多一个有界跳跃。将采样后的循环傅里叶系数分部求和一次，它们的模至多为 $`O(1)/(1+\min(i,k-i))`$，因此卷积核的绝对和为 $`O(\log k)`$。结合 $`\|Z\|_\infty=O(\log k)`$，得 $`\mathrm{osc} V=O(\log^2 k)`$，代入双峰定理即证。

**不能把 (5) 的右侧直接交给全局冠军。** 辅助能量最小和 $`R`$ 最大是不同问题。对真正的 $`G_k`$，目前能保留 (1) 以及[无条件速度上界](ring-next-rate.md)。现在的缺口具体化为：精确冠军是否也有足够小的二次原函数，或者能否绕开这个条件直接估计峰差？

[三格中心复算](verify_ring_next_center.py) · [两套旧参考词为什么落后](ring-next-quadratic.md) · [固定洞数的有限半径反转](ring-next-search.md)
