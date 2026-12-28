# 不必逐阶重推：从稀疏点到多重 zeta 值的生成器

[前三阶是什么](ring-edge-zeta.md) · [精确有理生成脚本](generate_ring_edge_zeta.py) · [对临界权重有什么用](ring-edge-powers.md)

高阶修正不只是某几个常数碰巧认得出来。这里证明：**首点定标的任意固定阶都能机械地化为有限多个收敛的多重 zeta 值，且每一阶有权重和奇偶限制。** 这是一条关于渐近展开的定理，不是无穷级数收敛性定理。

## 1. 记号和结论

采用严格降序：
```math
 H_{j-1}(s_1,\ldots,s_d)=
 \sum_{j>k_1>\cdots>k_d\ge1}k_1^{-s_1}\cdots k_d^{-s_d},\qquad
 \zeta(p,\mathbf s)=\sum_{j\ge1}\frac{H_{j-1}(\mathbf s)}{j^p}.
```
各 $`s_l\ge1`$ 为整数，空串的和为 1。$`\zeta`$ 式要求 $`p\ge2`$。权重是所有指数之和。记 $`\mathcal Z_r`$ 为所有权重不超过 $`r`$、且与 $`r`$ 同奇偶的这类值的有理线性张成；把常数 1 计作权重 0。特别地
```math
 \mathcal Z_0=\mathbb Q,\qquad \mathcal Z_1=\{0\},\qquad
 \mathcal Z_2=\mathbb Q+\mathbb Q\zeta(2).
```
这里只说有这种表达，不假设不同权重的数线性无关。有限和相乘时，把两条严格降序列按大小合并，相等的编号合成一项并把指数相加。遍历全部合并方法，就得到有限的乘积公式，保留总权重。收敛无穷和同理，故 $`\mathcal Z_i\mathcal Z_j\subseteq\mathcal Z_{i+j}`$。

沿用[前三阶稿](ring-edge-zeta.md)：$`A=-U_1(\eta)/\eta^{2/3}`$，$`e=A^{-3/2}\to0^+`$，$`c=2-1/\eta`$。对每个固定整数 $`R\ge1`$，
```math
 \boxed{\begin{aligned}
 -\log(\eta M_c(-A))&=\gamma_{\mathrm{E}}+\sum_{r=1}^R C_r e^r+O_R(e^{R+1}),\\
 \frac2{3e}&=\log(\eta/\pi)+\gamma_{\mathrm{E}}+\sum_{r=1}^R s_r e^r+O_R(e^{R+1}),\\
 C_r,\ s_r&\in\mathcal Z_{r+1}.
 \end{aligned}} \qquad (1)
```
$`s_r-C_r`$ 在偶数阶为 0，奇数阶是有理数。

## 2. 为什么同时换坐标和间距变量？

记
```math
 \begin{aligned}
 m&=\lfloor\eta^{1/10}\rfloor,\quad
 q_j=\sqrt A(x_j+A),\quad d_j=q_{j+1}-q_j,\quad
 \sigma(q)=\sqrt A\,\tau(-A+q/\sqrt A),\\
 \tau&=M_c/\rho_c,\qquad
 P_j=\sigma(q_j)/d_j,\qquad p_j=P_j-j,\qquad
 L_j=1+\log(j+1).
 \end{aligned}
```
本稿的 $`d_j`$ 等于前三阶稿的 $`\sqrt A/b_j`$。由该稿 §§1–2，$`j\le m+1`$ 时 $`1-e q_j`$ 有统一正下界，$`q_j=O(L_j)`$，$`P_j\asymp j`$，$`p_j=O(e)`$，$`d_j\asymp 1/j`$。

用[前三阶稿 (3)](ring-edge-zeta.md)和 $`\tau'=1-2g_c\tau/c`$，得到
```math
 \begin{aligned}
 q_1&=0,\qquad p_1=-\sigma'(0)+O(\eta^{-3/10}),\\
 d_j&=\frac{\sigma(q_j)}{j+p_j},\qquad q_{j+1}=q_j+d_j,\\
 p_{j+1}-p_j
 &=-d_j\int_0^1 v\,\sigma''(q_j+v d_j)\,dv+O(\eta^{-3/10}).
 \end{aligned} \qquad (2)
```
最后一行是把 $`\int_0^1\sigma'(q_j+v d_j)dv-\sigma'(q_j+d_j)`$ 分部积分。它有显式的 $`d_j=O(1/j)`$，这会阻止逐步累加的误差增至 $`m`$ 倍。

再写 $`I_j=\log M_c(x_{j+1})-\log M_c(x_j)`$。对 $`1/\sigma`$ 积分，有精确恒等式
```math
 \boxed{\displaystyle
 I_j-\frac1j=-\frac{p_j}{j(j+p_j)}
       +d_j^2\int_0^1(1-v)\left(\frac1{\sigma}\right)'(q_j+v d_j)\,dv .} \qquad (3)
```
**两项都带至少两个 $`1/j`$。** 这比先逐项展开两个 $`O(1/j)`$ 的量再指望相消更稳妥。

## 3. 只用有理数生成每个系数

先把 (2) 的 $`\eta`$ 负幂误差丢开，以下做形式运算，误差另证。由[前三阶稿 §2](ring-edge-zeta.md)中 $`\tau`$ 的乘积式以及 [Airy 扇区展开](https://dlmf.nist.gov/9.7#E5)，
```math
 \sigma(q)\sim\sum_{k\ge0} h_k e^{2k}(1-e q)^{-1/2-3k},
 \qquad h_0=1,\quad h_1=5/8. \qquad (4)
```
$`h_k`$ 用正轴上的 Ai、Bi 级数相乘得到。具体地取 $`a_0=1`$，
```math
 a_l=a_{l-1}\frac{(6l-5)(6l-1)}{48l},\qquad
 h_k=2^{2k}\sum_{l=0}^{2k}(-1)^l a_l a_{2k-l}.
```
奇次项成对消去。因此 $`\sigma`$ 及其倒数在 $`e^r`$ 上只含 $`q^r,q^{r-2},\ldots`$ 的非负次幂，系数有理。

把表达式保存为 $`j^{-p}H_{j-1}(\mathbf s)`$ 的有理线性组合，允许 $`p=0`$。此时总权重为 $`p+\sum s_l`$。同一 $`j`$ 下的乘法按 §1，求前缀和只需
```math
 \sum_{l=1}^{j-1} l^{-p} H_{l-1}(\mathbf s)
       =H_{j-1}(p,\mathbf s)\qquad(p\ge1).
```
于是每一阶 $`r`$ 可以按以下次序运算：

1. 用 (2) 的末行求 $`p_j`$ 的第 $`r`$ 阶，再加初值。$`\sigma''`$ 从 $`e^2`$ 才开始，不依赖本阶未知量。
2. 求 $`d_j`$ 的第 $`r`$ 阶。$`\sigma`$ 的常数项为 1，不用 $`q_j`$ 的本阶。分母以 $`1/j`$ 提出后作有限几何展开。
3. 对 $`d_j`$ 作前缀和得 $`q_j`$ 的第 $`r`$ 阶。最后用 (3) 读出 $`I_j-1/j`$。所有 $`v`$ 积分都是有理多项式积分。

零阶从 $`p_j=0,d_j=1/j,q_j=\mathcal H_{j-1}`$ 开始。由上述顺序，系数满足下表。每一行的权重还与表中上限同奇偶。

| 量的第 $`r`$ 阶系数 | 外面的 $`p`$ | 总权重上限 |
|---|---:|---:|
| $`p_j`$（$`r\ge1`$） | 0 | $`r-1`$ |
| $`q_j`$ | 0 | $`r+1`$ |
| $`d_j`$ | 至少 1 | $`r+1`$ |
| $`I_j-1/j`$（$`r\ge1`$） | 至少 2 | $`r+1`$ |

逐项验证：在 $`q_j+v d_j`$ 处，$`\sigma`$ 或 $`1/\sigma`$ 的第 $`k`$ 次导数的 $`r`$ 阶系数权重上限为 $`r-k`$，因为原来 $`q`$ 的次数不超过展开阶、每次求导少一次幂。将 $`p_j`$ 除以 $`j`$ 后权重上限从 $`r-1`$ 变为 $`r`$。据此 (2) 中的 $`d_j\sigma''`$ 权重上限为 $`r-1`$，$`d_j`$ 为 $`r+1`$，(3) 两项均为 $`r+1`$，且外面至少出现两个 $`1/j`$。前缀和不改变权重。这给出归纳，同时保留奇偶性。

## 4. 为什么形式计算给出真正的渐近系数？

用 $`[f]_R`$ 表示按上述规则保留到第 $`R`$ 阶。对每个固定 $`R`$，存在有限常数 $`D_R`$ 使以下界对 $`j\le m`$ 一致成立：
```math
 \begin{aligned}
 |p_j-[p_j]_R|+|q_j-[q_j]_R|+j|d_j-[d_j]_R|
   &\lesssim_R e^{R+1}L_j^{D_R},\\
 |I_j-[I_j]_R|&\lesssim_R e^{R+1}L_j^{D_R}/j^2 .
 \end{aligned} \qquad (5)
```

1. 先在**实际**的 $`q=q_j+v d_j`$ 处用 (4)。$`1-e q`$ 在正的固定区间内，$`q=O(L_j)`$。$`f/g`$ 的反正切修正和 $`c-2`$ 都是 $`\eta`$ 的负幂量级或更小。保留有限项 Airy 展开，再将每个因子按 $`eq`$ 作带余项的有限泰勒展开，截到 $`R`$ 的误差为 $`O_R(e^{R+1}L_j^{D_R})`$。有限阶导数和倒数也成立；导数由稍宽扇区的渐近，倒数由 $`\sigma`$ 一致远离 0。特别要避免对未知近似坐标直接取分数次幂。
2. 零阶由 $`p_j=O(e)`$、$`\sigma=1+O(e L_j)`$、$`d_j=(1+O(e L_j))/j`$ 求和。一般阶按 §3 的顺序归纳。各个形式系数去掉外面的 $`j^{-p}`$ 后至多按 $`L_j`$ 的固定次幂增长（直接逐层求和）。所以有限多项式代入时，只要低阶余项有这类界，更高阶截断损失仍只多若干个对数因子。在 (2) 的末行，$`\sigma''`$ 以 $`e^2`$ 开始，代入只需低阶精度；且有 $`d_j`$ 因子，单步误差为 $`O_R(e^{R+1}L_j^{D_R}/j)+O(\eta^{-3/10})`$。前缀求和至多增加一次对数幂；$`m\eta^{-3/10}`$ 比任何固定 $`e`$ 的正幂都小。这样先控制了 $`p_j`$。再用 $`|p_j|/j=O(e)`$ 对 $`1/(j+p_j)`$ 做有限几何展开。因 $`\sigma`$ 的常数项为 1，坐标也只用到低阶精度，从而 $`d_j`$ 的截断损失带一个 $`1/j`$，求和给 $`q_j`$ 的界。
3. 式 (3) 同理，但显式的 $`j^{-2}`$ 使余项可和，得到 (5) 第二行。

由[前三阶稿 (4)](ring-edge-zeta.md)，还剩 $`O(\log\eta/m)`$ 的端点对齐误差。各阶显式系数从前 $`m`$ 项延长到无穷所需代价为 $`O_R(L_m^{D_R}/m)`$，都比任何固定阶小。因此只需把 (3) 各阶的 $`j^{-p}H_{j-1}(\mathbf s)`$ 换成 $`\zeta(p,\mathbf s)`$，完全不需要为发散级数赋值。得 (1) 第一式。由反正切公式还原到第二式时，另有正负两支 Airy 级数之比的对数，只有奇次有理修正，正好是允许出现权重 0 的那些阶。定理得证。

## 5. 生成器怎么读？

[生成器](generate_ring_edge_zeta.py)给出 $`C_r`$ 的有理系数和严格降序的指标串；给出的不是 $`s_r`$，也不尝试找多重 zeta 值的最小基。以三阶为例，直接输出对应
```math
 C_3=\frac{35}{32}\zeta(2)-\frac9{64}\zeta(4)
       +\frac5{32}\zeta(2,2)-\frac5{16}\zeta(3,1).
```
[前三阶稿 §4](ring-edge-zeta.md)用双重和拆分把后两项化成 $`\zeta(4)`$ 的倍数。

~~~text
python -B generate_ring_edge_zeta.py
python -B -O generate_ring_edge_zeta.py --order 8 --json
~~~

输出长度随截断阶增长。程序可用来找新恒等式或检验推导，但不证明各个多重 zeta 值彼此独立。

**进一步区分：** [首个双重 ζ 障碍](ring-edge-shuffle.md) · [全阶判别](ring-edge-propagation.md) · [何时真的会全部消去](ring-edge-quadratic.md)。
