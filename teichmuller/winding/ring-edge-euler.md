# 最左端点的常数：为什么调和数之后出现欧拉常数？

[强权重的连续尺度](ring-edge-double.md) · [首隙归一的调和数](ring-edge-harmonic.md) · [间距单调性](ring-edge-motion.md)

考虑先取无限前沿，再令相邻额外权重 $`\eta\to\infty`$。用[双尺度稿](ring-edge-double.md)的记号，令
```math
 x_i=U_i(\eta)/\eta^{2/3},\qquad A=-x_1,\qquad c=2-1/\eta .
```
用 $`\mathcal H_j=\sum_{l=1}^j1/l`$ 表示调和数（$`\mathcal H_0=0`$），以免与场 $`H(z)`$ 混淆。记 $`\gamma_{\mathrm{E}}=\lim_{j\to\infty}(\mathcal H_j-\log j)`$。

[后续：对整列都成立的绝对误差](ring-edge-uniform.md) · [下一阶为何出现立方倒数和](ring-edge-zeta.md)

**首点。** 除了 $`A\sim(\tfrac32\log\eta)^{2/3}`$，还可以确定指数里面的常数：
```math
 \boxed{\displaystyle
 \frac23 A^{3/2}=\log(\eta/\pi)+\gamma_{\mathrm{E}}
                  +O\big(1/\log\eta\big).} \qquad (1)
```

**整个稀疏端。** 令 $`V=\log(\eta/i)`$。存在绝对常数 $`V_0`$，当 $`\eta`$ 充分大且 $`V\ge V_0`$ 时，$`x_i\lt0`$，并且一致有
```math
 \boxed{\begin{aligned}
 \frac23(-x_i)^{3/2}
   &=\log(\eta/\pi)+\gamma_{\mathrm{E}}-\mathcal H_{i-1}+O(1/V),\\
 \eta M_c(x_i)
   &=e^{\mathcal H_{i-1}-\gamma_{\mathrm{E}}}\big(1+O(1/V)\big).
 \end{aligned}} \qquad (2)
```
所以第一点左侧的连续预测粒子数趋于 $`e^{-\gamma_{\mathrm{E}}}\approx0.56146`$，而非半个或一个。第二式对任何 $`i=o(\eta)`$ 都是相对误差趋零的公式；若还令 $`i\to\infty`$，便有 $`\eta M_c(x_i)\sim i`$。这里 $`M_c`$ 是连续密度的累计量，不是实际阶梯计数除以 $`\eta`$。对 $`i`$ 与 $`\eta`$ 同阶的区域，本页不声称 (2) 渐近精确。

## 1. 需要的场与计数估计

记
```math
 d_j=x_{j+1}-x_j,\qquad b_j=1/d_j,\qquad b_0=0,\qquad
 s_j=-x_j,\qquad H(z)=\eta^{-1/3}L(\eta^{2/3}z).
```
这里 $`L`$ 取绝对坐标。[运动稿](ring-edge-motion.md)给出 $`b_j`$ 递增。[加权前沿稿 (4)](ring-edge-family.md)经两次定标后给出
```math
 \mathrm{Res}_{x_j}H=1/\eta,\qquad
 \mathrm{fp}_{x_j} H=b_j-b_{j-1},\qquad
 -\Im H(x+\mathrm i y)=\frac y\eta\sum_l\frac1{(x-x_l)^2+y^2},\quad y>0. \qquad (3)
```
$`\mathrm{fp}`$ 指扣去极点后的常数项。

引用[双尺度稿 (4)、(6)、(7)](ring-edge-double.md)：
```math
 \begin{aligned}
 |H(x+\mathrm i y)-F_c(x+\mathrm i y)|&\lesssim 1/(\eta y),\\
 N_\eta(x)=\#\{j:x_j\le x\}&=\eta M_c(x)+O_K(\log\eta)
            \qquad (|x|\le K(\log\eta)^{2/3}),\\
 A^{3/2}&\asymp\log\eta,\qquad b_1\sim\sqrt A .
 \end{aligned} \qquad (4)
```
下面选定一个充分大的固定 $`K`$ 即可。计数式的误差比前几个点的数目还大，故不能直接令 $`x=x_1`$ 解出常数。

写 $`F_c=-c u_c'/u_c`$，$`\rho_c=-\Im F_c/\pi`$（实轴边值），$`M_c(x)=\int_{-\infty}^x\rho_c(t)\,dt`$，以及 $`g_c(x)=\Re F_c(x)`$。由 $`F_c^2-c F_c'=-z`$ 的虚部，
```math
 g_c=\frac c2(\log\rho_c)' . \qquad (5)
```
这里及以下 $`1\le c\le2`$。对充分大的 $`s\gt0`$ 和 $`0\le y\le 3/\sqrt{s}`$，
```math
 \begin{aligned}
 F_c(-s+\mathrm i y)&=\sqrt{s-\mathrm i y}+O(1/s),\qquad
 |F_c'(-s+\mathrm i y)|\lesssim1/\sqrt{s},\\
 \rho_c(-s)&=\frac{\sqrt{s}}\pi
 e^{-4s^{3/2}/(3c)}(1+O(s^{-3/2})),\\
 M_c(-s)&=\frac c{2\pi}
 e^{-4s^{3/2}/(3c)}(1+O(s^{-3/2})).
 \end{aligned} \qquad (6)
```
第一行可由 $`u_c(z)=\mathrm{Ai}(e^{-\mathrm i\pi/3}c^{-2/3}z)`$ 的扇形渐近及 Riccati 方程得到，根号取实部为正的支。第二行用旋转公式和朗斯基恒等式写出
```math
 \rho_c(-s)=
 \frac{c^{1/3}}{\pi^2(\mathrm{Ai}(s/c^{2/3})^2+
                        \mathrm{Bi}(s/c^{2/3})^2)}
```
再用正轴渐近；第三行直接积分。标准公式见 NIST 的[旋转关系](https://dlmf.nist.gov/9.2#E11)、[朗斯基恒等式](https://dlmf.nist.gov/9.2#E7)、[扇形渐近](https://dlmf.nist.gov/9.7#E5)与[第二解的渐近](https://dlmf.nist.gov/9.7#E7)。

## 2. 先在两个不同高度读出间距

以下对所有 $`s_j`$ 充分大的粒子成立，常数一致。取 $`y=1/\sqrt{s_j}`$。右侧的间距不超过 $`1/b_j`$，故 $`[x_j,x_j+y]`$ 内含自身在内至少有 $`1+\lfloor y b_j\rfloor`$ 个点。每个都对 (3) 的虚部绝对值贡献至少 $`1/(2\eta y)`$。由 (4)、(6)，
```math
 b_j/\eta\lesssim s_j^{-1}+\sqrt{s_j}/\eta . \qquad (7)
```

换取 $`y_j=1/b_j`$。因为 $`b_j\ge b_1\sim\sqrt A`$，有 $`y_j\le 2/\sqrt{s_j}`$。除了自身，其他点到 $`x_j`$ 的距离都至少是 $`y_j`$。因此
```math
 \begin{aligned}
 \left|b_j-b_{j-1}-\Re H(x_j+\mathrm i y_j)\right|
 &\le\frac1\eta\sum_{l\ne j}
 \frac{y_j^2}{|v_l|(v_l^2+y_j^2)}
 \le-\Im H(x_j+\mathrm i y_j),\quad v_l=x_j-x_l .
 \end{aligned} \qquad (8)
```
这是逐项比较有限部与实部，极点自身在此高度的实部为零。由 (4)、(6)、(7)，得
```math
 b_j-b_{j-1}=\sqrt{s_j}+O(1/s_j+\sqrt{s_j}/\eta),\qquad
 b_j\gtrsim j\sqrt{s_j}. \qquad (9)
```
后式用前面所有 $`s_l\ge s_j`$ 相加。实际还可写成
```math
 b_j=j\sqrt{s_j}\big(1+O(s_j^{-3/2}+\eta^{-1})\big). \qquad (10)
```
确实，$`\sum_{l=1}^j(s_l-s_j)=\sum_{l\lt j}l/b_l\lesssim j/\sqrt{s_j}`$，故 $`\sum_{l=1}^j(\sqrt{s_l}-\sqrt{s_j})\lesssim j/s_j`$。代回 (9) 求和即可。

## 3. 保留实部，避免累积出假对数

(9) 中的 $`1/s_j`$ 若直接沿位置积分，误差会超过所求常数。改进为
```math
 \boxed{\displaystyle
 b_j-b_{j-1}=g_c(x_j)
   +O\left(\frac{b_j}{\eta}+\frac1{b_j\sqrt{s_j}}\right).} \qquad (11)
```
在 (8) 的和中，取固定充分小的 $`\lambda\gt0`$，将 $`|v_l|\le\lambda/\sqrt{s_j}`$ 的项称为近段。

* 左侧间距至少为 $`1/b_j`$。在近段右侧，(9) 给 $`b_l\le b_j+C\sqrt{s_j}(l-j)`$；而 $`l-j\le \lambda b_l/\sqrt{s_j}`$，因为从 $`j`$ 到 $`l`$ 的每一段都至少为 $`1/b_l`$。取 $`C\lambda\le1/2`$ 即知 $`b_l\le2b_j`$。这里若 $`s_l`$ 稍小于 $`s_j`$，仍然有 $`s_l\ge s_j/2`$，可用 (9)。故两侧近段均有 $`|v_l|\ge|l-j|/(2b_j)`$，对三次倒数求和，得到 $`O(b_j/\eta)`$。
* 远段有 $`y_j/|v_l|\lesssim\sqrt{s_j}/b_j`$。把这一因子提到和外，余下由 $`-\Im H(x_j+\mathrm i y_j)`$ 控制。于是远段误差为
  ```math
   O\left(\frac{\sqrt{s_j}}{b_j}
             \left(\frac1{s_j}+\frac{b_j}{\eta}\right)\right)
   =O\left(\frac1{b_j\sqrt{s_j}}+\frac{b_j}{\eta}\right).
  ```

最后用 (4) 的场比较以及 (6) 的导数界，把高度 $`y_j`$ 处的 $`\Re H`$ 换回 $`g_c(x_j)`$，得到 (11)。关键是把 $`g_c`$ 原样保留到积分之后。

## 4. 在比目标编号远、但仍稀疏的地方对齐

给定目标编号 $`i`$，令 $`V=\log(\eta/i)\ge V_0`$，选
```math
 R^{3/2}=\frac{3c}{8}V,\qquad
 m=N_\eta(-R),\qquad \delta=\frac1{\sqrt R\,V}.
```
以下 $`V_0`$ 取充分大的绝对常数，所有估计在 $`V_0\le V\le\log\eta`$ 内一致。由 (4)、(6)，
```math
 m=\frac c{2\pi}\sqrt{\eta i}\,(1+O(1/V))+O(\log\eta).
```
所以 $`m\asymp\sqrt{\eta i}`$、$`m\ge 2i`$、$`m/\eta\lesssim e^{-V/2}`$。特别地 $`s_i\ge R`$，并且 $`x_m\le-R\lt x_{m+1}`$。

还需要**此处的间距**，而不止是粒子数。由 (5)、(6)，在 $`[-R-\delta,-R+\delta]`$ 内 $`\rho_c`$ 相对 $`\rho_c(-R)`$ 的变化是 $`O(1/V)`$。在 $`-R`$ 左右各取长 $`\delta`$ 的左开右闭区间，由 (4) 知两边的点数分别为
```math
 \eta\delta\rho_c(-R)(1+O(1/V))+O(\log\eta),
 \qquad
 \eta\delta\rho_c(-R)\asymp \sqrt{\eta i}/V.
```
故 $`O(\log\eta)`$ 以及一个端点误差均可吸收到相对 $`O(1/V)`$ 中。若左、右点数为 $`l,r`$，由间距单调，
```math
 (l-1)/\delta\le b_m\le(r+1)/\delta.
```
左边是因为 $`l`$ 点至少占了 $`(l-1)/b_m`$ 的长度；右边是因为从 $`x_m`$ 到 $`x_{m+r+1}`$ 要跨越多于 $`\delta`$ 的长度，而每步不超过 $`1/b_m`$。因此
```math
 b_m=\eta\rho_c(-R)(1+O(1/V)). \qquad (12)
```
这就是为什么可以在这里用连续密度，却不能一开始就断言第一道间距是密度的倒数。

## 5. 比较调和和与对数积分

记 $`q_j=(b_j-b_{j-1})/b_j`$。把 (11) 乘以 $`1/b_j`$，从 $`j=i`$ 加到 $`m`$，总误差至多为常数乘
```math
 \frac m\eta+\sum_{j=i}^m\frac1{b_j^2\sqrt{s_j}}
 \lesssim e^{-V/2}+R^{-3/2}\sum_{j\ge1}j^{-2}
 =O(1/V).
```
由 (6) 的导数界，$`\sum_{j=i}^m g_c(x_j)/b_j`$ 换成从 $`x_i`$ 到 $`x_{m+1}`$ 的积分也只付出上式的第二项（最后一段内 $`-x`$ 仍与 $`R`$ 同阶）。把终点换成 $`-R`$ 的损失是 $`O(\sqrt R/b_m)=O(1/V)`$。再用 (5) 和 $`A^{3/2}=O(\log\eta)`$，
```math
 \begin{aligned}
 \sum_{j=i}^m q_j
 &=\int_{x_i}^{-R}g_c(x)\,dx+O(1/V)\\
 &=\frac c2\log\frac{\rho_c(-R)}{\rho_c(x_i)}+O(1/V)
 =\log\frac{\rho_c(-R)}{\rho_c(x_i)}+O(1/V).
 \end{aligned} \qquad (13)
```
最后一步因为 $`1-c/2=1/(2\eta)`$，对数至多为 $`O(\log\eta)`$。

另一方面，(9)、(10) 在这一区间给出 $`q_j=j^{-1}(1+O(1/V))`$。**不能直接相加这个相对误差**，因为 $`\sum_{j=i}^m1/j`$ 可以很大。先剥掉对数：
```math
 \sum_{j=i}^m q_j
 =\log\frac{b_m}{b_i}+q_i+
   \sum_{j=i+1}^m\left(q_j+\log(1-q_j)\right).
```
和中 $`j\ge2`$，$`q_j`$ 和 $`1/j`$ 均不超过 $`3/4`$。函数 $`t+\log(1-t)`$ 的导数在两者之间是 $`O(1/j)`$，故逐项换成 $`1/j`$ 的误差仅 $`O(1/(Vj^2))`$。单独保留的 $`q_i`$ 也可换成 $`1/i`$。于是
```math
 \begin{aligned}
 \sum_{j=i}^m q_j
 &=\log\frac{b_m}{b_i}+\mathcal H_m-\mathcal H_{i-1}-\log(m/i)+O(1/V)\\
 &=\log\frac{b_m}{b_i}+\gamma_{\mathrm{E}}-\mathcal H_{i-1}+\log i+O(1/V).
 \end{aligned} \qquad (14)
```
这里用 $`\mathcal H_m-\log m=\gamma_{\mathrm{E}}+O(1/m)`$，可由相邻单位区间上的积分比较得到。**欧拉常数来自将离散的相邻变化换成连续对数时保留下来的有限差额。**

联立 (12)–(14)，再用 (10)，
```math
 \log\frac{\eta\rho_c(x_i)}{\sqrt{s_i}}
 =\mathcal H_{i-1}-\gamma_{\mathrm{E}}+O(1/V).
```
由 (6) 和 $`s_i\ge R`$，左端等于 $`\log(\eta/\pi)-4s_i^{3/2}/(3c)+O(1/V)`$。将 $`4/(3c)`$ 换成 $`2/3`$ 只损失 $`O(A^{3/2}/\eta)=O(1/V)`$，得 (2) 第一式。再由 (6) 有 $`M_c(x_i)/\rho_c(x_i)=c(1+O(1/V))/(2\sqrt{s_i})`$，即得第二式。取 $`i=1`$ 给出 (1)。

**交叉核对。** 对固定 $`i`$，两处指数相减给出 $`(A+x_i)\sqrt A\to\mathcal H_{i-1}`$；由 $`d_1\sqrt A\to1`$，这与[首隙归一的调和数极限](ring-edge-harmonic.md)一致。只知道调和数极限并不足以推出 (1)：还需要 §4 的绝对定标。本页未估计从有限粒子模型到无限前沿的误差，故不能直接拿 (1) 处理粒子数和权重同时增长的情形。
