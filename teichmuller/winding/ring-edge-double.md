# 临界权重的斜率是 3，不是 2：两种尺度一起放大

[加权刻度族](ring-edge-family.md) · [固定权重的半格公式](ring-edge-phase.md) · [调和数极限](ring-edge-harmonic.md) · [细化到两个对数项](ring-edge-log.md) · [有限行实验](verify_ring_edge_double.cs)

把相邻粒子的排斥权重设为 $`1+\eta`$，其他粒子对仍为 1。记绝对刻度为 $`U_j(\eta)`$，令 $`\eta_n`$ 是 $`U_n(\eta_n)=0`$ 的临界**额外**权重。由[严格单调性](ring-edge-motion.md)与[强权重极限](ring-edge-harmonic.md)，每个临界值存在且唯一，$`\eta_n`$ 严格递增至无穷。

**主结论。**
```math
 \boxed{\displaystyle
 \lim_{n\to\infty}\frac{\eta_n}{n}=3,\qquad
 \eta_n=3n-1+o(1).}
```
本页先单独证明斜率和常数项。[对数修正稿](ring-edge-log.md)进一步证明主要余差是 $`-1/(2\log n)`$。以下对数均为自然对数。 [保留完整响应核](ring-edge-response.md)后，余项可以进一步压到对数的负三次幂。

为什么不是 2？[半格公式](ring-edge-phase.md)先固定 $`\eta`$，再让编号趋于无穷，讲的是边缘内侧很深处的相位。要追踪穿过原点的那个点，编号和权重必须同时变大。在这个区域，用原相位直接外推会漏掉一整段过渡。决定答案的变成了**旋转 Airy 解沿负半轴走过的相位角**，它恰是 $`\pi/6`$。

## 1. 双尺度下的精确方程

只考虑 $`\eta\ge1`$。令
```math
 x_j=\eta^{-2/3}U_j(\eta),\qquad A=-x_1,\qquad
 c=2-1/\eta,\qquad H(z)=\eta^{-1/3}L(\eta^{2/3}z).
```
这里 $`L`$ 是[运动稿 §1](ring-edge-motion.md)绝对坐标下规范整函数的对数导数。写 $`a_j(z)=1/(z-x_j)`$，$`D(z)=\sum_j(a_j-a_{j+1})^2`$。由相邻乘积的平方差恒等式（[相位稿 (4)](ring-edge-phase.md)），
```math
 \boxed{\displaystyle
 H^2-cH'=-z+\frac1\eta\left(\frac1{(z+A)^2}+D(z)\right).} \qquad (1)
```
最左端贡献的单项不能删掉。注意导数项的系数是 $`2-1/\eta`$，也不能一开始就改成 2。

对 $`z=x+\mathrm i y,\ y\gt0`$，令 $`P(z)=\sqrt{-z}`$，取负虚部支。极点留数全为 $`1/\eta`$，正则化常数为实数，故
```math
 -\Im H(z)=\frac y\eta\sum_j|a_j|^2,\qquad
 |H(z)-P(z)|\le\frac{2+1/\eta}{y},\qquad |D(z)|\le\frac{\pi^2}{y^2}.
```
第二式来自把 (1) 的平方差项还原：$`H^2+z=\eta^{-2}\sum a_j^2-2\eta^{-1}\sum a_j a_{j+1}`$，再除以 $`|H+P|\ge-\Im H`$。最后一式用 $`\sum|a_j-a_{j+1}|\le\int_{\mathbb R}|z-t|^{-2}dt=\pi/y`$。所有估计都不需要预先知道点数分布。

## 2. 不带离散余项的方程恰能解出

令
```math
 u_c(z)=\mathrm{Ai}(e^{-\mathrm i\pi/3}z/c^{2/3}),\qquad
 F_c=-c\,u_c'/u_c,\qquad \rho_c(x)=-\Im F_c(x)/\pi .
```
因 $`u_c''=-zu_c/c^2`$，有
```math
 F_c^2-cF_c'=-z. \qquad (2)
```
上半平面连同实轴无零点：旋转后辐角在 $`[-\pi/3,2\pi/3]`$，而 [Ai 的零点](https://dlmf.nist.gov/9.9#i)都在负实轴。原点亦非零。由[扇区渐近式](https://dlmf.nist.gov/9.7#E5)及其导数，
```math
 F_c(z)=P(z)+\frac{c}{4z}+O(|z|^{-5/2})
```
在闭上半平面的无穷远一致成立，$`1\le c\le2`$。也可先对主项取对数导数，再对稍宽扇区内的余项作柯西估计。实轴上 $`\Im(\overline{u_c}u_c')`$ 恒定，代入 0 得正号，因此 $`\Im F_c(x)\lt0`$。由大半圆上的渐近和最大原理，整个上半平面也有 $`\Im F_c\lt0`$。

令 $`M_c(x)=\int_{-\infty}^x\rho_c(t)\,dt`$。在负轴上用 [Airy 连接公式](https://dlmf.nist.gov/9.2#E11)，对 $`t\ge0`$ 有
```math
 u_c(-t)=\tfrac12 e^{\mathrm i\pi/3}
 \big[\mathrm{Ai}(t/c^{2/3})-\mathrm i\mathrm{Bi}(t/c^{2/3})\big].
```
方括号一直在第四象限，没有绕圈的歧义。$`u_c`$ 的连续相位从负无穷的 $`-\pi/6`$ 走到原点的 0。故
```math
 \boxed{\displaystyle M_c(0)=c/6,\qquad
 M_c(-t)=\frac c\pi\arctan\frac{\mathrm{Ai}(t/c^{2/3})}{\mathrm{Bi}(t/c^{2/3})}
 \asymp e^{-4t^{3/2}/(3c)}\quad(t\to+\infty).} \qquad (3)
```
最后一步用正实轴上 [Ai 的衰减](https://dlmf.nist.gov/9.7#E5)和 [Bi 的增长](https://dlmf.nist.gov/9.7#E7)。这是比值 $`1/3`$ 的来源。但要把它解释为实际点数，还须控制最左端，不能只证明局部收敛。

## 3. 从上方无穷远向下比较

记 $`B_x(y)=\eta(H-F_c)(x+\mathrm i y)`$，$`R(z)=a_1(z)^2+D(z)`$。将 (1)、(2) 相减，
```math
 B_x'(y)=q_x(y)B_x(y)-\mathrm i R(x+\mathrm i y)/c,\qquad
 q_x(y)=\mathrm i(H+F_c)(x+\mathrm i y)/c .
```
$`\Re q_x\gt0`$，且 $`y\ge C_0+|x|`$ 时 $`\Re q_x\gtrsim\sqrt y`$，只用 $`F_c`$ 就够。故从无穷远回推，
```math
 B_x(y)=\frac{\mathrm i}c\int_y^\infty R(x+\mathrm i t)
      \exp\left(-\int_y^t q_x(r)\,dr\right)dt .
```
终端项因 $`H,F_c`$ 至多多项式增长而消失。由 $`|R|\le(1+\pi^2)/y^2`$ 得
```math
 \boxed{\displaystyle
 |H(x+\mathrm i y)-F_c(x+\mathrm i y)|\lesssim\frac1{\eta y},
 \qquad |B_x(y)|\lesssim y^{-5/2}\quad(y\ge C_0+|x|).} \qquad (4)
```
第二个界用 $`\Re q_x(t)\gtrsim\sqrt y`$ 估计积分核。这里所有常数均可取为绝对常数。

## 4. 从上半平面的场读回点数，保留左端常数

沿用[相位稿 §2](ring-edge-phase.md)的两个宽度，记
```math
 K_h(t)=\frac{6h^3}{\pi(t^2+h^2)(t^2+4h^2)},\quad
 V_h(t)=\int_{-\infty}^t K_h(u)\,du,\qquad
 J_h(x)=\sum_j V_h(x-x_j).
```
$`K_h`$ 为偶概率密度，$`V_h(0)=1/2`$，相对硬阶跃的误差至多 $`C\min(1,(h/|t|)^3)`$。写 $`N_\eta(x)=\#\{j:x_j\le x\}`$。我们先证明在任意实数 $`x`$ 和 $`0\lt h\le1`$ 上，
```math
 \begin{aligned}
 J_h(x)&=\eta M_c(x)+O(\eta h^2)\\
 &\quad+\frac1\pi\Re\left(2\int_h^\infty B_x(t)\,dt
                     -\int_{2h}^\infty B_x(t)\,dt\right).
 \end{aligned} \qquad (5)
```

**积分从哪里起算？** 固定 $`\eta,x`$，取 $`R`$ 充分大使 $`-R\lt x_1`$。沿
```math
 -R\longrightarrow -R+\mathrm i(2R)
 \longrightarrow x+\mathrm i(2R)\longrightarrow x+\mathrm i h
```
积分 $`H`$，以 $`-\eta/\pi`$ 乘其虚部，称结果为 $`I(h)`$。逐项看极点的辐角变化，得 $`2I(h)-I(2h)=J_h(x)`$。具体地，一项 $`a_j/\eta`$ 给 $`1-\arg(x+\mathrm i h-x_j)/\pi`$，正则化的实常数贡献正比于 $`h`$，两高度组合恰好消去。先做有限截断再用路径上的一致收敛，不能单独丢掉发散的常数。

**为什么差的积分只剩右侧一条竖线？** 在左竖段及其半径 $`R/4`$ 的邻域，$`|P|\asymp\sqrt R`$。每个固定 $`\eta`$ 下，由[已证的大编号增长](ring-edge-family.md)有 $`\sum|a_j|^2=O_\eta(R^{-1/2})`$。因此 $`H^2-P^2=O_\eta(R^{-1/2})`$，由负实轴上的正支及连通性知 $`H-P=O_\eta(R^{-1})`$。对这一差作柯西估计，得 $`H'-P'=O_\eta(R^{-2})`$。又由 $`x_j`$ 递增，$`\sum|a_j-a_{j+1}|\le\int_{x_1}^\infty |z-v|^{-2}dv=O_\eta(R^{-1})`$。代回 (1)，在左竖段
```math
 H=P+\frac{c}{4z}+O_\eta(R^{-5/2}).
```
这和 $`F_c`$ 的前两项一致。左段差的积分趋零，顶段由 (4) 也趋零。因此令 $`R\to\infty`$，两场之差就给出 (5) 中向下积分的那一项，符号为正。这里先固定 $`\eta`$ 送走 $`R`$，不需要上面带下标的常数对 $`\eta`$ 一致。

对 $`F_c`$ 本身，沿实轴再上行即可：实轴段给 $`\eta M_c(x)`$，短竖段的线性项在两高度中相消。由 §2 的解析性及渐近，$`|F_c'|`$ 在 $`0\le\Im z\le2`$ 一致有界，余项为 $`O(\eta h^2)`$。这就证明了 (5)。这个定标步骤不能省：只控制两个有限位置之间的计数差，仍可能漏掉最左边的一整批点。

**粗计数。** 由 (4)，
```math
 \#\{j:|x_j-x|\le v\}\le-2\eta v\Im H(x+\mathrm i v)
 \lesssim 1+\eta v\sqrt{1+|x|+v}.
```
取 $`h=1/\eta`$。距离小于 $`h`$ 的点直接计数，再对距离 $`[2^m h,2^{m+1}h)`$ 的点用三次尾求和，得 $`|J_h(x)-N_\eta(x)|\lesssim 1+\sqrt{1+|x|}`$。在 (5) 中用 (4) 从 $`h`$ 积到 $`C_0+|x|`$，再对远处积分，便有对任意固定 $`K\gt0`$，
```math
 \boxed{\displaystyle
 N_\eta(x)=\eta M_c(x)+O_K(\log\eta)
 \qquad (|x|\le K(\log\eta)^{2/3},\ \eta\to\infty).} \qquad (6)
```
特别地，非正点数是 $`\eta/3+O(\log\eta)`$。在 $`\eta_n`$ 处正好有 $`n`$ 个非正点，这已证明 $`\eta_n/n\to3`$，不需要以下细化。

## 5. 最靠左的一个点有多远？

设 $`d_j=x_{j+1}-x_j`$。我们将用到
```math
 \boxed{\displaystyle
 A^{3/2}=\frac{3c}{4}\log\eta+O(\log\log\eta),\qquad
 A d_1^2=1+O(1/\log\eta).} \qquad (7)
```
后式不依赖前式：按[调和稿 §3](ring-edge-harmonic.md)的 $`B,s`$，有 $`A=B^{1/3}s/\eta^{2/3},\ d_1=B^{1/3}/\eta^{2/3}`$，而该稿已证 $`Bs=\eta^2(1+O(1/\log\eta))`$。

取 $`t_*^{3/2}=(3c/4)\log\eta`$，$`t_-^{3/2}=(3c/4)(\log\eta-2\log\log\eta)`$。由 (3)、(6)，$`N_\eta(-t_-)\gtrsim\log^2\eta`$，而 $`N_\eta(-t_*)=O(\log\eta)`$。所以 $`A\ge t_-`$。若 $`A\gt t_*`$，从第一点走到刚刚超过 $`-t_*`$ 的点，只须走 $`O(\log\eta)`$ 段。由[调和稿 (5)](ring-edge-harmonic.md)，总距离至多 $`O(d_1\log\log\eta)`$，故 $`A^{3/2}-t_*^{3/2}=O(\log\log\eta)`$，证明 (7)。[最左端的欧拉常数修正](ring-edge-euler.md)会进一步给出常数项，但不是下文的前提。

## 6. 为什么恰好要减半个点？

取 $`\eta=\eta_n`$，于是 $`x_n=0`$。令 $`h=\eta^{-3/4}`$。我们证明
```math
 \boxed{\displaystyle J_h(0)=n-\frac12+O(\eta^{-1/4}\sqrt{\log\eta}).} \qquad (8)
```

由[运动稿 §3](ring-edge-motion.md)，间距递减。在相邻点之间线性插值 $`N_\eta`$ 得到凸函数，其值与点数之差至多 1。由 (6)，固定紧区间内有足够的点覆盖两侧。对其中任一位置，以左右长度 $`\ell=\sqrt{(\log\eta)/\eta}`$ 的割线夹住插值斜率。除以 $`\eta`$ 后，两个割线斜率都与 $`\rho_c(x)`$ 相差 $`O(\ell+\log\eta/(\eta\ell))=O(\ell)`$，因为 $`\rho_c'`$ 在稍大紧集内一致有界。此处 $`\rho_c`$ 还有一致的正下界。故近原点各段 $`d_j\asymp1/\eta`$，且该段任意点 $`x`$ 给
```math
 d_j=\eta^{-1}\left(1/\rho_c(x)+O(\ell)\right).
```
于是存在固定 $`\epsilon\gt0`$，当 $`1\le k\le\epsilon\eta`$，
```math
 |x_{n\pm k}|\asymp k/\eta,\qquad
 |x_{n+k}+x_{n-k}|\lesssim (k/\eta)^2+\ell k/\eta .
```
第二式只需逐段比较 $`1/\rho_c(x)`$ 与 $`1/\rho_c(0)`$ 再相加。由对称性 $`V_h(t)+V_h(-t)=1`$，两点的平滑计数之和相对 1 的误差至多
```math
 C\,\frac{h^3}{(h+k/\eta)^4}\big((k/\eta)^2+\ell k/\eta\big).
```
以 $`k=\eta h`$ 为界分两段求和，得 $`O(\eta h^2+\eta h\ell)`$。余下点离 0 至少一个固定距离，按 §4 的窗口界和三次尾合计 $`O(\eta h^3)`$。原点本身只算半个，故得 (8)。

另一方面，由 (3)、(5)，记 $`B(t)=B_0(t)`$，有
```math
 \boxed{\displaystyle
 J_h(0)=\frac{\eta c}{6}
 +\frac1\pi\Re\left(2\int_h^\infty B(t)\,dt-\int_{2h}^\infty B(t)\,dt\right)
 +O(\eta h^2).} \qquad (9)
```
这里的 $`B(t)`$ 是一条竖线上的场差，不是 (7) 解释里的尺度系数。

## 7. 先不计算对数项，也能确定常数项

在 (9) 中，单用 $`|B(t)|\lesssim 1/t`$ 不够。要用到 (1) 中的相邻差来自真正的相邻点。由 §3 的终端积分及 $`-\Im F_c(\mathrm i y)\gtrsim\sqrt{1+y}`$，
```math
 \int_h^\infty |B(t)|dt\lesssim
 \int_h^\infty \min(y,y^{-1/2})
 \left(\frac1{A^2+y^2}+|D(\mathrm i y)|\right)dy. \qquad (10)
```
这是交换绝对积分后，用 $`\int_t^y\sqrt{1+v}\,dv\gtrsim(y-t)\sqrt{1+y}`$。单独的端点项为 $`O(A^{-3/2})`$。对相邻差，在每段使用
```math
 |a_j(\mathrm i y)-a_{j+1}(\mathrm i y)|^2
 \le d_j\int_{x_j}^{x_{j+1}}(y^2+v^2)^{-2}\,dv.
```
与 $`[-1,1]`$ 相交的各段长 $`O(1/\eta)`$，其余各段至多长 $`d_1`$，故 $`|D(\mathrm i y)|\lesssim 1/(\eta y^3)+d_1/(1+y)^3`$。代回 (10) 后得 $`O(A^{-3/2}+1/(\eta h)+d_1)=o(1)`$。

因此
```math
 n-\tfrac12=\eta_n/3-\tfrac16+o(1),\qquad
 \boxed{\eta_n=3n-1+o(1).}
```
**两个小常数来源不同。** 左边的半个点来自粒子处的对称计数，右边的 $`-1/6`$ 来自 $`c=2-1/\eta`$。只保留连续密度的主项会错过后者。再往下，最左点的单独贡献给出[衰减缓慢的对数项](ring-edge-log.md)。

## 8. 不只管过零点：一段通用的位置公式

把 $`x_n=0`$ 换为任意留在固定紧区间内的粒子 $`x_i`$。§6 的局部割线与配对误差一致成立：在稍大的紧区间里，连续密度有正的统一下界，左、右各至少有常数乘 $`\eta`$ 个可用点。(10) 的竖线改为 $`x_i+\mathrm i t`$ 后仍成立；近该区间的间距为 $`O(1/\eta)`$，其余部分用 $`d_1`$，端点距离为 $`A+O(1)`$。因而
```math
 i-\tfrac12=\eta M_c(x_i)+o(1).
```
令 $`\tau=\eta-1/2`$。由 §2 的旋转公式，$`M_c(x)=(c/2) M_2((2/c)^{2/3}x)`$。于是
```math
 \boxed{\displaystyle
 \tau M_2\!\left(\frac{U_i(\eta)}{\tau^{2/3}}\right)
 =i-\tfrac12+o(1).} \qquad (11)
```
这在 $`i/\eta`$ 落于 $`(0,\infty)`$ 的任一固定紧子区间时一致成立。事实上 $`M_2(-\infty)=0`$，从 §2 还有 $`\rho_2(x)\sim\sqrt x/\pi`$ 于 $`x\to+\infty`$，故 $`M_2`$ 右端无界。用 (6) 在两个足够远但固定的端点处夹住即可保证 $`x_i`$ 一致有界。

例如固定整数 $`k`$ 和实数 $`\lambda`$，取 $`\eta=3n+\lambda`$。因 $`M_2(0)=1/3,\ \rho_2(0)\gt0`$，在 0 处展开 (11)，得到
```math
 \boxed{\displaystyle
 (3n)^{1/3}U_{n+k}(3n+\lambda)
 \ \longrightarrow\ \frac{k-(\lambda+1)/3}{\rho_2(0)} .} \qquad (12)
```
这说明同一把局部尺子上，**每多加 3 份排斥，过零附近就向左走一格**。这是穿越区的规律，和固定权重、大编号的半格公式处在两个不同尺度。

## 9. 有限行能看到什么？

本页先取无限前沿，再使权重和编号变大。[复算脚本](verify_ring_edge_double.cs)改用原始连续二次势、有限 $`N`$ 点，只作诊断。未加权的宏观左端是 $`-\sqrt2`$。取 $`\eta=64`$，在这条线左边的点数随行长变化如下：

| $`N`$ | 1,024 | 4,096 | 16,384 | 65,536 |
|---|---:|---:|---:|---:|
| 实际有限行的越线点数 | 15 | 17 | 19 | 20 |

有限行的方程有两个端点。把相邻乘积展开为平方差，[刻度族稿 (13)](ring-edge-family.md)前的有限恒等式给出多项式部分 $`N^2(z^2-2)+(2\eta-1)N`$，其左根变成 $`-\sqrt{2-(2\eta-1)/N}`$。改用此根只是为了诊断有限尺寸偏差，**不能把它当成原始计数**。例如 $`N=65536,\eta=512`$ 时，原始计数 146，改阈值后为 171。两种输出都不是对无限临界权重的严格包围。

在 PowerShell 7 中可运行以下命令。求解使用近似加速，最后用全点对重新计算残差。13 组数据的最大单点绝对残差除以 $`N`$ 均小于 $`7\times10^{-9}`$，双精度核验，不是区间算术。

~~~powershell
Add-Type -Path ./verify_ring_edge_double.cs
[EdgeDouble]::Demo()
[EdgeDouble]::Large()
~~~
