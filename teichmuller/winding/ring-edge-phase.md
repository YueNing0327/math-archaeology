# 相邻多一份排斥，大编号的点就提前半格

[加权前沿的存在与唯一性](ring-edge-family.md) · [无加权的相邻力差判据](ring-edge.md) · [四点反例](ring-edge-counter.md)

固定相邻对的额外权重 $`\eta\ge0`$，其余点对的对数斥力权重为 1。用[加权前沿稿](ring-edge-family.md)的单边极限列 $`0=Z_1\lt Z_2=1\lt Z_3\lt\cdots`$ 和那里的常数 $`B\gt0,s`$。定义
```math
 N(X)=\#\{j:Z_j\le X\},\qquad
 A=\frac{2\sqrt B}{3\pi},\quad
 \Phi(X)=A(X-s)^{3/2},\qquad
 w(X)=\frac1{\Phi'(X)}=\frac{\pi}{\sqrt{B(X-s)}}\quad(X>s).
```

**结论。** 在这条无限点列内部继续向右看，有
```math
 \begin{aligned}
 N(X)&=\Phi(X)+O(1) &&(X\to\infty),\\
 \frac{Z_{n+k}-Z_n}{w(Z_n)}&\longrightarrow k &&(n\to\infty,\ k\in\mathbb Z\text{ 固定}),\\
 \boxed{\displaystyle\Phi(Z_n)=n-\frac14-\frac{\eta}{2}+o(1)}&&(n\to\infty).
 \end{aligned} \qquad (1)
```
特别地，去掉每一族自身的平移和尺度之后，
```math
 Z_n=s+A^{-2/3}\left(n-\frac14-\frac{\eta}{2}\right)^{2/3}
                  +o(n^{-1/3}).
```
也就是说，若相邻权重从 1 加到 2，则高编号位置在**累计计数坐标**中比 Airy 零点提前半格。用[加权前沿稿 §5](ring-edge-family.md)的绝对坐标 $`U_n(\eta)=B^{1/3}(Z_n-s)`$，等价地有
```math
 \lim_{n\to\infty}\frac{U_n(\eta)-U_n(0)}{U_{n+1}(0)-U_n(0)}
 =-\frac{\eta}{2}.
```
这不是说原始距离少了常数，也不是对某个有限排法的统一估计。$`\eta=0`$ 时相位 $`-1/4`$ 与 NIST 的 [Airy 零点公式](https://dlmf.nist.gov/9.9#E6)及[展开式](https://dlmf.nist.gov/9.9#E18)相符；下文不以该公式为前提。

## 1. 把极限方程改写为可积分的误差

上游只需以下输入：$`\sum_{j\gt1}Z_j^{-2}\lt\infty`$，以及
```math
 \begin{aligned}
 a_j(z)&=\frac1{z-Z_j},\qquad
 L(z)=\frac1z+\eta+\sum_{j>1}\left(a_j(z)+\frac1{Z_j}\right),\\
 W(z)&=\sum_{j\ge1} a_j(z)a_{j+1}(z),\qquad
 Q=L'+L^2+2\eta W=B(s-z).
 \end{aligned} \qquad (2)
```
$`z=x+\mathrm i y`$ 在上半平面，令 $`S(z)=\sqrt B\sqrt{s-z}`$，选虚部为负的支，在 $`x\lt s`$ 的实轴上取正边值。由 $`|2a_j a_{j+1}|\le|a_j|^2+|a_{j+1}|^2`$，
```math
 |L^2-S^2|\le(1+2\eta)\sum_j|a_j|^2
 =\frac{1+2\eta}{y}(-\mathrm{Im}L).
```
因 $`|L+S|\ge-\mathrm{Im}L\gt0`$，有 $`L-S=O(1/y)`$。这先给出一个不要求已知计数渐近的窗口界：对 $`X\ge1`$ 和 $`v\gt0`$，
```math
 \#\{j:|Z_j-X|\le v\}
 \le -2v\mathrm{Im} L(X+\mathrm i v)
 \lesssim 1+v\sqrt X+v^{3/2}. \qquad (3)
```
第一步是每个窗内点都给至少 $`1/(2v)`$ 的贡献。取 $`v=X`$ 即有 $`N(X)=O(X^{3/2})`$。本文隐常数可依赖固定的极限列。

直接积分 $`O(1/y)`$ 会丢掉对数，也看不到相位。为此引入
```math
 D(z)=\sum_j(a_j-a_{j+1})^2 .
```
由于各积分区间内部不交，
```math
 \sum_j |a_j-a_{j+1}|
 \le\int_0^\infty\frac{dt}{|z-t|^2}\le\pi/y,\qquad D=O(y^{-2}).
```
将平方展开，$`2W=-2L'-a_1^2-D`$，所以 (2) 变为
```math
 S^2=L^2+(1-2\eta)L'-\eta(a_1^2+D). \qquad (4)
```
在半径 $`y/2`$ 的圆上用 $`L-S=O(1/y)`$ 与柯西估计，得 $`L'-S'=O(y^{-2})`$。将 $`L^2`$ 写成 $`S^2+2S(L-S)+(L-S)^2`$，再用 $`S'/S=1/[2(z-s)]`$，得到
```math
 \boxed{\displaystyle
 L(z)=S(z)-\frac{\beta}{z-s}
       +O\left(\frac1{y^2|S(z)|}\right),\qquad
 \beta=\frac{1-2\eta}{4}.} \qquad (5)
```
这个展开式只用于远离实轴或离极点很远的积分段；不在粒子处直接取极限。

## 2. 为什么用两个不同的平滑宽度？

对于大 $`X`$ 和 $`0\lt h\le X/2`$，沿
```math
 -X\ \longrightarrow\ -X+\mathrm i X\
 \longrightarrow\ X+\mathrm i X\ \longrightarrow\ X+\mathrm i h
```
定义 $`I_X(h)=-\mathrm{Im}\int L(z)\,dz/\pi`$。起点在所有粒子左边。

**左竖段的误差。** 在该段及半径 $`X/4`$ 的邻域，$`\mathrm{Re} z\le-3X/4`$，$`|S|\asymp\sqrt X`$。由 $`N(t)=O(t^{3/2})`$ 按 $`X`$ 和其逐次加倍分段，
```math
 \sum_j|a_j|^2\lesssim\sum_j(X+Z_j)^{-2}=O(X^{-1/2}).
```
所以 $`(L/S)^2=1+O(X^{-3/2})`$。在 $`-X`$ 处 $`S\gt0`$，$`L(-X)\gt0`$（单用 $`j=2`$ 项 $`X/(X+1)`$ 已超过 $`1/X`$）。由连通性选正支，故该邻域内 $`L-S=O(X^{-1})`$。柯西估计给段上 $`L'-S'=O(X^{-2})`$；又 $`\int_0^\infty|z-t|^{-2}\,dt=O(X^{-1})`$，故 $`D=O(X^{-2})`$。照 (4) 展开，(5) 的余项在整条左竖段上可用 $`O(X^{-5/2})`$ 代替。

**其余两段。** 顶边 $`y=X`$，右侧 $`x=X`$，两处 $`|S|\asymp\sqrt X`$。所以全路径中 (5) 余项的积分是
```math
 O\left(X^{-3/2}+\frac1{h\sqrt X}\right).
```
$`S`$ 的实轴边值在 $`x\gt s`$ 处是 $`-\mathrm i\sqrt{B(x-s)}`$。用原函数或沿实轴再右端上行，$`S`$ 对 $`I_X(h)`$ 的贡献是 $`\Phi(X)+O(h^2/\sqrt X)`$；右端上行的虚部只需积分 $`\mathrm{Re}S(X+\mathrm i t)=O(t/\sqrt X)`$。对数项则给
```math
 \frac{\beta}{\pi}\big(\arg(X+\mathrm i h-s)-\pi\big)
 =-\beta+O(h/X).
```
因此 $`J_X(h)=2I_X(h)-I_X(2h)`$ 在 $`0\lt h\le X/4`$ 时有
```math
 J_X(h)=\Phi(X)-\beta+
 O\left(X^{-3/2}+\frac1{h\sqrt X}+\frac{h^2}{\sqrt X}+\frac hX\right). \qquad (6)
```

**另一面是带快速尾的计数。** 设
```math
 P_h(t)=\frac h{t^2+h^2},\qquad
 K_h(t)=\frac{2P_h(t)-P_{2h}(t)}{\pi}
 =\frac{6h^3}{\pi(t^2+h^2)(t^2+4h^2)},\qquad
 U_h(t)=\int_{-\infty}^t K_h(u)\,du .
```
则精确有
```math
 J_X(h)=\sum_j U_h(X-Z_j). \qquad (7)
```
先对 (2) 的有限截断积分。每个 $`a_j`$ 对 $`I_X(h)`$ 贡献 $`1-\arg(X+\mathrm i h-Z_j)/\pi`$，即 $`P_h/\pi`$ 在 $`X-Z_j`$ 左侧的积分。实常数的贡献正比于 $`h`$，在组合中消失。最后由正则化级数在路径上一致收敛，得到 (7)。**不能**先对无限点列把单个高度的正则化常数丢掉。

$`K_h`$ 非负、偶、积分为 1；故 $`U_h(0)=1/2`$，$`U_h(t)+U_h(-t)=1`$。尤其
```math
 \left|U_h(t)-\mathbf1_{\{t\ge0\}}\right|
 \lesssim\min\{1,(h/|t|)^3\}\qquad(t\ne0).
```
取 $`h=X^{-1/2}`$。由 (3)，距离不超过 $`h`$ 的点数有界，距离在 $`[2^m h,2^{m+1}h]`$ 的点数至多为 $`C(1+2^m+2^{3m/2})`$。每点误差 $`O(2^{-3m})`$，从 $`m=0`$ 一直加到无穷仍有界。所以 $`N(X)=J_X(h)+O(1)`$。代回 (6) 得 (1) 第一式。

## 3. 向内放大，所有相邻间距都趋于一格

令 $`d_j=Z_{j+1}-Z_j`$，$`w_n=w(Z_n)`$，忽略 $`Z_n\le s`$ 的有限前缀。下一步须排除一种可能：计数与理想值相差有界，但间距一直在一长一短地摆动。

在 (2) 中比较 $`Z_j`$ 处的留数，$`L`$ 的有限部是 $`\eta(1/d_j-1/d_{j-1})`$，约定 $`1/d_0=0`$。相邻有限部相减得到
```math
 d_j^2\sum_{l\ne j,j+1}\frac1{(Z_j-Z_l)(Z_{j+1}-Z_l)}
 =2+2\eta-\eta d_j\left(\frac1{d_{j-1}}+\frac1{d_{j+1}}\right). \qquad (8)
```
左边全为正项。单取任一相邻间隙 $`g`$ 对应的项，便有 $`(d_j/g)^2/(1+d_j/g)\le2+2\eta`$。互换两段再用一次，得到相邻间距比一致有正的上下界。

由第一式，$`\Phi(Z_j)=j+O(1)`$，于是对每个固定整数 $`k`$，
```math
 \frac{w_{n+k}}{w_n}\longrightarrow1,\qquad
 X_k^{(n)}=\frac{Z_{n+k}-Z_n}{w_n}=k+O(1)+o_k(1). \qquad (9)
```
这里 $`O(1)`$ 的常数不依赖 $`k`$：先对两点的 $`\Phi`$ 值作差，误差不超过原计数误差界的两倍，然后用中值定理，导数比对固定 $`k`$ 趋于 1。取固定而足够大的正整数 $`k`$，则 $`X_k^{(n)}\ge1`$ 最终成立。前 $`k`$ 段至少一段长于或等于 $`w_n/k`$，由间距比界向回传递，得
```math
 0<c\le d_n/w_n\le C .
```
上界只用了 (9) 的 $`k=1`$ 情形。

沿 $`d_n/w_n`$ 趋于其上极限的子列，逐坐标再抽子列，使 $`X_k^{(n)}\to Y_k`$。则 $`Y_0=0`$，$`Y_k=k+O(1)`$，$`g_k=Y_{k+1}-Y_k`$ 正且有界。由 (9) 知 $`g_0`$ 是所有 $`g_k`$ 中的最大值，因每个固定 $`k`$ 都有 $`g_k=\lim d_{n+k}/w_{n+k}`$。

把 (8) 于 $`j=n`$ 换成 $`X_k^{(n)}`$ 再取极限是合法的。由 (3)，对 $`T\ge1`$，
```math
 \#\{k:|X_k^{(n)}|\le T\}
 \lesssim 1+T+T^{3/2}.
```
在 $`|X_k^{(n)}|\ge T`$ 且 $`T`$ 充分大时，两分母的乘积与 $`|X_k^{(n)}|^2`$ 同阶。按倍长分壳，尾和至多 $`O(T^{-1/2})`$，一致趋零；有界区间内由排序和上面的计数界只涉及有限个固定编号。

取极限后的 (8) 除以 $`g_0`$，移项重排为
```math
 \boxed{\displaystyle
 0=\sum_{k\ne0}
 (1+\eta\mathbf1_{\{|k|=1\}})
 \frac{g_k-g_0}{(Y_1-Y_{k+1})(Y_0-Y_k)} .} \qquad (10)
```
验证时，把分式写成 $`1/(Y_1-Y_{k+1})-1/(Y_0-Y_k)`$。在 $`-m\le k\le m`$ 内将第一项平移一个编号，边界多出的两项为 $`O(1/m)`$；其余正好是相邻倒数力之差和两个最近邻的额外加权。原式绝对收敛，因为 $`Y_k=k+O(1)`$。

(10) 的权重和分母都是正的。因 $`g_0`$ 最大，只能每个 $`g_k=g_0`$。而 $`Y_k=k+O(1)`$ 强迫这个常数是 1。改取趋于下极限的子列，$`g_0`$ 最小，结论完全一样。所以 $`d_n/w_n\to1`$，再由 (9) 的尺度比对有限段求和，即得 (1) 第二式。

## 4. 在粒子处，平滑计数恰好少半个

取 $`X=Z_n`$，先固定 $`R\gt1`$，取 $`h=R w_n`$。这里要让窗口容纳多个粒子，才能把 (6) 的积分余项做到任意小。虽然这时一般位置的计数误差未必小，**在粒子处**却有
```math
 J_{Z_n}(R w_n)=n-\tfrac12+o(1)\qquad(n\to\infty,\ R\text{ 固定}). \qquad (11)
```
事实上，第 $`n`$ 项只贡献 $`1/2`$。对每个固定 $`k\gt0`$，编号 $`n-k`$ 和 $`n+k`$ 两项之和趋于
```math
 U_R(k)+U_R(-k)=1,
```
因为 $`U_h(t)=U_1(t/h)`$，且第二式已经证明。为交换配对和极限，先只看缩放距离不超过一个大半整数 $`T`$ 的点，由排序及第二式，最终恰有 $`|k|\le\lfloor T\rfloor`$ 这些编号。其余点与硬计数之差的绝对和，按 §3 的倍长计数界和 §2 的三次尾，至多为 $`O(R^3 T^{-3/2})`$，即使一侧已没有对应粒子也无妨。令 $`T\to\infty`$ 得 (11)。

另一方面，(6) 给出
```math
 J_{Z_n}(R w_n)=\Phi(Z_n)-\beta+O(1/R)+o_R(1),
```
这里 $`o_R(1)`$ 指固定 $`R`$、$`n\to\infty`$，而 $`O(1/R)`$ 的常数不依赖 $`R`$。先令 $`n\to\infty`$，再令 $`R\to\infty`$，得到
```math
 \Phi(Z_n)=n-\tfrac12+\beta+o(1)=n-\tfrac14-\tfrac{\eta}{2}+o(1).
```
这就完成了 (1)。

**范围。** 这里没有交换有限行长与粒子编号的两个极限，也没有把 $`\eta`$ 随编号增长的情形包括进来。相位的两部分来源不同：$`-1/2`$ 来自在一个粒子处平滑时它只算半个，$`(1-2\eta)/4`$ 来自 (4) 中乘在导数前面的系数。仅由宏观密度不能读出后者。
