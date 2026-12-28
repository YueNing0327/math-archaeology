# 相邻排斥趋于无穷：首隙归一后，刻度变成调和数

[有限权重族与绝对坐标](ring-edge-family.md) · [随权重移动](ring-edge-motion.md) · [格点模型](ring-edge-grid.md) · [固定权重的大编号相位](ring-edge-phase.md)

把相邻点之间的对数排斥权重从 1 加到 $`1+\eta`$，其他点对仍取 1。令 $`A_i(\eta)`$ 为[加权前沿稿](ring-edge-family.md)中首点为 0、首隙为 1 的那列位置，$`U_i(\eta)`$ 为同稿的绝对坐标。记 $`H_0=0`$，$`H_j=\sum_{l=1}^j1/l`$。

**结论一：相对位置。** 对每个固定编号 $`i`$，
```math
 \boxed{\displaystyle
 \lim_{\eta\to\infty} A_i(\eta)=H_{i-1},\qquad
 \lim_{\eta\to\infty}[A_{i+1}(\eta)-A_i(\eta)]=\frac1i .} \qquad (1)
```
前几处是 $`0,1,3/2,11/6,25/12,\ldots`$。不必先让粒子数趋于无穷再加强权重：二次束缚的连续最优解和格距 $`h\le C/N`$ 的全局格点最优解，只要 $`N,\eta_N`$ **同时**趋于无穷，按各行自己的首隙归一，就有同一极限。两者不需要指定增长速度之比。

**结论二：绝对位置。** 在先取无限前沿的绝对坐标中，$`U_i(\eta)`$ 对每个固定编号都趋于 $`-\infty`$。结合[运动稿](ring-edge-motion.md)的连续严格递减性，**每个位置都恰好穿过一次原点**，且穿过的临界权重依次严格增加，趋于无穷。这并不声称强加权的有限行仍可以用固定权重下的宏观端点定标。 [第一处临界值的有理包围](ring-edge-crossing.md)。

## 1. 一个同时适用于有限行和无限列的判据

下面考虑一系列行，权重 $`\eta\to\infty`$，行长 $`N\to\infty`$；也允许每行本身就是无限列。行内坐标归一为 $`z_1=0,z_2=1`$，严格递增。设
```math
 d_i=z_{i+1}-z_i,\qquad b_i=1/d_i,\quad b_0=0,\qquad
 P_i=\sum_{j\ne i,i+1}\frac1{(z_i-z_j)(z_{i+1}-z_j)} .
```
无限列要求各 $`P_i`$ 有限。每行给定同一个非负数 $`\kappa`$，可随行变化。假设每个固定 $`i`$ 上有
```math
 \boxed{\displaystyle
 \frac{\kappa+P_i}{\eta}
   =b_i(2b_i-b_{i-1}-b_{i+1})
           +\frac{2b_i^2}{\eta}+o(1)b_i^2 .} \qquad (2)
```
则
```math
 b_i\longrightarrow i,\quad z_i\longrightarrow H_{i-1},\quad
 \frac{\kappa+P_i}{\eta}\longrightarrow0 . \qquad (3)
```

**为什么是 (2)？** 在未归一化的有限行 $`x`$ 上记首隙为 $`\delta`$，原始间距为 $`D_i=x_{i+1}-x_i`$，$`T_i`$ 为[加权前沿稿](ring-edge-family.md)的总排斥力。若
```math
 D_i(T_{i+1}-T_i)=k_N D_i^2+o(\eta),\qquad k_N\ge0,
```
则取 $`z_i=(x_i-x_1)/\delta,\ \kappa=k_N\delta^2`$ 就是 (2)：互相排斥给 $`2(1+\eta)`$，其余普通点给 $`-d_i^2 P_i`$，额外两邻给 $`-\eta d_i(b_{i-1}+b_{i+1})`$。若在无限前沿上，取 $`z_i=A_i(\eta)`$、$`\kappa=0`$，则由[相位稿 (8)](ring-edge-phase.md)或相邻有限部相减，(2) 精确成立。因此只要证明这个判据，就已包括 (1)。

### 1.1. 只能先证明间距倒数的凹性

(2) 左边非负，故
```math
 b_{i-1}+b_{i+1}\le (2+o(1)) b_i .
```
从 $`b_1=1`$ 出发，每个固定的 $`b_i`$ 一致有正的上下界：用本处不等式向右推上界，用下一处向回比得下界。沿任意子列可再取子列，使每个 $`b_i\to c_i\gt0`$，同时由首式使 $`(\kappa+P_1)/\eta\to q\ge0`$。

现在 $`c_0=0,c_1=1`$，且 $`c_i`$ 是非负凹序列。增量若有一次为负，以后就会把序列拖到负数，故 $`1\le c_i\le i`$。于是每个固定编号的位置极限满足
```math
 \lim z_j=\sum_{l<j}\frac1{c_l}\ \ge H_{j-1}.
```
这一步不要求有限行的间距已经单调。

### 1.2. 远点留下的力差，所有固定位置必须共用

不能因为 $`\eta`$ 很大就把 $`P_i/\eta`$ 直接扔掉，毕竟行长也在增大。固定 $`i`$，只考虑 $`j\gt m\gt i+1`$，则两个求和项的比是
```math
 \frac{z_j(z_j-1)}{(z_j-z_i)(z_j-z_{i+1})}
 =1+O_i(1/z_j)
```
（$`m`$ 充分大后对充分靠后的行一致）。由于 $`P_1/\eta`$ 有界、$`\lim z_{m+1}\ge H_m`$，两段尾和除以 $`\eta`$ 后之差的绝对值上极限至多 $`O_i(1/H_m)`$。前 $`m`$ 项各自有限，除以 $`\eta`$ 后消失。先让行序号增大，再让 $`m\to\infty`$，得
```math
 (\kappa+P_i)/\eta\longrightarrow q\quad\text{对每个固定 }i .
```
因此在 (2) 中取极限，
```math
 (c_i-c_{i-1})-(c_{i+1}-c_i)=q/c_i\ge q/i.
```
若 $`q\gt0`$，增量至少按调和级数累积下降，最终为负，矛盾。故 $`q=0`$，全部增量都等于 1。这就证明了 (3)，且所有子列答案相同。这里调和级数的发散既排除了远尾的残余作用，也决定了最后的刻度。

## 2. 精确平衡时，多少个间距都近似调和？

若 (2) 对包括 $`i=1`$ 在内的所有间隙编号精确成立（右端没有 $`o(1)b_i^2`$），可给定量界。令
```math
 L=\min(N,\eta)
```
（无限行取 $`L=\eta`$），设 $`L`$ 充分大。则
```math
 \boxed{\displaystyle
 \kappa+\sum_{j>1}z_j^{-2}\lesssim \frac{\eta}{\log L}.} \qquad (4)
```
还有绝对常数 $`\epsilon\gt0`$，使得对 $`1\le i\le L^\epsilon`$，
```math
 \boxed{\displaystyle
 b_i=i\left(1+O\left(\frac{\log(i+1)}{\log L}\right)\right),\qquad
 z_i=H_{i-1}+O\left(\frac{\log^2(i+1)}{\log L}\right).} \qquad (5)
```
例如只要 $`\log(i+1)=o(\log L)`$，间距相对 $`1/i`$ 的误差就趋零；若要整个位置的**绝对**误差也趋零，(5) 给出的充分条件是 $`\log(i+1)=o(\sqrt{\log L})`$。

### 2.1. 截掉远点前先估算它们的总影响

取 $`m=\lfloor\sqrt L\rfloor`$，故 $`2m+1\lt N`$ 或行无限。令 $`\cosh\theta=1+1/\eta`$。由 (2)，
```math
 b_{i+1}-2\cosh(\theta)b_i+b_{i-1}
      =-\frac{\kappa+P_i}{\eta b_i}\le0.
```
以 $`b_0=0,b_1=1`$ 解此递推；每个负的右端对 $`b_j`$（$`j\gt i`$）的系数为正数 $`\sinh((j-i)\theta)/\sinh\theta`$。于是
```math
 b_j\le\frac{\sinh(j\theta)}{\sinh\theta}\lesssim j
 \qquad (j\le2m),
```
因为 $`\theta\le\sqrt{2/\eta}`$。记 $`v_i=b_i-b_{i-1}`$。对 $`m\le i\lt2m`$ 有 $`v_{i+1}\le v_i+2b_i/\eta\le v_i+C/m`$，故
```math
 0<b_{2m}\le b_m+m v_m+O(m),
```
从而 $`v_m\ge-O(1)`$。将 (2) 除以 $`b_i`$ 后从 1 加到 $`m-1`$，
```math
 \sum_{i<m}\frac{\kappa+P_i}{\eta b_i}
  =1-v_m+\frac2\eta\sum_{i<m}b_i=O(1).
```
对这些 $`i`$，每个 $`j\gt m`$ 都位于右侧，故 $`P_i\ge\sum_{j\gt m}z_j^{-2}`$。又 $`\sum_{i\lt m}1/b_i\gtrsim\log L`$，这就给出 (4) 的尾段与 $`\kappa`$ 之界。剩余 $`2\le j\le m`$ 的和至多为 $`m`$，可吸收进右侧。

### 2.2. 把总影响送回近处

在 $`i\le L^{1/6}`$ 的范围内，假设 $`b_j\ge j/2`$ 对 $`1\le j\le i`$ 都成立，则 $`z_{i+1}\le2H_i=O(\log L)`$。取 $`M=\lfloor L^{1/3}\rfloor`$。对 $`j\gt M`$，
```math
 z_j-z_{i+1}\ \ge \sum_{l=i+1}^M 1/b_l\ \gtrsim\log L,
```
所以 $`P_i`$ 在此段的和至多为常数乘 $`\sum_{j\gt M}z_j^{-2}`$。对 $`j\le M`$，每个间距都至少为常数乘 $`1/M`$，故相应的和至多为 $`O(M^2)`$（两侧分别求 $`\sum_{l\ge1}1/[l(l+1)]`$）。由 (4)，
```math
 \kappa+P_i\lesssim \eta/\log L.
```
于是对所有 $`j\le i`$，
```math
 |v_{j+1}-v_j|\ \lesssim\ j/\eta+1/(j\log L),\qquad
 |v_{i+1}-1|\ \lesssim\ \frac{\log(i+1)}{\log L}.
```
最后一步用 $`i^2/\eta\le L^{-2/3}`$。取绝对常数 $`\epsilon\in(0,1/6)`$ 足够小，则对 $`i\le L^\epsilon`$ 上式右端不超过 $`1/2`$。从 $`b_1=1`$ 归纳，假设 $`b_j\ge j/2`$ 在整个范围内都成立。把增量相加得 (5) 第一式；再将 $`|1/b_j-1/j|\lesssim\log(j+1)/(j\log L)`$ 相加得第二式。

## 3. 绝对位置与穿过零点的顺序

回到无限前沿 $`z_j=A_j(\eta)`$。沿用[加权前沿稿 (4)–(7)](ring-edge-family.md)中的 $`L(z),W(z),Q(z)=B(s-z)`$。这里 $`L(z)`$ 是函数，不再是 §2 的截断参数。记
```math
 S_p=\sum_{j\ge2}z_j^{-p},\qquad
 T=\sum_{j\ge2}\frac1{z_jz_{j+1}},\qquad
 G=\sum_{j\ge2}\frac{z_j^{-1}+z_{j+1}^{-1}}{z_jz_{j+1}} .
```
由于 $`z_1=0,z_2=1`$，
```math
 \begin{aligned}
 L(z)&=1/z+\eta-S_2z-S_3z^2+O(z^3),\\
 W(z)&=-1/z-1+T+(G-1)z+O(z^2).
 \end{aligned}
```
这些展开按每个固定权重取，只用常数项和一次项，不需余项对权重一致。由 $`Q=L'+L^2+2\eta W`$，
```math
 Bs=\eta^2-3S_2+2\eta(T-1),\qquad
 B=4S_3+2\eta(S_2+1-G). \qquad (6)
```
因 $`0\le T,S_3\le S_2`$ 及 $`G\ge0`$，(4) 给出
```math
 Bs=\eta^2(1+O(1/\log\eta)),\qquad
 0<B\lesssim \eta^2/\log\eta,\qquad s\gtrsim\log\eta .
```
固定 $`i`$，由 (1)，$`z_i`$ 有界。故
```math
 -U_i(\eta)
 =\frac{Bs}{B^{2/3}}\left(1-\frac{z_i}{s}\right)
 \gtrsim \eta^{2/3}(\log\eta)^{2/3}\longrightarrow\infty .
```
这只给向左移动的单侧速度界，不说该速度已是等价式。

由[运动稿](ring-edge-motion.md)，$`U_i(\eta)`$ 连续严格递减；且 $`U_i(0)=|a_i|\gt0`$。所以每个 $`i`$ 都有恰好一个 $`\eta_i`$ 使 $`U_i(\eta_i)=0`$。因 $`U_i(\eta)\lt U_{i+1}(\eta)`$，必有 $`\eta_i\lt\eta_{i+1}`$。若这些临界值有有限上界，那么在该上界处全部位置都非正，与[任一固定权重时 $`U_i`$ 趋于正无穷](ring-edge-phase.md)矛盾。因此 $`\eta_i\to\infty`$。

## 4. 有限行直接加强权重：实数和格点

考虑[格点稿](ring-edge-grid.md)的同一个模型
```math
 \mathcal E_N=\frac N2\sum_i(x_i-\bar x)^2
 -\sum_{i<j}\log(x_j-x_i)-\eta_N\sum_{i<N}\log(x_{i+1}-x_i).
```
取 $`N\to\infty,\ \eta=\eta_N\to\infty`$。实数最小点有 $`T_i=N(x_i-\bar x)`$，故 (2) 精确成立，$`\kappa=N\delta^2`$；(3)–(5) 直接适用。以下补充无限加权时的格点证明，不能直接套用格点稿里依赖权重上界的常数。

### 4.1. 单点移动与力差

设所有点在同一格距 $`h\gt0`$ 的格子上。先只要求每个合法的单点移动一格都不能降能，且 $`\delta/h\to\infty`$。沿用原始间距 $`D_i`$，令 $`p_{ij}=(x_i-x_j)(x_{i+1}-x_j)`$。在 $`D_i=D\ge2h`$ 处，分别尝试把两端向间隙内移一步，由[格点稿 (3)](ring-edge-grid.md) 得
```math
 N(D-h)+\frac1h\sum_{j\ne i,i+1}\log\left(1+\frac{h(D-h)}{p_{ij}}\right)
 +\frac{\eta}{h}\sum_g\log(1+h/g)
 \ \le\ \frac{2(1+\eta)}h\log\frac{D}{D-h}.
```
这里 $`g`$ 遍历现有的左右相邻间隙。各 $`\log(1+t)`$ 的 $`t\le1`$，因为 $`p_{ij}\ge h(D+h)`$ 且 $`g\ge h`$。由 $`\log(1+t)\ge t/2`$，对 $`\eta\ge1`$ 有
```math
 ND^2+D^2\sum_{j\ne i,i+1}1/p_{ij}\lesssim\eta,\qquad
 g\ge\frac{\eta D}{8(1+\eta)}\ge D/16.
```
最后一个估计用了**额外近邻项**。若只保留普通项，间距比常数会随权重恶化。

从第一道间隙出发，再向回比较，得每个固定 $`i`$ 有 $`D_i\asymp_i\delta`$ 且 $`D_i/h\to\infty`$。因此 $`N\delta^2\lesssim\eta`$，以及
```math
 \sum_{j\ne i}\frac{1+\eta\mathbf1_{\{|i-j|=1\}}}{(x_i-x_j)^2}
 \lesssim_i\eta/\delta^2 .
```
确实，靠左时 $`p_{ij}/(x_i-x_j)^2\le1+D_i/D_{i-1}`$，靠右时不超过 1；最近邻另用间距比。固定编号处两边都能移动，用[格点稿 (2)](ring-edge-grid.md)的两侧差商和泰勒余项便得到
```math
 |T_i-N(x_i-\bar x)|\lesssim_i h\eta/\delta^2,\qquad
 D_i(T_{i+1}-T_i)=ND_i^2+O_i(\eta h/\delta).
```
这正给 (2) 容许的 $`o(\eta)`$ 误差。因此 (3) 成立。本节不将 (4)、(5) 的定量界用于格点。

### 4.2. 为什么全局最优解的首隙跨越越来越多格？

恢复 $`h\le C/N`$，$`C`$ 固定。取任一格点全局最小解，减去均值，令 $`R=\max_i|x_i|`$。沿用[格点稿 §3](ring-edge-grid.md)移走最远端点、在固定区间挑新格点的比较。其候选位置和普通对数代价估计与权重无关；大 $`R`$ 时，增加的相邻对数代价至多为 $`O(\eta(\log(2R)+\log N))`$，因为至多删去两条旧边，新边长至少是 $`1/N`$。因此由最优性，
```math
 R^2\lesssim_C 1+\log(2R)+\frac{\eta}{N}(\log(2R)+\log N)
 \qquad (R\text{ 充分大}).
```
用 $`\log(2R)\lesssim R`$ 并解二次不等式，得
```math
 R\lesssim_C 1+\eta/N+\sqrt{\eta\log N/N}=o(\eta).
```
这一估计并不要求 $`R`$ 一致有界。最左点左移一格总是可行。只保留第一间隙的排斥收益，就有
```math
 (1+\eta)\log(1+h/\delta)
 \le -Nh x_1+(N-1)h^2/2\le C R+O_C(1/N).
```
所以 $`h/\delta\to0`$，可用 §4.1。这就验证了开头所说的无相对增长速度限制的格点结论。

## 5. 把参数补上一个端点

定义 $`A_i(+\infty)=H_{i-1}`$。由 (1) 及[有限权重族](ring-edge-family.md)的连续性、单射性，得到从扩充区间 $`[0,+\infty]`$ 到整列相对位置的逐坐标连续单射。新端点不与任何有限权重重合，因为调和数按 $`\log i`$ 增长，固定有限权重的刻度则与 $`i^{2/3}`$ 同阶。

因此对 §4 的实数或格点全局最小解，允许**任意**非负权重序列，包括无界而且不单调的序列：
```math
 \boxed{\begin{gathered}
 \text{所有固定编号的首隙归一位置均收敛}\\
 \Longleftrightarrow\
 \eta_N\text{ 在 }[0,+\infty]\text{ 中收敛}.
 \end{gathered}}
```
充分性按极限是否有限，分别用[格点稿](ring-edge-grid.md)和本页 §4。必要性是因为若参数有两个不同的子列极限，至少一个固定编号的位置会将它们区分开。特别地，得到 Airy 刻度当且仅当 $`\eta_N\to0`$，得到调和数刻度当且仅当 $`\eta_N\to+\infty`$。
