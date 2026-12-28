# 一次跨过 B 权，只把首次变化提前 δ 阶

[物理点的延迟读出](ring-anchor-transfer.md) · [小哈密顿量](ring-clock-hamilton.md) · [种子](ring-pulse-seed.md) · [末段切割](ring-pulse-cuts.md) · [流的有限复核](verify_ring_pulse_flow.py)

**切割本身的权重**和**它能让核的首次变化提前几阶**可以不同。一直用原物理核 $`K_0`$、初值 $`y=0,\ b=-1/4`$。$`b`$ 是动量，$`B`$ 是切割权重。

## 1. 两把切割与两个次数

取一把权 $`w`$ 的非平凡李括号或同权线性组合 $`X`$，在物理点 $`P_X(0)y=P_X(0)b=0`$，使得
```math
 J_0(y,y+h)=\mathcal V_X K_0
  =\gamma V^{w+m}h^m+O(h^{m+1}),\qquad
 V=(1-\tau y)^{-1},\quad\tau=3/2,\quad \gamma\ne0 .
```
这是[同权线性选择](ring-anchor-transfer.md)得到的偶数 $`m`$，不必知道其具体值。$`X`$ 负责消去底域。

第二把是权 $`B`$ 的非平凡李括号或同权线性组合 $`Y`$，不要求消去底域。按[哈密顿量约定](ring-clock-hamilton.md)，在**一般对称核**上有 $`\deg_b S_Y\le D`$，在**物理核**上满足
```math
 S_Y(y,b)=s(y)b^d+s_{d-1}(y)b^{d-1}+\cdots,\qquad
 s=uV^{B-d},\quad u\ne0 .
```
要求 $`d`$ 奇，$`\delta=d-1\ge2`$，且
```math
 D<2\delta,\qquad B>2\delta . \qquad (1)
```
$`S_Y`$ 只涉及 $`k_j(y)`$ 及其空间导数，$`j\le B`$。赋 $`k_j^{(l)}`$ 权 $`j+l`$、动量权 1，基本场齐次，$`[h^j]\mathcal V_Y K`$ 权 $`B+j`$，泊松括号的空间求导与动量求导相互抵消次数，故括号归纳仍为多项式且无负权变量。[可用种子](ring-pulse-seed.md)为 $`B=49,\ d=15,\ \delta=14,\ D=27`$。

## 2. 完整流的线性化

用形式时间 $`t`$ 沿 $`Y`$ 的场移动核及位置动量：
```math
 \begin{aligned}
 \partial_t K_t(y,y')&=S_t(y,(K_t)_y)+S_t(y',(K_t)_{y'}),\qquad
 S_t=S_Y[K_t],\\
 \partial_t y_t&=-\partial_b S_t(y_t,b_t),\qquad
 \partial_t b_t=\partial_y S_t(y_t,b_t).
 \end{aligned} \qquad (2)
```
核方程固定两端，点方程跟着移动。给初态加平方为零的变分 $`\epsilon X`$：核变化为上述 $`J_0`$，点变化为零。记核的一次变分为 $`J(t)`$，$`J_i=\partial_t^i J(0)`$。

**引理。** 若 $`m-k\delta\gt B`$，则到第 $`k`$ 阶为止，点的一次变分及 $`S_t`$ 的系数一次变分都为零，且
```math
 \begin{aligned}
 M_i&=m-i\delta,\qquad
 J_i(y,y+h)=g_i(y)h^{M_i}+O(h^{M_i+1}),\\
 g_i&=\gamma_i V^{w+iB+M_i},\qquad \gamma_i\ne0,\quad 0\le i\le k,\\
 g_{i+1}&=d\,s\,g_i'+M_i\,s' g_i . \qquad (3)
 \end{aligned}
```
这里的零变分不表示未加 $`\epsilon`$ 的 $`K_t`$ 或点不移动。

**证明。** 若已知到第 $`i`$ 阶的 $`J_j`$ 全部始于 $`h^{B+1}`$ 或更晚，则它们在 $`k_2,\ldots,k_B`$ 及其任意空间导数上为零。因此 $`S_t`$ 的系数变分到该阶为零，点方程的一次变分是零初值的齐次方程。对核方程求变分时只剩
```math
 \partial_t J=L_t J,\qquad
 L_t=A_t\partial_y+(C_t-A_t)\partial_h,\qquad
 \begin{cases}
 A_t=S_{t,b}(y,(K_t)_y),\\
 C_t=S_{t,b}(y+h,(K_t)_{y'}).
 \end{cases} \qquad (4)
```
此式只用到已证明系数变分为零的时间阶。算子中的 $`\partial_y`$ 固定 $`h`$，原核的第一个端点偏导则是 $`\partial_y-\partial_h`$。

先求 $`L_0`$。两端动量为 $`-h^{-1}+O(h)`$、$`h^{-1}+O(h)`$。$`S_Y(y,K_y)+S_Y(y+h,K_{y'})`$ 无极点，由 $`h^{1-d}`$ 的系数得 $`2s_{d-1}+s'=0`$。于是
```math
 A_0=d s\,h^{-\delta}+O(h^{1-\delta}),\qquad
 C_0-A_0=s' h^{1-\delta}+O(h^{2-\delta}).
```
第二个系数由 $`d s'+2(d-1)s_{d-1}=s'`$ 得到。故 $`L_0`$ 最多把首阶降低 $`\delta`$，作用在 $`g_i h^{M_i}`$ 上的首项正是 (3)。其标量因子为
```math
 \gamma_{i+1}=\tau u\gamma_i
 \big(d(w+iB+M_i)+M_i(B-d)\big)\ne0 .
```

**为什么后来长出的高动量项不破坏这个计算？** 对 $`a\ge1`$，$`\partial_t^a L_t|_0`$ 不能仍用物理次数 $`d`$，但可用一般次数 $`D`$。核两端偏导始终只有简单极点，故两系数的极点阶至多 $`D-1`$，再计 $`\partial_h`$，整个算子至多降低 $`D`$ 阶。把 (4) 求 $`i`$ 次时间导数，凡有 $`a\ge1`$ 次落到算子上，所得阶至少
```math
 M_{i-a}-D=M_{i+1}+(a+1)\delta-D>M_{i+1}.
```
最后严格不等式用的正是 $`D\lt2\delta`$。只有 $`a=0`$ 给出 (3) 的首项。这也闭合了低阶系数变分为零的归纳。证毕。

## 3. 怎样在保留余词时使用它

记 $`C_N^*=[C_{N-1}]_N`$、$`H_N^*`$ 为[第一支未换元的最高权响应](ring-anchor-transfer.md)，即局部源 $`b-Hb`$。两者在收敛时间词 $`(j_1,\ldots,j_l)`$ 上分别读 $`U_{j_1}\cdots U_{j_l}`$ 作用到 $`y,-b`$。$`Y^k X`$ 指**先切 $`X`$，再把 $`Y`$ 作为导子复合 $`k`$ 次**，不是取 $`k`$ 次括号。

对固定剩余词 $`Z`$ 的分块算子 $`P_Z(0)`$，令 $`O_Z=P_Z(0)y`$ 或 $`P_Z(0)(-b)`$。由[标记字的插入式](ring-tower-ideal.md)，$`Y^k X`$ 后该词的系数为
```math
 D_X D_Y^k O_Z,\qquad D_L=\mathcal V_L+\{S_L,\cdot\}. \qquad (5)
```
每次插入在余词左侧形成一次对算子系数的变分加 $`P_L(0)`$ 左乘；按原切割的逆序从余词向回插，就得 (5)。这里 $`X,Y`$ 均为非平凡括号，无单 ζ 修正。前导零由分块常数项过滤，非空纯零词的正则化积分为零；末指标 1 对两个坐标只有常数贡献，前面再有非空前缀便为零。这些都是对一般核成立的恒等式，沿流求导仍成立。

(5) 就是对 (2) 中 $`O_Z`$ 的初态变分再取 $`k`$ 阶时间导数。设 $`M=m-k\delta\gt B`$。展开链式法则：

* 变分为 $`J_k`$、其他因子取时间零的项，恰是固定核上一阶变化 $`g_k h^M+\cdots`$ 的读数，点变化为零。
* 若变分只用 $`J_i,\ i\lt k`$，至少要有一个词指标达到 $`M_i\ge M+\delta`$。因为对一步代换，核变化始于 $`h^a`$ 时，位置与动量变化分别从 $`x^{-a-1},x^{-a}`$ 开始，见[两坐标公式 (4)](ring-anchor-transfer.md)。未取变分的其他因子作时间导数仍不改变这个指标限制。

取剩余权 $`n=M+l`$，$`l\ge1`$。第二类项的词深度至多 $`l+1-\delta\le l-1`$。第一类项的最大深度在位置上至多 $`l`$，在 $`-b`$ 上至多 $`l+1`$，具体最高深度的词由[末段切割](ring-pulse-cuts.md)给出。故只要读最高深度，就完全排除了流的所有交叉项。若 $`k=0`$，第二类为空。

## 4. 第一临界列中的乘积不能直接删掉

取 $`W=w+kB+M+l`$。按[最高权换元](ring-edge-depth-finite.md)，$`[a_W]_W`$ 是 $`-2(2/3)^W H_W^*`$、$`C_W^*`$ 的有理倍数和更低权 $`H_i^*,C_i^*`$ 的正权乘积之和。这里所有单项式的总权都为 $`W`$；权零响应已并入数值常系数。因 $`Y^k X`$ 不是导子，须核对乘积。

在任一 Leibniz 分配中，$`X`$ 落入某个因子，随后该因子获得 $`i\le k`$ 个 $`Y`$。若其剩余权为 $`a`$，该因子至少损失 $`M_i-1`$ 个深度单位，即深度至多 $`a-M_i+1`$；若 $`a\lt M_i`$ 则这一项为零（空余词也为零，因为点的一次变分为零）。若 $`i\lt k`$，即使其他因子全按权重计深度，乘积总深度仍至多 $`l+1-\delta`$。若 $`i=k`$，其他因子没有被切，至少一个是正权收敛值，深度比权重至少少 1，故总深度至多 $`l`$。此处用交错乘积不增总深度。线性 $`C_W^*`$ 项同样至多 $`l`$。因此深度 $`l+1`$ 的读数只剩 $`-2(2/3)^W H_W^*`$，没有遗漏乘积贡献。

## 5. 把离散的次数接成无缺口的区间

给定整数 $`n=W-w\ge m+1`$，唯一写成
```math
 n=m+k(B-\delta)+l,\qquad
 k\ge0,\quad 1\le l\le B-\delta .
```
令 $`M=m-k\delta`$，则 $`W=w+kB+M+l`$。只要
```math
 \boxed{M>B,\qquad M\ge 2l+2,} \qquad (6)
```
由[末段切割](ring-pulse-cuts.md)，$`Y^k X`$ 作用后的最高深度在 $`C_{W-1}`$ 和 $`a_W`$ 各有非零读数；$`s_{W-1}`$ 与 $`C_{W-1}`$ 只差有理数。故 $`X`$ 对三项的最高权分量都非零，也不消去各自的完整系数。消去底域、用可分性排除代数性的始终是第一把导子 $`X`$，不需要 $`Y`$ 及后续读数消去底域。

例如一个便于使用的充分区间是
```math
 m+1\le n\le (B/\delta)(m-2B-4).
```
因为 $`k\le(n-m)/(B-\delta)`$，此时 $`M\ge 2B+4`$，故 (6) 成立。精确的取整用[计数稿](ring-pulse-count.md)。整个窗口不需要无穷尾估计。

~~~text
python -B verify_ring_pulse_flow.py
python -B -O verify_ring_pulse_flow.py
~~~
