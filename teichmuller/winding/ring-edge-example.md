# 把 Airy 前沿搬到直线：总能量误差多少才够小？

没有圆洞，也不必精确达到最小能量。先把 $`N`$ 个点放在实线上，规定
```math
 x_1<\cdots<x_N,\qquad
 H_N(x)=\frac N4\sum_i x_i^2-\sum_{i<j}\log(x_j-x_i).
```
外场把粒子往中间拉，对数斥力不让它们重合。记唯一最小点为 $`p`$，总能量差为 $`\varepsilon=H_N(x)-H_N(p)`$。这里**不除以** $`N`$ 或 $`N^2`$。

**结论。** 对 $`0\le\varepsilon\le1`$ 和任意 $`N\ge2`$，有绝对常数 $`C`$ 使
```math
 \boxed{\displaystyle \max_i|x_i-p_i|\le C N^{-2/3}\sqrt{\varepsilon}.} \qquad (1)
```
所以只要总能量差为 $`o(1)`$，对每个固定编号 $`j\ge1`$，
```math
 \boxed{\displaystyle
 \frac{N^{2/3}(2-x_{N+1-j})}{(3\pi/2)^{2/3}}
 \ \longrightarrow\ \frac{|a_j|}{(3\pi/2)^{2/3}}.} \qquad (2)
```
这里 $`a_j`$ 是 $`\mathrm{Ai}`$ 从原点向左数的第 $`j`$ 个零点。左端反射后同样成立。这与[奇环前沿](ring-airy.md)用了同一把尺子，**包括原点**，不需要拿第一粒子去对齐。

* 在任意平移的格子 $`b_N+h_N\mathbb Z`$ 上要求所有粒子互异，若 $`h_N=o(N^{-3/2})`$，则**每个格点最小解**也满足 (2)。这是充分条件，未声称网格门槛最优。
* 若仅把总能量差限制为 $`O(1)`$，就可移动最外点，改变 (2) 的第一个极限而完全不动第二个。甚至允许的正常数再小也一样。所以按**总能量差这一项**保证 (2) 时，$`o(1)`$ 不能统一放宽成有界。

精确连续最小点对应经典 Hermite 零点。该处 Airy 渐近早已知道，参阅 [NIST DLMF 18.16.17–18](https://dlmf.nist.gov/18.16#E17)，其中横坐标需乘 $`\sqrt{2/N}`$。下文从头给出本例需要的证明，重点是把精确基准转给别的点列，而不是把基准的渐近当成新发现。

## 1. 可单独复用的能量转移引理

把外场换成任意可微函数之和 $`\sum_i V_i(x_i)`$，假设 $`V_i(t)-\kappa N t^2/2`$ 凸，$`\kappa\gt0`$ 固定，保留相同的对数斥力。假定精确最小点 $`p`$ 满足一致的上界
```math
 p_j-p_i\le D\left(\frac{j-i}{N}\right)^\alpha,\qquad i<j,\quad 0<\alpha<1 . \qquad (3)
```
则当 $`\varepsilon\le1`$ 时
```math
 \max_i|x_i-p_i|\le C_{\kappa,D,\alpha} N^{-\alpha}\sqrt{\varepsilon}.
```
不要求近优点自身有任何间距估计。这个引理只**传递**已知的显微极限，不根据 (3) 猜测它的形状。

**证明。** 记 $`\delta_i=x_i-p_i`$，$`r_{ij}=(x_j-x_i)/(p_j-p_i)`$，$`f(r)=r-1-\log r`$。减去最小点的一阶项（总和为零），得到
```math
 \varepsilon\ge\frac{\kappa N}{2}\sum_i\delta_i^2+\sum_{i<j}f(r_{ij}). \qquad (4)
```
二次外场 $`V_i(t)=Nt^2/4`$ 时取 $`\kappa=1/2`$，这是等式。因各项非负且 $`f(4)\gt1`$，有 $`0\lt r_{ij}\lt4`$，从 $`f''(r)=1/r^2`$ 得 $`f(r_{ij})\ge (r_{ij}-1)^2/32`$。故
```math
 \sum_{i<j}\frac{(\delta_i-\delta_j)^2}{(p_i-p_j)^2}\le32\varepsilon. \qquad (5)
```

固定一个粒子，在编号轴上从它出发，每次把所含连续区间加倍，最后一步不足则只加到覆盖全体为止。若相邻两次的区间为 $`I\subset J`$ 且 $`|I|=m,\ |J|\le2m`$，则 (3)、(5) 给出
```math
 \left|\bar\delta_I-\bar\delta_J\right|^2
 \le\frac1{|I||J|}\sum_{u\in I,v\in J}(\delta_u-\delta_v)^2
 \le 64\varepsilon D^2(2m/N)^{2\alpha}/m^2 .
```
对 $`m=1,2,4,\ldots`$ 把平方根相加，因为 $`\alpha\lt1`$，总和至多为常数乘 $`\sqrt\varepsilon N^{-\alpha}`$。最后全体的平均位移由 (4) 至多为 $`\sqrt{2\varepsilon/\kappa}/N`$。这就证明了引理。

只看外场的强凸性，单个点仅能控制到 $`N^{-1/2}\sqrt\varepsilon`$，比目标尺度还大。真正补上精度的是**每个放大层次上所有点对的相对位移代价**。若只有凸性而无统一强凸性，上述证明仍控制减去全体平均后的位移，却不能凭空确定原点。

## 2. 精确基准的有限方程、间距和密度

回到二次外场。能量在碰撞或逃向无穷处趋于无穷，在有序区域严格凸，故唯一最小点存在。令 $`P(z)=\prod_i(z-p_i)`$。由平衡条件
```math
 \sum_{\ell\ne i}\frac1{p_i-p_\ell}=\frac N2p_i
 \quad\Longrightarrow\quad
 P''-NzP'+N^2P=0.
```
确实，$`P''(p_i)/(2P'(p_i))`$ 是左侧的和，而多项式方程左侧至多 $`N-1`$ 次且有 $`N`$ 个零点。令 $`S=\sqrt{4+2/N}`$，$`\psi(z)=e^{-Nz^2/4}P(z)`$，则
```math
 \psi''+q_N(z)\psi=0,\qquad q_N(z)=\frac{N^2}{4}(S^2-z^2). \qquad (6)
```
所有零点都在 $`(-S,S)`$ 内。否则从最右零点往右，$`\psi`$ 为正且凸，不可能趋零；左边同理。

若在一段上 $`q_N\ge\omega^2\gt0`$，则该段每超过 $`\pi/\omega`$ 的长度至少要遇到一次零点。直接写 $`\psi=R\sin\theta,\ \psi'=\omega R\cos\theta`$，就有 $`\theta'=\omega\cos^2\theta+(q_N/\omega)\sin^2\theta\ge\omega`$。取 $`d=p_j-p_i`$，在这两点之间正中的半段，$`q_N\ge N^2d/8`$。该半段至多有 $`j-i-1`$ 个零点，故
```math
 \frac{d}2\,N\sqrt{d/8}\le\pi(j-i).
```
这正给出 (3) 的 $`\alpha=2/3`$ 情形，从而得 (1)。反过来取 $`\omega=NS/2`$，由 $`\theta'\le\omega`$ 知相邻根至少相距 $`2\pi/(NS)`$。

同样，在 $`(-2,2)`$ 的任意紧子区间做有限分割，每小段分别用 $`\sqrt{q_N}`$ 的最小值和最大值作频率，所得零点计数与长度乘频率除以 $`\pi`$ 相差至多一个端点误差（分别作为下、上界）。先除以 $`N`$ 令 $`N\to\infty`$，再细分，即得经验分布极限
```math
 \rho(x)=\frac1{2\pi}\sqrt{4-x^2},\qquad -2<x<2.
```
由于积分为 1，质量不可能留在外面。特别地，右端长 $`s`$ 的区间质量为 $`\frac{2}{3\pi}s^{3/2}+O(s^{5/2})`$，所以按预计粒子数约为 $`u^{3/2}`$ 的约定，坐标应取 $`u=N^{2/3}s/(3\pi/2)^{2/3}`$。这解释了 (2) 的归一化，但**还没有确定第一粒子的位置**。

## 3. 钉住端点：正半轴衰减选出 Airy 解

令 $`t=N^{2/3}(z-S)`$，$`F_N(t)=\psi(S+N^{-2/3}t)/\psi(S)`$。由 (6)，
```math
 F_N''(t)=\left(\frac S2t+\frac{t^2}{4N^{2/3}}\right)F_N(t),\qquad F_N(0)=1 .
```
在 $`t\ge0`$ 上它为正、凸、递减至零。写 $`A(t)=\mathrm{Ai}(t)/\mathrm{Ai}(0)`$。只用 [Airy 方程](https://dlmf.nist.gov/9.2#E1)及[正半轴衰减](https://dlmf.nist.gov/9.7#E5)，对 $`F_N'A-F_N A'`$ 求导并积分，有
```math
 F_N'(0)-A'(0)=-\int_0^\infty
 \left[(S/2-1)t+\frac{t^2}{4N^{2/3}}\right]F_N(t)A(t)\,dt
 =O(N^{-2/3}).
```
因为 $`0\lt F_N\le1`$，$`S/2-1=O(1/N)`$，而 $`A`$ 乘任意多项式仍可积。无穷端的两项都消失。由方程写成一阶系统后在任意固定紧区间上积分并用 Grönwall 不等式，$`F_N,A`$ 连同一阶导数之差均为 $`O(N^{-2/3})`$。Airy 零点均为单根，故各固定零点附近恰有一个对应零点，紧区间其余部分也没有额外零点。于是
```math
 p_{N+1-j}=S+a_j N^{-2/3}+O_j(N^{-4/3}).
```
结合 (1)，得到有限误差的版本
```math
 \left|N^{2/3}(2-x_{N+1-j})-|a_j|\right|
 \le C\sqrt\varepsilon+O_j(N^{-1/3}).
```
注意 $`N^{-1/3}`$ 来自把 $`S`$ 换成 2，不是真正的格点误差。

## 4. 真正改成格点优化，以及能量误差的反例

需要两个有限恒等式：
```math
 \sum_{\ell\ne i}\frac1{(p_i-p_\ell)^2}
 =\frac{N^2}{12}(4-p_i^2)-\frac N3,\qquad
 \sum_{i<j}\frac1{(p_i-p_j)^2}=\frac{N^2(N-1)}8. \qquad (7)
```
第一式用 $`P'''(p_i)/P'(p_i)`$ 计算两次：由多项式方程求导得 $`N^2p_i^2+N-N^2`$，按乘积展开得三倍的“一次倒数和的平方减二次倒数和”。第二式用 $`\sum_i p_i^2=N-1`$，后者只需把平衡条件乘 $`p_i`$ 求和。

**格点。** 将 $`p_i`$ 各自舍到最近格点得到 $`y_i`$。若 $`h_N=o(N^{-3/2})`$，由 §2 的间距下界，充分大时仍严格有序，且各 $`|r_{ij}-1|\le1/2`$。故 $`f(r_{ij})\le 2(r_{ij}-1)^2`$。对 $`y`$ 使用 (4) 的等式与 (7)，得到
```math
 H_N(y)-H_N(p)\le N^2h_N^2/16+N^2(N-1)h_N^2/4=o(1).
```
格点最优解的能量只会更小，于是 (1)、(2) 适用。无需假定逐点取整本身就是格点最优解。允许格点能量比格点最优再高 $`o(1)`$ 也无妨。

**尖锐性。** 只把 $`p_N`$ 向右推 $`v=\eta N^{-2/3}`$，$`\eta\gt0`$ 固定。所有变化的比值都是 $`1+v/(p_N-p_i)\gt1`$。由 $`f(1+s)\le s^2/2`$（$`s\ge0`$）以及 (7)，
```math
 \varepsilon\le\frac N4v^2+\frac{v^2}2
 \left(\frac{N^2}{12}(4-p_N^2)-\frac N3\right),\qquad
 \limsup\varepsilon\le\frac{|a_1|}{6}\eta^2 .
```
反过来，只看最后一对就知 $`\liminf\varepsilon\ge f(1+\eta/(a_1-a_2))\gt0`$。这不改变宏观半圆密度，也不影响第二个及更深的点，却把第一个点的未除常数坐标改成 $`|a_1|-\eta`$。所以总能量差有界并不足够；任给正预算，取小而固定的 $`\eta`$ 就能做到在预算内偏离。

## 5. 复算与边界

[有限复核](verify_ring_edge_example.py)用整系数递推和有理数区间隔离 Hermite 根，核对网格舍入、式 (7)、能量差上界以及最右根向 Airy 值靠近的数值例子。运行：

~~~text
python -B verify_ring_edge_example.py
~~~

这里没有从平方根密度直接推出普适性，也没有把奇环的最坏点优化当成这条直线上的总能量优化。可复用的是 §1：当某个模型已有可验证的精确基准时，能量、编号间距和平均平移这三项控制可以把显微定位转给近优解。
