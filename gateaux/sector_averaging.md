# 四正四负的全部周期锁：在两条边刚好碰到时取等

[两链的密度公式](parity_locks.md) · [特例：每四阶锁两阶](sector_transfer.md) · [次指数贴边](boundary_matching.md)

四正四负，把奇、偶两链分别按周期上锁。若可动项要求的精度非常高，单有下确界还不够。本篇证明，对任意给定的、根极限存在的逐项误差表，下面的临界值**确能取到**。技术上的困难是：旋转后最需要的一条辅助射线，可能正好落在另一条未知边上，直接回传只得到自己不大于自己加常数。解决方法是在边上取一枚横跨两侧的小圆。

## 1　答案

第 0 阶起 $`s_k=(-1)^{\lfloor k/4\rfloor}`$。在第 $`b`$ 条链 $`k=2j+b`$，$`b=0,1`$，允许改变当且仅当 $`j\bmod m\in F_b`$。写 $`f_b=|F_b|`$，$`p=\min(f_0,f_1)/m`$。锁位要求 $`c_k=s_k`$，其余要求 $`|c_k-s_k|\le\epsilon_k`$，$`\epsilon_k\to0`$，沿自由位 $`\epsilon_k^{1/k}\to\rho\in[0,1]`$。记 $`J(c)`$ 为原点导数 $`k!M_kc_k`$ 的双侧代价。

```math
 \theta=\pi/4,\qquad
 \gamma=\min\{\pi p/2,\ (\theta-\arccos\rho)_+\},\qquad
 \boxed{\quad \min J(c)=\frac{2\cos(\theta-\gamma)}{1+\sin\gamma}.\quad}           \tag{1}
```

全部锁位或仅某一条链全锁时直接按 $`\gamma=0`$ 读。有限前缀可保留，全部符号也可保留。

下界分别用[两链密度障碍](parity_locks.md)与[无锁的精度障碍](exponential_tolerance.md)，取两者中较强的一条。若 $`\gamma=0`$ 用原串；若 $`\rho=1`$，用[一般次指数取等](boundary_matching.md)。具体说，对两链文的 $`o(1)`$ 见证先配自由位预算 $`\max(|c_k-s_k|,1/(k+1))`$，根极限为 1；[周期锁判据](periodic_locks.md)的下确界只看各类根极限，故对任何给定的同根极限趋零预算，贴边构造取到的正是 (1)。下文只须处理 $`0<\gamma<\theta`$。

## 2　准备两条边

置

```math
 \tau=\theta-\gamma,\quad \rho_0=\cos\tau\le\rho,\quad
 \omega=\pi/2-\gamma=\theta+\tau,\quad A=\sqrt{2/\rho_0},\quad
 \sigma=A\cos(\omega/2).
```

于是 $`0<2\tau<\omega`$，$`2/\sigma^2`$ 正是 (1) 的候选值。只需仿照[扇形回传 §§2–4](sector_transfer.md)证明下列统一估计。

取多项式 $`P`$，按该文式 (2) 给两个预算，即

```math
 \sum_{k\ {\rm 自由}}|p_k|k!M_k\epsilon_k/(k+1)^2\le1,\qquad
 \sup_t |P(it)|\,e^{-\sigma S(|t|)+4q(|t|) S(|t|)}\le1,
 \quad S(r)=\sqrt{r\log(e+r)} .
```

$`q`$ 在下面选，误差表上有限个零值可先换正数，最后还原（$`\rho>0`$）。取任一奇偶部 $`R`$，两个预算仍成立。记 $`Q`$ 为 $`R`$ 中的自由项。和前文一样，有与次数无关的径向界

```math
 \log |Q(z)|\le (A+e_0(r))S(r),\qquad |z|=r\to\infty ,
```

其中 $`e_0\to0`$；任何固定盘内也有统一常数界。因为预算的实际根极限 $`\rho`$ 不小于 $`\rho_0`$，引用原界时只把右端放大了。

按[指数精度 §3](exponential_tolerance.md)取

```math
 q(w)=\sum_{j\ge1}\frac{2^{-j}}{1+(w/R_j)^{1/8}},\quad
 F(w)=\big(A+e^{i(\pi/2-\tau/2)}q(w)\big)\sqrt{w}\sqrt{\log(e+w)},\quad
 H(r,v)=\operatorname{Re}F(re^{iv}).
```

让 $`R_j`$ 增长足够快，保证对充分大的 $`r`$，

```math
 q(r)\ge 2|e_0(r)|/\sin(\tau/2)+1/\sqrt{\log(e+r)} .
```

这样对 $`Q`$ 还留下严格余量。以 $`C,c>0`$ 表示与多项式无关、各处可变的常数。沿用[扇形回传式 (6)](sector_transfer.md)，有

```math
 \log|Q(re^{i\phi})|\le H(r,0)-c q(r) S(r)+C,\qquad
 \log|R(\pm ir)|\le H(r,\omega)+C,\qquad
 H(r,2\tau)\le\sqrt{2\rho_0}\,S(r)-c\sqrt r+C.                       \tag{2}
```

第一式对所有角度成立。至此只用到了自由项的界和原多项式在虚轴上的界。

## 3　从扇形内部控制两条边旁边的狭缝

设

```math
 M=\max\big(0,\ \sup_{r>0,\,\delta=\pm1}
        [\,\log|R(re^{i\delta\gamma})|-H(r,0)\,]\big).
```

这里 $`M`$ 是单个多项式的未知数。每个多项式的 $`M`$ 有限；若 $`M>0`$，由 $`|R(0)|\le1`$ 和无穷远的衰减，最大值在某固定半径处达到。对两侧用[扇形最大模式 (7)](sector_transfer.md)，即在上扇形考察
$`R(e^{i\gamma}w)\exp(-F(w)-M-i M\log w/\omega)`$，下扇形用共轭反射，得

```math
 \log|R(re^{\pm i(\gamma+v)})|
 \le H(r,v)+C+(1-v/\omega)M,\qquad 0\le v\le\omega.                 \tag{3}
```

由奇偶性，角度可按模 $`\pi`$ 读取。

**关于比较函数的三个事实。** 对充分大 $`r`$，

```math
 H_v(r,0)\le-cq(r)S(r),\qquad
 -CS(r)\le H_{vv}(r,v)\le-cS(r)\quad (|v|\le\omega),\qquad
 |H_v(r,0)|\le Cq(r)S(r).                                          \tag{4}
```

事实上 $`-q(r)/8\le rq'(r)\le0`$，$`r^2|q''(r)|=O(q(r))`$，同样的模估计对扇形内各角也成立（逐项对 $`1/(1+(w/R_j)^{1/8})`$ 求导）。在 $`v=0`$ 处，

```math
 H_v(r,0)=-\cos(\tau/2)
 \big[rq'(r) S(r)+q(r)r S'(r)\big],\qquad r S'(r)\ge S(r)/2 .
```

对二阶导，直接微分 $`\sqrt w\sqrt{\log(e+w)}`$，再除以 $`S(r)`$ 得 $`-e^{iv/2}/4+O(1/\log r)`$，其余含 $`q`$ 的贡献为 $`O(q(r))`$。$`\cos(v/2)`$ 有正下界，故 (4) 成立。

**旋转采样。** 记 $`h=\pi/m`$、$`f=f_b`$、$`l=m-f`$。在角 $`\gamma-v`$ 处，$`0<v<h/2`$，考察另外 $`l`$ 个角

```math
 \gamma-v+jh,\qquad 1\le j\le l .
```

它们都在 $`[\gamma+v,\pi-\gamma-v]`$，因为 $`fh\ge2\gamma`$。将 $`R-Q`$ 在这 $`l`$ 个角的值写成各个锁定余类之和，矩阵为 $`(e^{ijh(2r+b)})_{1\le j\le l,\,r\notin F_b}`$，即互异非零节点的连续幂 Vandermonde 矩阵。故 $`R-Q`$ 在原角的值由这些值线性给出，系数只依掩码。下边取负角及负旋转，同理。若 $`l=0`$ 就只有 $`Q`$。

每个新角到实轴的夹角都是 $`\gamma+v'`$，$`v'\ge v`$。由 (4) 的单调性及紧区间有界，$`H(r,v')\le H(r,v)+C`$。同时由 (2)(4)，取足够小的固定 $`c_1>0`$，在 $`0\le v\le c_1 q(r)`$ 上有

```math
 \log|Q(re^{i\phi})|\le H(r,v)+C.
```

因为该范围 $`H(r,0)-H(r,v)\le C S(r)(q(r)v+v^2)`$，能用 (2) 第一式的严格余量支付。故用 (3) 估所有旋转后的 $`R`$，再将 $`Q`$ 加回，得到

```math
 \log|R(re^{\pm i(\gamma+v)})|
 \le H(r,|v|)+C+(1-|v|/\omega)M
 \qquad (|v|\le c_1 q(r)).                                        \tag{5}
```

取 $`c_1<h/2`$ 且小于 $`\gamma,\omega`$。此式与 (3) 的差别是：**$`v`$ 也可以为负**。

## 4　跨过边界取平均

假设 $`M>0`$，在 $`r`$、某个符号 $`\delta`$ 达到它。将

```math
 z\longmapsto R(r e^{i\delta\gamma} e^z)
```

的对数模在零点与小圆 $`z=x+iy=\lambda e^{it}`$ 上的均值比较，其中 $`\lambda=c_2 q(r)>0`$。取 $`c_2`$ 足够小，因为 $`|r q'(r)|\le q(r)/8`$，圆上 $`q(re^x)`$ 与 $`q(r)`$ 一致可比，故整圈可用 (5)。圆上的 $`|v|`$ 就是 $`|y|`$。写 $`\langle\cdot\rangle`$ 为圆周平均，得

```math
 H(r,0)+M
 \le\left\langle H(re^x,|y|)\right\rangle+C+
       \left(1-\frac{2\lambda}{\pi\omega}\right)M .                   \tag{6}
```

去掉绝对值，$`\langle H(re^x,y)\rangle=H(r,0)`$，因为这是 $`F(r e^z)`$ 的实部。对大 $`r`$，由 (4) 在 $`|v|\le c_2 q(r)`$ 上仍有 $`H_v(re^x,v)\le-cq(r)S(r)`$，只须把 $`c_2`$ 再取小。故下半圆把 $`y`$ 换成 $`|y|`$ 后，均值至少降了 $`c\lambda q(r)S(r)`$。由 (6) 得

```math
 c\lambda q(r) S(r)+\frac{2\lambda}{\pi\omega}M\le C .
```

但 $`q(r)^2 S(r)\to\infty`$。因此 $`M`$ 不可能在任意大的 $`r`$ 上取到。余下有界半径上 $`H`$ 一致有界，$`\lambda`$ 有正下界，代回 (6) 便得 $`M\le C'`$。这个界不依赖多项式。正是跨边平均处理了 $`fh=2\gamma`$ 时仅在边上做旋转所遇到的等号。

## 5　从角度回到锁住的导数

在 (3) 取 $`v=2\tau`$，由 (2) 和刚得的统一界，

```math
 |R(re^{\pm i(\theta+\tau)})|
 \le C\exp(\sqrt{2\rho_0}\,S(r)-c\sqrt r).
```

四正四负在每条奇偶链上是两项 $`e^{\pm ik\theta}`$ 的线性组合。对 $`k!`$ 的积分转过 $`\pm\tau`$，用 $`\cos\tau=\rho_0`$，恰好落在[扇形回传 §4](sector_transfer.md)的同一个估计中：把该节 $`\rho`$ 换成 $`\rho_0`$，得到 $`|\sum p_k k!M_k s_k|\le C`$。再将泛函从两个预算的直和子空间延拓。第一分量只含自由指标，故锁住的全部阶**精确不动**；第二分量给出同一条函数，归一化增长率至多 $`2/\sigma^2`$。自由位的误差至多 $`C\epsilon_k/(k+1)^2`$，有限个超限项直接用多项式还原。即得 (1)。

本篇只需两条链有共同根极限的版本；若各链有各自的根极限，可分别按本链的自由率和精度计算，再取两值的较大者，因为奇偶投影不增加代价且两个结果相加的代价至多取大。

## 6　整个代价区间

如果至少有一个自由余类，令 $`D_*`$ 是式 (1) 右边，则

```math
 \{J(c):c\text{ 合规}\}=[D_*,\ \max\{\sqrt2,2\rho\}] .
```

没有自由位时只剩原价。上界是因为改动的归一化系数根上极限至多 $`\rho`$，代价至多 $`2\rho`$。若 $`2\rho<\sqrt2`$，由反向相减，全部代价都等于 $`\sqrt2`$。否则先用一半预算达到最低值，根极限不变。对任意 $`D_*<u\le2\rho`$，再只在自由位加

```math
 \frac12\epsilon_k\left(\frac{u}{2\rho}\right)^k .
```

这份改动非负，根上极限恰为 $`u/2`$；由[同号判据](endpoint_jets.md)代价恰为 $`u`$。与更便宜的部分相加，代价一定是 $`u`$。这同时证明了区间内没有空缺。将误差表预先截到 $`1/2`$，原来的符号就全保留。
