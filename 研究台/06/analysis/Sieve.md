# 把素数放回计数：再去掉一个根号对数

[多标签斜率与差分估计](Elementary.md) · [相位主文](README.md) · [本辑](../README.md)

**定理。** 固定 $`A>0`$。若 $`C_n(X;t)`$ 有 $`s>0`$ 个不同非负整数根，且 $`t>0`$ 的最大代数共轭 $`T`$ 满足 $`T\le n^A`$，则

```math
 \boxed{s=O_A(\sqrt n).}
```

有整根就自动有代数性与正实共轭，见[主文第 6 节](README.md)。这里比较的是最大共轭与 $`n`$，不是只用眼前这一个实参数作比较。

前篇估计所有整数 $`m`$ 中有多少使 $`k`$ 靠近 $`m^2`$ 的正倍数，最后却只需要素数 $`m`$。把整数上界和素数下界比较，损失了对数。以下用经典的 Selberg 上界筛思想，两边都数素数。为使论证可独立核对，筛权和误差都在这里给出。

## 1. 一个适合等差数列的平方权

取 $`Z>1`$，记 $`\mu`$ 为 Möbius 函数、$`\varphi`$ 为 Euler 函数。只取 $`1\le r,d\le Z`$。置

```math
 G=\sum_{r\le Z}\frac{\mu(r)^2}{\varphi(r)},\qquad
 y_r=\frac{\mu(r)}{\varphi(r)G},\qquad
 \lambda_d=d\sum_{j\le Z/d}\mu(j)y_{dj},\qquad
 W(m)=\left(\sum_{d\mid m,\ d\le Z}\lambda_d\right)^2 .
```

有 $`G\ge\sum_{l\le Z}1/l\ge\log Z`$：把 $`1/l`$ 按不同素因子之积 $`r`$ 分组，放开 $`l`$ 的上界，该组之和恰为 $`\prod_{p\mid r}1/(p-1)=1/\varphi(r)`$。于是 $`\lambda_1=1`$，$`|\lambda_d|\le d`$。特别地，$`W`$ 非负，且对每个素数 $`p>Z`$ 都有 $`W(p)=1`$。

记 $`[d,e]`$ 为最小公倍数。由 $`\sum_{r\mid l}\varphi(r)=l`$，再用 $`\sum_{j\mid l}\mu(j)=\mathbf1_{l=1}`$ 反演，得

```math
 \sum_{d,e\le Z}\frac{\lambda_d\lambda_e}{[d,e]}
 =\sum_{r\le Z}\varphi(r)
    \left(\sum_{\substack{d\le Z\\r\mid d}}\frac{\lambda_d}{d}\right)^2
 =\sum_{r\le Z}\varphi(r)y_r^2=\frac1G .
```

因此在任意实区间 $`I`$，按公倍数展开，整倍数的计数误差至多为常数，故

```math
 \sum_{m\in I\cap\mathbb Z} W(m)=\frac{|I|}{G}+O(Z^4). \tag{1}
```

这里 $`|I|`$ 为区间长度，开闭端点均可。粗略误差来自 $`(\sum_{d\le Z}|\lambda_d|)^2=O(Z^4)`$。

## 2. 素数平方的正倍数

固定 $`0<c<1,\ B\ge3`$。设 $`1\le k\le P^B`$，$`1\le n\le c^2P^2/2`$。下面证明，对某个只依赖 $`B`$ 的 $`\nu>0`$，

```math
 \#\{p\in[cP,P]:p\ \text{素数},\ p^2\le k,\ k\bmod p^2<n\}
 \ll_{c,B}\frac{n}{P\log P}+P^{1-\nu} . \tag{2}
```

选 $`Z=P^\theta`$。$`\theta>0`$ 只依赖 $`B`$，取得足够小，具体要求见下。对充分大的 $`P`$，区间中的每个素数都超过 $`Z`$。

若 $`k\le P^{5/2}`$，按正倍数 $`b`$ 分段。由[前篇第 2.1 节](Elementary.md)，$`k-n<bm^2\le k`$ 与 $`cP\le m\le P`$ 的交集总长 $`O_c(n/P)`$，段数 $`O_c(P^{1/2})`$。逐段用 (1)，得到

```math
 O_{c,B}\left(\frac{n}{P\log P}+P^{1/2+4\theta}\right).
```

若 $`k>P^{5/2}`$，记 $`w=n/(c^2P^2)`$。当 $`w\ge1/8`$ 时，在整段用 (1) 已足够。以下设 $`w<1/8`$。取 $`R=\lceil B+2\rceil`$。令 $`\eta>0`$ 是[前篇第 2.2 节 (4)](Elementary.md)中把指数上限换为 $`B+2`$ 后的节省量。取

```math
 0<\theta<\min\{1/16,\ 1/(2(B+2)),\ \eta/8\}.
```

对 $`l=[d,e]\le Z^2`$，令 $`Q=P/l`$，则

```math
 Q^{5/2}<k/l^2\le Q^{B+2},\qquad Q\ge P^{1-2\theta}.
```

把 $`m`$ 限于 $`l`$ 的倍数，写成 $`m=lj`$。对每个整数 $`1\le b\le P^{1/(16R)}`$，前篇 (4) 在区间 $`[cQ,Q]`$ 适用于实参数 $`k/l^2`$：该估计不要求参数是整数。于是

```math
 \left|\sum_{\substack{cP\le m\le P\\ l\mid m}} e(bk/m^2)\right|
 \ll_{c,B} Q^{1-\eta}\le P^{1-\eta},\qquad e(x)=\exp(2\pi i x).
```

把平方权展开，误差按绝对值相加，得到

```math
 \left|\sum_{cP\le m\le P} W(m)e(bk/m^2)\right|
 \ll_{c,B} Z^4 P^{1-\eta}. \tag{3}
```

取 $`M=\min(\lfloor P^{1/(16R)}\rfloor,\lfloor1/(4w)\rfloor)`$。命中时 $`k/m^2`$ 距整数小于 $`w\le1/(4M)`$，故[前篇第 2.3 节](Elementary.md)的非负核 $`K_M(k/m^2)`$ 至少为 $`4M/\pi^2`$。用 $`W(m)K_M(k/m^2)`$ 加权，零频率用 (1)，其余频率用 (3)，再除以 $`4M/\pi^2`$，命中素数至多

```math
 O_{c,B}\left(\frac{P}{M\log P}+\frac{Z^4}{M}+Z^4 P^{1-\eta}\right).
```

代入 $`1/M\ll w+P^{-1/(16R)}`$ 和 $`\theta`$ 的选择即得 (2)，例如可取 $`\nu=\min(1/4,1/(16R),\eta/2)`$。

## 3. 为什么这就够了

取足够小的固定 $`c>0`$，使 $`[cP,P]`$ 内至少有 $`c_0P/\log P`$ 个素数，$`c_0>0`$ 固定。这只用[初等素数估计](../IntegerRoots.md)。令 $`P=C\sqrt n`$，其中大常数 $`C`$ 稍后确定。若 $`s\ge P`$，取 $`C`$ 充分大使 $`cP>\sqrt n`$ 且 $`n\le c^2 P^2/2`$。至多一个这样的素数整除参数的代数次数 $`d\le n`$。对其余每个素数，由[前篇第 1 节](Elementary.md)，除至多

```math
 2(\lfloor n/p\rfloor+1)\le 2P/(cC^2)+2\le s/2
```

个例外根之外的全部整根都满足 (2) 中的两个命中条件。双计数知有某一个整根至少命中 $`c_0P/(3\log P)`$ 个素数。

由谱位置 $`k\le T+2\sqrt{nT}+n`$，可在选取 $`C\ge1`$ 之前就固定 $`B=\lceil 2\max(A,1)+3\rceil`$。因此 (2) 适用，且其隐含常数与 $`C`$ 无关。除以 $`P/\log P`$ 后得到

```math
 c_0/3\le O_{c,B}(C^{-2}+P^{-\nu}\log P).
```

先选定足够大的 $`C`$，再令 $`n`$ 足够大，矛盾。定理得证。

**界限。** 这个论证去掉了一个对数损失，没有声称平方根最佳，也没有把任意大的共轭限制成多项式。对不受限制的无理参数，仍须接上[相位与格链](README.md)；对不受限制的有理参数，仍须接上[短乘积](../IntegerRoots.md)。
