# 欧氏位置权：逐层补差的证明

本篇只处理 $`w(x)=\|x\|_2`$。与[相邻比例法](cube-symmetric.md)不同，这里保留上一轮[二维构造](../teichmuller/lab/weighted-area.md)中“一侧用尽额度，另一侧由相容性补齐”的思路。维数增加后，不再猜一个势函数，而是逐层补足剩余截面上的总通量。证明只涉及实变量积分。

## 1. 要构造什么？

令 $n\ge2$，$`r=|x|_2`$。对有界 Lipschitz 域 $E$，要证明

```math
\int_{\partial E}r\|\nu\|_1\,dS\ge C|E|,\qquad
C=n\int_{[0,1]^{n-1}}\sqrt{1+|u|_2^2}\,du .
```

常数取自中心立方体直接积分。只要造出 Lipschitz 场 $X$，满足 $`\mathrm{div}\,X=C`$ 几乎处处且 $`|X_i|\le r`$，用散度定理就完成。一般有限周长集合的截断及唯一性另见[主证明第 5 节](cube-symmetric.md)。

在排序锥 $`x_1\ge\cdots\ge x_n\ge0`$ 内，试取

```math
X_i=r-d_i(x_1,\ldots,x_i),\qquad d_1=0 .
```

第一坐标把全部额度用完。为什么其余分量**只减不加**就能补齐散度？答案在每一步的两个单调量里。

## 2. 用截面平均强制下一步

第 $i$ 步，$`2\le i\le n`$。固定前缀 $`x_1,\ldots,x_{i-1}`$，记

```math
m=n-i+1,\quad T=x_{i-1},\quad a^2=\sum_{j\lt i}x_j^2,\quad
S=\sum_{j\lt i}x_j,\quad B=C+\sum_{j\lt i}\partial_j d_j .
```

先在开锥内算。前缀分量的散度已确定，还需 $`H_i=B-S/r`$。尾部的 $m$ 个坐标暂不排序，全部在 $[0,t]$ 内变化，$`0\lt t\le T`$。写

```math
R_t(u)=\sqrt{a^2+t^2|u|_2^2},\quad
I(t)=\mathbb E_{\mathrm{face}}R_t,\quad
J(t)=\mathbb E_{\mathrm{cube}}R_t^{-1},\quad
L(t)=\mathbb E_{\mathrm{face}}R_t^{-1}.
```

cube 是 $`[0,1]^m`$ 上的均匀平均，face 是第一坐标置 1、其余坐标均匀的平均；$`m=1`$ 时面平均即端点值。定义

```math
\boxed{d_i(t)= I(t)-\frac{t}{m}\left(B-SJ(t)\right).}
```

这里 $`d_i(t)`$ 隐含固定前缀。它恰好使

```math
\int_{[0,t]^m} H_i\,dy
=m\int_{[0,t]^{m-1}} X_i(t,z)\,dz . \qquad (1)
```

左边是整个尾立方体需要的散度，右边是上侧各面的通量。式中 $`X_i(t,z)=\sqrt{a^2+t^2+|z|^2}-d_i(t)`$，无需规定尾部 $z$ 的顺序。$`i=1`$ 时以 $`H_1=C,\ X_1=r`$ 起步，式 (1) 正是常数 $C$ 的定义及齐次性。

## 3. 为什么接缝和最后一层没有漏项？

对 (1) 求 $t$ 导数，用对称性除以 $m$：

```math
\int_{[0,t]^{m-1}}(H_i(t,z)-\partial_i X_i(t,z))\,dz
=(m-1)\int_{[0,t]^{m-2}}X_i(t,t,z')\,dz' .
```

当 $`m\gt1`$，左边正是下一层在上端的剩余总量。比较下一层 (1)，$`X_i`$ 和 $`X_{i+1}`$ 在交界的平均相同；而其差 $`d_{i+1}-d_i`$ 不依赖更后面的坐标，所以**逐点**相同。特别地，第 $i$ 层的上端满足 $`d_i(T)=d_{i-1}`$。当 $`m=1`$，直接将一维 (1) 求导，得 $`\partial_n X_n=H_n`$，散度恰为 $C$。

## 4. 两个单调量

对积分求导，或对 $`\int_{[0,t]^m}r^{-1}`$ 按上边界求导，得

```math
J'(t)=\frac m t (L(t)-J(t))\le0,\qquad
\left(\frac{I(t)}t\right)'=-\frac{a^2 L(t)}{t^2}.
```

故 $`(d_i/t)'=-a^2L/t^2+(S/m)J'\lt0`$。从上端 $`d_i(T)=d_{i-1}\ge0`$ 反推，$`d_i(t)\ge0`$，且 $`t\lt T`$ 时严格。

另设 $F(t)=m(I(t)-a)/t+S J(t)$，则 $`d_i-a=t(F-B)/m`$。利用每个前缀坐标都不小于 $t$，有 $St\le a^2$。于是

```math
F'(t)=\frac m{t^2}\big[a-a^2 L(t)-St(J(t)-L(t))\big]
\ge\frac m{t^2}\big[a-a^2 J(t)\big]\gt0.
```

由上一步归纳 $`d_i(T)=d_{i-1}\le a`$，故 $F(T)\le B$，得到 $`d_i(t)\le a`$。因此 $`0\le X_i\le r`$。若 $`x_i\lt x_1`$，前面至少有一次严格下降，严格性从那一层传到本层，故 $`X_i\lt r`$（非零点）。

## 5. 延拓与低维回算

在 $`x_1\gt0`$ 的闭排序锥上，式中的 $`R_t`$ 在第 2 步以后都有正下界 $`x_1`$。$`d_i`$ 的原公式不除以 $t$，故在各非零边界点可由积分递推光滑延拓；$`d_i(0)=a`$，该坐标分量为零。所有分量一次齐次，单位球闭扇区上的导数有界。并列坐标由第 3 节匹配，零坐标可作奇反射。因此用符号和置换拼成全空间 Lipschitz 场，无接缝附加散度。

二维时，在 $x\ge y\ge0$ 有 $`X_1=\sqrt{x^2+y^2}`$，而

```math
X_2=Cy-x\,\mathrm{arsinh}(y/x).
```

这恰是平面构造中未饱和的另一方向。三维时沿完全相同的平均规则再多做一次即可，$`C=\sqrt3+4\mathrm{arsinh}(1/\sqrt2)-\pi/6`$。见[区间验算](cube-numerics.md)。

**可迁移的招法。** 若能让两个候选法向通量的差在交界上不依赖剩余坐标，通量守恒的平均恒等式就可以提升成逐点相容性。对于换权重、换截面的推广，必须分别重查这一点和两条单调性，不能只保留守恒。
