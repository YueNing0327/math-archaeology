# 六维小段：保留旧格的附加斜率

沿用[六维法向价格](six-normal.md) §§1–2 的 $`A,B`$。固定
```math
 c=\log2,\quad d=.157,\quad Q=1.04715,\quad M=1.0472,\quad
 P(w)=A(w)-B(-w),\qquad m(w)=P'(w).
```
因此 $`0\le m\le M`$。旧格的价格自变量从 $`w`$ 增加到 $`w+\Delta`$，以下界控制两个斜率之差，**不改动**同一对背景中新格自身的 $`P(w_{\mathrm{new}}+\Delta)-P(w_{\mathrm{new}})`$。这里的 $`H`$ 只是斜率包络，不是法向费用。

## 1. 固定自变量差，消去长度比

取 $`0\le u\le c,\ S=1+d+u`$，设 $`y\ge0`$ 且
```math
 0\le\Delta\le T(y,u):=y+(1-e^{-y})(u+d),\qquad
 V_\Delta=S+y-\Delta .
```
记 $`V(y,u)=1+e^{-y}(u+d)`$，于是 $`T=y+S-V`$。因 $`\partial_y T=V\gt0`$ 且 $`T(0,u)=0`$，存在唯一 $`y_*\in[0,y]`$ 满足 $`T(y_*,u)=\Delta`$。定义
```math
 H(t)=\max\{0,M-.52t,M-.067-.38t\},\qquad
 D(y,u)=SM-y-e^{-y}V(y,u)H(T(y,u)).
```
则对任意 $`w\in\mathbb R`$ 有
```math
 \boxed{\quad S m(w)-e^{-y}V_\Delta m(w+\Delta)-y
 \ \le\ D(y_*,u).\quad}\qquad (1)
```

证明第一步：固定 $`\Delta,u,w`$，左侧对 $`y`$ 的导数为
```math
 -1+e^{-y}(S+y-\Delta-1)m(w+\Delta)
 \le -1+M e^{1.851-2}<0 .
```
这里 $`S\lt1.851`$，而 $`e^{-y}(.851+y)`$ 在 $`y=.149`$ 取最大值；末步只须 $`e^{.149}\gt1+.149\gt M`$。故左侧可将 $`y`$ 降到 $`y_*`$。此时 $`V_\Delta=V_*:=V(y_*,u)\le S`$。置
```math
 W=\frac{S}{e^{-y_*}V_*}\ge e^{y_*},\qquad m_0=m(w),\qquad m_1=m(w+\Delta).
```
剩下只须
```math
 m_1+W(M-m_0)\ge H(\Delta).\qquad (2)
```

## 2. 低斜率靠长度比，高斜率靠负价拼接

零支显然。由 $`A`$ 凸、$`B''\le.52`$ 及 $`m`$ 连续分段光滑，$`m_1\ge m_0-.52\Delta`$；结合 $`W\ge1`$ 得 (2) 的第二支。

若 $`m_0\le j=.535`$，则 $`T(y_*,u)\le Sy_*`$，从而
```math
 (W-1)(M-m_0)\ge y_*(M-j)
 \ge\frac{\Delta}{1.851}(M-j)\ge .14\Delta .
```
加到 $`M-.52\Delta`$ 上已超过所需的第三支。若 $`w\ge0`$，则 $`m_1\ge m_0`$，也足够。

只剩 $`w\lt0,\ m_0\gt j`$。写 $`x=-w`$，取 $`t_a,t_1=4\log(1+j),t_2=5\log(1+Q)-c`$ 为原文的接点。此时 $`x\gt t_1`$，且即使跨过零点也有 $`m_1\ge B'(x-\Delta)`$。令
```math
 L(t)=B'(t)-.38t .
```
在负半轴 $`L\ge0`$。在 $`[0,1]`$ 上 $`L(t)=.35t^2-.06t^3-.38t`$ 凸，取 $`.65`$ 处的下切线，斜率 $`-.00105`$，在右端的值为 $`-.11597`$。在 $`[1,t_a]`$ 上 $`L`$ 递增，因为负价的二阶导数 $`K_1\gt.518`$；在 $`[t_a,t_1]`$ 上 $`L`$ 递减，且
```math
 L(t_1)>.535-.38\cdot1.7142>-.1164 .
```
在 $`[t_1,t_2]`$ 上，$`B''`$ 的两支分别至少为 $`(1+j)/4`$ 和 $`2/5`$，均大于 $`.38`$，所以 $`L`$ 又递增，且
```math
 L(t_2)<1.04715-.38\cdot2.889<-.0506 .
```
此后 $`L`$ 递减。故若 $`x-\Delta\le t_2`$，则 $`L(x)-L(x-\Delta)\lt.0658`$；若 $`x-\Delta\gt t_2`$，此差非正。两种情形均有
```math
 m_0-m_1\le B'(x)-B'(x-\Delta)<.38\Delta+.0658 .
```
这即给出 (2) 的第三支，完成 (1)。注意 $`B'(x)\gt j`$ 的严格条件：不能把高斜率分支的这条差值界直接用于初始线性增坡段。

**前缀外的格。** 在[同步填充](nine-marginal.md)中，若所加的格没有同时落在两个最优前缀内，实际乘数可写成 $`S-e_0,V_\Delta-e_1`$，其中 $`e_i`$ 为 $`0`$ 或 $`c+d`$，且最右最优前缀只向右移动，故 $`e_0\ge e_1`$。先把新背景中的旧格斜率降为 $`\widetilde m_1=\min(m_1,m_0)`$。这只放大待估量，因为 $`V_\Delta-e_1\gt0`$。式 (2) 对此截断仍成立：若截断生效，则左侧至少为 $`M`$。第一步的导数比较也不变。因此
```math
 (S-e_0)m_0-e^{-y}(V_\Delta-e_1)m_1-y
 \le S m_0-e^{-y}V_\Delta\widetilde m_1-y
 \le D(y_*,u),
```
首步用了 $`e_0m_0\ge e^{-y}e_1\widetilde m_1`$。这样不需要假设所有旧格的斜率沿填充都在下降。

## 3. 复算

[verify_six_small_slope.py](verify_six_small_slope.py) 只用标准库分数。以 $`2\mathrm{atanh}((x-1)/(x+1))`$ 的正项级数至 39 次及几何尾界包围对数，核对接点次序、导数范围及上述有理比较。没有对旧标签、截长比或 $`\Delta`$ 采样。

~~~sh
python -B verify_six_small_slope.py
~~~
