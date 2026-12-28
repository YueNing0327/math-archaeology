# 第二支的分母：为什么乘一个 7 就够了

[两列响应核](ring-depth-growth.md) · [固定输入的深度检测器](ring-edge-depth-finite.md) · [齐次系数](ring-edge-jets.md)

固定 $`d\ge4,\ w=3d`$，取深度检测器 $`D_d`$，省略权重零投影。这里只证明第二支特有的局部引理。沿用
```math
 V_j=\frac{2^j(3j)!}{\prod_{i=1}^j(6i+1)},\qquad
 J_r(z)=\sum_{j\ge0}V_j\binom{3j+r}{r}z^j,\qquad z=e^2 .
```
对 $`F_w,G_{w,u}`$ 取下列输入条件：系数在 $`\mathbb Z_{(7)}`$，变量 $`X_i=S_0^{i-1}S_i`$ 的次数为 $`i`$，两式齐次于 $`w-1,w-2-u`$；模 7 后 $`\deg_z S_i\le1`$，$`S_0=1+5z,\ S_1=1/2`$，且
```math
 S_0^2\mid F_w(X),\qquad
 G_{w,0}(1,0,\ldots)=-691\cdot 2^{d-4}/9 .
```
后两式在模 7 意义下使用。第二式来自[权 12 起步的交换子通式 (1)](ring-slope-commutator.md)。设
```math
 R_b=\sum_{u=0}^{w-2}J_{u+3}S_0^{u+2}G_{w,u}(X)
    -\frac32 S_0F_w(X)\left(\frac43+2z\partial_z\right)J_1 .
```

**结论。** $`7R_b`$ 各项均可模 7，且
```math
 H(z)=\frac{7R_b}{S_0^2}\bmod 7
 \quad\text{是次数不超过 }w\text{ 的多项式，}\qquad
 H(4)=4\cdot2^{d-4}\ne0\pmod7.
```
于是 $`\mathrm{ord}_z R_b\le w`$。按第二支换元前后首个非零项的位置关系，若 $`D_d b_k`$ 的首个非零阶为 $`w+2\mathrm{ord}_z R_b`$，则它不超过 $`3w=9d`$。这只保证存在这样的阶，不保证每个阶都非零。

## 1. 长尾中没有更多的分母 7

对 $`q=7^a,\ a\ge1`$，分子 $`(3j)!`$ 中 $`q`$ 的倍数有 $`\lfloor3j/q\rfloor`$ 个，分母中只有 $`i\equiv(q-1)/6\bmod q`$ 才会命中，个数至多 $`\lceil j/q\rceil`$。用各次幂的倍数计数相减再求和就是 $`v_7(V_j)`$。

* 若 $`q\le j`$，则 $`\lfloor3j/q\rfloor-\lceil j/q\rceil\ge1`$。
* 若 $`q\gt j`$，分母至多命中一次；出现净损失必须有 $`3j\lt q\le6j+1`$。该区间内至多有一个 7 的正次幂。

所以 $`j\ge7`$ 时，单是 $`q=7`$ 的盈余就能补足可能的损失。对 $`3\le j\le6`$，分母只命中 $`i=1`$ 的一个 7，分子至少含一个 7。因此 $`V_j`$ 在 $`j\ge3`$ 时都属于 $`\mathbb Z_{(7)}`$。剩下 $`V_0=1,\ 7V_1=12,\ 7V_2=2880/13`$，故
```math
 7J_r(z)\equiv
 5\binom{r+3}{r}z+4\binom{r+6}{r}z^2\pmod7 .
```
特别地，$`\binom93=84`$ 及 $`\binom71=7`$ 都消去了第二项，于是
```math
 7J_3\equiv2z,\qquad
 7J_1\equiv6z,\qquad
 7\left(\frac43+2z\partial_z\right)J_1\equiv6z\pmod7 .
```
最后一个导数项并非零，消去它还要用到 $`F_w`$ 的整除性。

## 2. 先除公因子再数次数

在模 7 的多项式环内，$`7R_b`$ 的求和项均含 $`S_0^2`$，校正项还多含一个 $`S_0`$。除去 $`S_0^2`$ 之后，求和项的次数至多为 $`2+u+(w-2-u)=w`$，校正项的次数至多为 $`1+(w-1)-1=w-1`$。这里用到 $`\deg_z X_i\le i`$。由于 $`S_0(0)=1`$，此除法也不改变首个非零项位置。

令 $`z=4`$，此时 $`S_0=0,\ X_1=4,\ X_i=0`$（$`i\ge2`$）。只有 $`u=0`$ 的求和项留下，由齐次性
```math
 H(4)=2\cdot4\cdot4^{w-2}G_{w,0}(1,0,\ldots)
      =4\cdot 2^{d-4}\quad\text{于 }\mathbb F_7 .
```
最后用了 $`4^3=1`$、$`-691/9=1`$ 在模 7 下成立。特别地，模 7 多项式的次数上界就给出原有理级数的消失阶上界，无须假设原级数收敛。
