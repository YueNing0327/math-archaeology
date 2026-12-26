# 两层拆线以后，有限维的额外费用有多大？

本篇证明从[压底图的估计](ramp-projection.md)回到任意形状时，新增的代价能由[预留的两层余量](ramp-slack.md)完全支付。每个方向的边际可以极小；不能假定各方向的流量可比。

## 1. 结论和记号

固定目标维数 $`n=m+1\ge4`$。单行所在的实际维数可为 $`2\le N\le n`$，即便合并了坐标也保留原 $`m`$ 和窗口。令
```math
c=\log2,\quad d=1/6,\quad \tau=1/m,\quad
0<\varepsilon\le\frac1{10000m},\qquad
P(u)=\min((u-\tau)_+,3m)-\min((-u-1)_+,3).
```
$`\Psi(u)=1+u+\varepsilon P(u)`$。用[压底投影定理](ramp-projection.md)的假设 (N)，并设 $`p_*\le p\le5.076`$。对正象限内的有界集合 $`H`$，第 $`i`$ 向截线 $`I`$ 的修正长度为
```math
L_i=|I|\exp[-\delta(I)/|I|],\qquad
\delta(I)=\min_{s\ge0}(c|I\setminus[0,s]|+d|[0,s]\setminus I|).
```
所有截长都按过当前点的截线取值。对任一严格正系数的齐次幂根行 $`w`$，令 $`G=\mathbb E\partial_i w(U)`$，$`q_j=\mathbb E U_j\partial_j w(U)`$，其中 $`U_i=1`$，其余独立均匀于单位区间。结论是
```math
\boxed{\quad
P_i^+(H)\ge G|H|+\sum_{j\ne i}q_j C_{ij}(H),
\qquad C_{ij}(H)=\int_H\Psi\left(\log\frac{L_j}{L_i}\right).
\quad}
\qquad (1)
```
$`P_i^+`$ 计所有正端点费，不收零点。只须检验有界网格并。下文证明也适用于有界可测集、几乎每根 $`i`$ 向截线模零是有限区间并的情形。

## 2. 相比极限证明只多出一项

沿用[两层单行证明](../limit-closure/alternate.md)的构造及式 (2) 的标量 $`z,h,h_2,k,s`$。对每条 $`i`$ 线，令 $`l=|I|,\ v=\delta(I)/(2c)`$，两层的高度分别为 $`l-v`$ 和 $`v`$，称为 $`H_1,H_2`$。第二层的投影估计**不变**，第一层改用[斜率修正后的投影定理 (3)](ramp-projection.md)。

固定除第 $`i,j`$ 轴外的坐标，将空片略去。将平面同倍缩放，使非空 $`i`$ 线的底集 $`D`$ 长度为 1。令 $`E=\{v\gt0\}`$，$`b=|E|`$，$`V_2=\int_E v`$；所有这些字母只指本片。记
```math
\begin{aligned}
\psi(l)&=1-l+l\log l,\qquad W=\int_D\psi(l),\\
\mathcal H^*&=-\int_H\log L_j,\qquad
\Delta=\int_D\delta(I)=2cV_2,\qquad
U^*=W+b^2+\mathcal H^*-\Delta,\\
\mathcal P(H)&=\int_H P(\log(L_j/L_i)).
\end{aligned}
```
此时 $`L_j\le1`$，所以 $`\mathcal H^*\ge0`$。$`H_1`$ 中对应量另记 $`\mathcal H_1^*,\mathcal P(H_1)`$，并置 $`W_1=\int_D\psi(l-v)`$。定义
```math
\Xi=U^*-h(W_1+\mathcal H_1^*)-h_2 T_\gamma(H_2)-k b^2+sV_2 .
```

原证明把最后的总差额下界化为每片的 $`\Xi`$，用 $`r_0q\pi_j`$ 作为非负权重求和取平均。现在目标多收 $`\varepsilon\mathcal P(H)`$；第一层的投影损失 $`M_j(D)-C_{ij}(H_1)`$ 则比原来少 $`\varepsilon\mathcal P(H_1)`$。由于这一损失在权重内的系数恰为 $`h`$，**只需证明**
```math
\Xi\ge\varepsilon\big[\mathcal P(H)-h\mathcal P(H_1)\big] .
\qquad (2)
```
这里 $`0\lt h\lt1`$。无需知道不同平面的 $`z`$ 或形状是否相关。还原尺度时双方均按面积缩放。

## 3. 三个基本估计

**对数窗口。** 因 $`P`$ 在 $`[-1,\tau]`$ 上为零且是 1-Lipschitz，
```math
|P(u)|\le(|u|-\tau)_+,\qquad
r(|\log r|-\tau)_+\le m\psi(r)\quad(r>0).
\qquad (3)
```
第二式在 $`r\ge1`$ 时，除以 $`r`$ 并写 $`x=\log r`$，只需 $`m(e^{-x}-1+x)\ge x-1/m`$。两边之差最小值为 $`(m-1)\log(m/(m-1))-1+1/m\ge0`$。在 $`r\lt1`$ 时左侧的相对余量更大，因为 $`e^x-e^{-x}\ge2x`$ 对 $`x\ge0`$ 成立。于是
```math
\begin{aligned}
|\mathcal P(H)| &\le mW+\mathcal H^*+\Delta,\\
|\mathcal P(H_1)| &\le mW_1+\mathcal H_1^*,\\
|\mathcal P(H)| &\le m\widetilde W+\mathcal H^*,\qquad
\widetilde W=\int_D e^{\delta(I)/l}\psi(l e^{-\delta(I)/l}).
\end{aligned}
\qquad (4)
```
第一行把 $`-\log L_j`$ 和 $`\delta(I)/l`$ 单独提出，第二行用第一层本身贴底，第三行直接在 $`r=L_i`$ 处用 (3)。

**两层之差。** 在原线和等长初始区间之间插入 $`\delta`$ 的最优比较区间，三角不等式给出
```math
|I\triangle[0,l]|\le 2\delta(I)/d,\qquad
|H\triangle H_1|\le(4c/d+1)V_2<18V_2 .
```
若两条线为 $`I,J`$，长度 $`l,l'\gt0`$，由 $`|\delta(I)-\delta(J)|\le c|I\triangle J|`$，得
```math
\min(l,l')\,|\log L(I)-\log L(J)|\le(1+2c)|I\triangle J|.
```
对数部分用 $`\min(l,l')|\log(l/l')|\le |l-l'|`$，分数部分先比较分子，再用 $`\delta\le c l`$ 比较分母即可。对 $`H\cap H_1`$ 分别沿两轴积分此界；对称差上用 $`|P|\le3m`$。因此
```math
|\mathcal P(H)-\mathcal P(H_1)|
\le [3m+2(1+2c)]\,18V_2\le 84m V_2.
\qquad (5)
```

**交叠与截长。** 由[两层证明 (5)、(6)](../limit-closure/alternate.md)，
```math
\mathcal H^*\ge \min\left\{\frac{(1-b)(-\log(1-b))}{bd},\frac{-\log b}c\right\}\Delta,\quad
\mathcal H_1^*\le(1+d/(2c))\,\mathcal H^*\le\tfrac98\mathcal H^* .
\qquad (6)
```
$`b=0`$ 时 $`\Delta=0`$；$`b=1`$ 时第一式只给非负。特别地，$`\mathcal H^*\ge(1-b)\Delta/c`$，因为 $`-\log u\ge1-u`$ 且 $`d\lt c`$。故
```math
U^*\ge W+b^2-b\Delta+(1-c)\mathcal H^*
\ge b(1+b-2^b)+(1-c)\mathcal H^* .
\qquad (7)
```
第二步在坏线上用 $`\psi(l)\ge bc\,l+1-2^b`$ 和 $`\delta(I)\le cl`$。而
$`1+b-2^b\ge(1-c)b(1-b)`$，可用 $`2^b=1+cb+\sum_{j\ge2}(cb)^j/j!\le 1+cb+(1-c)b^2`$。于是
```math
U^*\ge0,\quad \mathcal H^*\le4U^*,\qquad
b\ge1/4\ \Longrightarrow\ b(1-b)\le14U^* .
\qquad (8)
```

## 4. 小相对价与大相对价分别支付

[预留余量证明](ramp-slack.md)给出的两档下界为（该文的 $`W`$ 包含 $`\mathcal H^*`$，此处已按 §2 的定义展开；该文的 $`1/100`$ 预留比例不是此处的坡度 $`\varepsilon`$）
```math
\Xi\ge
\begin{cases}
\big[(1-h)(W+\mathcal H^*)+V_2\big]/100,&0<z\le3,\\
U^*/100,&z\ge3 .
\end{cases}
\qquad (9)
```

**第一档。** 由 (4)、(5) 及 $`\Delta=2cV_2`$，
```math
|\mathcal P(H)-h\mathcal P(H_1)|
\le (1-h)|\mathcal P(H)|+h|\mathcal P(H)-\mathcal P(H_1)|
\le 85m\big[(1-h)(W+\mathcal H^*)+V_2\big].
```
这一步要保留 $`1-h`$：它在 $`z`$ 趋零时也趋零，不能用与 $`z`$ 无关的正数替代。

**第二档，$`b\le1/4`$。** 由 (6) 有 $`\mathcal H^*\ge2\Delta`$，故 $`W\le U^*`$、$`\Delta\le U^*`$、$`\mathcal H^*\le2U^*`$。再由 (4)、(5)，
```math
|\mathcal P(H)-h\mathcal P(H_1)|
\le mW+\mathcal H^*+\Delta+84m\,\Delta/(2c)\le 66m U^* .
```

**第二档，$`b\ge1/4`$。** 展开 $`\widetilde W`$，得
```math
\widetilde W=W-\Delta+\int_E(e^{\delta(I)/l}-1)
\le U^*+b(1-b)\le15U^* .
```
而对 $`f_1=l-v,\ f_2=v`$，有
```math
(l-v)\log(l-v)+v\log v\le l\log l-2cv
```
（对 $`v/l\in[0,1/2]`$，二元熵在连接两端的弦之上）。于是
```math
W_1\le W_1+b\int_E\psi(v/b)
\le W+b^2-\Delta-(\log b)V_2\le U^*,
```
末步用 (6) 在 $`b\ge1/4`$ 时给出 $`\mathcal H^*\ge-2(\log b)V_2`$。代回 (4)、(6)、(8)，有
```math
|\mathcal P(H)-h\mathcal P(H_1)|\le 16m U^*+\tfrac{17}8\mathcal H^*
\le19m U^* .
```

两档的系数都小于 $`100m`$。因为 $`\varepsilon\le 1/(10000m)`$，(9) 足以推出 (2)。至此任意截线都得到 (1)。

**另一个直接结果。** 固定 $`i,j`$，原始投影和额外投影本身也能付清边价：
```math
C_{ij}(H)\le M_j(D)+M_j(E).
\qquad (10)
```
两边之差在归一化片上是 $`U^*-\varepsilon\mathcal P(H)`$。对 $`b\le1/4`$ 直接用 (4) 第一行及本节估计；对 $`b\ge1/4`$ 用第三行及 $`\widetilde W\le15U^*`$。式 (10) 用于将面上固定为 1 的坐标并入齐次行。
