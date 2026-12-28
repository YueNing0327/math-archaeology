# 每三阶多一重？一条会回落的锯齿线

[几何问题](ring-edge-guide.md) · [上一问：深度是否有上限](ring-depth.md) · [下界算法](ring-slope-more.md) · [上界证书](ring-slope-upper.md) · [无限纪录](ring-slope-deficit.md)

**先看一个反例。** 首点系数 $`C_{23},C_{24},C_{25},C_{26}`$ 的最小必需深度依次是 **8、7、8、9**。第 24 阶反而比第 23 阶浅。这排除了逐阶不减，却保留了每三阶刷新一次纪录的可能。

**新结果：** [原始输入的短窗口和无限子列](ring-tooth.md)已将四列的纪录下界都推进到 $`1/3`$。

## 1. 哪些数已确定？

设 $`K_h`$ 是在代数数上添加所有深度至多 $`h`$ 的收敛多重 ζ 生成的域，权重不限。$`K_0`$ 为代数数域。记
```math
 \Delta(Y)=\min\{h:Y\text{ 代数于 }K_h\},\qquad
 Y_w=(C_{w-1},s_{w-1},a_w,b_w).
```
把下标错开一位，是为了让四个系数的最高允许权重都是 $`w`$。只看原来的固定 Airy 输入，不包括倒对数变量里的欧拉常数和第二支外面的 $`C_*`$。

给定 $`w`$，记 $`h(w)`$ 为不超过 $`w/3`$、与 $`w`$ 同奇偶的最大整数。写开就是
```math
 \boxed{h(3d)=d,\quad h(3d+1)=d-1,\quad h(3d+2)=d.}
```

| 对齐的权重 $`w`$ | 对 $`Y_w`$ 每个分量分别成立 | 证据 |
|---|---|---|
| $`8`$ 及 $`10\le w\le51`$ | $`\Delta=h(w)`$ | [逐项下界](ring-slope-teeth.md)与[全空间上界](ring-edge-completion.md)及[权 51 补齐](ring-edge-51.md)相符 |
| $`52\le w\le96`$ | $`\Delta\ge h(w)`$ | [双素数非零读数](ring-slope-teeth.md)，没有拿到相配的上界 |
| 更高权重 | 未证明这条锯齿公式 | 有下面的无穷增长界 |

$`w=9`$ 处四项都可用普通 ζ 表示，见[全阶分类](ring-edge-propagation.md)，不能把公式向前延伸到这里。$`4\le d\le17`$ 时，四列第一次达到深度 $`d`$ 的位置分别是 $`C_{3d-1},s_{3d-1},a_{3d},b_{3d}`$。例如 $`C_{35}`$ 恰需十二重，$`C_{36}`$ 恰需十一重。到 $`C_{95},s_{95},a_{96},b_{96}`$，只能写成**至少三十二重**，不能删去“至少”。

## 2. 为什么会回落？

要证明“恰好”必须从两侧夹住。

* **排除更浅的表示。** [五坐标算法](ring-slope-more.md)把对所有二进制字的切割求和，变成原递推两个状态量与三种累计量上的运算。只枚举权重至 12 的初始表，随后按多项式规模递推。若仍逐字处理，权重 96 单行就有 $`2^{94}`$ 个收敛字。三个起点分别处理三种余数，读到非零便能排除浅层值的任意四则组合，乃至它们的代数扩张。88 个不同权重还可以各任选一个分量，得到在普通 ζ 域上代数独立的 88 个数。
* **证明不需要更深。** [共享网格证书](ring-diagonal-grid.md)、[权 49、50 的延伸](ring-edge-completion.md)及[权 51 证书](ring-edge-51.md)对权重至 51 的动机多重 ζ 模掉正权乘积，再构造足够多的独立方向，逐权填满已知总维数。结果是深度不超过权重三分之一的部分已经够用。为什么 $`3d+1`$ 掉一格？这一权重与 $`d`$ 奇偶相反，模乘积后不存在深度 $`d`$ 这一层；乘积中各因子权重至多 $`3d-1`$，也只需 $`d-1`$ 重。四列本身又只混入同奇偶的低权项，不会夹带上一阶的权重 $`3d`$。

两端均为有限计算证书，不是小数拟合。下界对生成器本身算，不能因为某个单独的词很深便断言它在和式中没有抵消。上界对整个权重空间算，不要求逐个化简每个系数。

## 3. 不受计算终点限制的结论

**纪录。** 对四列各自令 $`M_A(N)=\max_{1\le n\le N}\Delta(A_n)`$。由[模 7 的一次多项式](ring-slope-record.md)、[深词的次数损失](ring-slope-deficit.md)及 Hoffman 词中每个指标至少是 2，有
```math
 \left\lfloor\frac{9N}{77}\right\rfloor
 \le M_A(N)\le\left\lfloor\frac{N+1}{2}\right\rfloor
 \qquad(N\ge35).
```
更直接地，按[加强证明 §3](ring-slope-deficit.md)，要看到至少 $`d`$ 重，每列只需查到 $`\lfloor77d/9\rfloor`$ 阶（$`d\ge4`$）。例如 $`d=100`$ 时是第 855 阶，不要求四列同一阶出现。关键是模 7 后原来无穷长的泰勒级数 $`S_i`$ 都至多一次，在 $`S_0=0`$ 的点能把[三次扰动](ring-slope-commutator.md)从其他项中分离出来。先用[原函数消项](ring-slope-integral.md)和[第二支分母引理](ring-slope-second.md)，避免对不可逆的分母直接取模。

**逐项。** 纪录线性增长不代表每一项都线性增长。但[阶乘卷积的统一估计](ring-slope-growth.md)另给出
```math
 \liminf_{n\to\infty}
 \frac{\Delta(A_n)\log\log n}{\log n}\ \ge\ \frac14 .
```
两条定理都不能确定极限斜率为 $`1/3`$。

**精确的无穷族。** [只留两个非零坐标](ring-slope-family.md)可直接计算：对任意 $`d\ge4`$ 和正整数 $`a+b=d+1`$，都有
```math
 \Delta\big(\zeta(2a,2b,\underbrace{1,\dots,1}_{d-2})\big)=d.
```
这表明在每个目标权重 $`3d`$ 上，能给出恰好需要 $`d`$ 重的具体值。它不是整个 Airy 系数的非抵消证明。

## 4. 复算和未决问题

[三类下界命令](ring-slope-teeth.md) · [权重 12 起点](ring-slope-more.md) · [上界的秩计算](verify_ring_slope_upper.py) · [矩阵链](verify_ring_slope_commutator.py) · [整性及退化点](verify_ring_slope_record.py) · [余数支持](verify_ring_slope_deficit.py) · [两坐标读数](verify_ring_slope_family.py)

~~~text
python -B -O verify_ring_slope_more.py --seed 8 --depth 31
python -B -O verify_ring_slope_more.py --seed 10 --depth 30
python -B -O verify_ring_slope_more.py --seed 12 --depth 32
python -B -O verify_ring_slope_upper.py --weight 37 --prime 1000033
~~~

以上先在动机多重 ζ 中论证。正向多项式表示可直接取周期；不可表示性和代数独立性传至真实数值时采用[动机稿 §1](ring-edge-motivic.md)的外部 Hoffman 数值输入。若不采用它，保留动机结论。上游核验不覆盖这里的手稿与程序。

要把锯齿公式推广到无限，仍需分别解决两件事：证明三个初始切割族在固定 Airy 输入上总有非零读数（或找到能替补的检测器），以及证明高权系数不需要比 $`h(w)`$ 更深的生成元。后者可以尝试只对这四列降深度，不必先解决整个空间的深度分次猜想。

**后续进展：** 换成[同一首点递推中的固定四次输入](ring-tooth-tangent.md)，可以用[有限极点法](ring-tooth-poles.md)证明从权重 10 起的逐项锯齿下界。一个有理输入族还能任意逼近原最高权函数；非零性不能直接传给极限。
