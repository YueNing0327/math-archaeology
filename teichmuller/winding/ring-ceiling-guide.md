# 三分之一的上界：原四列的缺口和一个可解模型

[上一问：四列的纪录下界](ring-tooth.md) · [完整间隙和的精确极限](ring-ceiling-cone.md) · [原始输入的哈密顿量归约](ring-ceiling-action.md)

要证明深度纪录的增长率等于 $`1/3`$，只剩上界方向。这里需要分清三个对象：原始 Airy 输入、可调偏移的双直线、全部普通多重 ζ 的空间。**双直线的一个大类可以完整解出；原四列尚未夹到 $`1/3`$。**

## 1. 原始 Airy 四列

**后续进展。** [共享网格证书](ring-diagonal-grid.md)、[权 49、50 的延伸](ring-edge-completion.md)与[权 51 证书](ring-edge-51.md)把全空间三分之一界推进到权 51，并与四列的逐项下界吻合（权 8、10 至 51）。[独立推导](ring-free-depth.md)给出所有 $`4m+1`$ 权重的 $`2m-3`$ 重上界（$`m\ge2`$）。[三步递推](ring-diagonal-depth.md)又把全权重对数扣减系数提高到约 $`0.32673`$，一般三分之一上界仍未解决。

**任意长度。** [星形首项](ring-gap-star.md)证明深度一的任意两个独立方向自由。[整带降阶](ring-gap-four.md)、[缺口标记](ring-gap-five.md)和[路径分离](ring-gap-six.md)排除了 $`W=3k+8,3k+10,3k+12`$ 的所有越界可能，$`k`$ 是最短李长度。[真实系数与首层抵消](ring-gap-guide.md)解释它排除了哪些情况，及尚未解决的跨平面问题。

设 $`K_h`$ 为代数数上加入所有深度至多 $`h`$ 的收敛多重 ζ 生成的域，令 $`\Delta(Y)`$ 为使 $`Y`$ 代数于 $`K_h`$ 的最小 $`h`$，$`M_A(N)=\max_{1\le n\le N}\Delta(A_n)`$。仍指归一化后的 $`b_n`$，不加入第二支的外部常数。

对 $`W\ge7`$，下列三数的最小值是 $`C_{W-1},s_{W-1},a_W,b_W`$ 每一项都适用的上界：
```math
 \left\lfloor\frac W2-\frac14\log_2 W+\frac14\right\rfloor,\qquad
 2\lfloor W/4\rfloor-2+(W\bmod 2),\qquad
 \left\lfloor\frac W2\right\rfloor-1 .
```
第一项来自[交替块与符号立方体](ring-ceiling-lie.md)，实际应用可使用同稿的离散条件 (3) 及奇偶性。第二项来自[恰有两个 3 的 Hoffman 词](ring-ceiling-hoffman.md)，第三项来自[单个 3 的已知化简](ring-slope-upper.md)。原始系数只含权重 $`W,W-2,\ldots`$；第一、三项单调，第二项沿同奇偶权重不减，所以都能用在混合权重上。

具体来说，
```math
 \boxed{100\le\Delta(b_{302})\le148.}
```
下界来自[权 302 的非零读数](ring-tooth-flow.md)，上界取第二项。这里的上界是有理多项式表示，允许浅层值相乘；下界甚至排除了浅层值的分式和代数扩张。

第一项比 $`W/2`$ 少了一个随 $`W`$ 无界增长的量，但除以 $`W`$ 后这个改进消失。结合[此前的下界](ring-tooth.md)，原问题仍只得到
```math
 \frac13\le\liminf_{N\to\infty}\frac{M_A(N)}{N}
 \le\limsup_{N\to\infty}\frac{M_A(N)}{N}\le\frac12 .
```

## 2. 三种不同的工具

**原模型的归约。** [哈密顿量稿 §6](ring-ceiling-action.md)将四列、所有低权和乘积的一个充分条件，归到每个权重的一种首点多项式恒等式。对给定的最低深度过高的李切割 $`L`$，只需证 $`L\widetilde C_{w-1}(X)=0`$ 对符号输入恒成立。原因是不同初始动量可由分式线性变换取得，间隙响应又可由同一哈密顿量的变分取出。这个统一条件可能比固定 Airy 输入需要的更强。仅有保面积和时间反演还不够，见该稿 §5 的形式反例；那不是切割本身的反例。

**全权重的上界。** [块次数稿](ring-ceiling-lie.md)将插入任意多个指标 2 变成一条平移限制。若一个导子只能从很深的词开始读出非零值，对应的多项式就必须在符号立方体每个顶点同时有高重零。再利用方向导数方程消掉一条平移方向，剩下的多项式不够容纳这么多重零。这排除了距离 $`W/2`$ 任意固定距离的所有足够高权不可分解层。方向数随块次数指数增长，是这里仍然留下对数尺度的原因。

**进一步压缩。** [射影重数稿](ring-bridge-block.md)把一般上界中 $`\log_2 W`$ 的扣减系数从 $`1/4`$ 提到约 $`0.26907`$，仍未改变极限上界。对块次数至多 3 的子空间另有 $`\lfloor2W/5+5\rfloor`$ 的上界。

**一族更强的上界。** 若只看指标由 2 和 3 组成、且恰有两个 3 的词，[四直线法](ring-ceiling-hoffman.md)给出的上界是 $`2\lfloor(W+4)/8\rfloor`$。例如权 100 的原写法是 49 重，最多用 26 重即可。这些特殊词的界不能直接推广到任意多个 3。

## 3. 能完整解出的模型

[平衡双间隙稿](ring-ceiling-cone.md)保留两条直线间隙之积的全部层。将两条直线的起始偏移分别取为各自斜率的三分之一、三分之二，就有具体例子
```math
 B(u)=u^2\sum_{n\ge1}\frac1{(n-2u)^2}
 \prod_{j<n}\frac{(j+u)(j+4u)}{(j-2u)^2}.
```
对 $`W=8`$ 及每个 $`W\ge10`$，$`[u^W]B`$ 恰需的深度是**不超过 $`(W-2)/3`$、与 $`W`$ 同奇偶的最大整数**。于是逐项深度除以权重的极限就是 $`1/3`$，无需先取纪录。在同一类中，还允许偏移随参数高阶变化，见[离开平衡锥的证明](ring-ceiling-jets.md)。

原理是同一个超几何和拥有三种等价的展开方式。把它看作三个对称变量和一个偏差变量的级数，交换对称变量，把最小指数放到负责增加深度的位置。[一个例子](ring-ceiling-jets.md)将 31 个三十二重值的和先改写为二重值，再只用普通 ζ 表出。这里使用 [Broadhurst、Gracey、Kreimer 的超几何恒等式 (10)–(16)](https://arxiv.org/pdf/hep-th/9607174#page=5)，没有把计数猜想当作定理。

未偏移的原直线平方和不满足一阶平衡条件。后续[两条线到三条线](ring-bridge.md)证明，即使取消平衡，全部双直线系数仍不足以代数重构原始 Airy 四列；权 18 和 19 的缺口各是一维，用同一组三线就能补上。要沿原模型直接证明上界，可改攻[固定非零动量下的间隙平方判据](ring-bridge-action.md)。

## 4. 复算与依赖

~~~text
python -B -O verify_ring_ceiling_cone.py
python -B -O verify_ring_ceiling_jets.py
python -B -O verify_ring_ceiling_lie.py
python -B -O verify_ring_ceiling_hoffman.py
python -B -O verify_ring_ceiling_action.py
~~~

[整锥读数](verify_ring_ceiling_cone.py) · [系数交换](verify_ring_ceiling_jets.py) · [块微分方程](verify_ring_ceiling_lie.py) · [四直线](verify_ring_ceiling_hoffman.py) · [哈密顿量变分](verify_ring_ceiling_action.py)

脚本核对有限恒等式；无穷结论由各稿的推导给出，未形式化。上界的正向表达无需数值周期单射。谈论真实数值的最小深度下界时，采用[数值 Hoffman 基的外部输入](ring-edge-motivic.md)。这些工作没有作首创性判断。
