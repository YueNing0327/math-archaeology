# 反方检验：大跳步能击穿整行配比，不能击穿盒子

这里固定任一 $`9\le p\le R_5`$，包括真正的矩形门槛。构造一族**严格正、单位盒已归一化的五维表**。在这族表上，把每条三角环只按原始流量结清、保留其跳步方向的全部第二墙，再任选[相邻与相对的凸组合](../packing/thin-ring.md)，即使用[左端点补贴](../packing/left-turn.md)也不足。但对同一族表，把三角环剩下的角度额度还给四环，所有形状都能通过。

这是旧的充分判据的反例，**不是原几何问题的反例**。本页使用[位置报价](../../binary-transfer/rank-chain.md)、[五维面片判据](../../recursive-transfer/theorem.md)和[三角环定理](../../cross-scale/min-coordinate.md)。记 $`\gamma=1-1/p`$，于是 $`8/9\le\gamma\lt.894`$。

## 1. 把一个很重的三角环接到四环

自由点按 $`x\to y\to z\to w\to x`$ 排列，余点为 $`k`$。取 $`M=10^8`$，先用非负行定义两个边际：
```math
 W_y=(2^p y^p+z^p+M^p w^p)^{1/p},\qquad q=q_{yz},\quad J=q_{yw}.
```
以 $`t=z,\ v=Mw`$ 换元，在 $`t\in(0,1),\ v\in(0,M)`$ 上有
```math
 q=\frac1M\iint\frac{t^p}{(2^p+t^p+v^p)^\gamma}\,dt\,dv,\qquad
 J=\frac1M\iint\frac{v^p}{(2^p+t^p+v^p)^\gamma}\,dt\,dv .
```
希望的边际表是 $`q`$ 份上述四环，加 $`J`$ 份 $`y\to w\to x\to y`$ 三角环，再给全部 20 条有向非对角边各加 $`\epsilon\gt0`$。它显然平衡。

令 $`W_x=\lambda(M^p x^p+y^p)^{1/p}`$，唯一选择 $`\lambda\gt0`$ 使这一行的 $`x\to y`$ 边际为 $`q+J`$。指定五个自身单价（即各自坐标系数的 $`1/p`$ 次幂）
```math
 (c_x,c_y,c_z,c_w,c_k)=(\lambda M,2,\epsilon^2,\epsilon^2,1).
```
对上述正边际表应用[逐行实现 §5](homogeneous.md)，每个 $`\epsilon\gt0`$ 都得到一个真正的严格正幂根表，且单位盒是最佳轴平行盒。这里 $`W_x,W_y`$ 只是极限行，不是拿零系数行冒充严格正行。

对固定 $`p`$ 令 $`\epsilon\downarrow0`$。前两行实际系数根有界，因为每个系数根至多是该行面均值的两倍，而面均值不超过自身单价加总出流。极限边际为零当且仅当该输入单价为零，正输入由相同严格凸实现的唯一性确定，故前两行分别收敛到 $`W_x,W_y`$。所有相关边际和角度边际连续。后两行只需自身单价趋零。

在 $`k`$ 面，[排列公式](../../recursive-transfer/exception.md)给 $`U=(q-5\epsilon)_+`$：未扰动时，排列 $`(x,y,z,w)`$ 取得 $`q`$，上述分解证明不可能更大，每个排列加入底流后得分都减 $`5\epsilon`$。其余四个法向的 $`U`$ 都为零。

## 2. 跳步很重，顺向角度需求仍然很高

以下的 $`q,J`$ 和带帽角度边际先指极限行。把 $`q`$ 的积分按 $`v\le2`$、$`v\gt2`$ 分为两部分 $`q_0,q_1`$。直接估计
```math
 q_0\ge\frac{2}{M(p+1)(1+2\cdot 2^p)^\gamma}>\frac1{4000M},\qquad
 q_1\le\frac1{M(p+1)}\int_2^\infty v^{-(p-1)}\,dv\le\frac1{8960M}.
```
第一式用 $`1+2\cdot2^p\lt1500,\ 1500^{.894}\lt750`$。另一方面
```math
 0\le M/2-J\le\frac1M\left(2+\gamma(2^p+1)\int_2^\infty v^{-(p-1)}\,dv\right)
 <\frac3M .
```
这里在低段直接用 $`v`$，高段用 $`1-(1+s)^{-\gamma}\le\gamma s`$。

设一行的非自身输入幂和除以自身项为 $`B`$，在自身坐标等于 1 时，[角度边际](../../wall-prices/normal-price.md)被积量与普通相应边际被积量之比为
```math
 \frac{(1+B)^\gamma-1}{\gamma B}\ \ge\ (1+B)^{-1/p}.
```
这是沿 $`0`$ 到 $`B`$ 的导数平均。于是 $`x`$ 行 $`B\le M^{-p}`$，$`y`$ 行在 $`v\le2`$ 时 $`B\le1+2^{-p}`$，从而
```math
 \widehat q_{xy}\ge(1-M^{-9})(q+J),\qquad
 \widehat q_{yz}\ge.9q_0>.62q.
```
代回[四点配比 §2](../packing/thin-ring.md)中的 $`u_i=[\widehat q_{i,i+1}-(q_{i,i+1}-U)]_+/U`$，得到
```math
 \lim u_x>.999,\qquad \lim u_y>.62.
```
前者用 $`1+J/q\le1+2000M^2`$。在[虚底合并收紧](../packing/left-turn.md)中，前两行法向系数趋零、正后继保持非零，故 $`\alpha_i^-\to1`$，收紧版本有相同极限。

## 3. 为什么一根行固定一个转账比率会失败

明确限定旧规则：三角环及其他非必需部分先按原流量结清，不给四环附带角度补贴；在 $`y`$ 行，即使其余第二墙全免，也须保留跳步 $`J`$ 的整份第二墙。按[左端点式 (2)–(4)](../packing/left-turn.md)，行上选一个 $`m_y\in[0,1]`$，对任意第二墙底集 $`E`$ 须满足
```math
 m_y\int_E Z_y\ge J\mathcal B_w(E).
```
这里 $`Z_y`$ 是实际行自身坐标置零、法向置 1 的值。允许 $`m_y`$ 依整张权表改变，但不依 $`E`$ 改变。

反设一列 $`\epsilon\downarrow0`$ 都能通过，取子列令 $`m_y\to m`$。令 $`E`$ 在 $`x,w`$ 上全宽，在 $`z`$ 上为 $`(0,\eta)`$，就有 $`\mathcal B_w(E)=|E|`$。先让 $`\epsilon\to0`$，再让 $`\eta\downarrow0`$，极限平均 $`Z_y`$ 变成 $`M/2`$，所以
```math
 m\ge2J/M\ge1-6/M^2 .
```
由 $`L_p(m)=2[1-((1+m)/2)^{1/\gamma}]^\gamma`$，极限可给入边 $`x\to y`$ 的份额至多
```math
 \frac{2L_p(m)}{\gamma q}\le
 \frac4{\gamma q}\left(\frac{3}{\gamma M^2}\right)^\gamma
 \le 4\cdot\frac98\cdot4000M\cdot\frac{27}8 M^{-16/9}<.04.
```
此处用幂函数在 1 处的切线。$`z`$ 行给 $`y\to z`$ 的份额至多 $`2\epsilon^2/(\gamma U)\to0`$。而[两种主投影分配表](../packing/thin-ring.md)及其所有轮换，无论怎样凸组合，都给相邻两笔至多 $`1.001+.36=1.361`$。故合计至多 $`1.401`$，小于需求下界 $`.999+.62`$。矛盾。于是对每个上述 $`p`$，充分小的正底流下，旧规则必失败。

即使先按[平稳抽取](homogeneous.md)抽一份相同行比例的内部平衡流 $`s_i q^*_{ij}`$，也抽不掉固定正量：$`s_z\le\alpha_z^+\le c_z/(2\epsilon)=\epsilon/2`$，由平衡及 $`q^*_{yz}\to q\gt0`$ 得 $`s_y\to0`$。同理沿环回推，四点抽取量都趋零。这个观察只针对该种抽取，不排除局部转账或别的余量。

## 4. 同一族表在原几何问题上反而全部通过

在 $`k`$ 面不必先把剩余四环最小化，直接取 §1 定义的 $`q`$ 份四环、$`J`$ 份三角环和底流给出的二点环。留用[虚底第一笔和全部第二墙](../packing/left-turn.md)（$`m_i=1`$），所有角度均可按原核 $`T`$ 估计。除 $`z\to w`$ 外，先把角度边际放大到对应的全流量。二点环按原定理支付，经过 $`k`$ 的环也用原法向报价。

由[三角环定理](../../cross-scale/min-coordinate.md)在 $`P=13.1`$ 成立，且
```math
 \omega_P(v)\ge\frac{1-1/P}{1-1/p}\omega_p(v)\ge1.03\,\omega_p(v),
```
每份三角环还能给共同的 $`x\to y`$ 和 $`w\to x`$ 各多付 $`.03T`$。因为 $`q\le1/2`$ 且 $`.03J\gt1/2`$，四环这两笔都结清。还剩 $`q`$ 份 $`y\to z`$ 及至多 $`\widehat q_{zw}\le\epsilon^2/\gamma`$ 份 $`z\to w`$。按[相对两笔加转账](../packing/rise-next.md)轮换到 $`y\to z,w\to x`$ 为主，只要 $`\epsilon^2/\gamma\le q/8.411`$ 就够。其余四个法向本来就在原定理范围内。这是对**所有允许形状**的结论，且不需要浮点实验。

**启示。** 大跳步既会把本行左端点余量挤掉，也会在别的行上产生大额三角环余量。前者可让旧判据给出稳定的负缺口，后者恰恰排除了实际反例。二者不能混为一谈。本篇仍不确定一般五维的精确门槛。

[纯整数复核](verify_counter_obstruction.py)只核对文中的常数和相邻额度，不把连续极限和几何配比当作有限抽验。
