# 怎样拆了以后，还能保住盒价和每一条流量？

把真实横坐标改成**它在本条截线上的排序位置**。这样得到的二元项不再是固定单价；不同方向甚至允许各自排序。代价是要保留同一根线上的整份高度分布，好处是对任意形状给出下界，在参考盒上还精确到一阶。下面把这个结论和[任意维盒核](box-kernel.md)接起来。

## 1. 不经过网格的随机次序证法

沿用盒核 §1 的 $`N,Q_j,r_j,A_j,R_j`$。这里给出乘积界的另一个短证。各轴独立从包含相应坐标范围的 $`(0,M_j)`$ 均匀有放回抽样，直到第一次抽到 $`Q_j`$ 就停，终点也保留。各轴终点组成的向量均匀分布在 $`Q`$。如果它落在 $`N`$，候选笛卡尔积里至少有一个落在 $`N`$ 且不能单轴换成更早样本的点；在可行点中把各轴编号之和最小化即可。

固定各轴编号 $`k_j\ge1`$，该元组在 $`x\in N`$ 处是上述局部最早点的概率密度为
```math
\prod_j M_j^{-1}\left(1-\frac{R_j(x_{\widehat j})}{M_j}\right)^{k_j-1}.
```
因为比它更早的各次抽样既不能在 $`Q_j`$（否则已经停下），也不能在这条实际截线（否则它不是局部最早）。固定 $`x`$ 后这些限制相互独立。把各 $`k_j`$ 从 1 求到无穷，非负级数求和得期望个数为 $`\int_N\prod_jR_j^{-1}`$。它至少为 $`|N\cap Q|/|Q|`$。没有任何“各轴的截线长度作为随机变量互相独立”的假设。

## 2. 排序后的二元价

令 $`p\gt1`$，$`w(x,y)=(x^p+\sum_{j=1}^d\lambda_j y_j^p)^{1/p}`$，$`\lambda_j\gt0`$。$`U`$ 均匀于单位立方体，$`Z=\sum\lambda_j U_j^p`$，$`\pi_j=\lambda_j U_j^p/Z`$。设
```math
V_Z(t,u)=(t^p+Zu^p)^{1/p},\qquad
J_Z(t,u)=V_Z(t,u)+u\partial_2 V_Z(t,u).
```
在有界可测底集 $`D`$ 上给有界非负高度 $`f`$。在第 $`j`$ 条底线上，把 $`D`$ 的截长记作 $`L_j`$，在该截线上对 $`f`$ 作非减重排，记作 $`f_j^\uparrow(u)`$，$`0\lt u\lt L_j`$。则
```math
\boxed{\displaystyle
\int_D w(f,y)\,dy\ge
\sum_j\int_{y_{\widehat j}}\mathbb E\left[
\pi_j\int_0^{L_j}J_Z(f_j^\uparrow(u),u)\,du\right]dy_{\widehat j}.}
\qquad (1)
```
在[盒核式 (6)](box-kernel.md) 先放宽 $`\Lambda_{U_j}(A_j(t))\ge |A_j(t)|`$。置 $`H_Z(u/t)=1-\partial_1V_Z(t,u)`$。由
```math
\partial_u[uH_Z(u/t)]=1-\partial_t J_Z(t,u)\ge0
```
把 $`|A_j(t)|H_Z(|A_j(t)|/t)`$ 展成从 0 到 $`|A_j(t)|`$ 的积分。交换次序，固定 $`u`$ 时要积的正是 $`t\gt f_j^\uparrow(u)`$，不计边界的零测差异。由 $`J_Z(T,u)-T\to0`$，该积分为 $`J_Z(f_j^\uparrow(u),u)-f_j^\uparrow(u)`$。最后 $`\sum\pi_j=1`$，且重排保积分，恢复 (1)。此式对每层正端点分别使用即可，不要求所有方向同时实现这些重排。

## 3. 保住了哪些数，又没有保住哪些数？

取常高 $`t\gt0`$，底为长方体 $`\prod_j(0,L_j)`$。两边除以底体积，各得
```math
F(t,L)=\mathbb E(t^p+Z\textstyle\sum_j\pi_j L_j^p)^{1/p},
\qquad
\widetilde F(t,L)=\mathbb E\sum_j\pi_j(t^p+ZL_j^p)^{1/p}.
```
后一式来自 $`\int_0^L J_Z(t,u)du=L V_Z(t,L)`$。由严格凹性，$`F\ge\widetilde F`$，所有正系数轴等长时取等，否则严格。**在每个等长点 $`L_j=s\gt0`$，不仅整价相同，所有一阶偏导相同**：两者之差可微且在内部取零极小值。特别在 $`s=t=1`$，
```math
\partial_tF=G,\qquad \partial_{\log L_j}F=q_j
```
恰为原行自身导数与每条流量。任意自身系数都可以先归一再乘回。

若目标盒的边长比例为 $`R_1:\cdots:R_d`$，一开始令 $`y_j=R_j v_j`$，用 $`\lambda_j R_j^p`$ 重建核。此时恰在 $`L_j=sR_j`$ 处同时取等并保一阶。**同一个固定核不能对所有纵横比同时取等。** 也不能在已对全底积分之后，随当前点任意更换参考比例。这是“参考盒无损”的准确范围，不是[原坐标逐行替换](edge-split.md)。
