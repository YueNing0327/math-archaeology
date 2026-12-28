# 一个对照：多重 ζ 何时真的全部消失？

[原始递推](ring-edge-generator.md) · [有理多项式证书](ring-edge-jets.md) · [实数结论的依据](ring-edge-motivic.md)

这里刻意改动一个条件，只研究稀疏端的**形式递推**，不假设每个输入都来自真实的几何模型。取
```math
 f(q)=1+\sum_{r\ge1} X_r e^r q^r,\qquad X_r\in\mathbb Q.
```
变量 $`e`$ 是形式参数。令
```math
 \begin{aligned}
 q_1&=0,\quad P_1=1-f'(0),\quad d_j=f(q_j)/P_j,\quad q_{j+1}=q_j+d_j,\\
 P_{j+1}&=P_j+1+\frac{f(q_{j+1})-f(q_j)}{d_j}-f'(q_{j+1}),\\
 I_j&=\int_{q_j}^{q_{j+1}}\frac{dq}{f(q)}.
 \end{aligned}
```
每个固定阶的系数按有理运算递推，$`P_j`$ 的常数项是 $`j`$。关心的是 $`\widetilde C_r=[e^r]\sum_{j\ge1}(I_j-1/j)`$。由[齐次性](ring-edge-jets.md)和最外层下标至少为 2，各个系数收敛。

## 1. 二次函数：直接消掉全部多重结构

取 $`f(q)=1+u e q+v e^2 q^2`$。因为二次函数的割线斜率恰好是两端导数的平均，
```math
 W_j=P_j+\tfrac12 f'(q_j)=j-ue/2 .
```
同时 $`f'(q_j)^2-4v e^2 f(q_j)=e^2(u^2-4v)`$ 与 $`q_j`$ 无关。记 $`\Delta^2=u^2-4v,\ \lambda_\pm=(u\pm\Delta)/2`$。若 $`\Delta\ne0`$，在积分中换 $`q=q_j+f(q_j)t`$，分母变成 $`1+f'(q_j)t+ve^2f(q_j)t^2`$，上限 $`1/P_j`$。分解为两项再积分：
```math
 I_j=\frac1{e\Delta}\log\frac{W_j+e\Delta/2}{W_j-e\Delta/2}
     =\frac1{e\Delta}\log\frac{1-e\lambda_-/j}{1-e\lambda_+/j}.
```
所以
```math
 \boxed{\displaystyle
 \widetilde C_r=\frac{\lambda_+^{r+1}-\lambda_-^{r+1}}{(r+1)\Delta}\,\zeta(r+1),
 \qquad r\ge1.}
```
此处除以 $`\Delta`$ 后的差商是对称多项式，取值有理。若 $`\Delta=0`$，取差商极限，系数为 $`(u/2)^r\zeta(r+1)`$。更直接地，令 $`T_0=1,T_1=u,\ T_{r+2}=uT_{r+1}-vT_r`$，上式就是 $`T_r\zeta(r+1)/(r+1)`$。即使 $`\Delta`$ 不是实数也不必选分支。

## 2. 非负高阶项：什么时候第七阶已经不行？

现在设 $`X_1\gt0`$，$`X_2,\ldots,X_7\ge0`$。由[直接符号证书](verify_ring_edge_jets.py)和[有理插值的逐项交叉检查](verify_ring_edge_motivic.py)，
```math
 D_8\widetilde C_7=F_8(X_1,\ldots,X_7).
```
变量次数 7 的 15 种分拆中，4 种只含 1 和 2，系数全为零；其余 11 种系数严格为负。特别地每个 $`3\le r\le7`$ 的 $`X_1^{7-r}X_r`$ 都出现。因此
```math
 \boxed{\displaystyle
 D_8\widetilde C_7=0
 \quad\Longleftrightarrow\quad
 X_3=X_4=X_5=X_6=X_7=0.}
```
右边成立时，第七阶与二次输入完全相同。否则按[动机判据与外部输入](ring-edge-motivic.md)，第七阶已超越于普通 ζ 域。例如给二次式添加正的 $`w e^3q^3`$，不改变其余系数，读数变为
```math
 -\frac{29}{10}u^4w-\frac{131}{10}u^2vw
 -\frac{97}{5}uw^2-\frac72v^2w<0
 \qquad(u,w>0,\ v\ge0).
```
并非只要非二次就能在第七阶识别：只改第八项不影响第七阶，允许负系数时也要防止抵消。

## 3. 一个无需选择特殊测试点的函数族

若 $`p(t)`$ 是非恒定、系数非负有理的多项式，在任意正有理点 $`t_0`$ 取 $`f(q)=p(t_0+e q)/p(t_0)`$，则 $`X_1\gt0`$。若次数至少三，还有 $`X_3\gt0`$。因此在此函数族中，**首点递推的所有系数都能写成普通 ζ 多项式，当且仅当 $`p`$ 次数不超过二**。判别只需走到第七阶。非零常数函数则所有修正为零。

这里的对照只针对 $`\widetilde C`$，不直接适用于把位置和间隙另作加权的临界两支。原始 Airy 输入还带有低次项的再展开，其全阶结论见[传播证明](ring-edge-propagation.md)。
