# 费用接近最小，形状就必须接近哪个立方体？

最省的形状是原点居中的正立方体。下面进一步问：如果成本只多了一点，能有多少体积放错了位置？答案是，放错的体积比例至多与**相对单位体积的额外成本的平方根**同阶。比较时不允许先平移或旋转立方体。

本文沿用[排序比值校准](cube-symmetric.md)的记号和已证的向量场。后面的层积分和坐标切片论证不要求集合光滑。未主张文献优先权，也未断言稳定性系数最优。

## 1. 结论

设 $`n\ge 2`$，$`w`$ 为任意对坐标排列和单独变号不变的范数。位置权取 $`w`$，法向费用始终取一范数。对有限周长集合 $`E\subset\mathbb R^n`$，设 $`0\lt V=|E|\lt\infty`$，并记

```math
\begin{aligned}
P_w(E)&=\sum_{i=1}^n\int w(x)\,d|D_i\mathbf1_E|(x),\\[2pt]
C_n(w)&=n\int_{[0,1]^{n-1}}w(1,u)\,du,\qquad
\Delta_w(E)=P_w(E)-C_n(w)V,\\[2pt]
M(x)&=\|x\|_\infty,\qquad Q_t=[-t,t]^n,\qquad
R=\tfrac12 V^{1/n},\\[2pt]
\alpha&=\frac{|E\mathbin{\triangle} Q_R|}{V}\in[0,2],\qquad
c=\frac{w(1,\ldots,1)}n,\qquad p=\frac{n-1}n .
\end{aligned}
```

那么

```math
\boxed{\displaystyle
\frac{\Delta_w(E)}{V}
\ \ge\ c\,\frac{\Delta_M(E)}{V}
\ \ge\ \frac{c\,p}{4(1+\alpha/2)^{1/n}}\alpha^2
\ \ge\ \frac{c\,p}{4\cdot 2^{1/n}}\alpha^2 .}
```

这里 $`C_n(M)=n`$。因此知道每单位体积的额外成本 $`\delta=\Delta_w(E)/V`$，就得到直接可用的估计

```math
\frac{|E\setminus Q_R|}{V}=\frac{\alpha}{2}
\ \le\ \min\!\left(1,\sqrt{\frac{2^{1/n}\delta}{cp}}\right).
```

只要缺口为零，就有 $`E=Q_R`$（模零集）。二次幂本身不能换成更小的正幂，见 §5。

## 2. 先把一般位置权的缺口归约到最大范数

记 $X$ 为[排序比值校准 §3–4](cube-symmetric.md)构造的全局 Lipschitz 向量场。它满足 $`\mathrm{div}\,X=C_n(w)`$。以下只加强其分量估计。我们在 $`x_1\gt\cdots\gt x_n\gt0`$ 内证明

```math
c x_i\ \le\ X_i(x)\ \le\ w(x)-c(M(x)-x_i).
\qquad (1)
```

对非负向量 $y$，平均其所有排列并用凸性，得到 $`w(y)\ge c\sum_i y_i`$。若 $y$ 已按降序排列，取一个对偶范数为 1 的支撑向量 $b$，即 $b\cdot y=w(y)$。对偶范数有同样对称性，将 $b$ 取绝对值再降序排列，配对值只增不减，因此仍为支撑向量。于是 $`b_1\ge c`$，因为 $`w(y)\le b_1\sum_i y_i`$（这里只用非零 $y$）。

具体地，令 $`t_k=x_k/x_{k-1}`$，$`d_k=n-k+1`$。在第 $k$ 个修正 $`A_k`$ 内，把前缀比值视作独立随机变量 $`T_j`$，密度 $`d_j t^{d_j-1}`$，$`2\le j\lt k`$。置 $`q=\prod_{j=2}^{k-1}T_j`$，令 $u$ 为以 1 起始、逐项乘上 $`T_j`$ 得到的 $k-1$ 维前缀；$`k=2`$ 时 $u=(1),q=1$。再令 $`v=(x_k,\ldots,x_n)/x_k`$。按原构造，

```math
A_k=n\int_0^1 s^{d_k-1}\,
\mathbb E\big[w(u,qsv)-w(u,qst_kv)\big]\,ds,\qquad
X_i=x_i\left(\frac{w(x)}{M(x)}+\sum_{k=2}^{i}A_k\right).
```

这里 $w(u,qsv)$ 表示把两个向量首尾拼接后取范数。对每组固定的积分变量，取 $y=(u,qsv)$ 的上述支撑向量。只需逐点取，不必积分支撑向量。写 $`b_{\mathrm{tail}}=(b_k,\ldots,b_n)`$，则

```math
0\le w(u,qsv)-w(u,qst_kv)
\le qs(1-t_k)b_{\mathrm{tail}}\cdot v .
```

关键是把**同一个** $b$ 作用于原始点 $x$，保留它在第一坐标上已经花掉的预算：

```math
w(x)\ge b\cdot x\ge cM(x)+x_k\,b_{\mathrm{tail}}\cdot v .
```

由 $`n\mathbb E q/(d_k+1)=1`$，积分后

```math
A_k\le (w(x)-cM(x))
\left(\frac1{x_k}-\frac1{x_{k-1}}\right).
```

右边求和即得式 (1) 上界；下界用 $`A_k\ge0`$ 和 $w(x)\ge cM(x)$。连续延拓并恢复符号、置换后，

```math
|X_i-c x_i|\le w(x)-cM(x)\quad\text{对所有 }x.
```

右侧非负，但**不需要它仍为范数**。用 $Z=X-cx$ 作校准，得到

```math
(C_n(w)-nc)V\le P_w(E)-cP_M(E),
```

也就是第一条缺口比较。若 $`P_w`$ 无穷则主结论直接成立；否则 $`P_M`$ 也有限。对无界 $E$，先把 $Z$ 乘一个半径 $L$ 内为 1、$`2L`$ 外为 0、梯度为 $O(1/L)$ 的光滑截断，再分部积分。因为 $`|Z|=O(|x|)`$，截断产生的额外项为 $`O(|E\setminus B_L|)\to0`$。边界积分由 $`P_w`$ 控制。紧支撑 Lipschitz 场的分部积分可先卷积光滑化再取极限。

## 3. 把最大范数的成本写成一系列并集的普通周长

记

```math
\mathcal P(A;B)=\sum_{i=1}^n |D_i\mathbf1_A|(B),\qquad
\mathcal P(A)=\mathcal P(A;\mathbb R^n).
```

这是**不带位置权**的一范数周长。我们要用的恒等式是

```math
\boxed{\displaystyle
P_M(E)=V+\int_0^\infty
\big[\mathcal P(E\cup Q_t)-\mathcal P(Q_t)\big]\,dt .}
\qquad (2)
```

注意前面多出的 $V$：填入中心立方体时，落在 $E$ 内的那部分立方体表面不再是新边界。

**有限周长下的切割细节。** 对几乎处处的 $`t\gt0`$，有

```math
\mathcal P(E\cup Q_t)-\mathcal P(Q_t)
=\mathcal P(E;\{M\gt t\})-\int_{\partial Q_t}\mathbf1_E\,d\mathcal H^{n-1}.
\qquad (3)
```

为看清迹的含义，固定 $`\chi=\mathbf1_E`$ 的一个 Borel 代表。对几乎处处的 $t$，$`\sum_i|D_i\chi|`$ 不赋质量给 $`\{M=t\}`$，因为这些面两两不交。用 $`H_\varepsilon(s)=\min(1,\max(0,s/\varepsilon))`$，则 $`1-(1-\chi)H_\varepsilon(M-t)`$ 在局部 $L^1$ 中趋于 $`\mathbf1_{E\cup Q_t}`$。其分布导数为

```math
H_\varepsilon(M-t)D\chi
-(1-\chi)\,\mathbf1_{\{t\lt M\lt t+\varepsilon\}}\nabla M\,dx/\varepsilon.
```

第一项由支配收敛趋于 $`\mathbf1_{\{M\gt t\}}D\chi`$。第二项对测试函数配对后，按 $M$ 的层面积分，等于负的端面配对在 $[t,t+\varepsilon]$ 上的平均。这里 $`\nabla M=\nu_{Q_s}`$、$`|\nabla M|_2=1`$ 在各开面上成立；此层面积分也可直接在 $`2n`$ 个唯一最大坐标锥中按该坐标用 Fubini。由一维 Lebesgue 微分定理，几乎处处收敛到 $`-(1-\chi)\nu_{Q_t}\mathcal H^{n-1}\!\lfloor\partial Q_t`$。可先对可数稠密测试族取公共满测集，再用局部一致的面积界延伸。故无须在每个固定半径假定经典迹；改变代表也不影响几乎处处的结论。

极限中的两部分测度互相奇异；取逐坐标全变差并求和，注意立方体面上 $`\|\nu_{Q_t}\|_1=1`$，便得式 (3)。先取分布导数的极限再用互相奇异性，并没有假设全变差对弱收敛连续。最后，式 (3) 右边两项分别按层蛋糕公式和上述逐面 Fubini 积分为 $`P_M(E)`$、$`V`$，证明式 (2)。

**所需的普通周长界。** 对任何有限周长、有限体积集合 $A$，

```math
\mathcal P(A)\ge 2n |A|^p .
\qquad (4)
```

简证如下。记 $`B_i`$ 为去掉第 $i$ 坐标后，对应直线与 $A$ 的交集有正一维测度的基点集合。沿该坐标切片得 $`|D_i\mathbf1_A|(\mathbb R^n)\ge2|B_i|`$：例如将 $`\mathbf1_A`$ 用非负光滑核逼近，沿一列使全空间 $L^1$ 误差可求和，则几乎每条切片上也有 $L^1$ 收敛。凡截长正且有限，光滑切片的上确界趋于 1，而两侧有趋于 0 的点列，故其全变差下极限至少为 2。用 Fatou 引理和卷积不增加方向总变差即可。

再用坐标投影的 Loomis–Whitney 估计 $`|A|^{n-1}\le\prod_i |B_i|`$。此处的短证明是：对非负可积函数 $`f_i`$，$`x_{\hat i}`$ 表去掉第 $i$ 维，有
```math
\int_{\mathbb R^n}\prod_i f_i(x_{\hat i})^{1/(n-1)} dx
\le \prod_i\left(\int_{\mathbb R^{n-1}} f_i\right)^{1/(n-1)} .
```
二维即 Fubini；更高维先对 $`x_n`$ 用 Hölder 处理前 $n-1$ 个因子，再在余下变量中用指数 $n-1$ 和 $(n-1)/(n-2)$ 分离 $`f_n`$，剩下的正是低一维的不等式，函数为 $`\int f_i\,dx_n`$。令 $`f_i=\mathbf1_{B_i}`$，由 Fubini，左边的被积函数在 $A$ 几乎处处为 1。最后用算术几何平均即得式 (4)。

## 4. 多出来的体积产生一个三角形下界

设 $`z=|Q_t|/V=(t/R)^n`$，$`u(z)=|E\cup Q_t|/V`$，令 $a=\alpha/2\in[0,1]$。式 (2)、(4) 和 $`\mathcal P(Q_t)=2n|Q_t|^p`$ 给出

```math
\frac{P_M(E)}V\ \ge\ 1+\int_0^\infty (u(z)^p-z^p)z^{-p}\,dz.
```

若 $`E=Q_R`$，此处 $u(z)=\max(1,z)$，积分为 $`\int_0^1(z^{-p}-1)\,dz=n-1`$。减去这个基准，得到

```math
\frac{\Delta_M(E)}V\ \ge
\int_0^\infty [u(z)^p-\max(1,z)^p]\,z^{-p}dz .
```

$u$ 非减且增量不超过 $z$ 的增量，$`u(1)=1+a`$。所以

```math
u(z)-\max(1,z)\ge \max(0,a-|z-1|).
```

在 $[1-a,1+a]$ 上，右边给出的最低可能并集体积比例为 $z+a$（左半）或 $1+a$（右半）。将幂函数只应用到这个最低值，导数在 $[1,1+a]$ 上至少为 $p/(1+a)^{1/n}$。由此

```math
\frac{\Delta_M(E)}V
\ge \frac{p}{(1+a)^{1/n}}
\int_{1-a}^{1+a}(a-|z-1|)\,z^{-p}\,dz
\ge \frac{p\,a^2}{(1+a)^{1/n}} .
```

最后一步因为三角形权重关于 1 对称，总质量为 $a^2$，且 $z^{-p}$ 凸。$`a=1`$ 时端点奇性可积，$`a=0`$ 时结论直接成立。代入 $a=\alpha/2$ 并用 §2 的比较，完成证明。

## 5. 为什么不能把二次幂改成更小的正数？

固定 $`R\gt0`$，沿第一轴平移 $`E_h=Q_R+h e_1`$，$`0\lt|h|\lt R/2`$。此时 $`\alpha=|h|/R`$。对每个固定的对称范数 $w$，都有

```math
P_w(E_h)-P_w(Q_R)=O_{n,w,R}(h^2).
```

证明不需要对 $`w`$ 求二阶导：

**在法向不平行于第一轴的面上**，固定其余自由坐标，沿第一轴积分一个偶的 Lipschitz 函数 $f$。取 $`h\gt0`$，平移后的差值为 $`\int_0^h[f(R+s)-f(R-s)]\,ds`$，绝对值至多 $`\mathrm{Lip}(f)h^2`$；负 $h$ 同理。

**法向平行于第一轴的两面**合起来给出 $F(R+h)+F(R-h)-2F(R)$，其中

```math
F(s)=\int_{[-R,R]^{n-1}}w(s,y)\,dy
=s^n\int_{[-R/s,R/s]^{n-1}}w(1,u)\,du,\quad s\gt0.
```

对变边长积分 $`J(t)=\int_{[-t,t]^{n-1}}w(1,u)\,du`$，其导数是各面上的积分之和。将各面缩回固定单位面后，导数是 $t^{n-2}$ 乘若干个关于 $t$ 局部 Lipschitz 的积分。$`n=2`$ 时按两端点求和即可。因此 $J$ 以及 $F$ 都是局部 $C^{1,1}$，对称二阶差为 $O(h^2)$。

于是 $`\Delta_w(E_h)/V=O(\alpha^2)`$，而 §1 还给了匹配阶的正下界。若以固定正常数乘 $\alpha^\beta$ 作统一下界且 $`0\lt\beta\lt2`$，令 $h\to0$ 即矛盾。**指数最优不等于系数最优。**

## 6. 可复算的盒子检验

与本文同目录的 [stability_check.py](stability_check.py) 只用 Python 3.10+ 标准库。在该目录运行：

~~~sh
python -B stability_check.py
~~~

固定种子 1729，在 $n=2,\ldots,6$ 维中生成 239 个体积为 $32^n$ 的整数端点盒子，包含原点居中立方体、平移和边长变化。对每个 $k=1,\ldots,n$，取 $`w_k(x)`$ 为 $`|x_i|`$ 中最大的 $k$ 项之和，覆盖从最大范数到一范数的整个离散族。此时 $c=k/n$，由均匀分布的顺序统计量均值得 $`C_n(w_k)=k(2n-k+1)/2`$。

令 $`N_x(t)=\#\{i:|x_i|\gt t\}`$，则 $`w_k(x)=\int_0^\infty\min(k,N_x(t))\,dt`$。在盒子的每个面上，以所有端点绝对值为分段点，每个自由坐标区间与 $[-t,t]$ 的交长分段仿射。因此对 $`N_x(t)`$ 的每种计数，所占的面面积都是分段多项式。脚本按系数精确积分，先检查缺口非负，再以 $n$ 次幂消去稳定式中的根号，不使用浮点求积或容差。

本组复算：239 个最大范数稳定性检查、939 个盒子与范数组合的缺口比较均通过。该检验只用于查错，不代替任意有限周长集合上的证明。
