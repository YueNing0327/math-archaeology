# 下界 3.5513222211459…：普通截长熵能走多远？

[单行定理](row-entropy.md)给出了高维通用的保证区间。这里把它的端点算准，再检验能不能仅靠把那条不等式证得更精细，就继续推进。

## 1. 一个精确但范围有限的临界值

令
```math
h_p(v)=\left(1-\frac1p\right)\frac{1-v}{v}\,[1-(1-v)^p],\qquad
p_{\mathrm{ent}}=\sup\{p\ge1:\ h_p(v)\le-\log v\quad (0\lt v\le1)\}.
```
有
```math
\boxed{3.5513222211459043\lt p_{\mathrm{ent}}<3.5513222211459044.}
```
这个数是**普通截长熵的单行不等式**在所有正系数、所有维数和所有有界形状上成立的精确上端。单行成立足以推出整体成立，所以
```math
p_{\mathrm{ent}}\le p_{\mathrm{lim}}=\inf_{n\ge2}p_n .
```
反过来并不成立：单独一行上可能亏，另一行还会多收一面墙的钱。下文的单行失败例子甚至发生在二维，而二维的整体保证对所有指数都成立。

## 2. 如何严证小数

把判据乘以 $`v`$，置 $`b=1-v`$，得到
```math
g(v,p)=-v\log v-(1-1/p)b(1-b^p).
```
对固定 $`0\lt v\lt1`$，它关于 $`p`$ 连续严格递减，所以保证集合是闭初段。两端连续延拓均为零；只需要检查内部能否变负。对 $`p\gt1`$，
```math
\begin{aligned}
g_v&=-\log v-1+(1-1/p)[1-(p+1)b^p],\\
g_{vv}&=-1/v+(p^2-1)b^{p-1}.
\end{aligned}
```
由于 $`v(1-v)^{p-1}`$ 先升后降，严格凸区至多一段，前后均为凹区。若严格凸区中有一个驻点，它是唯一可能的内部极小点；在两侧凹区只需比端点。

取上式两个指数界组成的闭区间 $`P`$ 和
```math
X=[0.299198152117177,\ 0.299198152117178].
```
用[有理区间代码](entropy_limit.py)验证：在 $`X\times P`$ 上 $`g_{vv}\gt0`$；当 $`p\in P`$ 时，$`X`$ 左端的 $`g_v`$ 严格负，右端严格正。故唯一的内部极小点位于 $`X`$。在 $`P`$ 的下端，取 $`X`$ 中点的函数下界，扣掉两端导数绝对值上界乘半宽，仍超过 $`2.8\times10^{-18}`$；在 $`P`$ 上端，中点函数上界低于 $`-6.2\times10^{-18}`$。极小值随 $`p`$ 连续严格下降，因而上述严格包围成立，接触点也在 $`X`$ 内。

脚本复用[矩形界的向外取整运算](rect_limit.py)，只用整数和有理数。它不靠把区间离散为一串采样点。在本目录运行：

~~~sh
python -B entropy_limit.py
~~~

## 3. 为什么单行定理不能再推高

在正象限取两个坐标 $`z,x`$。只考察 $`z`$ 行的单价
```math
w(z,x)=(z^p+\lambda x^p)^{1/p},\qquad \lambda>0.
```
设 $`F=\int_0^1 w(1,x)\,dx`$，$`q=\int_0^1 x\partial_x w(1,x)\,dx\gt0`$，
$`D(x)=\partial_z w(1,x)`$。由 Euler 公式 $`\bar D=\int_0^1 D=F-q`$。对 $`0\lt v\lt1`$ 在单位正方形上加一条薄带：
```math
H_d=(0,1)^2\ \cup\ \{1\lt z<1+d,\ 1-v\lt x<1\}.
```
按[单行定理 §1](row-entropy.md)的记号，考察
```math
\mathcal J_z(H_d)=\mathcal A_z(H_d)-F|H_d|+
q(\mathcal L_z(H_d)-\mathcal L_x(H_d)).
```
初值为零；沿 $`z`$ 的长线从 1 变到 $`1+d`$，覆盖宽度 $`v`$；沿 $`x`$ 新增的各线长度为 $`v`$。所以
```math
\begin{aligned}
\mathcal L_z(H_d)&=v(1+d)\log(1+d),&
\mathcal L_x(H_d)&=dv\log v,\\
\frac{1}{qv}\frac{d}{dd}\mathcal J_z(H_d)\Big|_{0+}
&=-\log v-\frac{\bar D-\mathrm{avg}_{[1-v,1]}D}{q}.
\end{aligned}
```
当 $`\lambda\downarrow0`$，有 $`D(x)=1-(1-1/p)\lambda x^p+O(\lambda^2)`$ 和 $`q=\lambda/(p+1)+O(\lambda^2)`$，故末行趋于 $`-\log v-h_p(v)`$。只要 $`p\gt p_{\mathrm{ent}}`$，就能先选使极限严格负的 $`v`$，再取足够小的固定 $`\lambda`$，最后取足够小的 $`d\gt0`$，得到 $`\mathcal J_z(H_d)\lt0`$。本例沿 $`z`$ 每条非空线都从底部开始，不是用 $`\mathcal A_z`$ 低估了该行实付费用。

因此不能仅靠改进普通单行估计的证明来弥合空档：**不等式本身就失效了**。但这个 $`x`$ 方向的新增带子不接底，实际有两堵侧墙，$`\mathcal L_x`$ 只记录总长，没有区分它们。若能把这笔额外费用从别的行调过来，整体临界值仍可能高得多。见[长环上的双行配对](arbitrary-chain.md)与[矩形台阶的精确上界](rect-limit.md)。
