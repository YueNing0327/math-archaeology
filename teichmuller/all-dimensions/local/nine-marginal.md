# 九维压底：配对同一纵线的缺失层和多余层

[九维障碍](nine-barrier.md)排除了“在每条横线上加同一种缺陷补偿，使任意标签的并交比较都无损”的做法。这里不修补单线价格，而是允许边际随底集增大而下降。**将同一纵线上缺失和多出的高度配成对，每移动一次只扣一份边际落差。**

令 $`c=\log2,\ d=1/6,\ A_0=2c/d`$，沿用[冻结分母压底](shorter.md)的
```math
 \delta(I)=\min_{\tau\ge0}\{c|I\setminus(0,\tau)|+d|(0,\tau)\setminus I|\},
 \qquad L(I)=|I|e^{-\delta(I)/|I|}\quad(|I|>0).
```
价格 $`\Psi`$ 一阶连续、有限分段二次可微。令 $`m=\Psi'-1`$，所需的全部价格条件为
```math
 0\le m\le M=.506,\qquad
 m'\ge-\frac{1-\kappa m}{\lambda}\quad\text{在光滑段},\qquad
 \kappa=.25,\quad\lambda=4.8 .\qquad (1)
```
例如 $`\Psi(t)=1+t+A(t)-B(-t)`$，$`A,B`$ 在负半轴取零，$`A`$ 凸，$`0\le A',B'\le M`$，且 $`B''\le(1-\kappa B')/\lambda`$，即给出 (1)。这里不以法向或环的结论为前提。

**结论。** 对有界可测平面集 $`H`$，把纵线 $`I_y`$ 替换为等长的初始区间得 $`H^\circ`$。记 $`l(y)=|I_y|,\ v(y)=\delta(I_y)/(2c)`$；$`\mathcal H^*,\mathcal P,\mathcal P^\circ`$ 取 [lower-small.md §1](lower-small.md) 的定义，$`\mathcal P^\circ`$ **保留原纵线分母**。则
```math
 \boxed{\quad
 \mathcal H_H^*-\mathcal P(H)
 \ \ge\ \mathcal H_{H^\circ}^*-\mathcal P^\circ
       -\mu\int\min\{l,A_0 v\}\,dy,\qquad \mu=.146 .
 \quad}\qquad (2)
```
更精确的误差是 $`\mu|H\setminus H^\circ|`$。小相对价预算可放宽用 $`.16`$，但只对与第一层相减的 $`h`$ 份计费。当 $`v=l/2`$ 时，每行只扣 $`2\mu h v`$，而非 $`\mu h A_0 v`$。

## 1. 两个嵌套底集的边际落差

取任意有限横向网格，格 $`j`$ 的宽度为 $`b_j`$，有固定实标签 $`d_j`$。格并 $`S`$ 的价格是
```math
 F(S)=\int_S\Psi(\log L(S)-d_j)\,dy,\qquad F(\varnothing)=0.
```
若 $`a`$ 是 $`S`$ 外的一格，记 $`\Delta_a(S)=F(S\cup\{a\})-F(S)`$，此处以格编号表示格并。我们证明
```math
 X\subseteq Y,\quad a\notin Y
 \quad\Longrightarrow\quad
 \Delta_a(X)-\Delta_a(Y)\le\mu b_a .\qquad (3)
```

如 [shorter.md §2](shorter.md)，连续填充各格至 $`s_j\in[0,b_j]`$，令
```math
 \ell=\sum_j s_j,\qquad
 \delta=\min_\tau\left\{d\tau+c\ell-(c+d)\sum_{j\text{ 在前缀 }\tau\text{ 内}}s_j\right\},
 \qquad u=\delta/\ell,\qquad R=\log\ell-u .
```
最小值取遍网格前缀端点（含 0），空隙计入 $`\tau`$。在全格或空格的顶点恢复原价。$`\ell\gt0`$ 时 $`0\le u\le c`$，$`F=\sum_j s_j\Psi(R-d_j)`$。对填充量 $`s_a`$ 取右导数时选最右最优前缀，$`\delta_a`$ 在前缀内为 $`-d`$，在外为 $`c`$。因此
```math
 x=\ell R_a=1+u-\delta_a,\qquad
 F_a=\Psi(R-d_a)+x\left[1+\frac1\ell\sum_j s_j m(R-d_j)\right].
```

在 $`X,Y`$ 两份背景中给 $`a`$ 同时填入相同的 $`s_a\in(0,b_a)`$；以下也对任何逐格不减的两份填充成立。以下标 $`X,Y`$ 区分各量，另记
```math
 z=\log(\ell_Y/\ell_X),\quad r=e^{-z},\quad
 \bar c=.6932>c,\quad L_0=1+\bar c+d,\quad
 J=(L_0-1)(1-r),\qquad T=z+J .
```

较长前缀减去较短前缀的费用差随各格填充量不增，所以最右最优前缀只会右移，$`\delta_{a,Y}\le\delta_{a,X}`$。又每份前缀费用降低不超过 $`d(\ell_Y-\ell_X)`$，故 $`u_Y\ge r u_X-(1-r)d`$。由此
```math
 0<x_X,x_Y\le L_0,\qquad x_Y\ge x_X-J,\qquad
 0\le R_Y-R_X\le T .
```
非负性由每格的 $`R_j\ge(1-c)/\ell`$ 得出。用 $`\Psi'\ge1`$，边际中不含 $`m`$ 的两项相减至多为
```math
 -(R_Y-R_X)+x_X-x_Y=-z+\delta_{a,Y}-\delta_{a,X}\le-z .
```

**保留旧格的斜率。** 由 (1)，$`1-\kappa m`$ 乘以 $`e^{-\kappa t/\lambda}`$ 后对自变量 $`t`$ 非增。设某旧格在 $`X`$ 中的附加斜率为 $`m_0`$，则在 $`Y`$ 中至少为
```math
 \beta_T(m_0)=\left[\frac1\kappa-
 \left(\frac1\kappa-m_0\right)e^{\kappa T/\lambda}\right]_+,
 \qquad 0\le\beta_T(m_0)\le m_0 .
```
$`Y`$ 中新增长度的附加斜率非负，可以丢去。按旧格权重 $`s_{j,X}/\ell_X`$ 平均之前，每个旧格对附加项之差的贡献至多
```math
 \begin{aligned}
 x_X m_0-rx_Y\beta_T(m_0)
 &\le x_X[m_0-r\beta_T(m_0)]+rJ\beta_T(m_0)\\
 &\le L_0 m_0-r(L_0-J)\beta_T(m_0).
 \end{aligned}
```
末式关于 $`m_0`$ 非减：$`\beta_T`$ 的斜率至多 $`e^{\kappa T/\lambda}`$，而 $`T\le L_0z`$、$`\kappa L_0\lt\lambda`$ 给出 $`r e^{\kappa T/\lambda}\le1`$。故
```math
 F_{a,X}-F_{a,Y}
 \le D(z):=L_0M-z-r(L_0-J)\beta_T(M).\qquad (4)
```
下节给出 $`D(z)\lt\mu`$ 对一切 $`z\ge0`$。在 $`s_a`$ 上积分即得 (3)。当 $`X`$ 为空时从 $`s_a\gt0`$ 取极限；价格至多按对数线性增长，$`F`$ 在零总长处连续，导数的对数奇性可积。

## 2. 一条 14 次多项式覆盖全部长度比

置 $`w=1-r\in[0,1)`$，则 $`J=(L_0-1)w`$。先固定 $`r,J`$，把 (4) 右边的 $`z`$ 单独看成变量。截零分支上导数为 $`-1`$；$`\beta_{z+J}(M)\gt0`$ 时导数为
```math
 -1+\frac{r(L_0-J)}{\lambda}(1-\kappa M)e^{\kappa(z+J)/\lambda}
 \le -1+L_0/\lambda<0.
```
因此可将显式的 $`z`$ 和 $`\beta`$ 内的 $`z`$ **同时**换成下界
```math
 Z=w+w^2/2+w^3/3+w^4/4\le-\log(1-w).
```
令 $`t=\kappa(Z+J)/\lambda`$，则在整个闭区间 $`[0,1]`$ 上 $`0\le t\le2/3`$。从三次项开始按比值至多 $`t/4`$ 求和，
```math
 e^t-1\le t+t^2/2+\frac{t^3}{6(1-t/4)}
 \le E(t):=t+t^2/2+t^3/5 .
```
放掉 $`\beta`$ 的正部只会进一步增大上界，故
```math
 D(z)\le U(w):=L_0M-Z-(1-w)(L_0-J)
       \left[M-\left(\frac1\kappa-M\right)E(t)\right] .
```

[有理验证器](verify_nine_marginal.py)将 $`\mu-U(w)`$ 的幂系数 $`a_i`$ 换为 14 次 Bernstein 系数
$`b_j=\sum_{i=0}^j a_i\binom ji/\binom{14}i`$。在每次二分时，对系数列反复取相邻均值，三角表左右边即子区间的系数列，右边按反序取。因基函数非负且和为 1，最小系数就是函数下界之一。在 64 个闭区间上所有系数均 $`\gt.00034711`$。这是有理运算得到的连续上界，不依赖浮点极大点或任何截断长度比。

## 3. 缺失层与多余层配对，误差不乘二

先取有限网格并。按每格对应纵线长度 $`l_a`$ 递减排列格编号，同长任选固定顺序，**不移动格子的几何位置**。记 $`P_{a-1}`$ 为排在 $`a`$ 前面的全部格。对高度 $`x`$，令 $`S=H^x`$ 为原横线、$`T=(H^\circ)^x`$ 为压底横线；$`T`$ 正好是这一顺序的前缀。写
```math
 F(S)-F(T)=[F(S\cup T)-F(T)]-[F(S\cup T)-F(S)] .
```
两项都按编号从小到大逐格加入。对每格 $`a`$：

* 若 $`a\in S\setminus T`$，第一项加它时的背景是 $`X_a(x)=T\cup(S\cap P_{a-1})\subseteq P_{a-1}`$。
* 若 $`a\in T\setminus S`$，第二项加它时的背景是 $`Y_a(x)=S\cup P_{a-1}\supseteq P_{a-1}`$。

对固定 $`a`$，前一类高度集为 $`E_a=I_a\setminus(0,l_a)`$，后一类为 $`D_a=(0,l_a)\setminus I_a`$。两集等长，记作 $`\sigma_a`$。若 $`\sigma_a\gt0`$，**任取** $`x\in E_a,\ x'\in D_a`$ 都有
$`X_a(x)\subseteq P_{a-1}\subseteq Y_a(x')`$。同一格的标签不随高度改变，可将 (3) 用在这对不同高度上。对 $`E_a\times D_a`$ 积分，除以 $`\sigma_a`$，得
```math
 \int_{E_a}\Delta_a(X_a(x))\,dx
 -\int_{D_a}\Delta_a(Y_a(x'))\,dx'
 \le\mu b_a\sigma_a .
```
$`\sigma_a=0`$ 时两项皆零。逐格相加即得
```math
 \int [F(H^x)-F((H^\circ)^x)]\,dx
 \le\mu |H\setminus H^\circ|
 \le\mu\int\min\{l,A_0v\}\,dy .
```
最后一步用 $`|I\setminus(0,l)|\le l`$ 和 $`|I\setminus(0,l)|\le\delta(I)/d`$：比较前缀若短于 $`l`$，其外占据至少有这么长；若长于 $`l`$，其内空隙至少有这么长。这里用到 $`c\gt d`$。

取每格标签 $`d_a=\log L(I_a)`$，消去原图与压底图共有的体积和冻结分母项，得到 (2)。零长格不参与。对有界可测集，沿用 [shorter.md §2](shorter.md) 的对称差逼近：压底不扩大对称差，故 $`|H\setminus H^\circ|`$ 也随逼近收敛。先传递这一更强的误差界，再逐纵线放宽成 (2)。

~~~sh
python -B verify_nine_marginal.py
python -B verify_nine_marginal.py --refine 2
~~~
