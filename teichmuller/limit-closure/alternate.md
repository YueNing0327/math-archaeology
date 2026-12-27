# 同一条坏线，两种投影：把任意矩阵归约为两个标量区间

固定 $`p=p_{\mathrm{rect}}`$（[定义与定位](../high-limit/rect-limit.md)），令
```math
\gamma=1-\frac1p,\quad c=\log 2,\quad d=\frac16,\quad
A=\frac{2c}{d},\quad \rho=\frac{1}{A},\quad
\alpha=\frac7{20},\quad C=\frac32,\quad K=\frac{41}{10}.
```
这里 $`5\lt p\lt51/10`$。错位费始终使用 $`c,d`$，其法向可行性见[结构筛选 §1](../wall-prices/gap-structure.md)。$`\alpha`$ 只调节实付墙费的分配，不改变任何方向的报价。

要证明的是[实墙证明 (1)](../wall-prices/wall-payment.md)的**单行不等式**。难处在于：同一行中，某个方向流量很小，投影损失却可能占这个方向流量的很大比例。下文不逐方向强求这个比例小，而是在面平均之前，连同多出来的自身价一起结算。第一层始终用[带错位费的投影余量](../wall-prices/projection-rebate.md)，第二层始终用[封顶投影定理](capped-projection.md)。后文分区只改变怎样估计这两个量，并不在期望内部改换投影定理。

## 1. 把多出来的高度变成可转移的自身价

固定收费方向 $`i`$，记 $`x=x_i`$、$`y=x_{\widehat i}`$，
```math
w(x,y)=\left(a_i x^p+\sum_{j\ne i}a_j y_j^p\right)^{1/p},\quad
r_0=a_i^{1/p},\qquad w_B(x,y)=w(Bx,y)\quad(B\ge0).
```
先取所有系数严格正。让 $`H`$ 为正象限内有界可测集，几乎每个 $`x`$ 截线 $`I_y`$ 模零为有限个区间的并。沿 $`y`$ 积分各正端点的单价，得到 $`P_i^+(H)`$。用
```math
\delta(I)=\inf_{t\ge0}\{c|I\setminus(0,t)|+d|(0,t)\setminus I|\},\qquad
L^*(I)=|I|\log |I|-\delta(I),
```
并以 $`\mathcal L_j^*`$ 表示沿 $`j`$ 方向的逐线积分。沿用[两层构造](layers.md)：
```math
l=|I_y|,\quad D=\{l>0\},\quad E=\{\delta(I_y)>0\},\quad
v=\frac{\delta(I_y)}{2c},\quad f_1=l-v,\quad f_2=v.
```
两张沿自身轴从零起的下图 $`H_m=\{(x,y):0\lt x\lt f_m(y)\}`$ 的底分别是 $`D,E`$。总量 $`V=|H|`$，第二层体积 $`V_2=\int v`$；记 $`V_1=V-V_2`$。因 $`0\le v\le l/2`$，第一层付费不超过最远正端点。对 $`y\in E`$，最远端之前总空隙长 $`g=\mathrm{ess\,sup} I_y-l`$ 满足 $`g\ge\delta(I_y)/d=Av`$。其余正端点中，每个空隙的右端都在，故由坐标单调和三角不等式，费用至少是 $`w(g,y)`$。因此
```math
P_i^+(H)\ \ge\
\int_D w(f_1,y)\,dy+
\int_E \big[\alpha w_A(v,y)+(1-\alpha)w_0(v,y)\big]\,dy .
\qquad (1)
```
这里第二项只是取两个下界的凸组合。即使幅度很小的错位也按同一公式处理。

令 $`U=(U_j)_{j\ne i}`$ 为独立的单位均匀数。对 $`w_B`$ 记面平均 $`F_B=\mathbb E w_B(1,U)`$、自身导数均值 $`G_B=\mathbb E\partial_x w_B(1,U)`$、边际 $`q_{Bj}=\mathbb E[U_j\partial_jw_B(1,U)]`$，以及投影损失系数 $`\widehat q_{Bj}`$。省略下标 $`B`$ 表示 $`B=1`$，记 $`Q=\sum_{j\ne i}q_j`$，则 $`F=G+Q`$。设
```math
Z=\frac{\sum_{j\ne i}a_j U_j^p}{a_i},\quad z=Z^{1/p},\quad
\pi_j=\frac{a_j U_j^p}{a_iZ},\quad
r_B=(1+Z/B^p)^{-\gamma}\quad(B>0),\qquad q=Zr_1 .
```
几乎处处 $`Z\gt0,\ \sum_j\pi_j=1`$。直接代入[投影余量 (2)](../wall-prices/projection-rebate.md)得
```math
G_B=r_0\mathbb E[B r_B],\qquad
q_{Bj}=r_0\mathbb E[\pi_j B(Z/B^p)r_B],\qquad
\widehat q_{Bj}=r_0\mathbb E[\pi_j B(1-r_B)/\gamma].
```
对 $`B=0`$ 用 $`G_0=0,\ q_{0j}=r_0\mathbb E[\pi_j z]`$；此时只使用[纯投影界](../wall-prices/wall-payment.md) (5)，不扣损失。具体说，在纯投影界的证明中对 $`w(0,\cdot)`$ 自身取切线即可；也可以在该界右侧先取 $`w_B`$ 的边际，再令 $`B\downarrow0`$，由端点减平均公式得到同一结果。

记 $`M_j(D)=\int_D L_j^D`$，$`L_j^D`$ 为 $`D`$ 的第 $`j`$ 向截长，$`T_{\gamma,j}(H_2)`$ 表示[封顶投影定理](capped-projection.md)的 $`\mathcal T_j(v)`$。把两份投影定理写成成本下界即为
```math
\begin{aligned}
\int_D w(f_1,y)&\ge GV_1+\sum_j q_j M_j(D)-\sum_j\widehat q_j R_j^*(H_1),\\
\int_E w_A(v,y)&\ge G_A V_2+\sum_j q_{Aj} M_j(E)-\sum_j \widehat q_{Aj}T_{\gamma,j}(H_2),\\
\int_E w_0(v,y)&\ge\sum_j q_{0j}M_j(E).
\end{aligned}
```
从现在起各方向和均限于 $`j\ne i`$。设
```math
\begin{aligned}
h&=\frac{1-r_1}{\gamma q},&
h_2&=\frac{\alpha A(1-r_A)}{\gamma q},\\
k&=1-\frac{(1-\alpha)z+\alpha A(Z/A^p)r_A}{q},&
s&=\frac{\alpha A r_A-r_1}{q}.
\end{aligned}
\qquad (2)
```
注意 $`k`$ 可负，不能把 $`k`$ 当成概率。将 (1) 的下界代入目标左边
```math
P_i^+(H)-F V+Q\mathcal L_i^*(H)-\sum_j q_j\mathcal L_j^*(H)
```
得到其下界为
```math
r_0\mathbb E\!\left[q\sum_j\pi_j
\left(U_j^*-h R_j^*(H_1)-h_2 T_{\gamma,j}(H_2)-kM_j(E)+sV_2\right)\right],
\qquad (3)
```
其中 $`U_j^*=M_j(D)+M_j(E)-V+\mathcal L_i^*(H)-\mathcal L_j^*(H)`$。式 (3) 中的 $`sV_2`$ 来自两层的自身价减去原来的 $`GV`$，即 $`(\alpha G_A-G)V_2=r_0\mathbb E[qs]V_2`$。利用 $`\sum_j\pi_j=1`$ 才分到各方向，因而没有重复计入。注意 $`k,s`$ 在 $`z\downarrow0`$ 时可以无界，但 $`qk,qs,qh,qh_2`$ 对固定行的全部 $`U`$ 有界。期望保留外层因子 $`q`$，不拆成可能发散的无权积分。

## 2. 固定一个平面截片

固定除 $`x=x_i,y=x_j`$ 以外的坐标，以下 $`D,E`$ 表示该平面的底集。空片跳过，否则两轴同时除以原底长 $`|D|`$，使 $`|D|=1`$，记 $`b=|E|`$。不平移也不排列 $`D`$。式 (3) 括号内各量在这两个坐标中按面积缩放：两个截长对数的尺度项抵消，$`T_\gamma`$ 中的比值也不变。令
```math
\begin{gathered}
I^x=\{y:x\in I_y\},\quad \beta(x)=|I^x|,\quad
\mathcal H=-\int\beta\log\beta\,dx,\quad
\mathcal H^*=\mathcal H+\int\delta(I^x)\,dx,\\
\psi(t)=1-t+t\log t,\quad V_2=\int_E v,\quad
U^*=\int_D\psi(l)+b^2+\mathcal H^*-2cV_2 .
\end{gathered}
```
$`0\log0=0`$。$`V_2`$ 在本节及以下表示该片的第二层面积。将 $`I_y`$ 换成 $`(0,f_1(y))`$ 所得的横向报价记 $`\mathcal H_1^*`$，则
```math
R_1^*=\int_D\psi(l-v)+\mathcal H_1^*,\qquad
B_2=b\int_E\psi(v/b).
```
空第二层的量均取 0。我们要对每个 $`z\gt0`$ 证明
```math
\boxed{\quad U^*-hR_1^*-h_2T_2-k b^2+sV_2\ge0,\quad}
\qquad (4)
```
其中 $`T_2`$ 是第二层的 $`T_\gamma`$。以下各估计都保留 $`H`$ 原有的交叠，而非假定坏截线仅有一个区间。

### 2.1 原来的交叠提供多少熵

当 $`0\lt b\lt1`$，从好线和坏线两类中分别独立按条件均匀分布抽一条，记为 $`I_G,I_E`$。$`\beta(x)`$ 是 $`(1-b)\mathbf1_{I_G}+b\mathbf1_{I_E}`$ 的期望。由 $`-t\log t`$ 的凹性，
```math
\mathcal H\ge
\mathbb E\!\left[(1-b)(-\log(1-b))|I_G\setminus I_E|
+b(-\log b)|I_E\setminus I_G|\right].
```
好线为初始区间，所以 $`\delta(I_E)\le d |I_G\setminus I_E|+c |I_E\setminus I_G|`$，且 $`\mathbb E\delta(I_E)=2cV_2/b`$。因此
```math
\mathcal H^*\ge\mathcal H\ge C_b V_2,\qquad
C_b=\min\left\{A\frac{(1-b)(-\log(1-b))}{b},-2\log b\right\}.
\qquad (5)
```
取 $`C_1=0`$。$`b\ge1/16`$ 时 $`C_b=-2\log b`$：因 $`-\log(1-b)\ge b`$ 且 $`(-\log b)/(1-b)`$ 递减，在左端已小于 $`A/2=6c`$。$`0\lt b\le1/16`$ 时两项均至少为 $`8c`$。

### 2.2 第一层：两种控制

下列两式同时成立：
```math
\mathcal H_1^*\le\mathcal H^*+(1+d)V_2,\qquad
\mathcal H_1^*\le(1+\rho)\mathcal H^* .
\qquad (6)
```
第一式：把 $`I_y`$ 压成初始区间，横向的 $`\mathcal H^*`$ 不增，见[法向报价 §6](../wall-prices/normal-price.md)。再逐线删去长度 $`v`$。横向任一截线若由 $`S`$ 缩到 $`S'\subset S`$，则 $`\delta(S')-\delta(S)\le d |S\setminus S'|`$，用 $`S`$ 的比较区间即可。又 $`(t\log t)'\le1`$ 对 $`0\lt t\le1`$ 成立，故负熵也至多增加删掉的长度。积分得第一式。

第二式和下一节共用一个比较。对两个集合 $`I,J`$，在 $`\delta`$ 中试同一个初始区间，得
```math
\begin{aligned}
v(I)-v(J)&\le\tfrac12|I\setminus J|+\rho |J\setminus I|,\\
f_1(I)-f_1(J)&\le(1+\rho)|I\setminus J|-\tfrac12|J\setminus I|.
\end{aligned}
\qquad (7)
```
特别地，$`f_1`$ 按包含关系单调。

为比较熵，设非负高度 $`f`$ 支于 $`D`$，$`\ell_f(x)=|\{y:f(y)\gt x\}|`$。对 $`0\lt t\lt1`$，置 $`m_t(u)=\min(t,u)-tu`$。在 $`D`$ 中按 $`f`$ 取最高的长度 $`t`$ 的集合 $`S`$，必要时分割等值集，则
```math
\int_0^\infty m_t(\ell_f(x))\,dx
=\int_{S\times(D\setminus S)}(f(y)-f(y'))\,dy\,dy'.
```
右边如将差值换成 $`|I_y\setminus I_{y'}|`$，按 $`x`$ 分层后，被积项为
$`u(1-t-\beta+u)`$，$`u=|S\cap I^x|`$。两因子在可行区间内都非负且随 $`u`$ 增加，代入 $`u=\min(t,\beta)`$ 即得上界 $`m_t(\beta)`$。换成 $`|I_{y'}\setminus I_y|`$ 时对补集做同一计算，得到 $`m_t(1-\beta)`$。

因此对任一由 $`m_t`$ 非负叠加所得的函数 $`m`$，由 (7) 有
```math
\begin{aligned}
\int m(\ell_{f_1})&\le (1+\rho)\int m(\beta),\\
\int m(\ell_v)&\le \int\left[\tfrac12 m(\beta)+\rho m(1-\beta)\right].
\end{aligned}
\qquad (8)
```
这里 $`\ell_v`$ 也按整个 $`D`$ 计算，$`v`$ 在好线上为零。对 $`m(u)=-u\log u=\int_0^1 m_t(u)\,dt/t`$，第一行即为 (6) 第二式的熵部分。

还要核对错位费。对每条 $`I^x`$ 取一个比较初始区间 $`J^x`$，写 $`J_y=\{x:y\in J^x\}`$。随 $`y`$ 增大，$`J_y`$ 按包含关系递减，故 $`f_1(J_y)`$ 的超水平集均为初始区间。用它们作 $`\delta`$ 的比较区间，逐层积分，所得费用至多为
```math
\int \left[c(f_1(I_y)-f_1(J_y))_+
+d(f_1(J_y)-f_1(I_y))_+\right]dy
\le(1+\rho)\int [c|I^x\setminus J^x|+d|J^x\setminus I^x|]\,dx.
```
由 (7) 得最后一步。此处 $`y`$ 在整条正半轴上积分，不将比较区间截到 $`D`$ 内。为保证可测，可在包含 $`H`$ 的有界方框内取逐次细化的有限网格，逐线取费用最小的最短网格初始区间，空线取空集。目标关于端点连续且一致 Lipschitz，令网格趋细即可。这完成 (6)。

### 2.3 第二层：截断熵控制

我们将使用
```math
T_2\le \gamma b^2+K V_2,\qquad
T_2\le C B_2+C\left(\tfrac12+3\rho\right)\mathcal H .
\qquad (9)
```
对底长 $`L`$、高度 $`f`$ 写 $`\ell=\ell_f`$。按[封顶投影定理](capped-projection.md)，
```math
T_\gamma(f)=\gamma L^2+\int \ell(x)\phi(\log(x/\ell(x)))\,dx,\qquad
\phi(t)=
\begin{cases}
\gamma t,&t\le0,\\
h_p(e^{-t}),&t>0,
\end{cases}
```
其中 $`h_p(u)=\gamma(1-u)[1-(1-u)^p]/u`$，空截线贡献 0。因为 $`h_p(u)\le(p-1)(1-u)\le K(1-u)`$，立即有第一式。又有 $`h_p(u)\le C(-\log u)`$：由[统一报价](../wall-prices/gap-structure.md)，令 $`X=1/u`$，只需 $`\min(c,d(X-1))\le(\log X)/2`$。在 $`[1,4]`$ 上用 $`\log X\ge(X-1)/3`$，在 $`[4,\infty)`$ 上用 $`\log X\ge2c`$。

置 $`m(u)=u\min(-\log u,K/C)`$，$`m(0)=0`$。先证明一般的
```math
T_\gamma(f)\le C L\int\psi(f/L)+C L\int m(\ell(x)/L)\,dx ,
\qquad (10)
```
第一项对该层底集积分。共同缩放到 $`L=1`$，记 $`t=\ell(x)`$，则
```math
B=\int\psi(f)=1+\int t\log x\,dx
=\int_0^1 (1-t)(-\log x)\,dx+\int_1^\infty t\log x\,dx .
```
从 $`T_\gamma`$ 减去 $`\gamma B`$，只需逐点用 $`(C-\gamma)B`$ 的最后一种表示及 $`C m(t)`$ 控制 $`t[\phi(\log(x/t))-\gamma\log x]`$。略去 $`t=0`$。

* $`0\lt x\le t`$：差为 $`\gamma t(-\log t)`$，不超过 $`Ct(-\log t)`$。若 $`t\ge1/4`$，它也不超过 $`Kt`$；若 $`t\lt1/4`$，则 $`\gamma t\le(C-\gamma)(1-t)`$，可用 $`(C-\gamma)(1-t)(-\log x)`$ 直接控制。
* $`t\lt x\le1`$：用 $`\phi\le C\log(x/t)`$ 得上界 $`Ct(-\log t)`$。另用 $`\phi\le K(1-t/x)`$ 和 $`1/x\ge-\log x`$ 得上界 $`Kt+(\gamma t-Kt^2)(-\log x)`$。其中 $`\gamma t-Kt^2\le(C-\gamma)(1-t)`$，因为 $`Ct-Kt^2\le C^2/(4K)\lt C-\gamma`$。
* $`x\gt1`$：分别用 $`\phi\le C\log(x/t)`$ 及 $`\phi\le K`$，立即得 $`(C-\gamma)t\log x+C m(t)`$。

这就证明了 (10)。对 $`f=v,L=b`$ 使用它。因为 $`b\,m(\ell_v/b)\le m(\ell_v)`$，可以把熵按 $`D`$ 而非 $`E`$ 计算。函数 $`m`$ 可用于 (8)：令 $`\tau=e^{-K/C}`$，则 $`m(u)=m_\tau(u)+\int_\tau^1 m_t(u)\,dt/t`$，直接积分可验。又
```math
m(1-\beta)\le3(-\beta\log\beta)\quad(0\le\beta\le1).
```
事实上 $`-\beta\log\beta\ge\beta(1-\beta)`$；当 $`\beta\le11/12`$，用 $`-\log(1-\beta)/\beta`$ 递增且在右端小于 3；其余范围用 $`K/C=41/15\lt11/4\le3\beta`$。将这些估计代入 (8) 第二行，即得 (9) 第二式。

## 3. 只剩两个变量 $`z,b`$

由幂函数的严格凹性，$`h=((1+Z)^\gamma-1)/(\gamma Z)\in(0,1)`$。若 $`b=0`$，则 $`V_2=T_2=0`$，由 (6) 第一式 $`0\le R_1^*\le U^*`$，所以 (4) 成立。以下设 $`0\lt b\le1`$。为避免混淆，$`D_0`$ 只表示下表中的标量，不是底集。统一置 $`a=1-h`$，并按区域选择参数：

| 区域 | $`D_0`$ | $`m_0`$ | $`u`$ | $`J`$ |
|---|---|---|---|---|
| I：$`z\le3`$ 或 $`b\le1/16`$ | $`1-k-\gamma h_2`$ | $`1-h`$ | $`2-h`$ | $`h(1+d)+K h_2`$ |
| II：$`z\ge3`$ 且 $`b\ge1/16`$ | $`1-k-C h_2`$ | $`1-(1+\rho)h-C(\tfrac12+3\rho)h_2`$ | $`2-h-C h_2`$ | $`0`$ |

在区域 I 用 (6)、(9) 各自的第一式；在区域 II 用各自的第二式，并以 $`\mathcal H\le\mathcal H^*`$ 处理第二层。记 $`\lambda=0`$（I）或 $`\lambda=C h_2`$（II）。两区均有 $`D_0,m_0\ge0,\ u\gt0`$，后文的[常数验证](transfer-constants.md)同时检查这些条件。于是 (4) 左边至少为
```math
\int_D\!\left[\psi(l)-h\psi(l-v)\right]
-\lambda\int_E[v\log(v/b)-v]
+D_0 b^2+(s-2c-J+m_0 C_b)V_2 .
\qquad (11)
```
注意 $`B_2`$ 中常数项 $`b^2`$ 已并入 $`D_0 b^2`$，不再保留在积分内。好线上只剩 $`(1-h)\psi(l)\ge0`$。把常数 $`D_0 b^2`$ 均摊到 $`E`$，对固定 $`l`$ 得到关于 $`v\in[0,l/2]`$ 的凹函数；因此只需查两端。

* $`v=0`$ 时是 $`(1-h)\psi(l)+D_0 b\ge0`$。
* $`v=l/2`$ 时令 $`t=l/2`$，用 $`c=\log2`$，所得函数恰为
```math
  a+D_0 b+u t(\log t-1)+(s-J+m_0 C_b+\lambda\log b)t .
```
  对 $`t\gt0`$ 取最小，非负的充要条件为
```math
  s\ \ge\ J+u\log\frac{u}{a+D_0b}-m_0 C_b-\lambda\log b .
  \qquad (12)
```

具体地，两个待验标量条件为
```math
\begin{aligned}
\mathrm{I}:\quad &s\ge h(1+d)+K h_2+u\log\frac{u}{a+D_0 b}-m_0 C_b ,\\
\mathrm{II}:\quad &s\ge u\log\frac{u}{a+D_0 b}+(2m_0-C h_2)\log b .
\end{aligned}
```
区域 II 用了 (5) 中 $`C_b=-2\log b`$。因 $`\rho=1/(12\log 2)\lt1/8`$，区域 II 亦可用更小的 $`m_0=1-9h/8-21h_2/16`$ 来验证，前提是这个数非负。这里的充要性只针对上述单变量最小化；对原问题这是充分条件。

[常数证明](transfer-constants.md)及其[有理复算](transfer_constants.py)验证了两个区域。故 (11) 非负，依次得到 (4)、(3)，从而
```math
\boxed{\displaystyle P_i^+(H)-F|H|+Q\mathcal L_i^*(H)
-\sum_{j\ne i}q_j\mathcal L_j^*(H)\ge0 .}
```
这一步只在 $`p=p_{\mathrm{rect}}`$ 结算；不需要让两区常数对所有低指数都成立。各行的报价相同，所以可在驻点盒归一化之后按平衡流相消。全空间截断和指数传递沿用[实墙证明 §5](../wall-prices/wall-payment.md)的步骤。
