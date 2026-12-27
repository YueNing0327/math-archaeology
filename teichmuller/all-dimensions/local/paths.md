# 有限路径的两条局部估计：正向指数与第二层截长

这里处理**实际齐次行的分层估计**，不是对旧的 $`A^*,C`$ 两种低报价混用。两个结论都与路径长度无关。

1. [第一层压底图](../../finite-threshold/ramp-projection.md)可以在零点右边使用**精确的指数价格**，不必留平坡。关键是先对高度积分，再估计已有各线的导数。负向增扣可以从对数距离 1 开始，附加斜率至多 $`1/10`$。
2. [两层拆线](../../limit-closure/alternate.md)中的第二层可以直接用[任意维盒核](../../binary-transfer/box-kernel.md)。当 $`1\lt p\le 51/10`$，归一化后的损失 $`T_2`$ 同时满足
   ```math
   \boxed{\quad T_2\le (p-1)V_2,\qquad T_2\le \frac{21}{16}\mathcal H .\quad}
   \qquad (1)
   ```
   这里 $`\mathcal H`$ 是**原图**的横向截长熵。两式分别不需要原来的常数项 $`\gamma b^2`$、高度项 $`\frac32 b\int_E\psi(v/b)`$。这正好避开第二层在高度 $`v`$ 略低于底长 $`b`$ 时与指数价格争用同一笔余量的问题。

两式是独立的局部引理。把它们用于给定的 $`p,n`$，还要验证该价格的法向条件、两层合计与环上收支。下文不以 $`p_n=R_n`$ 为假设。

## 1. 第一层：价格与投影结论

取 $`c=\log 2,d=1/6`$，对截线 $`J`$ 记
```math
\delta(J)=\inf_{s\ge0}
\{c|J\setminus(0,s)|+d|(0,s)\setminus J|\},
\qquad L(J)=|J|e^{-\delta(J)/|J|}.
```
空线取零。考虑
```math
\Psi(u)=1+u+P(u_+)-N((-u)_+),
\qquad (2)
```
其中 $`P,N`$ 在非负半轴连续分段光滑、全局 Lipschitz，满足
```math
P(0)=0,\quad 0\le P'(t)\le e^t-1,\qquad
N|_{[0,1]}=0,\quad 0\le N'(t)\le 1/10.
\qquad (3)
```
于是 $`1\le\Psi'\le\mathrm{const}`$、$`\Psi(u)\le e^u`$。例如正侧取 $`1+u+P(u)=e^u`$ 至某个正的截点，以后沿切线延伸。若要封顶，也可把补差 $`P`$ 与某个非负常数取小。对应[法向与环](actual.md)的记号，本页的 $`P,N`$ 分别是该文的 $`A,B`$ 在非负半轴上的限制。$`N`$ 的高度上限不参与下文两条局部估计。

令 $`x`$ 为自身坐标，$`y`$ 为其他坐标，$`w(x,y)`$ 为正系数对角 $`p`$ 次幂根，$`p\gt1`$。取 $`U`$ 为其他坐标上独立的单位均匀数，记
```math
\begin{aligned}
G&=\mathbb E\partial_xw(1,U),\qquad q_j=\mathbb E[U_j\partial_jw(1,U)],\\
Z&=\sum_j a_j U_j^p/a_x,\qquad
\pi_j=a_j U_j^p/(a_x Z),\qquad \gamma=1-1/p,\\
\widehat q_j&=\frac{a_x^{1/p}}\gamma \mathbb E[\pi_j(1-(1+Z)^{-\gamma})]\le q_j.
\end{aligned}
```
末式用 $`(1+Z)^\gamma\le 1+\gamma Z`$。取有界可测压底图 $`A=\{0\lt x\lt f(y)\}`$，非空底集 $`D`$。对其第 $`j`$ 向原底截长 $`b_j`$ 与图内修正截长 $`L_j`$ 置
```math
M_j(D)=\int_D b_j,\qquad C_j(A)=\int_A\Psi(\log(L_j/f)),\qquad R_j(A)=M_j(D)-C_j(A).
```
第一层法向假设是对本行及任意合并行、对单位面上所有切集 $`S`$ 都有
```math
\int_S(G-\partial_xw(1,y))\le
\sum_j\widehat q_j\int_S[1-\Psi(\log L_j^S)] .
\qquad (4)
```
则在任何有限维有
```math
\boxed{\quad
R_j(A)\ge0,\qquad
\int_D w(f(y),y)\,dy
\ge G|A|+\sum_j\{q_j M_j(D)-\widehat q_j R_j(A)\}.
\quad}\qquad (5)
```
第一式由 $`L_j\le b_j,\ \Psi\le\exp`$ 得到，不用 (4)。第二式下文给出新的导数证明和合并步骤。

## 2. 切向面导数：正侧的全部增量恰好放得下

按最大坐标截取 $`A_t=A\cap(0,t)^N`$，本节 $`N`$ 作维数时与函数 $`N(\cdot)`$ 区分。固定除 $`x,y_j`$ 之外的坐标，令 $`y_j`$ 在右端增长，按当前尺度 $`t`$ 同比归一。此时高度 $`h(y)\in[0,1]`$ 定义在 $`0\lt y\lt1`$，底外延零；新增的线高度是 $`r\in[0,1]`$。记
```math
B_x=\{y:h(y)>x\},\quad \beta=\beta(x)=|B_x|,\quad
\delta_x=\delta(B_x),\quad \xi=\delta_x/\beta,\quad \theta=\log\beta-\xi.
```
记 $`\dot\delta_x`$ 为右端前缀增长的导数（先按原尺度求导）；$`0\le\dot\delta_x\le c`$。事实上，删去新端点区间、将比较前缀截短只会减小费用，而复用原前缀至多增加 $`c`$ 倍新增占据长。记 $`\mathbb E_x`$ 为 $`B_x`$ 上的均值。当 $`r\gt0`$，在该切向面的 $`C_j`$ 导数中，这条底线的归一化贡献为
```math
\mathcal C=\int_0^r\left[
\Psi(\theta-\log r)
+(1+\xi-\dot\delta_x)\mathbb E_x\Psi'(\theta-\log h)
\right]\,dx .
\qquad (6)
```
新线直接入场，旧线用 $`\partial\log L=(1+\xi-\dot\delta_x)/(t\beta)`$，连同积分中的线长 $`t\beta`$ 就得到第二项。$`r=0`$ 时本项为零。以下只在几乎处处的增长端计算；此时 $`x\lt r`$ 的截线几乎处处有 $`\beta\gt0`$。

**底价。** 只用 $`1+u`$ 时贡献为
```math
2r-r\log r+\int_0^r (\log\beta-\dot\delta_x)\,dx.
```

**新线的正补差。** 由 $`\theta\le0`$ 及 (3)，积分至多
```math
rP(-\log r)\le 1-r+r\log r.
```
新线的负补差只会降低索取。

**旧线的正补差。** 最重要的一步是按实际高度积分，而不只统计落在正坡上的点数。由 $`\xi\ge0`$ 及 $`(1+\xi)e^{-\xi}\le1`$ 得
```math
(1+\xi-\dot\delta_x)P'((\theta-\log h)_+)
\le (1+\xi)(\beta e^{-\xi}/h-1)_+
\le (\beta/h-1)_+ .
```
故相应积分至多为
```math
\begin{aligned}
\int_0^r\int_{B_x}(1/h-1/\beta)_+\,dy\,dx
&\le\int_0^1\int_{B_x}(1/h-1)\,dy\,dx\\
&=\int_{\{h>0\}}(1-h)\,dy\\
&\le1-r+\int_0^r(1-\beta)\,dx-\int_r^1\beta\,dx.
\end{aligned}\qquad (7)
```
这里 $`x\lt h`$，所以零高度没有奇性。最后一行即 $`1-\int h`$。

**旧线的负侧斜率。** 先合计前三项，距离 2 还剩至少
```math
\int_0^r[\beta-1-\log\beta+\dot\delta_x]\,dx+\int_r^1\beta\,dx .
```
当 $`\beta\ge1/2`$，比较整段可得 $`\delta_x\le d(1-\beta)`$，从而
$`\log h-\theta\le\log 2+1/6\lt1`$，负侧斜率没有附加项。其余情形
```math
(1+\xi-\dot\delta_x)N'((\log h-\theta)_+)
\le (1+\log 2)/10<\log 2-1/2\le\beta-1-\log\beta .
```
因此总有 $`\boxed{\mathcal C\le 2}`$。这一步完全不含 $`\lambda`$ 的小量要求，只用 (3)。

## 3. 从两种面导数到 (5)

按[压底图的分面公式 §§4–5](../../finite-threshold/ramp-projection.md)，截线积分对 $`t`$ 局部绝对连续。该证明只需要 $`\Psi`$ 的线性增长与有界斜率：两种旧点导数的绝对值分别由常数乘截长的前缀导数和常数乘截长除以 $`t`$ 控制；新线入场的对数项由 $`1+|\log x|+|\log\beta|`$ 的相应前缀积分控制。折点可统一选任一满足 (3) 的单侧导数，因为绝对连续的自变量在相应水平集上几乎处处导数为零；拆给两张面的斜率须一致。对网格并也可直接分段积分。

将 (5) 的左减右记为 $`\mathcal D`$，对维数归纳。一维无边取等。各面除去共同的尺度因子：

* 自身面新点的第 $`j`$ 份入价为 $`\int_S \Psi(\log L_j^S)`$，旧线因高度扩张的分母导数至多为 $`-|S|`$，因为 $`\Psi'\ge1`$。$`M_j`$ 不增长，故 $`\mathcal D`$ 在本面非负正好由 (4) 保证。
* 切向 $`k`$ 面将 $`x,y_k`$ 合并为 $`w'(x,u)=w(x,x,u)`$，记 $`\alpha=a_k/(a_x+a_k)`$、$`d_j=q_j-q'_j\ge0`$，$`j\ne k`$。令面上压底图为 $`B`$，底 $`D_0`$，高度 $`r\le1`$，记原第 $`k`$ 向归一化底截长为 $`\rho\le1`$。由[合并恒等式](../../finite-threshold/ramp-projection.md)有
  ```math
  G'-G=2q_k+\sum_{j\ne k}d_j,\qquad
  \alpha G'\ge G'-G,\qquad
  (1-\alpha)\widehat q'_j\le\widehat q_j.
  ```
  用 $`w(r,1,u)\ge(1-\alpha)w'(r,u)+\alpha w'(1,u)`$，第一项用低维 (5)，第二项用纯投影界 $`\int_{D_0}w'(1,u)\ge G'|D_0|+\sum_{j\ne k}q'_j M_j(D_0)`$。因 $`R_j(B)\ge0`$、$`M_j(D_0)\le|D_0|`$、$`|B|\le|D_0|`$，扣除 $`G|B|`$ 和所有 $`j\ne k`$ 的投影净价后至少留下 $`2q_k|D_0|`$。第 $`k`$ 项逐线只需 $`(q_k-\widehat q_k)2\rho+\widehat q_k\mathcal C\le2q_k`$，由 §2 付清。

从零积分到覆盖图形即得 (5)。本证明只说明**压底图**的报价；尚不能把任意移位截线直接当作压底图。

## 4. 第二层：只保留高度层的截长

仍用同一组 $`G,q_j,\widehat q_j`$，但本节**不要求 (4)**。设底集为 $`E`$，非负图高为 $`v`$。固定除一根底轴之外的其余底坐标，在该轴上记
```math
b=|E|,\quad \ell(t)=|\{y\in E:v(y)>t\}|,\quad
h_p(q)=\gamma\frac{1-q}{q}[1-(1-q)^p],\qquad
T_2=\int_0^\infty\ell(t)h_p(\ell(t)/b)\,dt .
\qquad (8)
```
空乘积取零。记 $`\mathcal T_{2,j}`$ 为本式按其余底坐标的积分。则
```math
\boxed{\quad
\int_E w(v(y),y)\,dy\ge
G\int_E v+\sum_j[q_j M_j(E)-\widehat q_j\mathcal T_{2,j}].
\quad}\qquad (9)
```
这是[盒核 §4](../../binary-transfer/box-kernel.md)与[图高分层 §3.2](../../finite-threshold/finite-shape.md)的合用。为核对 $`\widehat q_j`$ 没有损失，以下重写最后一步。

先令 $`a_x=1`$，写 $`S_j(u)=\mathbb E\pi_j[1-(1+Zu^p)^{-\gamma}]`$、$`A_j=S_j(1)=\gamma\widehat q_j`$。有 $`G=1-\sum_j A_j`$。由盒核式 (6)，放小有效长度到普通长度后，除 $`\int_E v`$ 外每根底线至少收入
```math
\int_0^\infty(b-\ell(t))S_j((b-\ell(t))/t)\,dt .
```
令 $`r=1-\ell(t)/b`$。$`S_j`$ 关于输入的 $`p`$ 次方非减且凹，故 $`S_j(ru)\ge r^p S_j(u)`$。当 $`t\le b`$，被积项至少
```math
b r^{p+1}A_j=b A_j-A_j\ell(t)-\widehat q_j\ell(t)h_p(\ell(t)/b).
```
当 $`t\gt b`$，同样先下界为 $`br^{p+1}S_j(b/t)`$，再用 $`S_j(b/t)\le A_j`$，得相同的下界但将首项 $`bA_j`$ 换为 $`bS_j(b/t)`$。两段首项积分之和为 $`q_j b^2`$，因为
```math
\int_1^\infty S_j(1/u)\,du
=\mathbb E\pi_j[(1+Z)^{1/p}-1]=q_j-A_j
```
（积分原函数用 $`u-(u^p+Z)^{1/p}`$）。积分即得 (9)，再乘回自身单价。因而将 (9) 用于 $`w_A(x,y)=w(Ax,y)`$ 时，原两层证明中的系数 $`h_2`$ 不变，变化的只有损失核。

## 5. 原图熵能单独控制第二层损失

在[两层拆线](../../limit-closure/alternate.md)的一张平面上，按原非空行底长归一为 $`|D|=1`$。记原行 $`I_y`$，令 $`v(y)=\delta(I_y)/(2c)`$、$`E=\{v\gt0\}`$，$`V_2=\int_E v`$，$`b=|E|`$。原图的真实列长 $`\beta(x)=|\{y:x\in I_y\}|`$，$`\mathcal H=\int -\beta\log\beta`$，$`\rho_0=d/(2c)\lt1/8`$。注意 $`b`$ 是第二层的底长，$`\beta`$ 在整份 $`D`$ 上计算。若 $`b=0`$ 则 (1) 显然。

对 $`1\lt p\le51/10`$，令 $`C=3/2,K=41/10`$，则
```math
h_p(q)\le\min(p-1,-C\log q).
\qquad (10)
```
第一项由 Bernoulli 不等式。第二项沿用[余量证明 §1](../../finite-threshold/ramp-slack.md)：取 $`u=1-q`$，将指数放大至 $`51/10`$，用 $`u^{-1/10}-1\le (1/u-1)/10`$ 得
```math
h_p(q)\le \frac{41}{51}\left(\sum_{j=1}^5u^j+u^5/10\right)
\le \frac32\sum_{j=1}^{10}u^j/j\le-C\log q.
```
中间不等式右减左除以 $`u`$ 后，九次 Bernstein 系数最低为 $`1129/25704`$。端点取极限。故 (8) 直接给出 (1) 第一式。为证第二式，令
```math
m(u)=u\min(-\log u,K/C),\qquad m(0)=0 .
```
这是两端为零的凹函数。由 $`b\le1`$ 得 $`b m(\ell/b)\le m(\ell)`$，所以 $`T_2\le C\int m(\ell(t))dt`$。

下面核对[高度比较式 (8)](../../limit-closure/alternate.md)在这里的使用。以 $`v`$ 最高的长度 $`s`$ 的行组成 $`U\subset D`$，等高可分割。对 $`m_s(u)=\min(s,u)-su`$，
```math
\int_0^\infty m_s(\ell(t))\,dt
=\int_{U\times(D\setminus U)}[v(y)-v(z)]\,dy\,dz .
```
在 $`\delta(I_y)`$ 中试用 $`I_z`$ 的最优前缀，得
```math
v(y)-v(z)\le \tfrac12|I_y\setminus I_z|+\rho_0|I_z\setminus I_y|.
```
固定 $`x`$，若该列在 $`U`$ 上占 $`a`$，则第一差集的配对贡献 $`a(1-s-\beta+a)`$ 至多为 $`m_s(\beta)`$，取 $`a=\min(s,\beta)`$ 即得；第二个用补集，至多为 $`m_s(1-\beta)`$。把此比较按 $`m=m_\tau+\int_\tau^1m_s\,ds/s`$、$`\tau=e^{-K/C}`$ 叠加，即得
```math
T_2\le C\int [m(\beta)/2+\rho_0 m(1-\beta)]\,dx
\le C(1/2+3\rho_0)\mathcal H\le (21/16)\mathcal H .
```
最后用 $`m(1-\beta)\le3(-\beta\log\beta)`$：当 $`\beta\le11/12`$，由 $`-\log(1-\beta)/\beta\le(12/11)\log12\lt3`$；其余由 $`K/C=41/15\le3\beta`$。两段都用 $`-\beta\log\beta\ge\beta(1-\beta)`$。这证明 (1)。特别地，第二层不必把近零处的精确指数价格再次降为对数。

## 6. 复核范围

在本目录执行 Python 标准库脚本 [verify_paths.py](verify_paths.py)。它以分数核对连续证明所用的 Bernstein 系数、对数与指数常数。另以有理数核查 (7) 的 2,500 组阶梯函数和 (1) 的 4,095 张非空 $`3\times4`$ 网格并；后一有限测试用 $`p=5,c=693/1000`$，取三项正级数下界核算熵。这两项枚举是对实现的检查，并不以有限样本代替以上解析推导。
