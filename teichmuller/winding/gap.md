# 缝隙决定上限：三个半圈可以精确指定任意大的绕数

延续[三个半圈的逃逸例](escape.md)。现在**固定洞半径**，只改变三个洞的位置。两个洞可以靠得很近，但始终不接触。这个自由度已经能让每一个最优绕法都出现任意大的整数。

下文是本组自设逼近问题的研究手稿，含解析证明与可复算的常数界，未作首创性判断。

[交互实验：固定洞半径，选择目标整数](gap.html) · [标量证书](verify_gap.py) · [最佳系数](interior.md)

## 结论速览

在单位圆盘挖去三个半径 $`\varepsilon=e^{-L}`$ 的不交闭圆盘，各洞与外壁也不相碰。要求 $`L\ge16`$，只是为显式估计取的充分条件。编号顺序为 0、1、2。取域中单值无零点全纯函数，最小化
```math
 E_*=\inf_f\left\|\log|f|-\tfrac12\sum_{i=0}^2\log|z-z_i|\right\|_\infty .
```
记绕数 $`n_i`$，偏差 $`p_i=n_i-1/2`$。互补绕数 $`n\mapsto\mathbf1-n`$ 对应误差整体反号。

**定理 A：没有只依赖半径的上界。** 对每个固定的 $`L\ge16`$ 和任意整数 $`N\ge5`$，都存在这样的三洞布局，全部最优绕数恰好是
```math
 \boxed{(0,1-N,N)\quad\text{和}\quad(1,N,1-N).}
```
不用改变 $`L`$，不必让任何洞贴外壁。这是对有限尺寸真实最优解的断言，不是对数主项的平局。构造同时调节近对的缝宽与中点，**不声称把中点钉死也能逐一命中**。当 $`N/L\to\infty`$ 时，所需净缝宽的量级是 $`\varepsilon(L/N)^2`$。

**定理 B：加上净隙约束后有匹配的增长阶。** 设 $`g\gt0`$ 是要求保留的最小边到边距离，既包括两洞之间，也包括洞和外圆之间。令
```math
 \sigma=\mathrm{arcosh}\left(1+\frac{g}{2\varepsilon}\right),\qquad
 B(n)=\max_i|n_i-1/2|.
```
只要这种几何布局存在，就有：

* 每个允许的布局、每个真最优解均满足 $`B(n)\le3(L+\log2)/\sigma`$。
* 存在一个允许的布局，使它的**每个**真最优解满足 $`B(n)\ge L/(32\sigma)`$。在 $`0\lt\sigma\le L/16`$ 的主要构造区，净隙恰为 $`g`$，并有更精细的式 (9)。

故不管最优解并列时按最大还是最小绕数来选，最坏布局的增长阶都是
```math
 \boxed{\displaystyle
 \Theta\!\left(\frac{L}{\mathrm{arcosh}(1+g/(2\varepsilon))}\right).}
```
特别地，$`g`$ 与半径成固定比例时是线性 $`L`$；$`g/\varepsilon\to0`$ 时是 $`L\sqrt{\varepsilon/g}`$；$`g/\varepsilon\to\infty`$ 时是 $`L/\log(g/\varepsilon)`$。这里的匹配是指量级，不声称一般构型的上下常数最优。

另见[不调中点的固定距离比证明](dipole.md)和[内域情形的最佳线性系数](interior.md)。[数值脚本](verify_gap.py)复核本页的显式标量界。

## 1. 任意布局的上界

记各内圈为 $`\Gamma_i`$，外圈为 $`\Gamma_o`$，$`H_i`$ 为第 $`i`$ 圈取 1、其余圈取 0 的调和测度。全篇用朝域外的法向，$`dm=ds/(2\pi)`$，
```math
 Q_i(u)=\int_{\Gamma_i}\partial_nu\,dm,\qquad
 C_i=Q_i(H_i)>0.
```
在内圈，逆时针共轭周期除以 $`2\pi`$ 为 $`p_i=-Q_i(u)`$。对一般有界调和函数，通量从域内的同心圈读取。记 $`E(p)`$ 为指定周期时最小一致范数。由[周期变分式及不要求连续边值的证明](README.md)，所有这些最小值都能达到，半整数周期的调和误差均能还原成单值无零点全纯函数；对实向量 $`\lambda`$ 有
```math
 |\lambda\cdot p|\le D(\lambda)E(p),\qquad
 D(\lambda)=\int_{\partial\Omega}\left|\partial_n\sum_{i=0}^2\lambda_iH_i\right|dm .
 \qquad (1)
```
取坐标方向给 $`|p_i|\le2C_i E(p)`$。用常数函数并将误差极差居中，$`E_*\le3(L+\log2)/4`$。

**两极比较。** 只保留第 $`i`$ 圈和第 $`j`$ 圈两条边界，记电位 1、0 下的正通量为 $`K_{ij}`$，允许 $`j=o`$。两内圈时在球面上填回无穷远。相应电位 $`h_{ij}`$ 取值在 0 和 1 之间，故 $`1-\sum_{j\ne i}(1-h_{ij})\le H_i`$，在 $`\Gamma_i`$ 上相等。比较法导得
```math
 C_i\le\sum_{j\ne i}K_{ij}.
```
设 $`d_{ij}=|z_i-z_j|`$。两极值为
```math
 K_{ij}=\frac{1}{2\mathrm{arcosh}(d_{ij}/(2\varepsilon))},\qquad
 K_{io}=\frac{1}{\mathrm{arcosh}((1+\varepsilon^2-|z_i|^2)/(2\varepsilon))}. \qquad (2)
```
第一式由 §3 的双极场从 $`\pm1`$ 改为 $`1,0`$。第二式可将 $`z_i`$ 转到正实轴，记 $`D=|z_i|`$。盘自同构把实轴两端点 $`D\pm\varepsilon`$ 送至 $`\pm q`$（在 $`\mathrm{arctanh}`$ 坐标中平移到中点为零），小圆于是同心化。用加减法得
$`2q/(1+q^2)=2\varepsilon/(1-D^2+\varepsilon^2)`$，即 $`\cosh(\log(1/q))=(1-D^2+\varepsilon^2)/(2\varepsilon)`$。同心环电容为 $`1/\log(1/q)`$，通量保角不变。

由 $`2\varepsilon+g\le2(1-\varepsilon-g)`$ 知 $`g\le1-2\varepsilon`$。又 $`D\le1-\varepsilon-g`$，从而 $`1+\varepsilon^2-D^2\ge2\varepsilon+g`$。两项内圈电容各至多 $`1/(2\sigma)`$，外圈一项至多 $`1/\sigma`$。所以 $`C_i\le2/\sigma`$，得定理 B 上界。

## 2. 缝隙中的两个临界点

以下三洞都在实轴上，按编号取
```math
 z_0=0,\qquad z_1=a+b,\qquad z_2=a-b,\qquad b>\varepsilon,\quad a-b>2\varepsilon,\quad a+b+\varepsilon<1 .
```
洞 0 孤立；洞 1 是近对里较远的那个。令 $`P=H_1+H_2`$。构造两个不同角色的场：

* $`U`$ 的边值按从左至右的顺序（洞 0、洞 2、洞 1、外圆）分别为 $`+1,-1,+1,-1`$。
* 取
```math
 F=H_0+\lambda P,\qquad \lambda=\frac{H_0(a)}{1-P(a)}\in(0,1).
```
分母是 $`H_0(a)+H_o(a)`$。$`F`$ 在近对两圈上都等于 $`\lambda`$，而且在两洞间隙的中点 $`a`$ 也等于 $`\lambda`$。

**关键引理：$`U`$ 的边值恰是 $`\mathrm{sgn}\partial_n F`$，不论间隙多窄。** 实轴上，两面对着的端点及中点给三个相等函数值。分别对左右半段用 Rolle 定理，再用实轴反射对称，得到两个不同的内部临界点。

四条圆形边界上的常值调和函数满足 $`2N_{\mathrm{int}}+N_{\partial}=4`$，按复梯度的零点重数计。理由见[三洞稿 §3](triangle.md)：复梯度跨圆反射，沿边界的辐角变化与切向转角相反，每个边界零点按半个计。两点已用完全部重数，所以法导在每圈都严格定号，也没有别的内部临界点。洞 0 和外圆的符号来自最大值原理；从洞 0 到洞 2、从洞 1 到外圆的实轴段上 $`F`$ 都严格递减，给出另两圈符号为负、正。这就锁定了整条边界，包括缝隙深处。

假设调好位置，使
```math
 Q_1(U)+Q_2(U)=0. \qquad (3)
```
记 $`A=Q_0(U)\gt0,\ B=Q_1(U)\gt0`$（与上文带参数的 $`B(n)`$ 区分），令
```math
 E_c=\frac1{2A},\qquad J=\frac B{2A}.
```
则 $`E_cU`$ 具有周期 $`(-1/2,-J,J)`$，而且 (1) 在方向 $`(1,\lambda,\lambda)`$ 的绝对值界上取等：格林互易给 $`D(1,\lambda,\lambda)=A`$。因此在所有周期 $`(-1/2,-s,s)`$、$`s`$ 可取实数的放松问题中，$`s=J`$ 是唯一最小点。唯一性来自 (1) 的支撑函数 $`D`$ 在此方向可微（四圈法导无零），所以饱和点的周期向量唯一；也可见[严格凸性证明](triangle.md)。

沿此直线的误差是凸函数，因而在唯一极小点两侧分别严格单调。恢复半整数限制后，只可能在紧夹 $`J`$ 的两个半整数中选；$`J`$ 本身为半整数时只能选它。**这不是假设按欧氏距离四舍五入。** 还要构造 (3) 并排除直线外的绕法。

## 3. 远场与窄缝场相加

以下令 $`0\lt\sigma\le L/16`$，定义
```math
 r=\sqrt{\varepsilon},\quad\gamma=e^{-7L/16},\quad
 b=\varepsilon\cosh\sigma,\quad c=\varepsilon\sinh\sigma,\qquad
 |\log(a/r)|\le2L\gamma. \qquad (4)
```
近对的净隙正是 $`g=2\varepsilon(\cosh\sigma-1)`$。有 $`\gamma\lt.001,\ L\gamma\lt.015,\ r\lt.00034`$，且 $`b/r\le\gamma,\ c\le\min(b,\sigma b)`$。中点 $`a/r`$ 介于 $`e^{-.03}`$ 与 $`e^{.03}`$，两洞边界都在 $`.969r\lt|z|\lt1.041r`$ 内（用 $`e^{-.03}-.001-.00034\gt.969`$）。故布局可行，其余间隙均大于 $`g`$。

取两个显式场
```math
 U_0(z)=-1-\frac2L\log|z|,\qquad
 V(z)=\frac1\sigma\log\left|\frac{z-a+c}{z-a-c}\right|.
```
$`U_0`$ 在洞 0 与外圆取 $`+1,-1`$，$`Q_0(U_0)=2/L`$。双极场 $`V`$ 在洞 1、2 取 $`+1,-1`$：其等值圆的圆心偏移和半径分别是 $`c\coth\sigma=b,\ c/\sinh\sigma=\varepsilon`$。极点在被挖去的洞里，$`Q_1(V)=1/\sigma,\ Q_2(V)=-1/\sigma,\ Q_0(V)=0`$。

令 $`W=U-U_0-V`$。近对上有 $`W=-U_0`$；孤立洞与外圆上有 $`W=-V`$。直接估计
```math
 \begin{aligned}
 |U_0(z)-U_0(a)|&\le4\gamma/(.968L)<.26\gamma &&(z\in\Gamma_1\cup\Gamma_2),\\
 |V(z)|&\le\frac{2c}{\sigma(|z-a|-c)}\le 2.1\gamma &&(z\in\Gamma_0\cup\Gamma_o).
 \end{aligned}
```
第一式用 $`|z-a|\le2b`$；第二式用 $`|z-a|-c\ge.968r`$。又 $`|U_0(a)|\le4\gamma`$，故最大值原理给
```math
 \|W\|_\infty\le4.3\gamma. \qquad (5)
```

**平衡一定可达。** 令 $`C=\int_{\Gamma_1\cup\Gamma_2}\partial_n P\,dm\gt0`$。该法导在近对为正，在另外两圈为负，总积分为零。$`U_0,V`$ 在近对的合计通量均为零，故
```math
 \left|\frac{Q_1(U)+Q_2(U)}C+U_0(a)\right|
 =\left|\frac1C\int_{\partial\Omega}W\partial_nP\,dm+U_0(a)\right|
 \le(.26+2.1)\gamma .
```
在 (4) 的左右两端，$`U_0(a)`$ 分别为 $`+4\gamma,-4\gamma`$。因而总通量严格异号。所有通量在不接触的域参数上连续：可在各圆周围用光滑截断的平移将邻近区域拉回原域，狄利克雷能量受 $`1+o(1)`$ 的双向乘法控制；对各组常边值的最小能量极化即得通量矩阵连续。由介值定理，每个 $`\sigma`$ 都有平衡位置。

**通量精度不随缝变窄而崩溃。** 下面在整个参数盒上估计 $`A,B`$，不限于平衡点。$`W`$ 在 $`\varepsilon\lt|z|\lt r/2`$ 上的圆均值对对数半径的斜率为 $`-Q_0(W)`$，故
```math
 \left|A-\frac2L\right|\le\frac{8.6\gamma}{L/2-\log2},\qquad
 \left|\frac{LA}2-1\right|\le10\gamma .
```
对洞 1，利用 $`V`$ 在本圈为 1，在洞 2 为 $`-1`$，以及另两圈上的小量界，
```math
 1/\sigma=Q_1(V)=\int_{\partial\Omega}V\partial_n H_1\,dm
 \ge(1-2.1\gamma)C_1 .
```
于是 $`|B-1/\sigma|=|Q_1(W)|\le8.6\gamma C_1`$。合并得到
```math
 \boxed{\left|\sigma B-1\right|\le9\gamma,\qquad
 \left|\frac{4\sigma J}{L}-1\right|\le20\gamma,\qquad
 \frac{L}{4(1+10\gamma)}\le E_c\le\frac{L}{4(1-10\gamma)}.} \qquad (6)
```
关键是相对界：$`B`$ 本身随 $`\sigma\downarrow0`$ 发散，上式仍然有效。

## 4. 排除其他绕数，证明定理 B

以下取任一平衡位置。把 $`J`$ 调到最近的半整数 $`s`$，只需在 $`E_cU`$ 上加 $`(s-J)\sigma V`$。因为 $`|V|\le1`$（可用最大值原理），新周期符合半圈条件，所以
```math
 E_*\le E_c+\sigma/2<.285L. \qquad (7)
```
这只是上界，不是舍入规则。

**近对不许欠整圈。** 用合并电位 $`P`$。其正通量除以 $`C`$ 为近对上的概率；另两圈负通量取反再除以 $`C`$ 也是概率。记后者在孤立洞上的质量为 $`w`$。对 $`-\log|z|/L=(1+U_0)/2`$ 用格林互易，因该函数在近对的通量为零，$`w`$ 正是其在近对上按第一套概率的平均值，故 $`w\le .5+2.13\gamma\lt.503`$。

对 $`f=-\log|z-z_1|`$ 用互易。它在近对的合计通量为 1，故 $`\int f\,\partial_nP\,dm=1`$。近对上 $`|z-z_1|\le 2b+\varepsilon\le 3\varepsilon e^\sigma`$；孤立洞上 $`|z-z_1|\ge.969r`$；外圆上 $`|z-z_1|\ge1-1.041r`$。从而
```math
 C^{-1}\ge L-\sigma-\log3-.503(L/2+.04)-.002>.61L. \qquad (8)
```
若 $`p_1+p_2\ne0`$，其绝对值至少为 1。由 (1) 在方向 $`(0,1,1)`$ 的下界，误差至少为 $`1/(2C)\gt.305L`$，与 (7) 矛盾。

现在 $`p_1+p_2=0`$。若 $`|p_0|\ge3/2`$，§2 的 $`F`$ 给误差下界 $`3E_c`$，也严格超过 (7)。整体取补后只能有 $`p_0=-1/2`$。由 §2 的唯一极小点，各最优解经取补后的形式均为
```math
 \boxed{\displaystyle
 n=(0,1-N,N),\qquad
 N\in\{\lfloor J+1/2\rfloor,\lceil J+1/2\rceil\},\qquad
 \left|J-\frac L{4\sigma}\right|\le\frac{5L\gamma}{\sigma}.} \qquad (9)
```
其中 $`N`$ 是正整数；(6) 与 $`L/\sigma\ge16`$ 给 $`B(n)=N-1/2\ge L/(8\sigma)`$。在 $`\sigma\gt L/16`$ 的剩余范围，只需用任何可行布局都有 $`B(n)\ge1/2\gt L/(32\sigma)`$。定理 B 证毕。

还有一条有用的非渐近结论。若保持 $`L`$ 固定，在每个足够小的正净隙上选平衡中点，则所有最优解的 $`B(n)`$ 都趋于无穷，而 (7) 始终把最优误差压在同一个有限上界之下。

## 5. 再拨动一个参数，证明定理 A

给定整数 $`N\ge5`$，令 $`M=N-1/2`$。取闭矩形
```math
 -2L\gamma\le x=\log(a/r)\le2L\gamma,\qquad
 \frac{(1-21\gamma)L}{4M}\le\sigma\le
 \frac{(1+21\gamma)L}{4M}.
```
它完全落在 $`0\lt\sigma\le L/16`$。第一个连续函数 $`Q_1(U)+Q_2(U)`$ 在左右边严格负、正。第二个连续函数 $`M-J`$ 由 (6) 在下上两边严格负、正。两者必有共同零点。为说明这一步，把矩形坐标减去这个二维函数后逐坐标截回矩形，应用 Brouwer 不动点定理。严格的边界符号排除边界不动点，内部不动点就是所求零点。这不需要先证明每条水平线的平衡点唯一。

在这个点，$`J=M`$ 已经是半整数。(9) 只允许指定的那一对互补绕数，且 $`E_*=E_c`$。当 $`N/L\to\infty`$ 时用 $`g/\varepsilon=2(\cosh\sigma-1)\sim\sigma^2`$ 得定理 A 的缝宽量级。若 $`L`$ 也趋于无穷，因 $`\gamma\to0`$，进一步有 $`g/\varepsilon\sim L^2/(16N^2)`$。固定 $`L`$ 时不把 (6) 的相对误差擅自换成零。

## 6. 可复算的量与不能从表里读出的量

运行 Python 3.11+ 的 [verify_gap.py](verify_gap.py)，与 [verify_winding.py](verify_winding.py) 同目录，只用标准库：

~~~text
python -B verify_gap.py
~~~

例：固定 $`L=16`$，所以四行中孔径完全相同。下表为向外放宽的参数包围，共用中点范围 $`.97124\lt a/r\lt1.02962`$。

| 指定 $`N`$ | 净缝宽与洞半径之比 $`g/\varepsilon`$ | 一组必能命中的最优绕数 |
|---:|---:|---|
| 5 | 0.80954 至 0.87836 | $`(0,-4,5)`$ |
| 10 | 0.17299 至 0.18699 | $`(0,-9,10)`$ |
| 100 | 0.0015550 至 0.0016789 | $`(0,-99,100)`$ |
| 1,000,000 | $`1.5393\times10^{-11}`$ 至 $`1.6619\times10^{-11}`$ | $`(0,-999999,1000000)`$ |

每行是**存在性矩形**：解析证明保证至少一组参数命中，不保证矩形内每个点都命中。脚本定向包围指数函数，复核常数、矩形范围及一组固定缝宽的整数候选，不是直接模拟窄缝中的极小电流，也未求出唯一坐标。
