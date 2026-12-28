# 洞壁上的读出端口：保留前一级，同时复制和取反

在[半圈逼近问题](README.md)里，能不能让第一个洞的最优绕数参与下一层选择，而不先读整数、再摆一块新板？下面给出有限层的肯定例子。关键是[贴壁小圆](satellite-adder.md)被选中以后，**它自己的圆周上会留下两类可区分的弧**。在两类弧上各接一个更小的圆，就能把上一层的整数保留下来，同时得到一个副本和一个反值。

## 1. 先看五洞结果

单位圆盘内挖五个互不相交且不碰外壁的闭圆盘。记圆心为 $`z_i`$，仍用单值无零点全纯函数 $`f`$ 最小化
```math
 \left\|\log|f|-\tfrac12\sum_i\log|z-z_i|\right\|_\infty.
```
$`n_i`$ 是沿第 $`i`$ 个洞逆时针读出的整数绕数。每组几何只求一次全局最优，不预先约束任何绕数。

**五洞定理。** 两个输入 $`m,n\in\{0,1\}`$ 各移动一个基准洞 $`A,B`$ 的圆心。其余三洞 $`X,Y,Z`$ 的圆心固定，五个洞的半径都固定。可以使全部最优绕数向量恰为
```math
 \boxed{(n_A,n_B,n_X,n_Y,n_Z)=(0,1,mn,mn,1-mn)} \qquad (1)
```
及整体互补 $`n_i\mapsto1-n_i`$。若读到 $`n_A=1`$，先整体取补。下文都沿用这一读数方向。

| $`m`$ | $`n`$ | $`X`$：与 | $`Y`$：复制 | $`Z`$：与非 |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 1 |
| 0 | 1 | 0 | 0 | 1 |
| 1 | 0 | 0 | 0 | 1 |
| 1 | 1 | 1 | 1 | 0 |

这三笔读数还有结构上的联系：只造 $`A,B,X`$ 时，$`X`$ 的最优读数已经是 $`mn`$；把 $`Y,Z`$ 接到 **$`X`$ 的洞壁附近**后，$`X`$ 自己的读数不变。复制和取反依据同一个局部端口规则，不需要重新为四行真值表分别设计接线。

* 加第三个输入 $`c\in\{0,1\}`$，只让 $`Y,Z`$ 在各自两个预定位置间切换，能使 $`n_X=mn`$、$`n_Y=(mn)\oplus c`$、$`n_Z=1-n_Y`$。这里 $`\oplus`$ 是异或。切换时半径不变，$`Y,Z`$ 的位置只看 $`c`$，不看 $`m,n`$。
* 对任意预定的有限深度，可在同一个域中同时保留各级读数，每级都可向任意有限多对下游洞分叉。各级尺度依次选小，但选取时不需要知道实际输入。

证明分为一个通用的端口引理和最后的基准布局。引理并不假定旧最优解只有一个支撑方向。

## 2. 端口引理：先分清母洞、子洞与合计通量

### 2.1 原问题的对偶

设旧域 $`\Omega`$ 为单位盘去掉有限个两两不交且不碰外壁的闭圆盘，内圈编号 $`1,\ldots,k`$，外圈记作 $`o`$。置
```math
 d\ell=\frac{ds}{2\pi},\qquad Q_j(u)=\int_{\Gamma_j}\partial_{\mathrm{out}}u\,d\ell.
```
法向从域内指向外，内圈上指入洞中；没有逐点边值时从域内领圈读取。对实调和误差函数 $`u`$，合法性等价于
```math
 Q_j(u)=1/2-n_j\in\mathbb Z+1/2 .
```
这是[周期变分式](README.md)中共轭周期除以 $`2\pi`$ 后再取负号。外圈通量是内圈通量之和的负值，不另外施加半整数限制。

对实向量 $`\lambda`$，令 $`F_\lambda`$ 是各内圈取 $`\lambda_j`$、外圈取 $`\lambda_o=0`$ 的调和函数。记
```math
 h_0(\lambda)=\int_{\partial\Omega}|\partial_{\mathrm{out}}F_\lambda|\,d\ell,\qquad
 E_0(P)=\max_{\lambda\ne0}\frac{\lambda\cdot P}{h_0(\lambda)}. \qquad (2)
```
$`h_0`$ 是范数不超过 1 的调和场的通量集合的支撑函数，$`E_0(P)`$ 是实现指定通量 $`P`$ 的最小范数。格林互易给出支撑上界，取法导符号作边值取等；内缩领圈证明与内部紧性见上述变分式。$`h_0`$ 是范数：若为零则狄利克雷能量为零，且外圈取零。所有非零方向都可按正倍数归一化，不用在分子再取绝对值。

设旧最优通量向量仅有 $`\pm p`$，令 $`T=E_0(p)\gt1/4`$。选定 $`p`$ 的方向后，考虑全部最优对偶方向
```math
 \Lambda=\{\lambda:\|\lambda\|_2=1,\ \lambda\cdot p=T h_0(\lambda)\}.
```
这是非空紧集。选一批互异的附着点 $`P_i^{\mathrm{wall}}`$，各点所在的旧边界记为 $`j(i)`$，可为内圈也可为外圈。要求对每个点，所有 $`\lambda\in\Lambda`$ 的外法导均非零且符号一致，记此符号为 $`s_i`$。这只要求逐点一致，不要求整圈同号。

### 2.2 固定的贴壁几何

母圈的圆心、半径记为 $`z_c,r_c`$，附着点 $`P_i^{\mathrm{wall}}=z_c+r_c e^{i\psi}`$。置 $`\zeta=(z-z_c)/(r_c e^{i\psi})`$。用如下保角图将母圈靠域的一侧化为上半平面：
```math
 \phi_i(z)=
 \begin{cases}
 i(1-\zeta)/(1+\zeta),&\text{母圈为外圈},\\
 i(\zeta-1)/(\zeta+1),&\text{母圈为内圈}.
 \end{cases}
```
每个点都在局部坐标 0。记 $`a=\cosh1,\ b=\sinh1`$，在各点同时挖去子洞
```math
 |\phi_i(z)/\epsilon-ia|\le1,\qquad\epsilon>0 . \qquad (3)
```
附着点有限且互异，故取充分小的同一个 $`\epsilon`$，新圆两两分离且不碰任何旧边界。这里说的“接上”是隔着正缝宽摆放，不是圆周相切。

直接反解圆的方程，令 $`\xi=+1`$ 表示外母圈、$`\xi=-1`$ 表示内母圈，$`D_\xi=1+2\xi a\epsilon+b^2\epsilon^2`$。子洞的圆心与半径为
```math
 z_c+r_c e^{i\psi}\frac{1-b^2\epsilon^2}{D_\xi},\qquad
 r_c\,\frac{2\epsilon}{D_\xi}. \qquad (4)
```
因此在同一母圈上换附着点只转动子洞，半径确实不变。这里及以下可令 $`\epsilon\lt1/(a+1)`$。

### 2.3 引理的精确表述

旧内圈 $`j`$ 在新域上的自身通量记为 $`Q_j`$，新子洞的通量记为 $`q_i`$。改用坐标
```math
 P_j=Q_j+\sum_{i:j(i)=j}q_i,\qquad j=1,\ldots,k.
```
外母圈不列入 $`P`$。**每个内母圈上要求接偶数颗子洞**，外母圈不限制。这样新域合法通量与 $`(P,q)`$ 各坐标全为半奇整数严格等价；若内圈只接一颗，则不能这样沿用旧格点。

**端口引理。** 满足上述假设时，存在 $`\epsilon_0\gt0`$，使 $`0\lt\epsilon\lt\epsilon_0`$ 时全部新最优解在整体取补后恰有
```math
 \boxed{P=p,\qquad q_i=-s_i/2.} \qquad (5)
```
新最小误差趋于 $`T`$。更强地，对每颗子洞，在 §3 定义的局部角坐标中，有两类非空开弧，定向后所有新最优对偶方向的法导在其上分别具有符号 $`s_i`$ 和 $`-s_i`$。这两类弧只需按一个局部核和 $`T`$ 选定。后文给出对一整段 $`T`$ 都可通用的弧。

特别地，若每个内母圈上接的 $`s_i=+1,-1`$ 子洞各半，则 $`\sum_{i:j(i)=j}q_i=0`$，各旧内圈的**自身**通量不变。只知道合计通量保持，还不能推出这一点。

## 3. 两条局部法导公式

### 3.1 不改变母圈电位的基线

记新域为 $`\Omega_\epsilon`$。令 $`F^\epsilon_{\lambda,0}`$ 在旧圈仍取 $`\lambda_j`$，在每颗子洞也取其母圈电位 $`\lambda_{j(i)}`$。令 $`G_i^\epsilon`$ 为第 $`i`$ 颗子洞的调和测度。与坐标 $`(P,q)`$ 配对的对偶势及支撑函数正是
```math
 F^\epsilon_{\lambda,\nu}=F^\epsilon_{\lambda,0}+\sum_i\nu_iG_i^\epsilon,\qquad
 h_\epsilon(\lambda,\nu)=\int_{\partial\Omega_\epsilon}
             |\partial_{\mathrm{out}}F^\epsilon_{\lambda,\nu}|\,d\ell . \qquad (6)
```
因为子洞的实际对偶系数为 $`\lambda_{j(i)}+\nu_i`$，故分子为 $`\lambda\cdot P+\nu\cdot q`$。记
```math
 A^\epsilon_\lambda=\partial_{\mathrm{out}}F^\epsilon_{\lambda,0}\,d\ell,
 \qquad B_i^\epsilon=\partial_{\mathrm{out}}G_i^\epsilon\,d\ell.
```
以下测度范数均为全变差，不含额外的 $`1/2`$。

在任一附着点，令 $`w=\phi_i(z)/\epsilon`$。局部极限是上半平面去掉 $`|w-ia|\le1`$。用双极坐标
```math
 e^{x+i\theta}=\frac{w+ib}{w-ib},\qquad 0<x<1,\qquad
 d\beta=\frac{d\theta}{2\pi}.
```
$`x=1`$ 是子圈，$`x=0`$ 是母壁，墙上 $`\theta=0`$ 对应无穷远。引用[贴壁卫星的局部核，§3](satellite-adder.md)：$`V=x`$ 为子圈的调和测度；$`P_{\mathrm{loc}}`$ 在两侧都取零且与 $`\Im w`$ 之差有界。二者的有符号外法导测度分别为

| 位置 | $`V`$ | $`P_{\mathrm{loc}}`$ |
|---|---:|---:|
| 子圈 | $`d\beta`$ | $`-M_s\,d\beta`$ |
| 母壁 | $`-d\beta`$ | $`-M_w\,d\beta`$ |

其中
```math
 \begin{aligned}
 M_s(\theta)&=\pi^2 b\sum_{k\in\mathbb Z}
 \frac1{\cosh(\pi(\theta+2\pi k))+1},\\
 M_w(\theta)&=\pi^2 b\sum_{k\in\mathbb Z}
 \frac1{\cosh(\pi(\theta+2\pi k))-1},\\
 M_w&\ge M_s+\Delta,\qquad
 \Delta=\frac{2\pi^2 b}{\sinh^2(\pi^2)}>0 .
 \end{aligned} \qquad (7)
```
最后一行只需在 $`|\theta|\le\pi`$ 取第零项之差。$`M_s`$ 是正的非常值实解析函数：级数在实轴的小复邻域中局部一致收敛，且 $`M_s(0)\ge\pi^2 b/2`$，$`M_s(\pi)\le4\pi^2 b e^{-\pi^2}/(1-e^{-2\pi^2})\lt\pi^2 b/2`$。$`M_w`$ 在零点发散，不能单独在全墙积分。

### 3.2 统一的局部收敛与尾部

写
```math
 c_i(\lambda)=-\partial_y(F_\lambda\circ\phi_i^{-1})(0).
```
这是局部单位下的**外**法导。对 $`\lambda\in\Lambda`$，$`c_i=s_i\gamma_i`$ 且 $`\gamma_i=|c_i|`$ 有统一正下界。下列几何估计对任意有界的 $`\lambda`$ 一致，不要求每个 $`c_i`$ 非零。

令 $`V_i^\epsilon(z)=V(\phi_i(z)/\epsilon)`$。在母圈坐标的极点按极限取值 0。它非负，在自身子圈为 1，在母圈为零，离附着点固定正距离时为 $`O(\epsilon)`$，由双极对数的远场展开即得。原势在子圈上距母圈常值为 $`O(\epsilon)`$，故最大值原理给
```math
 |F^\epsilon_{\lambda,0}-F_\lambda|
       \le C\epsilon\sum_i V_i^\epsilon,\qquad
 0\le V_i^\epsilon-G_i^\epsilon\le C\epsilon . \qquad (8)
```
后一式在其他非母边界上用远场界，在母圈及本子圈上差为零。第一式在离所有附着点固定正距离处为 $`O(\epsilon^2)`$，且在那里的旧边界上，差过零值圆反射后的一阶导数也为 $`O(\epsilon^2)`$。

在第 $`i`$ 个局部坐标中，
```math
 \frac{F^\epsilon_{\lambda,0}(\phi_i^{-1}(\epsilon w))-\lambda_{j(i)}}{\epsilon}
 \longrightarrow -c_i(\lambda)P_{\mathrm{loc}}(w),\qquad
 G_i^\epsilon(\phi_i^{-1}(\epsilon w))\longrightarrow V(w).
```
第一式中原势的缩放极限为 $`-c_i(\lambda)\Im w`$，由 (8) 实际极限与它在整个局部模型上只差一个有界量，且在两侧取零。这样的解唯一：差函数有界、两侧零边值，在双极圆环中只可能漏掉无穷远对应的一个边界点，用该点的对数屏障即可。内部紧性因此给出收敛，跨圆或直线反射给出光滑边界紧段上的一阶收敛；对子圈上的 $`G_i^\epsilon`$ 先减 1。对 $`k\ne i`$，$`G_k^\epsilon`$ 在这片局部坐标中连同一阶导数趋于零。关于 $`\lambda`$ 的一致性可对有限组坐标基分别证明再线性组合。

外法导乘弧长在保角坐标下不变，故下表的收敛均指相对于 $`d\beta`$ 的密度一致收敛：
```math
 \begin{array}{c|ccc}
 &A^\epsilon_\lambda/\epsilon&B_i^\epsilon&B_k^\epsilon\ (k\ne i)\\ \hline
 \text{整条子圈}&c_i M_s&1&0\\
 \text{避开零点的母壁紧弧}&c_i M_w&-1&0 .
 \end{array} \qquad (9)
```
当 $`c_i\ne0`$ 时，两个位置上 $`A^\epsilon_\lambda/\epsilon`$ 的极限符号相同，$`B_i^\epsilon`$ 的极限符号相反。这是后面区分复制与取反的来源。

还有两条整体控制：

1. $`B_i^\epsilon`$ 在本子圈为正，其他地方为负，总质量为零。由 (9)，$`\|B_i^\epsilon\|\to2`$。给定 $`\delta\gt0`$，在本子圈外再取母壁上避开零点、$`\beta`$ 质量超过 $`1-\delta/2`$ 的紧弧，合称 $`K_i^\epsilon`$。则充分小时
   ```math
    \|B_i^\epsilon\|_{(K_i^\epsilon)^c}<\delta,\qquad
    \|A^\epsilon_\lambda\|_{K_i^\epsilon}=O_\delta(\epsilon). \qquad (10)
   ```
   每块在原平面只占 $`O_\delta(\epsilon)`$ 邻域，故可同时互不相交。这里只对 $`B_i^\epsilon`$ 要求尾部小。
2. $`h_\epsilon(\lambda,0)\to h_0(\lambda)`$。子圈贡献由 (9) 是 $`O(\epsilon)`$。旧边界远离附着点处已有法导收敛。靠近附着点时，母圈与子圈的净距至少为固定正数乘 $`\epsilon`$，这是 (3) 及 $`a\gt1`$ 的结果。故对 (8) 中第一个差，在旧圈上用半径为固定小倍数乘 $`\epsilon`$ 的反射邻域和内部梯度界，即得法导一致 $`O(1)`$。先删去任意短的旧弧估计其总量，再令弧长趋零即可。

## 4. 先看整圈通量，再看单颗卫星

### 4.1 旧整数不会被其他格点取代

对任意有界 $`\lambda`$，由 (10) 和三角不等式有
```math
 \begin{aligned}
 h_\epsilon(\lambda,\nu)-h_\epsilon(\lambda,0)
 &\le\sum_i|\nu_i|\|B_i^\epsilon\|,\\
 h_\epsilon(\lambda,\nu)-h_\epsilon(\lambda,0)
 &\ge\sum_i|\nu_i|\left(\|B_i^\epsilon\|
      -2\|B_i^\epsilon\|_{(K_i^\epsilon)^c}\right)-C_\delta\epsilon .
 \end{aligned} \qquad (11)
```
下界的做法是先把每份 $`B_i^\epsilon`$ 截到自己的块上，丢掉部分只损失其尾部范数乘 $`|\nu_i|`$。在各互不相交块上用 $`|a+b|-|a|\ge |b|-2|a|`$，再由 (10) 控制 $`A^\epsilon_\lambda`$。令 $`\epsilon\to0`$ 再令 $`\delta\to0`$，得到在单位方向上一致的收敛
```math
 h_\epsilon(\lambda,\nu)\longrightarrow h_0(\lambda)+2\sum_i|\nu_i| .
```
极限是范数，故在单位球面上有正下界。指定合计通量和子通量的最小范数因此满足
```math
 \boxed{\displaystyle E_\epsilon(P,q)\longrightarrow
       \max\{E_0(P),\,\tfrac12\max_i|q_i|\}.} \qquad (12)
```
确实，(2) 的对应商式分母一致收敛，分子的两项分别被右端乘各自分母控制；取 $`\nu=0`$ 或只取一个 $`\nu_i`$ 即达极限最大值。

取候选 $`P=p,\ q_i^\circ=-s_i/2`$，其代价 $`E^\circ_\epsilon`$ 趋于 $`T`$。任一不比候选差的向量均有统一界，因为各坐标绝对值不超过 $`E^\circ_\epsilon`$ 乘相应坐标方向的支撑函数值。半整数格内只剩有限项，故 (12) 和旧最优向量的唯一性排除 $`P\ne\pm p`$。整体取补后只需比较 $`P=p`$。这一步还没有决定 $`q`$。

### 4.2 最优对偶偏置只能是 $`O(\epsilon)`$

取候选的任一最优对偶方向 $`(\lambda_\epsilon,\nu_\epsilon)`$，先按联合欧氏范数归一化。任一极限方向都满足 $`\nu=0,\lambda\in\Lambda`$：因为 $`|q_i^\circ|/2=1/4\lt T`$，极限商要达到 $`T`$ 就不能给 $`\nu`$ 分配非零分母。故以下可改按 $`\|\lambda_\epsilon\|_2=1`$ 归一化。

在同一个 $`\lambda_\epsilon`$ 上用零偏置比较，最优性给
```math
 E^\circ_\epsilon
 [h_\epsilon(\lambda_\epsilon,\nu_\epsilon)-h_\epsilon(\lambda_\epsilon,0)]
 \le\nu_\epsilon\cdot q^\circ\le\tfrac12\sum_i|\nu_{\epsilon,i}| .
```
先固定小 $`\delta\gt0`$ 使 $`(2-3\delta)T\gt1/2`$，再令 $`\epsilon`$ 足够小。将 (11) 下界代入并吸收右项得
```math
 \nu_\epsilon=\epsilon\eta_\epsilon,\qquad \|\eta_\epsilon\|=O(1). \qquad (13)
```
此界对候选的全部最优方向一致。只靠 $`\nu_\epsilon\to0`$ 不能辨认子圈上的法导符号。

## 5. 一阶比较给唯一整数，也留下两种端口

### 5.1 支撑函数的局部增量

在 $`\Lambda`$ 的一个小邻域内写 $`c_i(\lambda)=s_i\gamma_i(\lambda)`$，其中 $`\gamma_i`$ 有正下界。对有界 $`\eta`$，有
```math
 \frac{h_\epsilon(\lambda,\epsilon\eta)-h_\epsilon(\lambda,0)}{\epsilon}
 =\sum_i\mathcal D_{s_i,\gamma_i(\lambda)}(\eta_i)+o(1), \qquad (14)
```
其中
```math
 \begin{aligned}
 \mathcal D_{s,\gamma}(\eta)
 &=\int\left[(|s\gamma M_s+\eta|-\gamma M_s)
          +(|s\gamma M_w-\eta|-\gamma M_w)\right]d\beta,\\
 \mathcal D_{s,\gamma}(-sx)
 &=2\int\left[(x-\gamma M_s)_++(-x-\gamma M_w)_+\right]d\beta .
 \end{aligned} \qquad (15)
```
这里 $`u_+=\max(u,0)`$。$`M_s,M_w`$ 的下标分别表示子圈和母壁，与符号变量 $`s=\pm1`$ 无关。第一行的两个差各自有界，**不能先将墙上的两个无穷积分拆开**。第二行由两项绝对值差中的线性项相消得到。

证明 (14)：仍用 (10) 的分块。将每个 $`\epsilon\eta_i B_i^\epsilon`$ 截到自己的块上，除以 $`\epsilon`$ 后的总误差不超过 $`\delta\sum_i|\eta_i|`$。分块内对两个绝对值的差用 (9)，得到 (15) 第一行相应的截断积分。墙上被舍弃的极限被积函数绝对值至多 $`|\eta_i|`$，再令 $`\delta\to0`$ 即得。这样无需控制 $`M_w`$ 的积分，也不用要求旧法导在所有未选弧上远离零。展开对上述有界参数一致。

### 5.2 为什么相反方向或额外整圈严格更贵

取任意 $`\epsilon\to0`$ 的子列，按 (13) 可再抽取使 $`\lambda_\epsilon\to\lambda\in\Lambda,\ \eta_\epsilon\to\eta`$。下文简写 $`\gamma_i=\gamma_i(\lambda)`$。在固定 $`\lambda_\epsilon`$ 上比较任意其他偏置 $`\epsilon\zeta`$，得
```math
 \lambda_\epsilon\cdot p+\epsilon\zeta\cdot q^\circ
 - E^\circ_\epsilon h_\epsilon(\lambda_\epsilon,\epsilon\zeta)\le0 ,
```
而 $`\zeta=\eta_\epsilon`$ 时等号成立。两式相减除以 $`\epsilon`$，用 (14) 和 $`E^\circ_\epsilon\to T`$。于是每个 $`\eta_i`$ 都单独最大化
```math
 \eta_i q_i^\circ-T\mathcal D_{s_i,\gamma_i}(\eta_i).
```
在一颗子洞上，省去下标，代 $`q^\circ=-s/2,\ \eta=-sx`$。若 $`x\lt0`$，目标严格为负；若 $`x\ge0`$，目标为
```math
 \frac x2-2T\int(x-\gamma M_s)_+\,d\beta .
```
$`M_s`$ 的每个等值集都为零测集，且其值域内部任一非空开区间的逆像都有正测度。故唯一最大点为
```math
 x=\gamma x_T,\qquad
 \boxed{\beta\{M_s<x_T\}=\frac1{4T}},\qquad
 \min M_s<x_T<\max M_s . \qquad (16)
```
这是 $`T\gt1/4`$ 的第二个作用。特别地，每个极限最优偏置都满足 $`\eta_i=-s_i\gamma_i x_T`$。

现在反设存在任意小尺度上不比候选差的其他整数向量。由 §4.1 可取子列固定为 $`(p,q)`$，其中 $`q\ne q^\circ`$。沿上面为候选抽出的最优对偶子列，若 $`E_\epsilon(p,q)\le E^\circ_\epsilon`$，则对每个固定 $`\zeta`$ 仍有
```math
 \lambda_\epsilon\cdot p+\epsilon\zeta\cdot q
 -E^\circ_\epsilon h_\epsilon(\lambda_\epsilon,\epsilon\zeta)\le0 .
```
减去候选在自身最优方向的等式，再除以 $`\epsilon`$ 取极限，得到
```math
 \sum_i \big[\zeta_i q_i-T\mathcal D_{s_i,\gamma_i}(\zeta_i)\big]
 \le
 \sum_i \big[\eta_i q_i^\circ-T\mathcal D_{s_i,\gamma_i}(\eta_i)\big]. \qquad (17)
```
这是在同一个旧方向上比较，所以完全不必估计 $`h_\epsilon(\lambda_\epsilon,0)-h_0(\lambda_\epsilon)`$ 的一阶系数。

逐项选取 $`\zeta_i`$：

* 若 $`q_i=q_i^\circ`$，取 $`\zeta_i=\eta_i`$，两项相等。
* 若同号但 $`|q_i|\ge3/2`$，仍取 $`\zeta_i=\eta_i`$，左侧至少多 $`\gamma_i x_T\gt0`$。
* 若反号，写 $`q_i=s_i|q_i|`$，取 $`\zeta_i=s_i\gamma_i(x_T+\Delta)`$。由 (7)，
  ```math
   (x_T+\Delta-M_w)_+\le(x_T-M_s)_+ .
  ```
  所以 (15) 的罚项不增，而线性项至少多 $`\gamma_i\Delta/2`$。

每个错项都严格增加，矛盾。因此 (5) 成立。整个论证只对候选的最优对偶用了 (13)，无需假设错误整数的对偶也有同样的尺度。

### 5.3 新圆上的法导符号

如今候选就是定向后的唯一最优通量向量。由 (9)、(13)、(16)，对其任意最优对偶方向，仍按旧坐标 $`\|\lambda_\epsilon\|_2=1`$ 归一化，在第 $`i`$ 颗子圈上有
```math
 \boxed{\displaystyle
 \frac{\partial_{\mathrm{out}}F^\epsilon_{\lambda_\epsilon,\nu_\epsilon}\,d\ell}
      {\epsilon\,d\beta}
 =s_i\gamma_i(\lambda_\epsilon)(M_s(\theta)-x_T)+o(1).} \qquad (18)
```
收敛是整条子圈上的一致密度收敛，也对所有最优方向一致。否则取一列反例，§4.2 的紧性和 §5.2 的唯一局部最大点会给出满足该式的子列。若回到按单个新内洞编号的对偶坐标，各子洞系数只是 $`\lambda_{j(i)}+\nu_i`$，势没有改变。再作正倍数归一化也不改变符号。

在 $`M_s\gt x_T`$ 的内部取闭小弧，法导符号就是 $`s_i`$；在 $`M_s\lt x_T`$ 的内部取闭小弧，则为 $`-s_i`$。两类都可取有正长度的弧，且 $`\gamma_i`$ 有统一正下界。端口引理证毕。

这一点比只读出半整数强：已知本洞 $`q_i=-s_i/2`$ 后，**高核弧接出的下一颗仍取 $`-s_i/2`$，低核弧接出的则取 $`s_i/2`$**。两颗合在一起不会改变本洞的通量。这里的“高、低”只指 $`M_s`$ 的大小，不是上下半圆，也不是把实际误差函数当成对偶势。

## 6. 固定的第一层：两个输入，第三个洞不动

### 6.1 两个基准洞

置 $`d=2^{-10},\ R=2^{-16}`$。两个基准洞半径都为 $`R`$，圆心为
```math
 \begin{aligned}
 a_m&=(1-m)/10,& z_A&=d\big(\sqrt{1-a_m^2}+i a_m\big),\\
 b_n&=(n-1/2)/10,& z_B&=d\big(-\sqrt{1-b_n^2}+i b_n\big).
 \end{aligned} \qquad (19)
```
两个圆心都在 $`|z|=d`$ 上，距离大于 $`1.9d`$。实轴不再是对称轴，但通过原点的垂直平分线仍严格交换两洞。

先不接任何子洞。记 $`H_A,H_B`$ 为两洞的调和测度，$`F=H_A-H_B`$，$`D_0=h_0(1,-1)`$。有
```math
 \frac54\log2\le T_0=\frac1{D_0}\le\frac12\log129<\frac52.
```
具体地，$`\tfrac12\log|(z-z_B)/(z-z_A)|`$ 给出上界，因为两点距离之比和倒数均不超过 $`1+2d/R=129`$。只须比较范数不超过 $`5/2`$ 的竞争者。在 $`2d\lt|z|\lt1/2`$ 的环上，圆均值对对数半径的斜率为整数，环宽 $`8\log2\gt5`$，故总通量为零。在各洞的同心环 $`R\lt|z-z_j|\lt d/2`$ 上，宽度为 $`5\log2`$，半奇整数的绝对值只能为 $`1/2`$，也给出上述范数下界。整体取补后只能是 $`p=(1/2,-1/2)`$。取 $`F`$ 的法导符号作边值，反射令两通量相反，互易令其差为 $`D_0`$；按 $`1/D_0`$ 缩放即达到对偶下界。

**还要固定对偶方向。** $`F`$ 在更靠近 $`A`$ 的半域为正，在更靠近 $`B`$ 的半域为负。由 Hopf 引理，外圈法导在前一弧为负、后一弧为正。任一同样最优的 $`\lambda`$ 必须在上面的取等符号场处也取等，故其法导在这两弧分别非正、非负。当两弧相接时必为零。交点处 $`H_A,H_B`$ 的外法导因反射相等，且都严格为负，所以 $`\lambda_A+\lambda_B=0`$。再由 $`\lambda\cdot p\gt0`$，$`\Lambda`$ 只有 $`(1,-1)/\sqrt2`$ 一点。这里不能只用某一个最优方向的符号来替代所有方向。

### 6.2 在北点读取第一个整数

在单位外圆北点 $`i`$ 按 (3) 加一颗洞 $`X`$，位置、半径和尺度 $`\epsilon_1`$ 均与 $`m,n`$ 无关。由于 $`|i-z_A|^2=1+d^2-2da_m`$，对 $`B`$ 亦然，
```math
 s_X=\mathrm{sgn}\partial_{\mathrm{out}}F(i)=+1
 \quad\Longleftrightarrow\quad b_n>a_m
 \quad\Longleftrightarrow\quad m=n=1 .
```
四组输入没有等距情形。这里的正号是**更靠近 $`B`$** 时的外法导符号。端口引理允许在外圈上单接一颗，所以充分小的 $`\epsilon_1`$ 给
```math
 Q_X=-s_X/2,\qquad n_X=(1+s_X)/2=mn .
```
没有改动 $`A,B`$ 的通量。这一步既给出三洞与门，也在 $`X`$ 圆周上确定了下一层可用的两类弧。

## 7. 从同一个洞接出复制、取反与受控异或

### 7.1 端口的位置不需要知道输入

可以为所有层预先选两类局部角，而不逐次查询 $`T`$。记核值的分布函数
```math
 B(v)=\beta\{\theta:M_s(\theta)<v\}.
```
在核的值域上它连续且严格递增。选
```math
 \mathcal H=\{\theta:B(M_s(\theta))>3/4\},\qquad
 \mathcal L=\{\theta:B(M_s(\theta))<1/24\}.
```
两者都是非空开集。只要 $`1/2\lt T\lt3`$，便有 $`1/12\lt1/(4T)\lt1/2`$。因此由 (16)，$`\mathcal H`$ 中的角严格位于高核侧，$`\mathcal L`$ 中的角严格位于低核侧。在各自内部可预选任意有限个互异角。要把角标在刚接好的子圈上，直接用
```math
 z(\theta)=\phi_i^{-1}\left(\epsilon\, i b
       \coth\left(\frac{1+i\theta}{2}\right)\right).
```
这是 $`x=1`$ 的逆双极变换，角度属于**这颗子洞被造出时的局部坐标**。下一层再以这个 $`z(\theta)`$ 为母壁附着点使用 (3)。并不把 $`\theta`$ 误作欧氏圆心角。

基准误差 $`T_0`$ 在 $`(3/4,5/2)`$ 内，四组输入可取同一个足够小的 $`\epsilon_1`$，使 (18) 在所选高低角上同时严格定号，且新最优误差 $`T_1`$ 仍在 $`(1/2,3)`$ 内。$`X`$ 的几何不随输入改变，所以标在 $`X`$ 上的这些点也都固定。

### 7.2 同时保留与门，读出副本与与非

在 $`X`$ 的一处高核点接 $`Y`$，一处低核点接 $`Z`$，用同一个充分小的 $`\epsilon_2`$。由 (18) 及第二次端口引理，
```math
 Q_Y=-s_X/2,\qquad Q_Z=s_X/2,\qquad Q_X+Q_Y+Q_Z=-s_X/2 .
```
所以 $`Q_X`$ 仍为 $`-s_X/2`$。其他未接子洞的旧通量也不变。四组输入共用一套 $`X,Y,Z`$ 的圆心与半径，得到 (1)。特别地，不是把一个洞拆成两个后只保留它们的和；旧洞和两个新洞同时存在，能在同一个全局最优解上分别读出。

### 7.3 第三个输入只控制第二层

预选两个不同的高核点 $`H_0,H_1`$ 和两个不同的低核点 $`L_0,L_1`$。按下表选择 $`Y,Z`$ 位置：

| 第三输入 $`c`$ | $`Y`$ 的附着点 | $`Z`$ 的附着点 | $`n_Y`$ | $`n_Z`$ |
|---:|---|---|---|---|
| 0 | $`H_0`$ | $`L_0`$ | $`mn`$ | $`1-mn`$ |
| 1 | $`L_1`$ | $`H_1`$ | $`1-mn`$ | $`mn`$ |

这两档是不同的实际位置集合，不是把同一组圆洞的名字交换。因为母圈都是 $`X`$，且八种输入可共用 $`\epsilon_2`$，由 (4) 两颗洞半径相等，切换时半径也各自不变。$`Y`$ 的两个候选位置与 $`Z`$ 的两个候选位置互不相同，单看几何即可区分读哪个洞。此版 **$`Y,Z`$ 的位置依赖 $`c`$**，并不主张在它们也完全不动时能接收这一位。前级 $`X`$ 不动且仍读出 $`mn`$。

## 8. 任意预定的有限深度

先指定有限分叉图：从 $`X`$ 起，每次可在一个上一层洞的高、低核弧上各接同样多的子洞，每颗子洞只有一个母洞。高核侧全部复制，低核侧全部取反。若只想读某一侧，仍保留另一侧作通量配平。

设第 $`j`$ 层加完后的最小误差为 $`T_j`$，第 1 层为 $`X`$。归纳地，在已固定的上一层几何上预选下一层要用的有限个高低角。选择第 $`j`$ 层的尺度时，使该层整数结论成立，使新洞上供第 $`j+1`$ 层使用的那些角都已有 (18) 的严格符号，并要求
```math
 |T_j-T_{j-1}|<2^{-j-2}.
```
(12)、(18) 保证尺度足够小时三件事同时成立。每层涉及的布局数有限，可取共同的充分小尺度。总变化小于 $`1/4`$，故所有 $`T_j`$ 都在 $`(1/2,3)`$ 内，高低角选法始终适用。旧整数在每次扩展后都由配平保留；不要求旧对偶场本身一成不变。

例如每颗洞各接一个副本和一个反值，到第 $`h`$ 层时，从 $`X`$ 起共有 $`2^h-1`$ 颗洞，加两个基准洞共 $`2^h+1`$ 个内洞。除两个基准洞外，其余圆可全都预先固定。这里逐层选择的是**设计尺度**，不是运行时逐层求解；实际对每组输入只优化最后得到的一个圆域。

**范围。** 这给出有限分叉的信号保持、复制、取反与单独受控的异或。证明没有把两条已算出的不同支路汇到同一端口，不主张任意逻辑网络已能级联，也没有证明无限深度极限。各层只给出充分小的存在性条件，不给实用加工容差。唯一性均指绕数向量除整体互补外唯一。
