# 两个圆洞各移动一次，固定的第三个洞读出和

在[半圈逼近问题](README.md)中，每个洞的绕数都是优化的结果。这里给出一个二元加法器：两个输入分别只移动自己的圆心，**半径不变**，输出和其他洞都不动。没有把任何一笔绕数写成约束，也不需要针对四种输入分别联合校准。

## 1. 结论与使用方式

在单位盘内挖去五个不交闭圆盘，记为输入 $`A,B`$、输出 $`O`$ 和辅助洞 $`C,H`$。对于余域上单值无零点全纯函数 $`f`$，最小化
```math
 \left\|\log|f(z)|-\tfrac12\sum_{j=A,B,O,C,H}\log|z-z_j|\right\|_\infty ,
```
其中 $`z_j`$ 是实际洞心。输入 $`m,n\in\{0,1\}`$，$`A`$ 的圆心只由 $`m`$ 决定，$`B`$ 的圆心只由 $`n`$ 决定。

**定理。** 有一组这样的圆洞，对于四种输入，全部最优绕数向量恰好是
```math
 \boxed{(n_A,n_B,n_O,n_C,n_H)=(1-m,1-n,m+n,0,1)} \qquad (1)
```
及其整体取补 $`n_j\mapsto1-n_j`$。甚至 $`A,B,C`$ 三洞可以取同一半径。以下给出由一个充分小的正数 $`\epsilon`$ 确定的构造，$`\epsilon`$ 只选一次。

| $`m`$ | $`n`$ | $`n_A`$ | $`n_B`$ | 固定输出洞 $`n_O`$ |
|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 1 | 0 |
| 0 | 1 | 1 | 0 | 1 |
| 1 | 0 | 0 | 1 | 1 |
| 1 | 1 | 0 | 0 | 2 |

表中统一选 $`n_H=1`$ 的方向。若读到 $`n_H=0`$，就对全部读数一起取补。这是消除原问题固有的两重对称，**不是事先钉住辅助洞**。

证明分两步。先让每个小输入洞靠近一条已有符号的边界，证明最优性会选出特定方向的半圈，而不是相反方向或额外的整圈。再把这条边界变成输出洞，让通量守恒完成加法。

## 2. 先把输出放在外圆

先在 $`z`$ 平面取单位盘，挖两个半径 $`R=2^{-16}`$、圆心分别为 $`\pm d`$ 的洞，其中 $`d=2^{-10}`$。称它们为 $`+`$ 洞、$`-`$ 洞。这是尚未加入小洞的基准域 $`\Omega_0`$。

对实调和误差 $`u`$，记
```math
 Q_j(u)=\int_{\Gamma_j}\partial_{\mathrm{out}}u\,d\ell,\qquad d\ell=\frac{ds}{2\pi}.
```
法向总指向域外。若没有逐点边值，从领圈读通量。对内洞，合法性恰好是 $`Q_j(u)=1/2-n_j`$，允许所有半奇整数；见[周期变分式](README.md)。所有边界通量之和为零。保角换元保持每个边界分量的这种通量，即使内、外边界互换也不变号。

下文多次使用如下边值表示。若 $`H_j`$ 是一个内洞的调和测度，则
```math
 Q_j(u)=\int_{\partial\Omega}u_{\partial}\,\partial_{\mathrm{out}}H_j\,d\ell,
 \qquad |u_{\partial}|\le\|u\|_\infty . \qquad (2)
```
同一边值代表同时适用于所有洞。确实，在对称内缩的各圈上用格林互易，拉回原边界后取弱星收敛子列，余项由[内缩圈论证](README.md)控制。反过来有界可测边值也可用：取保持上下界的光滑近似，在 $`L^1`$ 中收敛，作调和延拓，再取内部紧极限，通量积分不变。这里只处理有限个光滑圆周。

### 基准通量与边界符号

两洞的调和测度记为 $`H_+,H_-`$，令
```math
 F=H_+-H_-,\qquad S=H_++H_-,\qquad k=\partial_{\mathrm{out}}F,\qquad
 D_0=\int_{\partial\Omega_0}|k|\,d\ell.
```
$`F`$ 在右半域严格为正，左半域严格为负。由反射和 Hopf 引理，$`k`$ 在 $`+`$ 洞为正、$`-`$ 洞为负；在外圆右半弧为负、左半弧为正，仅在 $`\pm i`$ 为零。记这些符号为 $`s`$，其调和延拓为 $`U_0`$。

以下两个领圈在加入小洞后也完整保留：
```math
 2d<|z|<1/2,\qquad R<|z\mp d|<d/2 .
```
只要 $`\|u\|_\infty\le5/2`$，第一圈的整数斜率只能为零，因为其对数宽度为 $`8\log2\gt5`$。第二圈的半奇整数斜率绝对值只能是 $`1/2`$，因为 $`(3/2)\,5\log2\gt5`$。故整体取补后
```math
 Q_+(u)=1/2,\qquad Q_-(u)=-1/2. \qquad (3)
```
在基准域，试探场 $`\tfrac12\log|(z+d)/(z-d)|`$ 的范数至多 $`\tfrac12\log129\lt5/2`$。由 (2)、(3) 和左右反射，$`Q_+(U_0)-Q_-(U_0)=D_0`$ 且两者互为相反数。因此基准最优范数是
```math
 E_0=1/D_0,\qquad \tfrac54\log2\le E_0\le\tfrac12\log129<5/2 . \qquad (4)
```
下界来自第二个领圈。我们将用到 $`2E_0\gt1/2`$。

## 3. 单个贴壁圆洞：为什么两种方向的代价不同？

局部坐标为 $`w`$。在上半平面挖一个圆心 $`ia`$、半径 1 的圆盘，固定
```math
 a=\cosh1,\qquad b=\sinh1.
```
称小圆为卫星圈，实轴为墙。用[双极坐标](anchor-focus.md)
```math
 e^{x+i\theta}=\frac{w+ib}{w-ib},\qquad 0<x<1,\quad
 \theta\bmod 2\pi .
```
墙对应 $`x=0`$，卫星圈对应 $`x=1`$，无穷远对应 $`(0,0)`$。卫星的调和测度为 $`V=x`$，法导测度在两端按这个坐标分别为 $`-d\beta,+d\beta`$，其中 $`d\beta=d\theta/(2\pi)`$。

另取调和函数 $`P`$，它在墙和卫星圈都取零，且 $`P-\Im w`$ 有界。显式地，
```math
 P(x,\theta)=\pi b\sum_{k\in\mathbb Z}
 \frac{\sin(\pi x)}
 {\cosh(\pi(\theta+2\pi k))-\cos(\pi x)} . \qquad (5)
```
每项是条带上的正调和函数（可取余切的实部），远项连同导数指数收敛。由 $`w=ib\coth((x+i\theta)/2)`$，
```math
 \Im w=b\frac{\sinh x}{\cosh x-\cos\theta}.
```
在 $`(0,0)`$ 附近，两式奇部都是 $`2bx/(x^2+\theta^2)`$，余项有界，故 (5) 满足要求。唯一性来自有界零边值差的最大值原理；可在双极环域用发散于唯一例外点的对数屏障。

比较 $`P`$ 和 $`V`$ 的法导绝对值之比，保角变换的尺度因子抵消。由 (5)，在卫星圈和墙上分别为
```math
 \begin{aligned}
 M_s(\theta)&=\pi^2 b\sum_{k\in\mathbb Z}
 \frac1{\cosh(\pi(\theta+2\pi k))+1},\\
 M_w(\theta)&=\pi^2 b\sum_{k\in\mathbb Z}
 \frac1{\cosh(\pi(\theta+2\pi k))-1}.
 \end{aligned} \qquad (6)
```
关键是**同一角坐标上，墙比卫星圈贵**。逐项比较，单取 $`|\theta|\le\pi`$ 时 $`k=0`$ 的差就给出
```math
 M_s>0,\qquad M_w\ge M_s+\Delta,\qquad
 \Delta=\frac{2\pi^2 b}{\sinh^2(\pi^2)}>0 . \qquad (7)
```
墙在 $`\theta=0`$ 的权重趋于无穷，不影响这个下界。

定义局部代价
```math
 \mathcal C=\inf\left\{\int M_s v\,d\beta:
 0\le v\le2E_0,\quad \int v\,d\beta=1/2\right\}>0. \qquad (8)
```
常数 $`1/2`$ 是可行函数。可以用光滑且严格介于两端界之间的函数任意逼近此下确界：先与常数 $`1/2`$ 作小比例混合，再作保均值的圆周卷积。若非负 $`v\le2E_0`$ 的均值为 $`q\ge1/2`$，按比例缩至均值 $`1/2`$，即得 $`\int M_s v\,d\beta\ge2q\mathcal C`$。这条缩放不等式也会排除额外的整圈。

## 4. 一次选定几何，两个输入各自平移

旧外圆上备选五个点，每次使用三个：

| 小洞 | 输入 0 | 输入 1 |
|---|---|---|
| $`A`$ | $`e^{3\pi i/4}`$ | $`e^{\pi i/4}`$ |
| $`B`$ | $`e^{-3\pi i/4}`$ | $`e^{-\pi i/4}`$ |
| $`C`$ | $`1`$ | $`1`$ |

对每个候选点 $`p`$，令
```math
 \phi_p(z)=i\,\frac{1-\bar p z}{1+\bar p z},\qquad
 \Psi(z)=\frac R{z-d}.
```
前者把单位盘送到上半平面，$`p`$ 送到 0；后者是最后交换边界的变换。我们在旧盘中挖去
```math
 K_p=\{z:|\phi_p(z)/t_p-ia|\le1\}. \qquad (9)
```
为了让**最终实物**的半径固定，$`t_p`$ 按以下规则预先计算。

由 $`\phi_p^{-1}(u)=p(i-u)/(i+u)`$，复合变换为
```math
 \Psi(\phi_p^{-1}(u))=\frac{R(i+u)}{i(p-d)-(p+d)u}.
```
把圆 $`|u-iat|\le t`$ 代入。记 $`Z_p(t)=p-d-at(p+d)`$、$`D_p(t)=|Z_p(t)|^2-t^2|p+d|^2`$，像圆的半径、圆心分别为
```math
 \mathcal R_p(t)=\frac{2Rt}{D_p(t)},\qquad
 z_p^{\mathrm{final}}(t)=R\,\frac{(1+at)\overline{Z_p(t)}+t^2\overline{(p+d)}}{D_p(t)}.
```
分母在零附近为正，$`\mathcal R_p(0)=0`$，$`\mathcal R_p'(0)=2R/|p-d|^2\gt0`$。选同一个充分小的 $`\epsilon\gt0`$，令 $`t_p`$ 为 $`\mathcal R_p(t_p)=2R\epsilon`$ 在零附近的正解。令 $`h=1+2\epsilon a(1-d^2)`$，解二次方程得
```math
 t_p=\frac{2\epsilon|p-d|^2}{h+\sqrt{h^2-4\epsilon^2 b^2|p+d|^2|p-d|^2}}
     =\epsilon|p-d|^2+O(\epsilon^2). \qquad (10)
```
五个候选位置只需各算一次，$`A,B,C`$ 的最终半径全为 $`2R\epsilon`$。每个输入切换时只改变自己的圆心。各候选点分离，故对全部四种选择，圆洞都不相交，也不碰外壁，且 §2 的领圈不受影响。

旧外圆在 $`\Psi`$ 下成为输出洞 $`O`$，旧 $`-`$ 洞成为辅助洞 $`H`$，旧 $`+`$ 洞成为外壁。前两者的洞心、半径分别是
```math
 \left(\frac{dR}{1-d^2},\frac{R}{1-d^2}\right),\qquad
 \left(-\frac{2dR}{4d^2-R^2},\frac{R^2}{4d^2-R^2}\right).
```
它们完全固定。下面仍在旧盘中证明卫星绕数必然如何选择。

## 5. 从真实区域到局部代价

对任一输入组合，记所选三点的集合为 $`\mathcal P`$，挖去三颗卫星后的旧盘余域为 $`\Omega_\epsilon`$。在此域置
```math
 F_\epsilon=H_+^\epsilon-H_-^\epsilon,\qquad
 S_\epsilon=H_+^\epsilon+H_-^\epsilon,\qquad
 k_\epsilon=\partial_{\mathrm{out}}F_\epsilon,\qquad
 D_\epsilon=\int|k_\epsilon|\,d\ell .
```
$`H_\pm^\epsilon`$ 是原来两洞的新调和测度，故 $`F_\epsilon,S_\epsilon`$ 在卫星和旧外圆上都为零。$`G_p^\epsilon`$ 是卫星 $`K_p`$ 的调和测度。记
```math
 s_p=s(p)\in\{-1,1\},\quad
 \gamma_p=\left|\partial_y(F\circ\phi_p^{-1})(0)\right|>0,\qquad
 L_p=|p-d|^2\gamma_p>0 .
```
这里是局部上半平面内向的 $`y`$ 导数。$`L_p`$ 允许因位置而异，后面不能把各颗卫星的代价当作等权。

### 5.1 局部极限和远处控制

记 $`V_p^\epsilon(z)=V(\phi_p(z)/t_p)`$，在 $`-p`$ 处按极限取零。这是只挖本颗卫星时的精确调和测度。在离 $`p`$ 固定正距离处它为 $`O(\epsilon)`$，由双极对数远场展开即得。最大值原理给
```math
 \begin{aligned}
 |F_\epsilon-F|+|S_\epsilon-S|&\le C\epsilon\sum_{p\in\mathcal P} V_p^\epsilon,\\
 0\le V_p^\epsilon-G_p^\epsilon&\le C\epsilon .
 \end{aligned} \qquad (11)
```
第一行因原场在各卫星上为 $`O(\epsilon)`$，第二行因单颗卫星场在其他内圈上为 $`O(\epsilon)`$。远离所选点，第一行是 $`O(\epsilon^2)`$；在旧外圆和两个固定内圈的相应弧段，因差的边值为零，跨圆反射后法导差也是 $`O(\epsilon^2)`$。旧外圆上 $`0\le G_p^\epsilon\le V_p^\epsilon`$ 且两者均为零边值，故 $`|\partial_{\mathrm{out}}G_p^\epsilon|\le|\partial_{\mathrm{out}}V_p^\epsilon|`$，在离 $`p`$ 固定正距离的外圆弧上为 $`O(\epsilon)`$。

以 $`z=\phi_p^{-1}(t_pw)`$ 拉回本颗卫星附近。局部紧集上，连同有限边界弧处的一阶导数，有
```math
 \frac{F_\epsilon(\phi_p^{-1}(t_pw))}{t_p\gamma_p}
 \longrightarrow -s_p P(w),\qquad
 G_p^\epsilon(\phi_p^{-1}(t_pw))\longrightarrow V(w). \qquad (12)
```
确实，原来的 $`F/(t_p\gamma_p)`$ 在该坐标中趋于 $`-s_p\Im w`$。由 (10)、(11)，归一化后的差一致有界。内部紧性和跨零边值圈反射给出收敛子列，其极限场在卫星圈和墙上为零，与 $`-s_p\Im w`$ 之差在整个局部模型上有界。故由 (5) 的唯一性得到第一式。第二式直接来自 (11)。固定局部边界上的导数收敛用零值反射，卫星测度在本圈先减 1。这里也得到 $`S_\epsilon`$ 拉回后在卫星圈上的法导为 $`O(\epsilon)`$，因为它在局部为 $`O(\epsilon)`$ 且在卫星圈取零。

法导与弧长的乘积在这些坐标下不变。因此 (12) 在卫星圈上给出一致的密度收敛
```math
 \partial_{\mathrm{out}}G_p^\epsilon\,d\ell\ \longrightarrow\ d\beta,\qquad
 \frac{|k_\epsilon|\,d\ell}{\epsilon}\ \longrightarrow\ L_p M_s\,d\beta .
 \qquad (13)
```
在墙的任一固定紧弧（$`\theta`$ 避开 0），极限相应为 $`-d\beta,L_pM_w\,d\beta`$。

**墙外没有遗漏的通量。** 卫星测度在本圈为正，在其他所有边界为负，总积分为零。因此负部总质量也趋于 1。对任意 $`\delta\gt0`$，取墙上避开 0、$`\beta`$ 质量超过 $`1-\delta`$ 的紧弧；由 (13)，其外全部负质量的上极限至多 $`\delta`$。这一点允许对任意有界的最优边值取极限，不只对固定试探函数取极限。

### 5.2 固定符号的损失

在旧边界保留基准符号 $`s`$，每颗卫星圈取常值 $`s_p`$，合称 $`s_\epsilon`$。记其调和延拓为 $`U_\epsilon`$。则
```math
 \|U_\epsilon-U_0\|_{\infty,\Omega_\epsilon}=O(\epsilon),\qquad
 \int\bigl(|k_\epsilon|-s_\epsilon k_\epsilon\bigr)d\ell=O(\epsilon^2).
 \qquad (14)
```
第一式是因为 $`U_0`$ 在每个候选点附近有常边值，故在卫星上与该常数只差 $`O(\epsilon)`$。和 (11) 一样，实际有 $`|U_\epsilon-U_0|\le C\epsilon\sum_p V_p^\epsilon`$。可用最大值原理忽略 $`\pm i`$ 两个跳点，方法同[基准对证明](anchor.md)。

说明第二式。取 $`p`$ 附近一个固定小半圆邻域（在 $`\phi_p`$ 坐标中），各邻域互不相交，且基准场 $`-s_p F`$ 在其内部严格为正。在辅助半圆弧上，$`-s_p F_\epsilon`$ 对充分小的 $`\epsilon`$ 仍为正：离开弧端用 (11)，靠近弧端用跨旧外圆反射后的导数收敛和原来的严格内向导数。故在该邻域挖去卫星后，$`-s_pF_\epsilon`$ 仍为正，贴墙弧和卫星圈上的 $`k_\epsilon`$ 符号均为 $`s_p`$。其余旧边界上，$`k_\epsilon-k=O(\epsilon^2)`$，即使符号改变也只损失 $`O(\epsilon^2)`$。这就证明了 (14)。

记 $`Q_\Delta=Q_+-Q_-`$，$`Q_\Sigma=Q_++Q_-`$。由 (14) 在固定领圈或局部放大后的领圈上取通量，
```math
 Q_\Delta(U_\epsilon)=D_0+O(\epsilon^2),\quad
 Q_\Sigma(U_\epsilon)=O(\epsilon^2),\quad
 Q_p(U_\epsilon)=O(\epsilon).
```
前两式用了基准洞附近 $`\sum_p V_p^\epsilon=O(\epsilon)`$；最后一式还用了 $`U_0`$ 在卫星洞内正则。由 (2)、(14) 得 $`D_\epsilon=D_0+O(\epsilon^2)`$。

对满足 (3) 且范数不超过 $`E`$ 的场，精确的损失恒等式是
```math
 \boxed{\displaystyle
 E D_\epsilon-1=
 \int \big(E-\mathrm{sgn}(k_\epsilon)u_\partial\big)
             |k_\epsilon|\,d\ell .} \qquad (15)
```
右边每项非负。下两节分别证明可达到的上界与所有其他绕数要付出的严格额外代价。

## 6. 先造一个合法竞争者：五笔通量都要精确

给定 $`\delta\gt0`$，取 (8) 中的光滑函数 $`v_*`$，满足
```math
 0<\min v_*\le\max v_*<2E_0,\qquad
 \int v_*\,d\beta=1/2,\qquad \int M_s v_*\,d\beta\le\mathcal C+\delta .
```
对每颗卫星，在它的圈上取边值 $`-s_p v_*(\theta)`$，其他边界取零，记调和延拓为 $`W_p`$。由 (12)、(13)，
```math
 Q_l(W_p)=-\tfrac12s_p\,\mathbf1_{\{l=p\}}+o(1)
       \quad(l,p\in\mathcal P),\qquad
 Q_\Delta(W_p),\,Q_\Sigma(W_p)=O(\epsilon).
 \qquad (16)
```
不同卫星间的 $`o(1)`$ 来自 §5.1 的负质量集中。先解四个线性方程
```math
 u^{(0)}=E^{(0)}U_\epsilon+\sum_p b_p^{(0)}W_p,\qquad
 Q_\Delta(u^{(0)})=1,\qquad Q_p(u^{(0)})=-s_p/2 .
```
系数矩阵趋于对角元为 $`D_0,-s_p/2`$ 的可逆矩阵，故 $`E^{(0)}\to E_0,\ b_p^{(0)}\to1`$，且 $`Q_\Sigma(u^{(0)})=O(\epsilon)`$。

**不能把最后这个 $`O(\epsilon)`$ 当作零。** 在旧外圆的 $`i`$ 点两侧各取一段弧，与 $`i`$ 的角距离介于 $`\sqrt\epsilon`$ 和 $`2\sqrt\epsilon`$。每段上取非负函数 $`\psi`$，支持于该段，归一化为
```math
 \int\psi\,(-\partial_{\mathrm{out}}S)\,d\ell=1,\qquad
 \|\psi\|_\infty=O(\epsilon^{-1/2}).
```
这可行，因为 $`-\partial_{\mathrm{out}}S`$ 在 $`i`$ 处严格为正。令 $`Z_\pm`$ 为两种边值 $`-s_\epsilon\psi`$ 的调和延拓，以弧上的 $`s_\epsilon=\pm1`$ 命名。由 (11) 及 $`k(i)=0`$，
```math
 Q_\Sigma(Z_\pm)=\pm1+o(1),\qquad
 Q_\Delta(Z_\pm)=O(\sqrt\epsilon),\qquad Q_p(Z_\pm)=O(\epsilon).
```

对任一方向，给 $`u^{(0)}`$ 加上 $`tZ_\pm`$，同时重解上面四个方程，允许 $`E,b_p`$ 随 $`t`$ 改变。由矩阵逆一致有界，$`E,b_p`$ 对 $`t`$ 的斜率为 $`O(\sqrt\epsilon)`$。所以合计通量仍是斜率为 $`\pm1+o(1)`$ 的仿射函数。选能消掉原偏差的一侧，得到 $`t\ge0,\ t=O(\epsilon)`$，使 $`Q_\Sigma=0`$ **精确成立**。因此 $`Q_+=1/2,Q_-=-1/2`$，三颗卫星的通量也仍精确。

最终的 $`E\to E_0,\ b_p\to1`$。卫星上有 $`0\le b_p v_*\le2E`$，在补偿弧上有 $`0\le t\psi=O(\sqrt\epsilon)\le2E`$，故这确实是一个范数不超过 $`E`$ 的合法场。将其代入 (15)：固定符号的损失为 $`O(\epsilon^2)`$，补偿弧的损失为 $`O(\epsilon^{3/2})`$，卫星补丁用 (13)。因此
```math
 E D_\epsilon-1
 \le\epsilon\sum_{p\in\mathcal P}L_p(\mathcal C+\delta)+o(\epsilon).
```
令 $`E_\epsilon`$ 为真实最优误差。它最终小于 $`5/2`$，故所有最优解均可按 (3) 定向，(15) 给 $`E_\epsilon\ge1/D_\epsilon`$。于是 $`E_\epsilon\to E_0`$，且对每个固定 $`\delta`$ 先取上极限，再令 $`\delta\downarrow0`$，得到
```math
 \limsup_{\epsilon\downarrow0}\frac{E_\epsilon D_\epsilon-1}{\epsilon}
 \le\mathcal C\sum_{p\in\mathcal P}L_p . \qquad (17)
```

## 7. 其他绕数为什么严格输？

任取趋于零的参数列和对应真最优解，按 (3) 定向。定义
```math
 q_p=-s_p Q_p(u).
```
它们全是半奇整数，由 (2) 和卫星测度总变差趋于 2，绝对值一致有界。故可抽子列令每个 $`q_p`$ 固定。

对每颗卫星，取非负边值亏量 $`v=E_\epsilon-s_p u_\partial`$，它在全边界都介于 0 与 $`2E_\epsilon`$ 之间。将本卫星圈、旧外圆分别拉回局部双极坐标的 $`x=1,0`$，对两份边值同时取弱星收敛子列，记极限为 $`v_s,v_w`$。不同的 $`p`$ 各自这样做，只需有限次抽取。两极限介于 0 与 $`2E_0`$ 之间。由 (2) 及卫星法导总积分为零，
```math
 q_p=\lim_{\epsilon\downarrow0}\int v\,\partial_{\mathrm{out}}G_p^\epsilon\,d\ell
     =\int v_s\,d\beta-\int v_w\,d\beta . \qquad (18)
```
最后一步先在固定墙弧上用 (13)，再用负质量集中控制遗漏部分。这里没有假设其余洞的通量能独立调节。

由 (15) 的非负性，先只计卫星圈和各自避开 $`\theta=0`$ 的固定紧墙弧。对充分小的 $`\epsilon`$，这些弧落在各自的固定符号邻域内，彼此不重叠。由 (13)、弱星收敛，再将墙弧扩大至除一点外的整圈，得
```math
 \liminf\frac{E_\epsilon D_\epsilon-1}{\epsilon}
 \ \ge\sum_{p\in\mathcal P} L_p
 \left(\int M_s v_s\,d\beta+\int M_w v_w\,d\beta\right). \qquad (19)
```
此处每项用各自的极限函数。扩大墙弧时只用非负积分的单调收敛，不要求 $`M_w`$ 在奇点可积。

现在逐颗比较括号中的代价：

* 若 $`q_p\ge1/2`$，由 (18) 有 $`\int v_s\,d\beta\ge q_p`$，故至少付出 $`2q_p\mathcal C`$。特别地 $`q_p\ge3/2`$ 时至少是 $`3\mathcal C`$。
* 若 $`q_p\le-1/2`$，则 $`\int v_w\,d\beta\ge1/2`$。把 $`v_w`$ 按同一角坐标代入 (7)、(8)，至少付出 $`\mathcal C+\Delta/2`$。

所以每颗都至少付出 $`\mathcal C`$，任何一颗选错方向或多绕整圈都要严格多付。由于每个 $`L_p`$ 严格为正，(17) 与 (19) 迫使
```math
 \boxed{q_p=1/2\quad\text{对全部三颗卫星}.} \qquad (20)
```
若有任意小的 $`\epsilon`$ 仍存在错误的最优绕数，就能在上述抽取时保留同一颗错误卫星及其错误整数，与 (20) 矛盾。四种输入只有有限组，故可为它们同时选定一个充分小的正 $`\epsilon`$。顺便，(17)、(19) 还夹出首阶代价：
```math
 E_\epsilon=E_0+\epsilon E_0\mathcal C\sum_{p\in\mathcal P}L_p+o(\epsilon),
```
因为 $`D_\epsilon=D_0+O(\epsilon^2)`$。

## 8. 输出读数

左半圆上 $`s_p=+1`$，右半圆上 $`s_p=-1`$。按 §4 的位置表及 (20)，
```math
 Q_A=m-1/2,\qquad Q_B=n-1/2,\qquad Q_C=1/2.
```
两个基准洞合计通量为零，因此旧外圆的通量恰为
```math
 Q_O=-(Q_++Q_-+Q_A+Q_B+Q_C)=1/2-m-n.
```
用 §4 的 $`\Psi`$ 交换边界。旧域有五个内洞，故只要五个内圈通量都是半奇整数，外圈也自动是半奇整数；新域反过来同样成立。因此保角换元给出两个问题全部合法**实误差场**之间的等距双射，不需假定全纯拟合函数本身直接复合后仍拟合同一个目标。由周期表述，各自都能还原出真实无零点全纯函数。

新域的固定辅助洞 $`H`$ 是原 $`-`$ 洞，$`Q_H=-1/2`$。于是五个绕数恰为 (1)。存在性由有限域的周期变分式保证，整体取补给另一组，两组之外没有第三组最优绕数。

## 9. 任意预定有限范围的整数加法

任给正整数 $`K`$，要把两个输入的取值范围都改为 $`0,\ldots,K`$，可以用 **$`4K+1`$ 个内洞**。其中 $`2K`$ 个卫星洞可动，$`2K-1`$ 个卫星洞固定，另有固定输出 $`O`$ 与固定辅助洞 $`H`$。

把可动卫星分成两组，每组 $`K`$ 个。为每个可动卫星预留左、右半弧各一个候选点，另在右半弧预留 $`2K-1`$ 个固定点。所有候选点互异并避开 $`\pm i`$，按 §4 各算一次半径补偿。第一组从左半弧的位置出发，把前 $`m`$ 个放到各自的右半弧位置；第二组对 $`n`$ 做同样操作。这里的左右是旧盘中的位置。每一组的最终几何仍只由自己的输入决定，所有卫星仍然等大。

证明只需把卫星数改成 $`J=4K-1`$。固定 $`K`$ 后所有局部极限、非交叠邻域和加权损失的求和仍然只涉及有限项。§6 的第一组方程改为 $`J+1`$ 个，极限矩阵仍是可逆对角阵，合计通量仍只需一次补偿。新旧域都有奇数个内洞，故交换边界同样合法。输入组合只有有限组，可一次选定适用于所有组合的 $`\epsilon`$。

由 (20)，两组卫星绕数和分别为 $`K-m,K-n`$，固定卫星绕数都是零。两个基准通量仍相消，所以
```math
 \boxed{\displaystyle n_O=\frac{J+1}{2}-\sum_{\text{卫星 }j}n_j
 =2K-(K-m)-(K-n)=m+n .}
```

这是一条充分小尺度下的存在性定理，未给出可加工的 $`\epsilon`$ 数值或统一容差。推广中的洞数和充分小阈值可依赖 $`K`$；没有断言同样数量的圆洞已经能相加两个任意大的整数。
