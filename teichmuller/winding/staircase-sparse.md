# 充分稀疏的四洞：从第一级起，每级恰好换挡一次

沿用[绕数阶梯](staircase.md)的四个圆洞，只改变数据对的缝宽。这里让稀疏倍率 $`B`$ 可选，证明**存在一个与绕数无关的阈值，超过它，整条阶梯从第一步起就没有回跳**。证明比较两个候选最优值的相对变化，不对最优边界上的变号点求导。

## 1. 结论和通量约定

从单位盘挖去四个闭圆盘。上半盘的两个洞为 $`A,D`$，另两个是它们关于实轴的镜像。记
```math
 R=\frac1{4B},\quad r=\frac R4,\quad d=\frac34,\quad
 \sigma=\frac1\lambda,\quad \lambda\ge1.
```
$`A`$ 的半径为 $`R`$，洞心是 $`iR\cosh2`$；$`D`$ 的半径为 $`r`$，洞心是 $`d+ir\cosh\sigma`$。一次选定 $`B`$ 后，基准对、中点和半径都固定不动。$`\lambda`$ 增大时数据对的净缝宽 $`2r(\cosh\sigma-1)`$ 严格减小。

在余域中用单值无零点全纯函数拟合四个洞心距离之积的平方根，最小化一致对数误差。按[周期表述](README.md)，实调和误差 $`u`$ 的通量为 $`Q_i(u)=1/2-n_i`$，其中 $`n_i`$ 为逆时针绕数。通量一律沿指入洞内的外法向积分，带 $`dm=ds/(2\pi)`$；没有逐点边值时从领圈读取。

**定理。** 存在绝对常数 $`B_0`$，对每个 $`B\ge B_0`$，有
```math
 1<\tau_1<\tau_2<\cdots,\qquad \tau_n\longrightarrow\infty .
```
允许整体取补后，最优绕数向量为
```math
 (n_A,n_{\bar A});\ (n_D,n_{\bar D})=(0,1);\ (n,1-n).
```
在 $`1\le\lambda\lt\tau_1`$ 仅有 $`n=1`$；对 $`n\ge2`$，在 $`\tau_{n-1}\lt\lambda\lt\tau_n`$ 仅有 $`n`$；在 $`\lambda=\tau_n`$ 恰好 $`n,n+1`$ 并列。在切换点，[原稿的实数读数](staircase.md)还满足
```math
 \boxed{0<n+1-s(\tau_n)\le C R^2.} \qquad (1)
```
常数 $`C`$ 与 $`n,B`$ 无关。本页给出存在性证明；[逐项常数估计](staircase-explicit.md)进一步验证 $`B_0=2^{26}`$ 足够。式 (1) 是对每一级都适用的粗界，不是固定 $`B`$ 后的窄缝渐近式。

以下只用绝对常数。所有 $`O(\cdot)`$ 和不等式中的常数在 $`\lambda\ge1`$ 上一致，$`R`$ 可取得充分小；不允许因为 $`\lambda`$ 变大而继续缩小半径。

## 2. 先把变化的量分开

在上半余域中记外半圆为 $`O`$，实轴直径为 $`I`$。奇场在 $`I`$ 上为零。$`H_A,H_D`$ 为各自洞取 1、其他边界取 0 的调和测度；$`U`$ 在 $`A,D,O`$ 上分别取 $`+1,-1,-1`$。沿用
```math
 a=Q_A(U),\qquad b=-Q_D(U),\qquad
 c=Q_D(H_D),\qquad \kappa=-Q_A(H_D)=-Q_D(H_A).
```
把法导密度拆成正测度。对 $`i=A,D`$，记另一上洞为 $`k`$，置
```math
 d\mu_i=\partial_n H_i\,dm\big|_i,\qquad
 d\nu_i=-\partial_n H_k\,dm\big|_i,\qquad
 d\omega_i=-\partial_n H_i\,dm\big|_O .
```
由 Hopf 引理和互易性，$`\mu_A,\mu_D`$ 的质量分别为 $`a_0:=Q_A(H_A),c`$，两个 $`\nu_i`$ 的质量均为 $`\kappa`$，记 $`\omega_i`$ 的质量为 $`o_i`$。于是
```math
 a=a_0+\kappa+o_A,\qquad b=c+\kappa-o_D . \qquad (2)
```
在同一洞上还有 $`d\mu_i\gt d\nu_i`$，因为 $`H_A+H_D`$ 在两洞取最大值 1。

对每一对，令 $`x_i`$ 为中点，$`r_i`$ 为半径，$`\sigma_A=2,\ \sigma_D=\sigma`$。孤立双极场为
```math
 V_i(z)=\frac1{\sigma_i}\log\left|
 \frac{z-x_i+\mathrm i r_i\sinh\sigma_i}{z-x_i-\mathrm i r_i\sinh\sigma_i}\right|.
```
上半域中 $`0\le V_i\le1`$，本上洞取 1。其本洞法导测度记为 $`\mu_i^0`$，质量分别为 $`1/2,\lambda`$。在另一洞的通量为零。见[双极场与焦点](anchor-focus.md)。

**一致估计引理。** 以圆心角识别不同位置的数据圆周，用 $`\|\cdot\|`$ 表示测度的全变差。对 $`\lambda'\ge\lambda\ge1`$，记 $`\Delta`$ 为新减旧，$`\ell=\log(\lambda'/\lambda)`$。则对 $`i=A,D`$，
```math
 \begin{aligned}
 \|\mu_i-\mu_i^0\|+\|\nu_i\|&\le C R^2,&
 \|\omega_i\|&\le C R,\\
 \|\Delta(\mu_i-\mu_i^0)\|+\|\Delta\nu_i\|&\le C R^2\ell,&
 \|\Delta\omega_i\|&\le C R\ell,\\
 \|\Delta\mu_D^0\|&\le C(\lambda'-\lambda). &&
 \end{aligned} \qquad (3)
```
还存在绝对常数 $`K\gt0`$，使外圆上逐点有
```math
 d\omega_D\le K\,d\omega_A. \qquad (4)
```
注意，(3) 中随缝缩窄可以发散的那条测度没有被当成小量。我们先减掉了它的孤立双极部分。

## 3. 一致估计的证明

### 3.1 远处的场与移动圆附近的梯度

写 $`z=x+iy`$，置 $`\alpha=\cosh\sigma`$，令 $`F_i=H_i-V_i`$。只要离相应的中点至少 $`1/16`$，便有
```math
 |V_i(z)|\le C R y\quad (|z-x_i|\ge1/16),\qquad
 |\partial_\alpha V_D(z)|\le C R y\quad (|z-d|\ge1/16). \qquad (5)
```
事实上
```math
 V_D(z)=\frac1\sigma\mathrm{artanh}
 \frac{2r y\sinh\sigma}{|z-d|^2+r^2\sinh^2\sigma}.
```
将反双曲正切除以自变量后是其平方的光滑函数，自变量绝对值小于 $`1/2`$。又 $`\sinh^2\sigma=\alpha^2-1`$，而 $`\sinh\sigma/\sigma=\int_0^1\cosh(t\sigma)\,dt`$ 对 $`\alpha`$ 的导数介于 0 和 $`1/2`$ 之间。故没有 $`1/\sigma`$ 损失。固定的 $`V_A`$ 同理。

由最大值原理，$`0\le H_i\le V_i`$，且 $`|F_i|\le C R y`$：本洞上 $`F_i=0`$，其余边界用 (5)。特别地，靠近 $`D`$ 时 $`|H_A|+|F_D|\le C R y`$，靠近 $`A`$ 时 $`|H_D|+|F_A|\le C R y`$，两项都在相应洞壁取零。

在各自坐标 $`w=(z-x_i)/r_i`$ 中，设 $`\zeta`$ 为上洞圆周上一点，$`\rho=\Im\zeta`$。上述两个零边值场在 $`\zeta`$ 附近的模至多 $`C R^2\rho`$。具体地，在半径 $`\rho/32`$ 的小圆盘中可跨洞圈作零值奇反射：因为 $`\rho\le1+\cosh2\lt5`$，反演后到 $`\zeta`$ 的距离仍小于 $`\rho/16`$，不碰实轴或其他边界。内部梯度估计给
```math
 |\nabla_w H_k|+|\nabla_w F_i|\le C R^2
 \qquad(|w-\zeta|\le\rho/64,\ k\ne i). \qquad (6)
```
这里包括反射延拓部分。对圆周积分时，法导与弧长的缩放抵消，得到 (3) 第一行的内圈界。

### 3.2 新旧圆周对齐后再读法导

先做小步。记 $`\alpha'=\cosh(1/\lambda')`$，$`\delta=|\alpha'-\alpha|`$，$`g=\min(\alpha-1,\alpha'-1)`$，设 $`\delta\le g/1000`$。在新旧公共域，
```math
 |\Delta H_A|+|\Delta F_D|\le C R\delta(y+R). \qquad (7)
```
在新旧数据圈上露出的部分，一侧取零，另一侧距其零边值圈至多 $`\delta`$ 个局部长度单位，沿 (6) 的小圆盘积分即可得到 $`C R^2\delta`$。在 $`A,O`$ 上，$`H_A`$ 的数据不变，$`F_D`$ 的变化由 (5) 控制；在 $`I`$ 上都为零。用右边的正调和函数比较即得 (7)。

接着在数据洞坐标中比较 $`H_A`$ 或 $`F_D`$，把被比较的场简记为 $`f,f'`$。令 $`\gamma=i(\alpha'-\alpha)`$。在旧圈点 $`\zeta`$ 的 $`\rho/512`$ 邻域中，先看圆外一侧：
```math
 |f(w)-f'(w+\gamma)|\le C R^2\delta . \qquad (8)
```
若 $`w`$ 在两洞之外，先用 (7)，再用新圈的 (6) 估计平移段，必要时沿反射延拓积分。若 $`w`$ 落入新洞，则它到旧圈的距离至多 $`\delta`$，而 $`w+\gamma`$ 到新圈有相同距离；两边分别与自己的零边值比较即可。小步条件保证新旧对应点的高度可比。

对齐后的差在旧圈上为零；再反射到半径 $`\rho/2048`$ 的完整小圆盘，用一次梯度估计，得到旧圈上两法导之差至多
```math
 C R^2\delta/\rho\le C R^2\delta/g .
```
这就是 $`D`$ 上两条剩余测度的变化界。对固定的 $`A`$，由 (7)、(5) 知两调和测度在固定比例领圈上变化至多 $`C R^2\delta`$，差在 $`A`$ 上为零；反射和求导不必再付 $`1/g`$。

在靠外圆的一条固定宽度领圈内，$`H_i`$ 和 $`\Delta H_i`$ 的模分别至多为 $`C R`$ 和 $`C R\delta`$，由 (5)、(7) 及 $`H_D=F_D+V_D`$ 即知。先沿实轴奇延拓，再沿单位圆作零值反射，便能在整条外圆上使用固定半径的内部一、二阶导数估计。外圈测度及其差的界由此得到。

最后
```math
 \left|\frac{d\log(\alpha-1)}{d\log\lambda}\right|
   =\sigma\coth(\sigma/2)\le3.
```
在足够短的对数参数步长内，$`\delta/g\le e^{3\ell}-1\le C\ell`$ 且小步条件成立。将任意有限对数区间等分后累加，得到 (3) 第二行。这里不依赖整段中最窄缝的宽度。

### 3.3 孤立主项和外圆密度比

由焦点公式，$`\mu_D^0`$ 是 $`\lambda`$ 倍的泊松概率测度，极点在圆心坐标中为 $`-i e^{-\sigma}`$。相对于 $`d\theta/(2\pi)`$ 的密度为
```math
 \lambda\,\frac{1-v^2}{|e^{i\theta}+iv|^2},\qquad v=e^{-1/\lambda}.
```
其对数对 $`\lambda`$ 的导数绝对值不超过 $`1/\lambda+4|v'|/(1-v)\le C/\lambda`$。乘回密度再积分得 (3) 末行。

外圈估计还需在端点附近保留消失阶。由 3.2 节的二阶估计和实轴奇性，外圆上的 $`-\partial_nH_D`$ 在两端为零，切向导数为 $`O(R)`$，故 $`d\omega_D\le C R y\,dm`$。要从下方估计 $`d\omega_A`$，令
```math
 G(z,t)=\log\left|\frac{1-\bar t z}{z-t}\right|,\quad
 u_0=R\sinh2,\qquad
 J(z)=\tfrac12[G(z,iu_0)-G(z,-iu_0)] .
```
上半盘中的极点落在 $`A`$ 内。$`J`$ 在 $`I,O`$ 上为零；在 $`A`$ 上 $`J\le V_A=1`$，因为添入的镜像项为 $`\tfrac12\log|(1+iu_0z)/(1-iu_0z)|\le0`$。在 $`D`$ 上也有 $`J\le V_A\le C R^2`$。于是 $`H_A+C R^2 H_D\ge J`$。外圆上比较内向导数，利用
```math
 -\partial_n J(z)=
 \frac{2u_0(1-u_0^2)y}{|z-iu_0|^2|z+iu_0|^2}\ge c_1 R y ,
```
得到 $`d\omega_A\ge(c_1R-C R^3)y\,dm`$，从而有 (4)。引理证毕。

## 4. 哪两个整数需要比较？

一组总能使用的误差场是 $`V_A-V_D/(2\lambda)`$。它在上洞给出通量 $`1/2,-1/2`$，下洞反号；上半域内两个被减的量都在 $`[0,1]`$，故全域范数不超过 1。因而只需考虑范数至多 1 的合法误差。围绕每对中点，从 $`(1+\cosh2)r_i`$ 到 $`Br_i`$ 的环上，圆均值的对数斜率为一整数，环宽大于 2，只能为零。所以每对通量互为相反数，取奇部保留两笔上洞通量且不增范数。

令 $`\mathcal K_\lambda`$ 为范数不超过 1 的奇场的 $`(Q_A,-Q_D)`$ 通量集合。它紧、凸、中心对称，并由两个双极场知道原点在内部。其支撑函数为
```math
 h_\lambda(u,v)=\int_{A\cup D\cup O}
      |\partial_n(uH_A-vH_D)|\,dm. \qquad (9)
```
这里不积实轴，因为它不是自由边界。公式由[原稿 §2 的边值表示](staircase.md)直接得到，也可将两测度奇延拓到全域，用[内缩圈互易](README.md)，再用相应法导符号作边值达到上界。非零方向的法导在任何一圈上都不恒为零，否则常值边界与零法导使整个势为常数。由实解析性，零集的弧长为零；所以支撑点唯一，其通量可由该符号边值读出。特别地，$`\mathcal K_\lambda`$ 严格凸。

第一坐标的最大值为 $`a`$，唯一支撑点是 $`(a,b)`$。由 (2)、(3)，
```math
 a=1/2+O(R),\qquad b=\lambda+O(R),\qquad
 |\Delta a|+|\Delta(b-\lambda)|\le C R\ell . \qquad (10)
```
所以整体取补后，基准通量只能是 $`p:=1/2`$，不可能达到 $`3/2`$。记 $`q=n-1/2`$，并令
```math
 E_\lambda(q)=\max_{(u,v)\ne(0,0)}\frac{up+vq}{h_\lambda(u,v)},
 \quad q_*=\frac{pb}{a},\quad s=\frac12+q_* .
```
这是固定 $`(p,q)`$ 的精确最小范数。它随 $`\lambda`$ 连续：由 (3)、(9)，$`\lambda'\to\lambda`$ 时支撑函数在单位方向上一致收敛，且极限有正下界。对 $`q`$，它是凸函数，唯一最低点为 $`q_*`$，最低值 $`p/a`$；所以在 $`q_*`$ 两侧分别严格单调。

当 $`\lambda'\gt\lambda`$，置 $`w=(\lambda'-\lambda)/\lambda`$。由 (10) 和 $`\ell\le w`$，
```math
 b'/b\ge1+c_2w,\qquad a'/a\le1+C Rw
```
其中 $`c_2\gt0`$ 为绝对常数。因此 $`s`$ 严格递增，从 $`3/2+O(R)`$ 趋向无穷。只需在 $`n\lt s\lt n+1`$ 内比较
```math
 q_-=n-1/2<q_*<q_+=n+1/2,\qquad E_\pm(\lambda)=E_\lambda(q_\pm).
```
此处 $`n\ge1`$，故 $`q_-\gt0`$。

## 5. 两个支撑法向的范围

若 $`(u,v)`$ 在 $`E_\lambda(q)`$ 的公式中取到最大值，比较同一方向在 $`q_*`$ 的值可知：$`q\lt q_*`$ 时必有 $`v\lt0`$，$`q\gt q_*`$ 时必有 $`v\gt0`$。否则与严格极小矛盾。下面还需限制另一坐标。

**低支。** 由于 $`p,q_-\gt0`$，法向可归一化为 $`(1,-t)`$，$`t\gt0`$。若 $`t\ge1`$，势 $`H_A+tH_D`$ 在 $`D`$ 上达到最大值，故支撑场在 $`D`$ 上为 $`+1`$，第二坐标至多 $`-c+\kappa+o_D\lt0`$，矛盾。因此 $`0\lt t\lt1`$。支撑场在 $`A`$ 上为 $`+1`$，在 $`O`$ 上为 $`-1`$。在 $`D`$ 上，它只在
```math
 J_t=\{d\nu_D>t\,d\mu_D\}
```
取负值（零集忽略，测度比较指密度比较）。所以第二坐标为 $`\kappa-o_D+2\mu_D(J_t)-c`$。它必须为正，故
```math
 t\le\frac{2\kappa}{c-\kappa+o_D}\le C R^2/\lambda . \qquad (11)
```
这里用了 $`t\mu_D(J_t)\le\nu_D(J_t)\le\kappa`$。这个小因子会抵消数据洞的大通量。

**高支。** 将法向归一为 $`(u,1)`$。若 $`u\le-1`$，势 $`uH_A-H_D`$ 在 $`A`$ 上取最小值，支撑场在 $`A`$ 为 $`-1`$，第一坐标至多 $`-a_0+\kappa+o_A\lt0`$，矛盾。若 $`u\gt K`$，则由 (4)，该势的法导在 $`A,D,O`$ 上的符号恰为 $`+,-,-`$。支撑点就是 $`(a,b)`$，不可能对应 $`q_+\gt q_*`$。所以
```math
 -1<u\le K . \qquad (12)
```
在整个范围内，$`D`$ 上的法导都为负，因为 $`d\mu_D\gt d\nu_D`$。重要的是，(11)、(12) 的常数与整数 $`n`$ 无关。

## 6. 不跟踪变号点，直接比较两支的相对速度

取同一个区间 $`n\lt s\lt n+1`$ 内的 $`\lambda\lt\lambda'`$。以下每次比较都固定同一个支撑方向；第二个参数处不要求该方向仍为最优。测度的范数仍为全变差。

在**旧参数**取低支的法向 $`(1,-t)`$。对两参数都有
```math
 h_\lambda(1,-t)=a_0-t\kappa+\|t\mu_D-\nu_D\|+o_A+t o_D .
```
由 (3)、(11)，变化量绝对值至多
```math
 C R\ell+C t(\lambda'-\lambda)\le C Rw .
```
支撑函数本身至少为 $`a_0-\kappa\gt1/3`$。在新参数处沿用这个方向作下界，得到
```math
 \frac{E_-(\lambda')}{E_-(\lambda)}
 \ge \frac{h_\lambda(1,-t)}{h_{\lambda'}(1,-t)}
 \ge\frac1{1+C Rw}. \qquad (13)
```

这次在**新参数**取高支的法向 $`(u,1)`$。由 (12)，对两参数都有
```math
 h_\lambda(u,1)
 =c+u\kappa+\|u\mu_A+\nu_A\|+\|\omega_D-u\omega_A\|.
```
此式中唯一的大变化是 $`c`$ 内的 $`\lambda`$。由 (3)，
```math
 h_{\lambda'}(u,1)-h_\lambda(u,1)
 \ge\lambda'-\lambda-C R\ell,\qquad
 h_\lambda(u,1)\le C_3\lambda .
```
在旧参数处沿用新方向作下界，故存在绝对常数 $`c_4\gt0`$ 使
```math
 \frac{E_+(\lambda')}{E_+(\lambda)}
 \le\frac{h_\lambda(u,1)}{h_{\lambda'}(u,1)}
 \le\frac1{1+c_4 w}. \qquad (14)
```
两次都只用到 $`|\|\mu\|-\|\nu\||\le\|\mu-\nu\|`$。取 $`R`$ 充分小使 (13) 中的 $`CR\lt c_4`$，则 **$`E_+/E_-`$ 严格递减**。无需知道低支本身是不是单调的。

每个完整区间的左右端点分别是低支、高支的严格胜点，因为在那里 $`s`$ 恰为整数。第一段在 $`\lambda=1`$ 开始，低支由 §4 的竞争者知不超过 1，而高支至少为 $`(3/2)/(c+\kappa+o_D)\gt1`$。由连续性及严格比值单调，每个区间恰有一个切换点。又 $`s`$ 连续严格递增且趋于无穷，故这些切换点依次趋于无穷。

最后证明 (1)。在切换点取低支最优法向，由 (11) 和 $`h_\lambda(1,-t)\gt1/3`$ 得
```math
 E_-\le\frac p a+\frac{t(q_*-q_-)}{h_\lambda(1,-t)}
 \le\frac p a+C R^2/\lambda .
```
固定取高支试探方向 $`(K+1,1)`$，由 (4) 知它在 $`(a,b)`$ 处支撑，故
```math
 E_+\ge\frac p a+\frac{q_+-q_*}{(K+1)a+b}.
```
两支相等且 $`(K+1)a+b=O(\lambda)`$，即得 $`0\lt q_+-q_*=n+1-s\le C R^2`$。定理证毕。
