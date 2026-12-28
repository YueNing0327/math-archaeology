# 三个圆洞直接比较：最长边、中位点和两数平均值

[三洞收拢的常数项](cluster.md)说明：在收拢指数大于 $`1/4`$ 时，固定一个不等边三角形，洞足够小就能由最优绕数选中最长边的对顶点。但若两条边几乎一样长，那里的小参数阈值可能依赖这两条边究竟差多少。这里换一种比较方法：**先固定洞的大小，允许位置连续变化，长短差再小也不设判定死区**。

## 1. 定理

取
```math
 t\ge20,\qquad d=e^{-t},\qquad \varepsilon=d^2,\qquad
 k=d^{1/16}.
```
在单位盘中挖三个半径为 $`\varepsilon`$ 的闭圆盘，圆心为 $`z_i=d u_i`$，要求
```math
 |u_i|\le1,\qquad |u_i-u_j|\ge k\quad(i\ne j). \qquad (1)
```
对余域中的单值无零点全纯函数 $`f`$，最小化
```math
 \left\|\log|f|-\tfrac12\sum_{i=1}^3\log|z-z_i|\right\|_\infty .
```
默认将绕数整体取补 $`n_i\mapsto1-n_i`$ 的两种解视作同一读数。若三个绕数中一个为 1，其余为 0，就说选中了那个洞。固定选中洞 $`i`$ 的这种绕数向量，记其最小误差为 $`E_i`$。

**同轨道定理。** 若 $`|u_i|=1`$，则最优解一定选中某个洞，且**可选洞恰为最长边的对顶点**。更强地，若顶点 $`i,j`$ 的对边长度分别为 $`a\gt b`$，则
```math
 \boxed{E_j-E_i\ \ge\ \frac1{20}\log\frac ab.} \qquad (2)
```
两条边相等时两种误差精确相等。特别地，最长边有两条时恰好两类并列，正三角形时三类并列。每类都允许整体取补。

**共线定理。** 若三个点共线，不要求直线通过原点，则最优解恰好选中中位点。式 (2) 对 $`i`$ 为中位点、$`j`$ 为任一端点成立。这里不对两个端点之间的误差排序作断言。

条件 (1) 限制的是**点与点的最小间距**，不是两条边的长度差。比如 $`t=20`$ 时，单位轨道上只要求弦长不小于 $`e^{-5/4}`$。附录说明，若连间距条件也完全删掉，同轨道上就能发生大绕数逃逸。

## 2. 不摆整数刻度，直接比较 $`x+y`$ 与 $`2z`$

用弧度表示三个独立输入，取单位轨道上的点
```math
 A=e^{ix},\quad B=e^{iy},\quad C=-e^{iz},\qquad
 \begin{aligned}
 -0.55&\le x\le-0.18,\\
  0.18&\le y\le 0.55,\\
 -0.30&\le z\le 0.30.
 \end{aligned}
```
实际洞心分别为 $`dA,dB,dC`$。三条归一化边长为
```math
 |A-B|=2\sin((y-x)/2),\quad
 |A-C|=2\cos((x-z)/2),\quad
 |B-C|=2\cos((y-z)/2).
```
第一条在 $`2\sin(0.18)`$ 与 $`1.1`$ 之间，其余两条至少为 $`2\cos(0.425)\gt1.8`$。因 $`2\sin(0.18)\gt e^{-5/4}`$，所有输入均满足 (1)。又
```math
 (y-z)^2-(x-z)^2=(y-x)(x+y-2z),\qquad y-x>0.
```
故 (2) 给出如下精确读数。右列按 $`A,B,C`$ 排列，选只有一个 1 的方向。

| 比较结果 | 最长边 | 全部最优读数 |
|---|---|---|
| $`x+y\lt2z`$ | $`BC`$ | $`(1,0,0)`$ |
| $`x+y=2z`$ | $`BC,AC`$ | $`(1,0,0)`$ 和 $`(0,1,0)`$ |
| $`x+y\gt2z`$ | $`AC`$ | $`(0,1,0)`$ |

还能给出误差间隙。函数 $`v\mapsto-\log\cos(\sqrt v/2)`$ 在这里的导数为 $`\tan(\sqrt v/2)/(4\sqrt v)\ge1/8`$，零点处取极限。因此
```math
 |E_A-E_B|\ge\frac{y-x}{160}|x+y-2z|
 \ \ge\ \frac9{4000}|x+y-2z|. \qquad (3)
```
精确相等指两类最优解并列；只读一个任意选出的最优解并不能单独识别平局。这里也未给测量带噪时的无限分辨能力。

## 3. 用同一个支撑方向比较两个域

把三个内圈的**外法向**通量向量记为 $`p`$（法向指入洞内，积分除以 $`2\pi`$）。对实际误差，$`p_i=1/2-n_i`$。固定 $`p`$ 的最小范数记为 $`E_g(p)`$，其中 $`g=(u_1,u_2,u_3)`$。记
```math
 \rho=\frac{\varepsilon}{dk}=\frac d k=e^{-15t/16}<10^{-8},\qquad
 N(\ell)=\sum_i|\ell_i|+\left|\sum_i\ell_i\right|.
```
取一个实向量 $`\ell`$。在三个内圈取常值 $`h_i`$、外圆接地，使所得调和函数 $`H`$ 的三个内圈通量为 $`\ell_i`$。这种 $`h=h_g(\ell)`$ 存在唯一：从内圈电位到通量的矩阵对称正定，二次型就是归一化狄利克雷能量。记
```math
 D_g(\ell)=\frac1{2\pi}\int_{\partial\Omega}|\partial_nH|\,ds .
```
于是[精确周期变分式](README.md)换一组坐标就是
```math
 E_g(p)=\max_{N(\ell)=1}\frac{p\cdot h_g(\ell)}{D_g(\ell)}. \qquad (4)
```
取最大时不必加绝对值，因为可反号。虽然几何变化后实际电位 $`h_g`$ 会变，但可以使用**同一组通量 $`\ell`$** 作为试探支撑方向。

令 $`M_g`$ 为对数矩阵：
```math
 (M_g)_{ii}=2t,\qquad (M_g)_{ij}=t-\log|u_i-u_j|\quad(i\ne j).
```
下面给出需要的两域比较界。若 $`g,g'`$ 都满足 (1)，令 $`s=\max_i|u_i'-u_i|`$，$`\Delta`$ 表示新减旧，固定 $`N(\ell)=1`$。则
```math
 \begin{aligned}
 h_g(\ell)&=M_g\ell+e_g,&
 \|e_g\|_\infty&\le10\rho,\qquad 1\le D_g(\ell)\le1+72\rho,\\
 \|\Delta e\|_\infty&\le25\rho\,s/k,&
 |\Delta D|&\le330\rho\,s/k .
 \end{aligned} \qquad (5)
```
其中 $`\Delta e`$ 的估计不是把第一行的小误差直接求导。**第二行才是允许接近平局的原因。**

### 3.1 角坐标下的电荷方程

把第 $`j`$ 个内圈上的有符号法导测度 $`\partial_n H\,ds/(2\pi)`$ 拉回单位圆，记为 $`\mu_j`$，质量为 $`\ell_j`$。将 $`H`$ 在洞内延成常数，用单位盘的格林函数表示，有
```math
 H(z)=\sum_j\int G(z,\zeta_j)\,d\mu_j(\eta),\quad
 \zeta_j=z_j+\varepsilon\eta,\quad
 G(z,\zeta)=\log\left|\frac{1-\bar\zeta z}{z-\zeta}\right|.
```
也可直接在余域用格林公式：各个常边值乘格林核法导的积分为零，因为观察点在洞外；取边界极限得到同一公式。外圆上的法导测度为 $`-\sum_j\int\mathcal P_{\zeta_j}\,d\mu_j`$，$`\mathcal P_\xi`$ 为单位盘从 $`\xi`$ 看到的泊松概率测度。

令 $`m`$ 为单位圆均匀概率，$`K(w)=\mathcal P_{\bar w}-m`$。在观察圈 $`z=z_i+\varepsilon v`$ 上比较非零傅里叶系数，得到
```math
 \begin{aligned}
 \mu_i&=\ell_i m+(\mathcal T_g\mu)_i,\\
 (\mathcal T_g\mu)_i
 &=\sum_j\int\big[K(\alpha_{ij})-\mathbf1_{\{j\ne i\}}K(\beta_{ij})\big]\,d\mu_j,\\
 \alpha_{ij}&=\frac{\varepsilon\bar\zeta_j}{1-z_i\bar\zeta_j},
 \qquad \beta_{ij}=-\frac{\varepsilon}{z_i-\zeta_j}\quad(j\ne i).
 \end{aligned} \qquad (6)
```
这里和下文带 $`\mathbf1_{\{j\ne i\}}`$ 的项在 $`j=i`$ 时直接略去。具体地，自身奇项为 $`-\log|v-\eta|`$，其余振荡项为 $`\log|1-\alpha_{ij}v|`$ 及 $`-\log|1-\beta_{ij}v|`$。等势条件消掉每个非零频率；利用 $`\int\bar v^n\,d\mathcal P_{\bar w}=w^n`$ 即得 (6)。对数奇项可从径向极限读取，见[双洞的测度方程](transition.md)。

### 3.2 各项常数

测度向量用各分量全变差的和作范数。两组几何使用同一个 $`\eta`$，直接做分式差：
```math
 \begin{aligned}
 |\alpha_{ij}|&\le2d^3,&|\Delta\alpha_{ij}|&\le2d^3s,\\
 |\beta_{ij}|&\le2\rho,&|\Delta\beta_{ij}|&\le3\rho\,s/k.
 \end{aligned}
```
第一行分母至少为 $`1-d^2(1+d)`$，差的分子通分后至多为 $`d^3s[1+d^2(1+d)^2]`$。第二行用 $`|z_i-\zeta_j|\ge dk(1-\rho)`$ 以及非对角分母变化至多 $`2ds`$。不需要连接两布局的直线路径也满足间距条件。

由泊松核的几何级数，$`|w|,|w'|\le2\rho`$ 时
```math
 \|K(w)\|\le3|w|,\qquad
 \|K(w')-K(w)\|\le3|w'-w|.
```
例如第二个常数用 $`2/(1-2\rho)^2\lt3`$。按每个源圈计入三个像项、两个非对角项，得
```math
 \|\mathcal T_g\|\le30\rho,\qquad
 \|\Delta\mathcal T\|\le40\rho\,s/k .
```
由于 $`\sum|\ell_i|\le1`$，由 (6) 及其差分，
```math
 \|\mu\|\le2,\qquad
 \|\mu-\ell m\|\le60\rho,\qquad
 \|\Delta\mu\|\le160\rho\,s/k . \qquad (7)
```
外圆测度与 $`-(\sum\ell_i)m`$ 的距离至多为 $`3(2d)\cdot2=12d`$，变化至多为 $`\|\Delta\mu\|+6ds`$。加上内圈界得 (5) 中两条 $`D`$ 的上界，下界 $`D\ge1`$ 则来自各圈总质量的绝对值之和。

最后，对格林表示在观察圈上取均值。自身对数奇项均值为零，留下
```math
 (e_g)_i=\sum_j\int b_{ij}(\eta)\,d\mu_j,\qquad
 b_{ij}=\log|1-z_i\bar\zeta_j|-
 \mathbf1_{\{j\ne i\}}\log\left|1-\frac{\varepsilon\eta}{z_i-z_j}\right|.
```
两个对数的扰动量分别至多为 $`2d^2,\rho`$，变化分别至多为 $`3d^2s,2\rho s/k`$。在这些小圆盘上 $`\log|1-w|`$ 的梯度不超过 $`3/2`$，所以 $`|b_{ij}|\le5\rho`$，$`|\Delta b_{ij}|\le10\rho s/k`$。由 (7)，
```math
 \|e_g\|_\infty\le10\rho,\qquad
 \|\Delta e\|_\infty\le(20+800\rho)\rho s/k\le25\rho s/k.
```
这证明了 (5)。

## 4. 任一最优支撑方向都朝向正确的一侧

取特殊洞为 1，即 $`p=(-1,1,1)/2`$。写三条归一化边长
```math
 a=|u_2-u_3|,\qquad b=|u_1-u_3|,\qquad c=|u_1-u_2|.
```
直接相乘：
```math
 M_gp=\left(-\tfrac12\log(bc),\
       t+\tfrac12\log(c/a),\
       t+\tfrac12\log(b/a)\right). \qquad (8)
```
由于 $`k\le a,b,c\le2`$，有 $`|\log a|,|\log b|,|\log c|\le t/16`$。故 (8) 的三个坐标与 $`(0,t,t)`$ 的对应坐标分别相差至多 $`t/16`$。所以对任意 $`N(\ell)=1`$，
```math
 |p\cdot h_g(\ell)-t(\ell_2+\ell_3)|\le t/16+15\rho .
```
此归一化下，正坐标总和与负坐标绝对值之和都不超过 $`1/2`$。用 $`\ell=(0,1/2,0)`$ 作下界，并用 (5) 得
```math
 .437t<
 \frac{t/2-t/16-15\rho}{1+72\rho}
 \le E_g(p)\le t/2+t/16+15\rho<.563t . \qquad (9)
```
所以任何达到最大值的 $`\ell`$ 都有 $`\ell_2+\ell_3\gt.374`$，进而 $`\ell_1\lt.126,\ \ell_3\gt-.126`$。例如 $`\ell_3\ge\ell_2+\ell_3-1/2`$。得到关键的方向界
```math
 \boxed{\frac{-\ell_1+\ell_2+2\ell_3}{2}>.061.} \qquad (10)
```
这里不必知道最优对偶势的法导在哪一圈变号，也不必假设最优支撑方向唯一。

**没有别的绕数可以插进来。** 任一竞争者若能最优，其范数至多为 $`.563t`$。每个洞心周围 $`\varepsilon\lt|z-z_i|\lt dk/2`$ 的对数宽为 $`15t/16-\log2`$。若 $`|p_i|\ge3/2`$，只看圆均值振幅就至少为 $`(3/2)(15t/16-\log2)\gt1.126t`$，矛盾。若三笔半圈都同号，在 $`2d\lt|z|\lt1`$ 上同理有 $`(3/2)(t-\log2)\gt1.126t`$。所以只剩 (8) 的三种置换与整体反号。

## 5. 交换顶点而不损失微小差值

设 $`a\gt b`$，记 $`\delta=\log(a/b)\gt0`$。交换 1、2 后允许再对整个图形作保持单位盘的反射，所得几何记为 $`g'`$。仍使用 $`p=(-1,1,1)/2`$，则 $`E_g(p)=E_1,\ E_{g'}(p)=E_2`$。此处反射不改变径向通量，亦可直接在实调和函数上作反射。由 (8)，有一条**精确的差分式**
```math
 (M_{g'}-M_g)p=\delta\,(-1/2,1/2,1). \qquad (11)
```

同轨道时，关于经过 $`0,u_3`$ 的直线反射。交换与反射合起来的最大位移满足
```math
 s=|u_1-u_3^2\bar u_2|=\frac{|a^2-b^2|}{c}\le\frac{8\delta}{k}. \qquad (12)
```
事实上把 $`u_3`$ 旋到 1，写 $`u_j=e^{i\theta_j}`$，则 $`s=2|\sin((\theta_1+\theta_2)/2)|`$，$`c=2|\sin((\theta_1-\theta_2)/2)|`$，两者相乘就是 $`|a^2-b^2|`$。不等式用 $`1-e^{-2\delta}\le2\delta`$ 及 $`a\le2`$。若 $`a=b`$，同一反射把交换后的布局精确送回，故两项误差相等。

共线时只比较最长边与任一短边。由于 $`a`$ 是两段之和，$`a-b\ge k`$，故 $`\delta\ge k/2`$，不用反射也有 $`s\le2\le4\delta/k`$。

现在取旧布局在 (4) 中任一最优的 $`\ell`$，固定它，在新布局中试探。用 (5)、(9)–(12)，
```math
 \begin{aligned}
 E_2-E_1
 &\ge \frac{p\cdot(h_{g'}-h_g)-E_1(D_{g'}-D_g)}{D_{g'}}\\
 &\ge \frac{.061\delta-(38+186t)\rho\,s/k}{D_{g'}}\\
 &\ge \frac{.061-8(38+186t)e^{-13t/16}}{1+72\rho}\,\delta
 \ >\ \frac{\delta}{20}.
 \end{aligned} \qquad (13)
```
这里 $`38\gt25\cdot3/2,\ 186\gt330\cdot.563`$；最后的指数损失自 $`t=20`$ 起递减，在左端小于 $`.00264`$。这就证明了 (2)。共线时最长边的对顶点正是中位点；同轨道时逐对比较即得全部并列规则。

## 附录：只留同轨道条件，不限间距，会怎样？

即使三个洞心到外壁的距离完全相同，且仍取 $`\varepsilon=d^2`$，也不能把零一规则直接推广到所有间距。下面用一个固定距离比的近对说明。沿用[偶极场](dipole.md)，但这次三个点都在同一条圆轨道上。

记 $`L=\log(1/\varepsilon)`$，$`R=\sqrt\varepsilon`$，令
```math
 a=\cosh4,\quad b=\sinh4,\quad
 \omega=e^{i\pi/3},\quad \theta=\arcsin(aR),\quad
 z_0=R,\quad z_\pm=R\omega e^{\pm i\theta}.
```
三点模均为 $`R`$，近对中心距为 $`2a\varepsilon`$，约 54.62 个洞半径。这里改用**共轭周期** $`p_i=n_i-1/2`$，与正文的外法向通量相反。对所有真最优解，整体取补后 $`p_0=-1/2`$，且
```math
 \boxed{p_++p_-=0,\qquad
 \liminf_{\varepsilon\downarrow0}\frac{-p_+}{L}
 \ge\frac{\sqrt3\,b/16-3/2}{\sqrt3\,a}>.03.} \qquad (14)
```
前两条周期等式均指充分小的 $`\varepsilon`$；极限下界对任意选取最优解的序列成立。

### 一组能利用近对的竞争者

令 $`Z=R\omega\cos\theta`$，$`w=(z-Z)/(i\omega\varepsilon)`$。于是 $`z_\pm`$ 的局部坐标为 $`\pm a`$。取
```math
 \chi(w)=\log\left|\frac{w+b}{w-b}\right|,\qquad
 J=\lfloor L/16-3/2\rfloor+1/2,\qquad
 v=-\tfrac12\log|z-z_0|+J\chi(w).
```
其周期为 $`(-1/2,-J,J)`$。在近对边界 $`\chi=\pm4`$，第一项为 $`L/4+O(R)`$，而 $`4J\le L/4-4`$，故两圈的值在 $`[1,L/2-1]`$ 内。外圆上 $`v=O(R)+O(LR^2)`$。

在孤立圈，$`w=w_0+O(1)`$，其中
```math
 w_0=\frac{-\sqrt3/2+i(\cos\theta-1/2)}{R}.
```
故 $`\Re(1/w)=-\sqrt3 R/2+O(R^2)`$，于是 $`\chi=-\sqrt3 b R+O(R^2)`$。由最大值原理和极差居中，
```math
 2E_*\le L/2-\frac{\sqrt3 b}{16}LR+O(R)<L/2. \qquad (15)
```

### 任意最优解都必须利用近对

取最优误差 $`U`$。孤立洞领圈的半径从 $`\varepsilon`$ 到 $`R/2`$，故 $`|p_0|=1/2`$，可取补为负。近对各自半径从 $`\varepsilon`$ 到 $`a\varepsilon`$ 的领圈给 $`p_\pm=O(L)`$。在以 $`Z`$ 为心，半径从 $`(a+2)\varepsilon`$ 到 $`R/3`$ 的领圈上，整数斜率 $`q=p_++p_-`$ 满足
```math
 |q|\left(L/2-\log(3(a+2))\right)\le2E_*,
```
所以 $`q\in\{-1,0,1\}`$。

按[分圈傅里叶界](escape.md)对 $`U`$ 本身估计，写
```math
 U=C+\sum_{j=0,+,-}p_j\log|z-z_j|
 +\Re\left(\sum_{n\ge1}A_n z^n+
 \sum_{j=0,+,-}\sum_{n\ge1}D_{jn}\left(\frac{\varepsilon}{z-z_j}\right)^n\right).
```
其中 $`C`$ 为外圆均值极限。每个内领圈都可取外半径 $`a\varepsilon`$，外领圈取内半径 $`2R`$。故各 $`|D_{jn}|\le4E_*/[\pi(1-a^{-n})]\lt2E_*`$，各 $`|A_n|\le4E_*/[\pi(1-(2R)^n)]\lt2E_*`$。关键是这些界不乘绕数。

用 $`D_\pm=|z_0-z_\pm|=R(1\pm\sqrt3 aR/2+O(R^2))`$，记孤立圈均值极限为 $`m_0`$。自身主部均值为零，其他部分取中心值，故
```math
 \begin{aligned}
 m_0-C&=L/2+p_+\log D_++p_-\log D_-+b_0,\\
 |b_0|&\le 2E_*\left(\frac R{1-R}
       +\frac{\varepsilon}{D_+-\varepsilon}
       +\frac{\varepsilon}{D_--\varepsilon}\right)
 \le(3/2+o(1))LR .
 \end{aligned} \qquad (16)
```
若 $`q=-1`$，则 $`m_0-C=L+O(LR)`$，与 (15) 矛盾。若 $`q=1`$，在 $`|z-Z|=(a+2)\varepsilon`$ 上取均值。两个近洞的主部均值为零，因为每个负次幂在此圈外正则并在无穷远消失；孤立洞主部和外圆正次项为 $`O(LR)`$。故这一均值减 $`C`$ 为
```math
 -\tfrac12\log|Z-z_0|+\log((a+2)\varepsilon)+O(LR)
 =-3L/4+O(1),
```
仍与 (15) 矛盾。因此 $`q=0`$。

最后，$`\log(D_+/D_-)=\sqrt3 aR+O(R^2)`$。把 (16) 中的 $`p_-`$ 换成 $`-p_+`$，用 $`m_0-C\le2E_*`$ 与 (15) 比较，除以 $`LR`$ 就得到 (14)。所有余项都对所选最优解一致。可见三洞等半径、同轨道这两个条件本身，并不能排除绕数逃逸。

## 复核

[标量证书](verify_comparator.py)用有理数验证参数范围、算子常量、误差余量、短弧条件和附录的极限系数。它不解狄利克雷问题，也不把附录的充分小阈值当作已算出的数值。

~~~text
python -B verify_comparator.py
~~~
