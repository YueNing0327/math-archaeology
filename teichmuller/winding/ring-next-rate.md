# 奇数环的有限收敛速度：不预设二次原函数小

[奇数闭合定理](ring-sharp.md)给出最优值趋于 $`1/16`$。这里把上界中的两次取极限都换成有限估计。没有要求词能配对、取整或由几种周期拼出，也没有对整环的二次原函数作次线性假设。

令 $`k=2m+1\ge65`$，沿用[等距环](ring.md)的定重词 $`\sigma_i=\pm1,\ \sum_i\sigma_i=1`$，记 $`R=D_A D_B/k^2`$。**定理：** 对每条这样的词，
```math
 \boxed{\quad 0<\delta\le2^{-12},\quad \log_2 k\ge 2^{930}\delta^{-8}
 \quad\Longrightarrow\quad \log(16R)\le31\delta^2 .\quad} \qquad (1)
```
除了写明底数的 $`\log_2`$，对数均取自然底。于是
```math
 -\eta_k\ \le\ \log(16\max R)
 \le\ \min\{\log4,\ 2^{258}(\log_2 k)^{-1/4}\},\qquad
 \eta_k=\frac1m+\frac{3a}{k}+\frac{14}{3a},\quad
 a=2\lfloor(k/8)^{1/4}\rfloor+1. \qquad (2)
```
左端见[参考词估计](ring-density.md)，$`\eta_k=O(k^{-1/4})`$。右端用 $`R\le1/4`$（两组分别用范德蒙德界），当 $`\log_2 k\ge 2^{1026}`$ 再取 $`\delta=(2^{930}/\log_2 k)^{1/8}`$。**常数极大，只为给出统一模量**，不能用于判断小环里谁胜，也没有推出真正的次阶项是对数级。

对轨道半径 $`e^{-t}`$、洞半径 $`e^{-3t}`$、$`t\ge8k`$ 的真实域，[等距环 §4](ring.md)表明把 (2) 中的 $`\max R`$ 换成真实赢家的 $`R`$ 后也成立，只须把左端再减 $`1/(100k^2)`$。该节的双向误差界还给出
```math
 \left|2E_*-(2t-\log k+\log 16)+\log(16\max R)\right|
 <\frac1{100k^2}.
```

证明有三个要点：

* 二进尺度的平方和同时管住局部原函数和长尾势差；只需要**一个尺度上的大多数窗口**是好的。
* 在每个纪录点，把两臂**分别**向下取成偶数，坏距离只能挤在稀疏共振附近。相位偏差 $`\alpha`$ 的代价从一次降到二次。
* 解析相位在对数平面通过一条窄通道。通道两端各用一个弯曲四分圆，穿越代价是两次 $`\delta^2`$，从而能和第一步的例外比例比较。

## 1. 有限环的三个场

记 $`\Delta_l^2 X_i=X_{i+l}+X_{i-l}-2X_i`$。设
```math
 g_0=\log\sin(\pi/k),\qquad g_l=\log(2\sin(\pi l/k))\ (0<l<k),
 \quad u=g*\sigma,\qquad A_*=\log(16/\pi).
```
由[振幅公式](ring-windows.md)，
```math
 \Omega=\mathrm{osc}u=2\log\frac1{k\sin(\pi/k)R},\qquad
 \log(16R)=A_*-\Omega/2+\log\frac{\pi}{k\sin(\pi/k)}.
```
下文假定 (1) 的大小条件；它们特别给出 $`k^{-1/6}\le\delta^{12}`$。最后一项由 $`\sin x\ge x-x^3/6`$ 不超过 $`2/k^2\le\delta^2`$。故只需考虑 $`\Omega\le2A_*`$ 的情形。置
```math
 c=(\max u+\min u)/2,\quad v=u-c,\qquad
 H_{i+1}-H_i=\sigma_i-1/k,\quad Y_i-Y_{i-1}=H_i,
```
$`H,Y`$ 均取零均值周期解。用均匀随机根 $`i`$ 定义 $`\|H\|_2^2=\mathbb E_i |H_i|^2`$。则
```math
 \|v\|_\infty\le A_*,\qquad \|H\|_2<5 . \qquad (3)
```
确实，将每格的符号质量均匀摊到格弧上。[窗口稿 §3](ring-windows.md)给连续对数势振幅小于 8、均值为零；其共轭函数是 $`-\pi H`$ 的分段线性插值（格的左端取 $`-\pi H_i`$），两者均方相等，见[闭合稿 §1](ring-sharp.md)。插值与左端点的差至多 2，故 $`\|H\|_2\le8/\pi+2`$。

由[密度稿 §2](ring-density.md)，令 $`w_l=2g_l-g_{l-1}-g_{l+1}`$，$`f_1=0`$，$`f_l=\log(l^2/(l^2-1))`$（$`l\ge2`$），有
```math
 u_i-\mathrm{mean}(u)=-\sum_{l=1}^m w_l\Delta_l^2Y_i,
 \qquad w_l\ge f_l,\qquad \sum_{l=1}^m(w_l-f_l)\le1/m .
```
我们还要用
```math
 \sum_{l>r}^m w_l\le1/r,\qquad \sum_{l\le r}l^2w_l\le3r,\qquad
 \sum_{l\ge2} f_l(2+\mathbf1_{l\ {\mathrm{odd}}})=A_* . \qquad (4)
```

## 2. 选出同时控制原函数和远尾的尺度

取 $`k^{2/3}\le L\le k^{3/4}`$ 中所有形如 $`L=2^j`$ 的尺度（$`j`$ 为整数），$`M=L/8,\ r=L/2`$。写三角平均及远尾为
```math
 a_n=\frac{(M-|n|)_+}{M^2},\qquad
 h_i=\sum_n a_n H_{i+n},\qquad
 Z_i=-\sum_{l=r+1}^m w_l\Delta_l^2Y_i .
```
所有这些量都随 $`L`$ 而变。对根 $`i`$ 记
```math
 \mathcal B_L(i)=
 \frac1L\max_{|n|\le L}|Y_{i+n}-Y_i-nh_i|
 +\max_{|n|\le L}|Z_{i+n}-Z_i|.
```
则有平方和估计
```math
 \boxed{\displaystyle\sum_L\|\mathcal B_L\|_2^2<2^{30}.} \qquad (5)
```

**证明。** 将 $`H`$ 按离零频的距离 $`x`$（以整圈为单位，$`0\lt x\le1/2`$）分带，$`\lambda\le x\lt2\lambda`$，其中 $`\lambda`$ 跑过 2 的整数次幂。对单带 $`X`$，把定义中的 $`H`$ 换成 $`X`$，其零均值原函数记为 $`J`$，相应远尾记为 $`Z(X)`$。令 $`\nabla X_i=X_{i+1}-X_i`$。由 Parseval，
```math
 \|\nabla X\|_2\le4\pi\lambda\|X\|_2,\qquad
 \|J\|_2\le\|X\|_2/(4\lambda).
```
下述单带计算归一化 $`\|X\|_2=1`$。

* 若 $`L\lambda\le1`$，第一项至多为 $`X`$ 在 $`[i-L,i+L]`$ 上的总变差，因为每个增量减去的是该窗内的加权平均。它的二范数至多 $`8\pi L\lambda`$。而 $`\nabla Z(X)`$ 对 $`X`$ 的乘子模长由 (4) 满足
  ```math
   4\sum_{l>r}^m w_l\sin^2(\pi l x)
   \le (12\pi^2+8)x .
  ```
  这里在 $`\min(m,\lfloor1/x\rfloor)`$ 截断，短端用二阶矩，若有长端则用尾和。因此第二项的二范数至多 $`4(12\pi^2+8)L\lambda`$，同样只用总变差。
* 若 $`L\lambda\ge1`$，对任意周期列 $`D`$，沿窗口望远镜求和 $`|D|^2`$，再用 Cauchy 不等式，得到
  ```math
   \mathbb E_i\max_{|n|\le L}|D_{i+n}|^2
   \le \|D\|_2^2+4L\|D\|_2\|\nabla D\|_2 .
  ```
  用于 $`J`$ 得右边至多 $`2L/\lambda`$。三角权一阶总变差为 $`2/M`$，故平均 $`X`$ 的二范数至多 $`2\|J\|_2/M\le4/(L\lambda)`$。第一项二范数因此至多 $`7/\sqrt{L\lambda}`$。又 $`\|Z(X)\|_2\le 2/(L\lambda)`$，$`\|\nabla Z(X)\|_2\le8/L`$，因为远尾权和至多 $`2/L`$。代入同一最大值界，第二项二范数至多 $`18/\sqrt{L\lambda}`$。

合起来每带的贡献至多
```math
 2^{10}\min\{L\lambda,(L\lambda)^{-1/2}\}\|X\|_2 .
```
在二进指标上，权 $`\min(2^j,2^{-j/2})`$ 的绝对和小于 5。故先按带求和再取尺度二范数，由卷积不等式及正交性得上界 $`2^{10}\cdot5\|H\|_2`$，平方后即 (5)。

称 $`\mathcal B_L(i)\le2^{-16}\delta^2`$ 的根为好根。可选尺度数至少为 $`(\log_2 k)/16`$。故由 (1) 的条件和 (5)，存在一个 $`L`$ 使
```math
 \mathbb P_i\{i\text{ 不是好根}\}
 \le\frac{2^{66}\delta^{-4}}{\log_2 k}
 \le 2^{-864}\delta^4 . \qquad (6)
```
以下固定这一尺度。不认为 $`Z_i`$ 本身小，也不认为所有尺度都好。

## 3. 好根上的二次共振界

令 $`\widetilde v_i=\sum_n a_n v_{i+n}`$。在好根 $`i`$，若
```math
 h_i-H_i=b+1/2+\alpha,\qquad b\in\mathbb Z,\quad
 \delta\le\alpha\le1/16,\qquad \beta=\alpha+\delta^2/2,
```
则有
```math
 \boxed{\quad A_*-\Omega/2+|\widetilde v_i|\le5\beta^2+5\delta^2 .\quad} \qquad (7)
```

### 3.1. 先减去同一局部平均

在 $`[-L,L]`$ 内令
```math
 V_n=Y_{i+n}-Y_i-nh_i+\frac{n(n+1)}{2k},\qquad
 U_n=-\sum_{l=2}^r f_l\Delta_l^2 V_n\quad(|n|\le M).
```
于是 $`\Delta_1^2V_n=\sigma_{i+n}`$，$`\max|V_n|\le2^{-15}\delta^2 L`$，用到了 $`L/k\le\delta^{12}`$。有
```math
 \max_{|n|\le M}|v_{i+n}-\widetilde v_i-U_n|\le\delta^2 . \qquad (8)
```
确实，在 (4) 的势公式中，短端把 $`Y`$ 换成 $`V`$ 只产生与 $`n`$ 无关的常数，因为二次修正的 $`l`$ 步二阶差分是 $`l^2/k`$。再将短端 $`w_l`$ 换成 $`f_l`$，代价至多 $`4\max|V|/m`$；远端换成 $`Z_i`$，代价至多 $`2^{-16}\delta^2`$。最后减去三角平均，误差至多加倍。被减去的 $`U`$ 的平均满足
```math
 \left|\sum_n a_n U_n\right|
 \le \max|V|\sum_{l=2}^r f_l\|\Delta_l^2 a\|_1
 \le 2^{-15}\delta^2 L\frac{4}{M^2}\frac{4r}{3}
 <\delta^2/128 .
```
这里 $`\|\Delta_1^2 a\|_1=4/M^2`$，$`l`$ 步差分是 $`l^2`$ 个一步差分的平移和，$`l^2f_l\le4/3`$。上述误差合计小于 (8) 所写的界。

### 3.2. 右邻的两个偶数取整

沿用[双纪录方法](ring-sharp.md)，置
```math
 \tau_n=(-1)^{n+b},\qquad W_n=-\tau_n/4,\qquad
 E_n=V_n-W_n+\alpha n+W_0 .
```
$`E_0=0`$，$`E_0-E_{-1}=-b-1/2+\tau_0/2\in2\mathbb Z`$，$`\Delta_1^2E_n=\sigma_{i+n}-\tau_n`$，故全为偶整数。取
```math
 q=\frac{\delta^2}{4L},\qquad \phi(x)=\alpha x+qx^2,
 \qquad p\in\operatorname*{arg\,max}_{|n|\le L}(E_n-\phi(n)).
```
与 0 比较，$`qp^2\le2^{-15}\delta^2 L+1/2\le2^{-14}\delta^2 L`$，故 $`|p|\le L/64`$。在整窗上 $`0\lt\phi'\le\beta\lt1/15`$。左邻至少低 2，右邻不升，$`\Delta_1^2E_p\ge-2`$，因此
```math
 E_{p-1}=E_p-2,\qquad E_{p+1}=E_p,\qquad \tau_p=1 .
```
令 $`j=p+1`$，此处 $`-\Delta_l^2W_j=\mathbf1_{l\ {\mathrm{odd}}}`$。记 $`s=\phi'(p)`$，则 $`\delta/2\lt s\le\beta`$。关键是 $`2\le l\le r`$ 时精确保留两臂的整数上界：
```math
 \Delta_l^2 E_j\le
 2\left\lfloor\frac{s(1+l)+q(1+l)^2}{2}\right\rfloor+
 2\left\lfloor\frac{s(1-l)+q(1-l)^2}{2}\right\rfloor . \qquad (9)
```

取 $`B=\lceil\delta^{-2}\rceil\lt r`$。对 $`2\le l\le B`$，有 $`q(l+1)^2\le\delta^2`$，记 $`e=s+\delta^2\le1.01s`$。于是 (9) 右端至多为
```math
 2\lfloor(sl+e)/2\rfloor+2\lfloor(-sl+e)/2\rfloor.
```
这等于 $`-2`$，除非闭区间 $`[sl-e,sl+e]`$ 内有偶整数 $`2n`$，此时等于 0。**碰到端点也按坏距离计**，不论 $`s`$ 是否有理。因 $`l\ge2`$，只可能 $`n\ge1`$；每个 $`n`$ 给长度至多 $`2.02`$ 的 $`l`$ 区间，至多三个整数，且 $`l\ge1.9n/s`$。故这部分相对理想下界 $`2+\mathbf1_{l\ {\mathrm{odd}}}`$ 的加权损失至多
```math
 \sum_{l\ {\mathrm{bad}}}2f_l
 \le \frac{8s^2}{1.9^2}\sum_{n\ge1}\frac1{n^2}<5s^2 .
```
对 $`B\lt l\le r`$，不再计数。直接去掉 (9) 中的下取整得 $`\Delta_l^2E_j\le 2s+2q(1+l^2)`$，故损失至多 $`3+2ql^2`$；对截掉的 $`l\gt r`$ 也只损失至多 3。合计
```math
 3\sum_{l>B}f_l+2q\sum_{l\le r}l^2f_l
 \le 3/B+8qr/3<4\delta^2 .
```
所以 $`U_j\ge A_*-5\beta^2-4\delta^2`$。

在同一窗上改用 $`V'_n=-V_{-n}, W'_n=-W_{-n}, E'_n=-E_{-n}`$，偶整数和正漂移 $`\alpha`$ 均不变，导数上界仍为 $`\beta`$。重复即有另一个 $`|j'|\le M`$ 使 $`U_{j'}\le-A_*+5\beta^2+4\delta^2`$。将两点分别代入 (8)，用 $`|v|\le\Omega/2`$ 得 (7)。这里对长尾的处理在 (8) 已经完成，两个纪录共享同一个被减去的常数。

## 4. 把相位和局部平均同时送到复平面

令 $`b_i=\sum_n a_n\sigma_{i+n}=1/k+h_{i+1}-h_i`$，将质量 $`b_i`$ 均匀摊到第 $`i`$ 格 $`[i/k,(i+1)/k]`$ 得测度 $`\nu`$，总质量 1。由 (3) 与权的一阶总变差，
```math
 \|b\|_\infty\le1/k+10\sqrt k/M\le\delta^2/100 .
```
设
```math
 B(z)=\int\log(1-ze^{-2\pi\mathrm i t})\,d\nu(t)-c,\qquad
 T(z)=e^{-2\pi\mathrm i H_0} z\exp(-2B(z)).
```
对数在 0 取零。$`T`$ 在开盘内全纯，连续到边界，只有 0 处一个单零点。在格内点 $`z=\exp(2\pi\mathrm i(i+s)/k),\ 0\le s\le1`$，有
```math
 \frac{\arg T(z)}{2\pi}\equiv h_i-H_i+s b_i\pmod1,
 \qquad \big|\log|T(z)|+2\widetilde v_i\big|\le\delta^2/8. \qquad (10)
```
第一式由[相位恒等式](ring-phase.md)，即 $`\Im B=-\pi(h_i+s(h_{i+1}-h_i))`$，再用 $`H_i+i/k\equiv H_0`$。第二式用[窗口稿 §3](ring-windows.md)的核差绝对和：实部与以各格中点为节点的 $`\widetilde v`$ 的线性插值相差至多 $`(1+\log\pi)\|b\|_\infty`$，插值与本格值相差至多 $`2A_*/M`$，再乘 2 即可。因 $`2A_*+\log 2+\delta^2/8\lt4`$，最大值原理给
```math
 |T(z)|<e^4\quad(|z|\le1),\qquad
 |T(z)|>e^{-4}\quad(|z|=1/2). \qquad (11)
```

用对数坐标 $`T(z)=\exp(x+\mathrm i(\pi+y))`$。假设边界点属于好根的格，且
```math
 8\delta<y<3/8 .
```
由 (10)，§3 的 $`\alpha=y/(2\pi)-s b_i`$ 满足 $`\delta\le\alpha\le1/16`$，$`\beta\le y/6`$。因此 (7) 给
```math
 |x|\le 10\beta^2+(10+1/8)\delta^2
 \le \left(\frac{10}{36}+\frac{10+1/8}{64}\right)y^2<y^2/2 . \qquad (12)
```
若还能找到这样的好根使 $`y\lt12\delta`$，则 $`\beta\le2\delta`$，由 (7) 得 $`A_*-\Omega/2\le25\delta^2`$，足够推出 (1)。以下只需证明这样的好根存在。

## 5. 通过窄口的显式质量：两次四分圆

考虑对数平面内的通道
```math
 \mathcal D=\{(x,y): |x|<5,\quad 8\delta<y<3/8,\quad
      y<12\delta\ \text{或}\ |x|>y^2/2\}.
```
由 (12)，好根上的边界像若落入通道，必在所需的 $`y\lt12\delta`$ 内。我们将证均匀边界点满足
```math
 \boxed{\displaystyle
 \mathbb P\{T(z)\in\exp(\mathcal D+\mathrm i\pi)\}
 >2^{-840}\delta^4 .} \qquad (13)
```
与 (6) 比较即证 (1)。此处将 $`(x,y)`$ 视为 $`x+\mathrm i y`$。

令 $`P`$ 为通道右端的调和测度，即右端取 1、其他边界取 0 的有界调和函数，角点不计。指数坐标在通道上单叶；将 $`P`$ 移回像域，在零边值外延为 0，得 $`|w|\lt e^5`$ 内连续、介于 0 和 1 间的次调和函数 $`\Phi(w)`$（零边界点由非负性即得次均值不等式）。只要证明某个 $`y_0`$ 有
```math
 P(-4,y_0)>e^{-580}\delta^4, \qquad (14)
```
便由 (11) 和 Rouché 定理在 $`|z|\lt1/2`$ 内找到 $`T(z)=\exp(-4+\mathrm i(\pi+y_0))`$ 的原像。对 $`\Phi\circ T`$ 作泊松比较，该原像处泊松密度至多为 3，故 (13) 左端至少为 $`P(-4,y_0)/3`$。

**右侧。** 取 $`R_0=1/4`$，在四分圆 $`u,v\gt0,\ u^2+v^2\lt R_0^2`$ 上定义两个弯曲坐标
```math
 F_\pm(u,v)=
 \left(\pm(100\delta^2+u-u^2+v^2),\ 10\delta+v(1-2u)\right).
```
右边是 $`\zeta-\zeta^2`$ 的平移，$`\zeta=u+\mathrm i v`$，左边再作镜像，故保调和性。两侧都在通道内，因为 $`8\delta\lt y\lt3/8`$，且
```math
 |x|>100\delta^2+v^2\ge(10\delta+v)^2/2\ge y^2/2 .
```
在右外弧 $`u+\mathrm i v=R_0e^{\mathrm i\theta},\ \pi/6\le\theta\le\pi/3`$ 上，从 $`F_+`$ 水平走到 $`(4,y)`$ 全程离边界至少 $`1/32`$。确实，起点 $`x\ge3/32`$，$`1/16\le y\le10\delta+1/4`$，在半径 $`1/32`$ 内仍有 $`x\ge1/16\gt y^2/2`$，且上下均不触边。

矩形 $`3\lt X\lt5,\ |Y-y|\lt1/32`$ 在通道中，右边贴住出口。比较调和函数
```math
 \frac{\sinh(16\pi(X-3))}{\sinh(32\pi)}
 \cos(16\pi(Y-y))
```
得 $`P(4,y)\ge1/(2\cosh(16\pi))\gt e^{-52}`$。由圆盘泊松公式，正调和函数满足 $`|\nabla\log P|\le2/\mathrm{dist}(\cdot,\partial\mathcal D)`$。水平走回右外弧的对数损失至多 $`4\cdot64=256`$，所以该段弧上 $`P\ge e^{-308}`$。

**进入窄口。** 将右四分圆用 $`\zeta\mapsto\zeta^2/R_0^2`$ 映为上半单位盘。上半圆中 $`\pi/3\le\theta\le2\pi/3`$ 的边值至少 $`e^{-308}`$，其余边值非负。把此段弧取 1，向下半圆作奇延拓，其余取 0，所得圆盘泊松积分在直径上为零，可乘 $`e^{-308}`$ 作下比较。在点 $`\mathrm i s,\ s=\delta^2/R_0^2`$，上下镜像的泊松核之差是
```math
 \frac{4s(1-s^2)\sin\theta}{(1+s^2)^2-4s^2\sin^2\theta}\ge s
 \qquad(\pi/3\le\theta\le2\pi/3).
```
故 $`P(F_+(\delta/\sqrt2,\delta/\sqrt2))\ge e^{-308}s/6\gt e^{-308}\delta^2`$。

从此点直连左四分圆中半径 $`\delta`$ 的任意弧点的像。两端 $`|x|\lt1.1\delta,\ 10\delta\le y\le11\delta`$，故路长小于 $`3\delta`$，离边界至少 $`\delta`$（整个 $`8\delta\lt y\lt12\delta`$ 的横带都可用）。再用对数梯度界，得到左内弧全段 $`P\gt e^{-314}\delta^2`$。

**离开窄口。** 在左四分圆的原坐标中，用极坐标 $`(\rho,\theta)`$，对 $`\delta\lt\rho\lt R_0`$ 比较调和函数
```math
 e^{-314}\delta^2\cdot
 \delta^2(\rho^{-2}-\rho^2/R_0^4)\sin(2\theta).
```
它在外弧及两侧为零，在内弧不超过刚得的下界。因此在 $`\rho=R_0/2,\ \theta=\pi/4`$ 的像处，$`P\gt e^{-314}\delta^4`$。记这个点的纵坐标为 $`y_0`$。该点 $`|x|\gt1/16,\ 1/16\lt y_0\lt1/8`$，故水平走到 $`(-4,y_0)`$ 仍离边界至少 $`1/32`$：在这条路的半径 $`1/32`$ 内，$`|x|\gt1/32`$ 而 $`y^2/2\lt(5/32)^2/2`$。再损失至多 256，得到 (14)。

这里两个四分圆分别给出 $`\delta^2`$。弯曲是为了贴合 (12) 的**抛物线**，同时不把直角削小；若只保留一次夹逼，就不能照用这两个四分圆。

## 6. 可复算部分与边界

[复核脚本](verify_ring_next_rate.py)用有理数和有理区间检查尺度常数、共振计数、通道净空和传递因子；并在有限带标号奇环上核对三角平均的相位、局部二次修正与两臂向下取偶数的边界情形。运行：

~~~text
python -B verify_ring_next_rate.py
~~~

脚本不枚举 (1) 的巨大环长，也不以有限实验替代平方和或调和测度的证明。本文证明的是最优分数的统一收敛速度，没有断言所有近优词的局部相位都按同一速度收敛。
