# 平方根前沿的刚性：奇数环的正修正是 $`k^{-2/3}`$ 量级

沿用[等距环](ring.md)的奇数 $`k`$ 定重词，$`R=D_A D_B/k^2,\ G_k=\max\log(16R)`$。结合[两面护栏上界](ring-corridor.md)，本文证明
```math
 \boxed{\displaystyle G_k\asymp k^{-2/3}.} \qquad (1)
```
对 $`t\ge8k`$ 的真实圆域，$`t-\frac12\log k+\log4-E_*`$ 也与 $`k^{-2/3}`$ 同阶。这是两侧常数界，**不说** $`k^{2/3}G_k`$ 有极限，也不说某个构造词一定是冠军。

更强地，取[护栏稿 (17)](ring-corridor.md) 的周期解 $`\Delta^2 V=\sigma-1/k`$，记 $`C_V=1+\mathrm{osc}V`$。任何充分大奇环的离散冠军和真圆域冠军（必要时整体取补，使 $`\sum\sigma_i=1`$）都满足
```math
 \boxed{\displaystyle \mathrm{osc}V\asymp k.} \qquad (2)
```
确实，(1) 的下界和 $`\log(16R)\lesssim C_V^{1/3}/k`$ 强迫起伏至少线性；另一向见护栏稿 §8。真圆域用[有限误差界](ring.md)即可，$`1/(100k^2)`$ 的分数损失不影响这两条结论。

本文补的是 (1) 的下界。[倾斜能量](ring-tilt.md)已有一个差 $`(\log k)^{1/3}`$ 的下界。那里先控制累计势，再用这个误差估计前沿的位置。这里仍借助那个粗定位，但**只拿它处理远处**。靠近前沿时，用单步移动的稳定性直接比较每一个正向对的位置。下面固定任意 $`-\log(4/\pi)\lt\lambda\lt0`$，隐含常数均可依赖它。

## 1. 正向对的位置定理

写 $`k=4h+2b+1,\ b\in\{0,1\},\ m=2h+b,\ K=k/2`$。在 $`[-b,b]`$ 取符号 $`(-1)^{j+b}`$，其余关于 0 镜像，在右半圈令
```math
 a_j=2j+b-1,\qquad c_j=a_j+\tfrac12,\qquad
 (\sigma_{a_j},\sigma_{a_j+1})=(s_j,-s_j),\quad s_j=\pm1,\quad 1\le j\le h .
```
取[倾斜能量 (1)](ring-tilt.md) 的任意稳定词，即任意单对翻转或两异号对交换（同步镜像）都不能降能。因候选有限，必有这样的词。把 $`s_j=1`$ 的位置 $`c_j`$ 从左到右列为 $`y_1\lt y_2\lt\cdots`$，有时称为粒子。

记
```math
 \gamma=\frac{\arccos(e^\lambda)}{\pi},\qquad
 x_*=\gamma k,\qquad T=k^{1/3},\qquad L=1+(\log k)^2,\qquad J=\lceil L^{30}\rceil.
```
连续参考密度、半质量和网格为
```math
 \begin{aligned}
 F_*(t)&=\pi^{-1}\arccos\min\{1,e^{-\lambda}\cos(\pi t/k)\}\qquad(0\le t\le K),\\
 H(t)&=\tfrac12\int_0^t F_*(s)\,ds,\qquad
 x_i=(i-\tfrac12)^{2/3},\\
 c_f&=\sqrt{2\tan(\pi\gamma)/\pi},\qquad c=(3/c_f)^{2/3}.
 \end{aligned}
```
每个粒子对应质量 2。本文证明，充分大的 $`k`$ 有至少 $`J`$ 个粒子，并且
```math
 \boxed{\displaystyle \max_{1\le i\le J}
       \left|\frac{y_i-x_*}{cT}-x_i\right|=O(1).} \qquad (3)
```
这里 $`J`$ 的幂次只为留出足够的远尾，不是一个实用的有限尺寸阈值。判定阶数其实无需追踪这么多粒子的位置；长窗口用于反证中隔离外面的误差。

### 1.1. 从累计势取一个粗定位

记 $`n(t)=\#\{i:y_i\le t\}`$。由[倾斜稿 §§4–5](ring-tilt.md)，
```math
 \sup_{0\le t\le K}|n(t)-H(t)|\lesssim L,\qquad
 y_1\ge x_*-O\big(T(\log k)^{2/3}\big). \qquad (4)
```
补充第一式从光滑测试到计数的细节：在长 $`k`$ 的圆上，把 $`[0,t]`$ 的指示函数与一个固定的光滑单位质量核卷积，支撑只向外多 1 格，得 $`\psi`$。端点平滑仅改变 $`O(1)`$ 质量。其 $`l`$ 步二阶差分的积分绝对值为 $`O(\min(l^2,l,k))`$：依次用二阶导数、总变差及一范数。由倾斜稿 (8) 的差分积分，有 $`\||\partial|\psi\|_1=O(\log k)`$。该稿 (7) 给连续势差的无穷范数也是 $`O(\log k)`$，便得 (4)，其中 $`F`$ 的半积分与实际计数至多相差端点常数。第二式是该稿排除前沿左侧过远正对的结论。

因为 $`H(K)\asymp k`$，故 $`y_J`$ 存在。设 $`Z(s)`$ 是 $`H`$ 在 $`[x_*,K]`$ 上的逆。由 $`F_*(t)\asymp\sqrt{(t-x_*)/k}`$（$`t\ge x_*`$），
```math
 Z(s)-x_*\asymp T s^{2/3},\qquad Z'(s)\lesssim T s^{-1/3}.
```
在 $`0\le u=o(k)`$ 上有
```math
 F_*(x_*+u)=c_f\sqrt{u/k}\,(1+O(u/k)),\qquad
 Z(s)=x_*+cT s^{2/3}+O(s^{4/3}/T)\quad(0\le s\le J).
```
第一式括号内是 $`u/k`$ 的光滑函数，在 0 取值 1，由 $`\cos`$ 展开、再将 $`\arccos(1-z)`$ 除以 $`\sqrt{2z}`$ 即知。由 (4) 及上述两式可得
```math
 z_i=x_*+cT x_i,\qquad u_i=\frac{y_i-z_i}{cT},\qquad
 |u_i|\lesssim L i^{-1/3}\quad (i\le J). \qquad (5)
```
这里 $`u_i`$ 指位移，不是势。确实，$`i`$ 大于充分大常数乘 $`L`$ 时，把计数误差乘以 $`Z'`$ 的相应上界；对更小的 $`i`$，用 (4) 两式把 $`|y_i-x_*|`$ 估为 $`O(TL^{2/3})`$。$`Z(i-1/2)`$ 与 $`z_i`$ 的差甚至一致为 $`o(1)`$。

## 2. 一个带符号的离散比较核

本节只用无限网格 $`x_j=(j-1/2)^{2/3}`$。取 $`X\ge1`$ 和权
```math
 \phi(x)=(X+x)^{-1/4},\qquad \phi_i=\phi(x_i).
```
下面是两个关键估计，常数与 $`i,X`$ 无关。对充分大的 $`X`$，
```math
 \boxed{\displaystyle
 \sum_{j\ne i}\frac{\phi_j/\phi_i-1}{(x_j-x_i)^2}
 \le-\frac{c_0}{\sqrt{X+x_i}},\qquad c_0>0 .} \qquad (6)
```
此外
```math
 \sum_{j\ne i}\frac{(\phi_j/\phi_i-1)^2}{|x_j-x_i|^3}
 \lesssim\frac{\log(2+X+x_i)}{(X+x_i)^{3/2}}. \qquad (7)
```
(6) 提供指向参考位置的力，(7) 让我们能在实际的、并不相等的间距上使用它。

### 2.1. 中点公式与主值

若 $`J'\ge2i`$ 是整数，则
```math
 \left|\sum_{\substack{1\le j\le J'\\j\ne i}}\frac1{x_i-x_j}
 -\mathrm{pv}\int_0^{J'}\frac{ds}{x_i-s^{2/3}}\right|\lesssim 1/x_i. \qquad (8)
```
令 $`v=i-1/2,\ x=x_i,\ t=(s/v)^{1/3}`$。有恒等式
```math
 \frac1{x-s^{2/3}}-\frac{3\sqrt x}{2(v-s)}
 =-\frac{2t+1}{2x(t+1)(t^2+t+1)}.
```
右端连续、总变差 $`O(1/x)`$。所以中点求积误差连同漏掉的第 $`i`$ 格中点值为 $`O(1/x)`$。简单极点项的离散和与积分在去掉 $`3\sqrt x/2`$ 后分别为
```math
 H_{i-1}^{\mathrm{harm}}-H_{J'-i}^{\mathrm{harm}},\qquad
 \log\frac{i-1/2}{J'-i+1/2},
```
其中 $`H_n^{\mathrm{harm}}=\sum_{j=1}^n 1/j`$。二者差为 $`O(1/i)`$，可逐格比较 $`1/t`$ 与中点值，或用调和数减对数的余项。乘回即得 (8)。

### 2.2. 正叠加给出严格符号

令 $`x=x_i,\ a\gt0`$。由 (8) 和单调函数 $`1/(a+s^{2/3})`$ 的中点误差，
```math
 \begin{aligned}
 &\sum_{j\ne i}\left(\frac1{x_j-x}-\frac1{x_j+a}\right)\\
 &=\frac32\mathrm{pv}\int_0^\infty\sqrt y
       \left(\frac1{y-x}-\frac1{y+a}\right)dy+O(1/x+1/a)\\
 &=\tfrac{3\pi}{2}\sqrt a+O(1/x+1/a).
 \end{aligned} \qquad (9)
```
两项先在同一 $`J'`$ 截断，再令 $`J'\to\infty`$；$`y=s^{2/3}`$ 在极点附近光滑且导数非零，变换主值不产生额外常数。最后令 $`y=t^2`$，余下 $`2x/(t^2-x)`$ 的主值为零，$`2a/(t^2+a)`$ 的积分为 $`\pi\sqrt a`$。特别是 $`a\ge X`$、$`X`$ 充分大时，(9) 的和一致不小于常数乘 $`\sqrt a`$。

对函数 $`f_a(x)=1/(a+x)`$，有
```math
 \sum_{j\ne i}\frac{f_a(x_j)-f_a(x)}{(x_j-x)^2}
 =-\frac1{(a+x)^2}
 \sum_{j\ne i}\left(\frac1{x_j-x}-\frac1{x_j+a}\right).
```
又 $`\phi(x)`$ 是 $`f_a(x)`$ 按 $`(a-X)^{-1/4}\,da`$ 在 $`a\gt X`$ 上的积分乘一个正常数，直接换元可见。逐项积分合法，因为每一项差的符号固定，而所得绝对值和收敛（远端按 $`j^{-4/3}`$）。利用 (9) 的一致正号，只保留 $`X+x\le a\le2(X+x)`$，负的模至少为常数乘
```math
 \int_{X+x}^{2(X+x)}\frac{\sqrt a\,(a-X)^{-1/4}}{(a+x)^2}\,da
 \ \gtrsim\ (X+x)^{-3/4}.
```
除以 $`\phi_i`$ 即为 (6)。

### 2.3. 二次余项

写 $`Y=X+x`$。由四次方差分解，
```math
 \frac{|\phi(y)/\phi(x)-1|}{|y-x|}
 \le \frac1Y\left(\frac{Y}{X+y}\right)^{1/4}\le\frac1X\quad (y\ge0,\ y\ne x). \qquad (10)
```
故 (7) 中 $`x_j\le2Y`$ 的部分至多为
```math
 Y^{-3/2}
 \sum_{\substack{j\ne i\\x_j\le2Y}}\frac1{(X+x_j)^{1/2}|x_j-x|}.
```
余和为 $`O(\log(2+Y))`$。在 $`x/2\le x_j\le2x`$，由 $`|x_j-x|\gtrsim |j-i|/\sqrt x`$ 得调和和；在 $`x_j\lt x/2`$，用 $`x^{-1}\sum_{j\le i}j^{-1/3}=O(1)`$；在 $`2x\lt x_j\le2Y`$ 则逐项为 $`O(1/j)`$。最后 $`x_j\gt2Y`$ 时直接用 $`|\phi_j/\phi_i-1|\le1`$，其余尾为 $`O(Y^{-3/2})`$。这证明了 (7)。

## 3. 假想有一个越过护栏的粒子

若 (3) 不成立，取一列环使（本节 $`A`$ 记最大位移，而不是势的预算）
```math
 A=\max_{j\le J}|u_j|\to\infty,\qquad X=A^{3/2}.
```
取 $`i`$ 在前 $`J`$ 个粒子中最大化 $`|u_i|/\phi_i`$，记 $`\epsilon=\mathrm{sgn}u_i`$。由 (5)，
```math
 A\lesssim L,\qquad
 |u_i|\ge A\left(\frac{X}{X+x_i}\right)^{1/4}
 \gtrsim A i^{-1/6},\qquad
 i\lesssim L^6,\quad x_i\lesssim L^4 . \qquad (11)
```
这就把真正的接触点隔在了长窗口内部。对 $`l\le J`$ 定义比较位置
```math
 \widehat y_l=x_*+cT(x_l+u_i\phi_l/\phi_i).
```
有 $`\widehat y_i=y_i`$，且 $`\epsilon y_l\le\epsilon\widehat y_l`$。由 (10)，
```math
 \frac{\widehat y_l-y_i}{cT(x_l-x_i)}=1+O(A/X)
 \qquad(l\ne i). \qquad (12)
```
故所有比较位置与 $`y_i`$ 的距离至少为常数乘 $`T J^{-1/3}`$，趋于无穷（不含自身）。若 $`\epsilon=1`$，则 $`y_i`$ 左边的紧邻配对格一定是负向的：上一粒子若存在，它的位置不超过 $`\widehat y_{i-1}`$。若 $`\epsilon=-1`$，则右边的紧邻配对格一定是负向的，同理。$`y_i=x_*+o(k)`$，离两端都有正比例距离，所以这些配对格都存在。

### 3.1. 从一次相邻交换读出不带自身的力

设 $`G(t)=\log|2\sin(\pi t/k)|`$，在非零格距等于离散核 $`g_t`$，后者另有 $`g_0=\log\sin(\pi/k)`$。置
```math
 P_\epsilon(t)=\epsilon\,[G(t)-G(t-2\epsilon)].
```
记 $`U=g*\sigma-\bar u`$，$`\bar u=k^{-1}\log(k\sin(\pi/k))`$。若 $`y_i=c_j`$，令 $`v_i`$ 为把第 $`j`$ 对和镜像暂改回负向时，$`U`$ 在两格 $`p,p+1`$ 上的均值，其中 $`p=a_j-\epsilon`$。有
```math
 \begin{aligned}
 v_i&=G(y_i-K-\epsilon)-\bar u+
 \sum_{l\ne i}\big[P_\epsilon(y_i-y_l)-P_\epsilon(y_i+y_l)\big],\\
 \epsilon(v_i-\lambda)&\ge-O(1/k).
 \end{aligned} \qquad (13)
```
求和遍及全部其余粒子。这里不会在 $`G`$ 中取到奇点：沿移动方向的紧邻格刚已证为空，另一方向即使紧挨着也不碍事。

核对两式：全负基准的两格均值是 $`g_{p-m}-\bar u`$。加一个正对和它的镜像，按[倾斜稿 §3](ring-tilt.md) 的格势增量相邻两格取半和，直接项就是 $`P_\epsilon(y_i-y_l)`$，镜像项是 $`-P_\epsilon(y_i+y_l)`$。加回自身时，直接项须用 $`g`$，为
```math
 \epsilon(g_0-g_2)=-\epsilon(2\log2-w_1),\qquad
 w_j=2g_j-g_{j-1}-g_{j+1},
```
镜像项 $`O(1/k)`$。由[倾斜稿 (4)](ring-tilt.md) 的第一条，在 $`\epsilon=1`$ 的左侧转折，原两格均值至少 $`\lambda-(2\log2-w_1)`$；在 $`\epsilon=-1`$ 的右侧转折，则至多 $`\lambda+2\log2-w_1`$。移去自身正好得到第二式。只用一次允许的移动，而非假定两侧都空。

### 3.2. 连续力用参考位置，离散力碰到护栏

由[倾斜稿 §4](ring-tilt.md) 中 $`Z_*'=0`$，在前沿右侧的 $`z_i`$ 有
```math
 \lambda=G(z_i-K)+
 \mathrm{pv}\int_0^K [G'(z_i-t)-G'(z_i+t)]F_*(t)\,dt . \qquad (14)
```
**这里代的是 $`z_i`$ 而不是 $`y_i`$**，所以不需要事先证明第一个粒子已在连续前沿右边。

在 (13) 中，对 $`l\le J,\ l\ne i`$ 的直接项，可用 $`\widehat y_l`$ 代替 $`y_l`$，使 $`\epsilon v_i`$ 只增不减。因为 $`P_\epsilon`$ 在有关区间中严格递减：它是 $`G'`$ 在长度 2 区间上的积分，而 $`G''\lt0`$。由 §3，原位置与比较位置在 $`y_i`$ 同侧，且移向的一侧留足两格，整个替换过程不穿奇点。镜像项和窗口外的直接项不作这种替换。

将 (13) 减去 (14)，乘 $`cT/2`$ 并利用单侧不等式，得到
```math
 \boxed{\displaystyle
 \epsilon\left[
 \sum_{\substack{l\le J\\l\ne i}}
 \frac1{x_i-x_l+u_i(1-\phi_l/\phi_i)}
 -\mathrm{pv}\int_0^J\frac{ds}{x_i-s^{2/3}}\right]
 \ge -O(L^{-9}).} \qquad (15)
```

以下把误差列清楚。凡固定幂次 $`L^C/T`$，都比 $`L^{-9}`$ 小。文中的误差在比较前按格势计，比较后别忘乘 $`cT/2`$。

* **基准与全部镜像。** $`y_i,z_i`$ 离两端至少常数乘 $`k`$；$`y_i+t`$ 对 $`0\le t\le K`$ 离 $`k\mathbb Z`$ 也如此。将 $`y_i`$ 换成 $`z_i`$，以及将长度 2 差商换成导数的两倍，基准与镜像的总误差至多 $`O((1+AT)/k)`$，用到二阶导数 $`O(k^{-2})`$。省略自身镜像只付 $`O(1/k)`$。由 (4) 分部积分，$`2\sum_l G'(z_i+y_l)`$ 与相应密度积分相差 $`O(L/k)`$，因为被积核的上界与总变差都是 $`O(1/k)`$。
* **窗口外的直接项。** 离散尾为 $`l\gt J`$，连续尾为 $`t\gt Z(J)`$。两者与 $`z_i,y_i`$ 的距离都至少为常数乘 $`T J^{2/3}`$，而第 $`l`$ 个尾粒子的距离至少为常数乘 $`T l^{2/3}`$，由 (4)、(11) 得到。将差商换成 $`2G'(z_i-y_l)`$ 共付
  ```math
   O\left(\frac{1+AT}{T^2}\sum_{l>J} l^{-4/3}\right)
   =O\left(\frac{1+AT}{T^2 J^{1/3}}\right).
  ```
  两尾的累计计数之差仍为 $`O(L)`$，因为从 $`n,H`$ 同时扣掉 $`J`$ 再取正部即可。故换成密度积分再付 $`O(L/(TJ^{2/3}))`$，同样用核的上界和总变差。乘 $`T`$ 后这两项均为 $`O(L^{-9})`$。不必使离散与连续的总粒子数完全相等。
* **窗口内的直接项。** 代入比较位置后，(12) 给距离下界，且最大距离为 $`O(T L^C)`$。故 $`P_\epsilon(t)=2/t+O(t^{-2}+|t|/k^2)`$ 逐项代入，即得 (15) 中的和，缩放后总误差为 $`O(L^C/T)`$。
* **窗口内的连续项。** 置 $`t=x_*+cT v`$，上端为 $`v_J=J^{2/3}+O(J^{4/3}/T^2)`$。有
  ```math
   cT F_*(x_*+cT v)=3\sqrt v\,(1+O(v/T^2)).
  ```
  余项（包括 $`\sqrt v`$ 因子）对 $`v`$ 的导数为 $`O(\sqrt v/T^2)`$。用 $`G'(w)=1/w+O(|w|/k^2)`$，乘 $`cT/2`$ 后主项为
  ```math
   \tfrac32\mathrm{pv}\int_0^{J^{2/3}}\frac{\sqrt v}{x_i-v}\,dv
   =\mathrm{pv}\int_0^J\frac{ds}{x_i-s^{2/3}}.
  ```
  换上端远离奇点；密度余项先减去它在 $`x_i`$ 的值，用导数界处理差，常数项只乘一个对数。因 $`x_i\gtrsim1`$ 且 $`x_i\ll J^{2/3}`$（二者比趋零），全部缩放误差为 $`O(L^C/T^2)`$。

## 4. 恢复力压过位移误差

写 $`Y=X+x_i`$。由 (12)，(15) 左端可按分母的一阶变化展开。常数项由 (8) 为 $`O(1/x_i)`$；一次项为
```math
 |u_i|\sum_{\substack{l\le J\\l\ne i}}
       \frac{\phi_l/\phi_i-1}{(x_l-x_i)^2}
 \le -\frac{c_0 |u_i|}{\sqrt Y}+O(A J^{-1/3}).
```
这里用了 (6)，截尾只用 $`x_i\ll J^{2/3}`$ 及 $`\sum_{l\gt J}l^{-4/3}\lesssim J^{-1/3}`$。由 (7)，全部二次余项的模至多为
```math
 C |u_i|^2\frac{\log(2+Y)}{Y^{3/2}}
 =o\left(\frac{|u_i|}{\sqrt Y}\right)
```
因为 $`A\log(2+X)/X\to0`$。常数项也可忽略，由 (11)，
```math
 \frac{\sqrt Y}{|u_i|x_i}
 \le \frac{(X+x_i)^{3/4}}{A X^{1/4}x_i}
 \lesssim \sqrt X/A=A^{-1/4}.
```
最后 $`A J^{-1/3}=O(L^{-9})=o(1/x_i)`$。这使 (15) 左端严格低于其允许的下界，矛盾。故 (3) 成立。

## 5. 从位置还原所有转折的余量

最后把 (3) 送回[倾斜稿 (4)](ring-tilt.md)。记 $`p_j=2j+b`$，在任一内部转折 $`s_j=-s_{j+1}`$ 上，须估计
```math
 T_j=\min_{\nu=\pm1}
 \sum_{\substack{l\ne j,j+1\\s_l=\nu}}
 \left(w_{p_j-a_l}-w_{p_j+a_l+1}\right).
```
已知各项非负。下面证明每个转折都有 $`T_j\gtrsim T^{-2}`$。

* **靠前沿的半段。** 设 $`c_j\le(x_*+K)/2`$。两对中恰有一个正向，记其粒子编号为 $`n`$，则 $`c_j\ge x_*-O(T)`$。若 $`n\lt J`$，由 (3) 及 $`x_{n+1}-x_n=O(1)`$，再往右 $`O(T)`$ 格必有下一粒子。若 $`n\ge J`$，当前位置在前沿右侧至少常数乘 $`T J^{2/3}`$，由 (4) 和 $`F_*`$ 的平方根下界，往右长 $`T`$ 的区间内理想半质量至少为常数乘 $`J^{1/3}`$，足以压过 $`O(L)`$ 的计数误差和端点。总之，在 $`j+1`$ 之后的 $`O(T)`$ 格中有正向对。同一范围放大一个固定常数也必有负向对，因为 $`F_*\le1/2`$，计数误差 $`O(L)=o(T)`$。每个选到的对满足 $`3\le a_l-p_j\lesssim T`$，镜像距离却与 $`k`$ 同阶，故各自贡献至少为常数乘 $`T^{-2}`$。
* **靠对顶点的半段。** 设 $`c_j\gt(x_*+K)/2`$。向左取距离在 $`[B L,2B L]`$ 的窗口，固定 $`B`$ 充分大。这里 $`F_*`$ 与 0、1 均有固定距离，由 (4) 两种对都存在。令 $`n=p_j-a_l\asymp L`$。第二个权重的循环距离至少为 $`n+1`$，因为 $`p_j\le m-2`$ 且 $`a_l\gt0`$。由权重从距离 2 起递减，单项至少
  ```math
   w_n-w_{n+1}\gtrsim L^{-3}\gg T^{-2},
  ```
  其中用 $`w_n=\log(n^2/(n^2-1))+O(k^{-2})`$ 和 $`L`$ 是对数幂。

由倾斜稿 §2 的内部转折和两个端点估计（端点有固定余量），
```math
 \|U-\lambda\|_\infty\le\log(16/\pi)-c_\lambda T^{-2}.
```
代回 $`\log(16R)=\log(16/\pi)-\tfrac12\mathrm{osc}U+\log((\pi/k)/\sin(\pi/k))`$，得到每个上述稳定词均满足 $`\log(16R)\gtrsim_\lambda k^{-2/3}`$。结合[统一上界](ring-corridor.md)，即得 (1) 和 (2)。

## 6. 范围与复算

本页只需要一个固定的负偏置。没有在 $`\lambda\to0`$ 时一致控制常数，没有证明最优偏置收敛，也没有用一个固定偏置覆盖所有精确冠军。位置结论 (3) 针对稳定镜像词，不是精确冠军都有这种表示的断言。

[复核脚本](verify_ring_rigid_front.py)用有理数及有理区间检查中点公式、正叠加的核恒等式、相邻移动的不等号和删去自身后的两侧力公式。运行：

~~~text
python -B verify_ring_rigid_front.py
~~~

有限复核不枚举 $`J`$ 随 $`k`$ 增大的渐近区间，也不替代 (6)、(15) 的一致误差证明。
