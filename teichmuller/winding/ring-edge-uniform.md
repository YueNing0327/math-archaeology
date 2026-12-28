# 一把尺子量全列：从第一点到任意远处的绝对误差

[无限刻度族](ring-edge-family.md) · [双尺度场](ring-edge-double.md) · [稀疏端的欧拉常数](ring-edge-euler.md) · [间隙的逐项展开](ring-edge-zeta.md)

先取无限前沿，再令相邻额外权重 $`\eta\to\infty`$。本页所有对编号的一致估计，都包括编号与权重任意快慢地同时增长。记
```math
 \begin{gathered}
 x_i=\eta^{-2/3}U_i(\eta),\quad A=-x_1,\quad a=A^{3/2},\quad c=2-1/\eta,\\
 u_c(z)=\mathrm{Ai}(e^{-\mathrm i\pi/3}z/c^{2/3}),\quad
 F=-c\,u_c'/u_c,\quad \rho_c(x)=-\Im F(x)/\pi,\quad
 M_c(x)=\int_{-\infty}^x\rho_c(t)\,dt,\\
 Q_i=\exp(\mathcal H_{i-1}-\gamma_{\mathrm{E}}),\qquad
 \mathcal H_j=\sum_{l=1}^j\frac1l,\qquad Z_2(i)=\sum_{j=i}^\infty\frac1{j^2}.
 \end{gathered}
```
这里 $`Q_1=e^{-\gamma_{\mathrm{E}}}`$，而 $`Q_i=i-1/2+O(1/i)`$。问的是**连续预测点数减去这一刻度的绝对值**，不是除以 $`i`$ 后的相对误差。

**结论。** 对整条无限列，有
```math
 \boxed{\displaystyle
 \sup_{i\ge1}|\eta M_c(x_i)-Q_i|
 =\frac1{4A^{3/2}}+O\!\left(A^{-3}\right)\sim\frac1{6\log\eta}.} \qquad (1)
```
这是一致趋零，但不能改善为 $`o(1/\log\eta)`$。更精细地，令 $`v_+=\max(v,0)`$，
```math
 \Phi(v)=\frac2\pi\int_{v_+}^{\infty}\frac{dt}{\sqrt t(1+t)^2}.
```
当 $`v\le0`$ 时它恒为 1，过零后衰减到 0。下式的误差常数与 $`i`$ 无关：
```math
 \boxed{\begin{aligned}
 \eta M_c(x_i)={}&Q_i-\frac{Q_i Z_2(i)}{4a}\,\Phi(x_i/A)\\
 &+\frac{\rho_c(x_i)-\sqrt{(x_i)_+}/\pi}{A^2}
   +O\!\left(A^{-3}\right).
 \end{aligned}} \qquad (2)
```
在负半轴，第一项修正的地点依赖只剩离散因子 $`Q_i Z_2(i)`$。在正半轴，修正还会随 $`x_i/A`$ 改变。证明不需要先固定一个包含所有点的窗口，也没有把固定权重时的远处相位直接外推到大权重。

## 1. 先收掉最稀疏的一段

写 $`d_j=x_{j+1}-x_j,\ b_j=1/d_j,\ b_0=0`$。由[欧拉稿 (1)](ring-edge-euler.md)，$`a\sim(3/2)\log\eta`$。对 $`i\le\eta^{1/20}`$，由[逐项展开 (9) 及其后的对齐说明](ring-edge-zeta.md)，
```math
 \log\frac{\eta M_c(x_i)}{Q_i}
 =-\frac{Z_2(i)}{4a}+O\!\left(\frac1{i a^2}\right).
```
确实，取 $`m=\lfloor\eta^{1/10}\rfloor`$，从 $`j=i`$ 加到 $`m`$，除首项以外的和至多为常数乘 $`a^{-2}\sum_{j\ge i} j^{-2}`$。尾部对齐的 $`O(\log\eta/m)`$ 及补足首项至无穷的误差都能吸收。因 $`Q_i\asymp i`$，取指数还原为**绝对**误差 $`O(a^{-2})`$。这些点都有 $`-x_i\asymp A`$，且 $`\rho_c(x_i)`$ 指数小，故 (2) 成立。

以下只考察 $`i\ge\eta^{1/20}`$。有两个反复使用的间隔估计，记
```math
 x=x_i,\qquad L=A+x,\qquad J=\lfloor\eta^{1/40}\rfloor .
```
在 $`j\le\eta^{1/10}`$ 内，[欧拉稿 (10)](ring-edge-euler.md)及 $`-x_j\asymp A`$ 给 $`d_j\asymp1/(j\sqrt A)`$。从 $`J+1`$ 加到 $`\lceil\eta^{1/20}\rceil-1`$，得到
```math
 x-x_{J+1}\gtrsim\frac{\log\eta}{\sqrt A}\asymp A,
 \qquad L\gtrsim A,\qquad \sum_{j\le J}d_j^2\lesssim A^{-1}. \qquad (3)
```

## 2. 要平滑的是两种点数的差

令 $`N(t)=\#\{j:x_j\le t\}`$，$`E(t)=N(t)-\eta M_c(t)`$，并记
```math
 H(z)=\eta^{-1/3}L_{\mathrm{abs}}(\eta^{2/3}z),\qquad
 B_x(t)=\eta(H-F)(x+\mathrm i t),
```
其中 $`L_{\mathrm{abs}}`$ 是[绝对刻度的对数导数](ring-edge-motion.md)，不同于 (3) 的距离 $`L`$。以下用[双尺度稿 §§1–4](ring-edge-double.md)的场比较及窗口界：
```math
 \begin{aligned}
 |B_x(t)|&\lesssim 1/t,\quad t>0,\\
 \#\{j:|x_j-x|\le v\}&\lesssim 1+\eta v\sqrt{1+|x|+v},\quad v>0 .
 \end{aligned} \qquad (4)
```
在闭上半平面取 $`S(z)=\sqrt{-z}`$ 的负虚部支。由同稿 §2 的旋转 Airy 渐近和紧集上的非零性，
```math
 \begin{gathered}
 |F(z)|\asymp \sqrt{1+|z|},\qquad |F'(z)|\lesssim(1+|z|)^{-1/2},\\
 F(z)=S(z)+\frac c{4z}+O(|z|^{-5/2}),\qquad
 F'(z)-S'(z)=O(|z|^{-2})\quad(|z|\ge1).
 \end{gathered} \qquad (5)
```
下文隐常数在 $`1\le c\le2`$ 一致。记
```math
 K_h(t)=\frac{6h^3}{\pi(t^2+h^2)(t^2+4h^2)},\qquad
 V_h(t)=\int_{-\infty}^t K_h(u)\,du .
```
要用的是一个**无连续侧平滑余项**的等式：
```math
 (K_h*E)(x)=\frac1\pi\Re\left(
 2\int_h^\infty B_x(t)\,dt-\int_{2h}^\infty B_x(t)\,dt\right). \qquad (6)
```
其中 $`(K_h*N)(x)=\sum_j V_h(x-x_j)`$。若先单独把连续计数换成未平滑值，产生的 $`O(\eta h^2)`$ 足以淹没稀疏区域的修正。

为证 (6)，$`-\Im F(x+\mathrm i y)`$ 恰是实边值 $`\pi\rho_c`$ 的 Poisson 延拓。确实，延拓积分收敛，且由 $`\rho_c(t)\lesssim\sqrt{1+|t|}`$ 可知它至多平方根增长。与原调和函数之差在实轴为零，奇反射成全平面次线性增长的调和函数，故为零。另有 $`-\eta\Im H(x+\mathrm i y)=\sum_j y/((x-x_j)^2+y^2)`$。于是 (6) 两边对 $`x`$ 的导数相同：右侧用解析性，$`\partial_x\int_h^\infty B_x(t)\,dt=\mathrm i B_x(h)`$；左侧用 $`K_h=(2P_h-P_{2h})/\pi`$，其中 $`P_h(t)=h/(t^2+h^2)`$。求导可先在有界位置区间作，远端用双尺度稿 (4) 及柯西估计。对每个固定 $`\eta,h`$，两边在 $`x\to-\infty`$ 都为零：左侧用三次尾及固定权重的点数增长，右侧用双尺度稿 §4 左竖段的 $`H-F=O_\eta(|x|^{-5/2})`$（到高度 $`2|x|`$）及其上方 $`B_x(t)=O(t^{-5/2})`$。故常数为零。

还需要整个实轴的粗界
```math
 \|E\|_\infty\lesssim\log\eta. \qquad (7)
```
在 $`[-A,0]`$ 上直接用双尺度稿 (6)；左侧更远处 $`N=0`$ 且 $`\eta M_c(-A)=O(1)`$。在 $`x\ge0`$ 写 $`s=\sqrt{1+|x|}`$，取 $`h_0=1/(\eta s)`$。由 (5) 及严格负虚部，$`-\Im F(x+\mathrm i t)\gtrsim s`$。双尺度稿 §3 向下积分公式的核因而至多为 $`e^{-c_0 s(u-t)}`$（$`u\ge t`$，$`c_0\gt0`$），源项至多 $`C/u^2`$，故
```math
 |B_x(t)|\lesssim\min(1/t,1/(s t^2)).
```
从 $`h_0`$ 积到无穷，在 $`1/s`$ 处分开，得 $`O(1+\log\eta)`$，**不含 $`\log s`$**。由 (4) 和三次尾按 $`h_0`$ 的倍长区间求和，$`|(K_{h_0}*N)(x)-N(x)|\lesssim 1+\eta h_0 s+\eta h_0^{3/2}=O(1)`$。连续侧因 $`\rho_c'`$ 一致有界、核偶且二阶矩为 $`O(h_0^2)`$，代价 $`O(\eta h_0^2)`$。代回 (6) 得 (7)。

## 3. 用局部间距选择高度，撤掉平滑

对任一粒子位置 $`x=x_i`$ 重新记 $`s=\sqrt{1+|x|}`$。我们有
```math
 b_i\asymp\eta\rho_c(x)\asymp s\min(i,\eta),\qquad
 0\le b_i-b_{i-1}\lesssim s . \qquad (8)
```
证明如下。选充分大的固定 $`M`$。若 $`x\le-M`$，双尺度稿 (6) 在 $`-M`$ 处保证 $`\log(\eta/i)`$ 足够大，可用[欧拉稿 (2)、(6)、(9)、(10)](ring-edge-euler.md)：$`\eta M_c(x)\asymp i,\ \rho_c(x)/M_c(x)\asymp s,\ b_i\asymp i s`$，且增量为 $`O(s)`$。

若 $`x\ge-M`$，则 $`i\gtrsim\eta`$，且 $`\rho_c(x)\asymp s`$。由[间距递减](ring-edge-motion.md)，向右长 1 的点数至少为 $`\lfloor b_i\rfloor`$，故 (4) 给 $`b_i\lesssim\eta s`$。为证反向界，对任意实位置 $`X\ge-M`$，令 $`s_X=\sqrt{1+|X|},\ y=C_1/(\eta s_X)`$。由 (4)、(5) 和实轴严格符号，固定 $`C_1`$ 足够大时，$`-\Im H(X+\mathrm i y)\gtrsim s_X`$。然而距离超过 $`D y`$ 的点对该虚部绝对值的贡献至多为
```math
 C\left(\frac1{\eta D^2y}+\frac{s_X}D+\sqrt{y/D}\right),
```
只需将 (4) 用于半径 $`2^l D y`$ 的窗口后对 $`y/(\eta |X-x_j|^2)`$ 分壳求和。故取固定大 $`D`$，在 $`D y`$ 内必遇到粒子。将 $`X`$ 取在 $`x_i`$ 右方 $`3DC_1/(\eta s)`$ 处，$`s_X/s\to1`$ 一致，得到 $`d_i\lesssim1/(\eta s)`$。最后用欧拉稿 (8) 的有限部比较，在高度 $`d_i`$，
```math
 |b_i-b_{i-1}-\Re H(x_i+\mathrm i d_i)|\le-\Im H(x_i+\mathrm i d_i).
```
右边和实部的模由 (4)、(5) 都至多为 $`O(s+b_i/\eta)=O(s)`$。这就证明了 (8)。

现在只看 $`i\ge\eta^{1/20}`$，取
```math
 b=b_i,\quad m=b/s\asymp\min(i,\eta),\quad
 R=\eta^{1/80},\qquad h=R/b .
```
在 $`x`$ 两侧距离 $`O(1/s)`$ 内，$`\rho_c`$ 与中心可比，因为 $`|(\log\rho_c)'|=|2\Re F/c|\lesssim s`$。由 (8)，这段内各个 $`b_j\asymp b`$，增量为 $`O(s)`$。固定小 $`\epsilon\gt0`$，对 $`1\le k\le\epsilon m`$ 有
```math
 \pm(x_{i\pm k}-x)=k/b+O(s k^2/b^2)\asymp k/b. \qquad (9)
```
具体地，向左的第一步用 $`b_{i-1}\ge b_i-Cs`$，每步仍在窗口内就能同样递推；向右亦然。令 $`\epsilon`$ 足够小，累计步长小于 $`1/(2s)`$，且左侧编号足够。将倒数之差逐步相加即得 (9)。

以硬计数在粒子上取半值。式 (9) 中左右每对的平滑和偏离 1 至多
```math
 C\,\frac{h^3}{(h+k/b)^4}\frac{s k^2}{b^2}.
```
按 $`k=R`$ 分开求和，总共 $`O(R^2/m)`$。在距离 $`1/s`$ 以内，余下的未配对点至多 $`O(m)`$ 个，距中心至少常数乘 $`1/s`$，每个贡献 $`O((hs)^3)`$。相同对称窗口内，连续侧的平滑误差也至多 $`O(R^2/m)`$：在距离 $`v`$ 的两侧，密度之差乘 $`\eta`$ 至多 $`C b s v`$，对 $`v\min(1,(h/v)^3)`$ 积分即可。

**窗口之外不要分别估计两种计数。** 在两条外臂用 $`V_h(x-t)-\mathbf1_{\{t\lt x\}}`$ 对有符号测度 $`dE(t)`$ 积分。权的端点模和总变差都是 $`O((hs)^3)`$，故分部积分及 (7) 给 $`O((\log\eta)(R/m)^3)`$。若端点有粒子，放入近段或远段都满足相同的界。于是
```math
 (K_h*E)(x)=i-\tfrac12-\eta M_c(x)
       + O\big(R^2/m+(\log\eta)(R/m)^3\big). \qquad (10)
```
这里的误差为 $`\eta`$ 的固定负幂，即使 $`x`$ 无上界也不变。

## 4. 负半轴上要保留振荡

沿 $`z=x+\mathrm i t`$ 记
```math
 \begin{aligned}
 q(t)&=\mathrm i(H(z)+F(z))/c,\qquad f(t)=(L+\mathrm i t)^{-2},\\
 a_j(z)&=(z-x_j)^{-1},\qquad D(z)=\sum_{j\ge1}(a_j-a_{j+1})^2 .
 \end{aligned}
```
若 $`Y'=qY+g`$ 在无穷端至多多项式增长，向下积分再对高度积分时，源项 $`g(u)`$ 前面的核（差一个负号）为
```math
 W_h(u)=\int_h^u\exp\left(-\int_t^u q(v)\,dv\right)dt .
```
有统一界
```math
 \boxed{\displaystyle |W_h(u)|\lesssim\min(u,u^{-1/2}).} \qquad (11)
```
这估计的是**积分的模**，并非把指数换成模再积分。实部 $`\Re q\gt0`$ 先给 $`|W_h|\le u`$。当 $`t\ge h`$，(4) 给 $`|H-F|\le C/(\eta h)\lesssim s/R`$，故由 (5) 及对 $`H-F`$ 用半径 $`t/2`$ 的柯西估计，
```math
 |q(t)|\gtrsim\sqrt{s^2+t},\qquad
 |q'(t)|\lesssim (s^2+t)^{-1/2}+\frac1{\eta t^2}.
```
对指数的 $`t`$ 导数除以 $`q(t)`$，分部积分得
```math
 |W_h(u)|\lesssim s^{-1}+\int_h^\infty\frac{|q'(t)|}{|q(t)|^2}dt
 \lesssim s^{-1}+1/(\eta h s^2)\lesssim s^{-1}.
```
这在 $`u\le C_2s^2`$ 已经足够。若 $`u\gt C_2s^2`$，取 $`C_2`$ 足够大，则 $`[u/2,u]`$ 上仅用 (5) 就有 $`\Re q\gtrsim\sqrt u`$，从而 $`|W_h|\lesssim u^{-1/2}+u e^{-c_0 u^{3/2}}`$。这就证明了 (11)，换成 $`2h`$ 也一样。对下面的源项，交换积分可先固定 $`\eta,x,h`$：大高度有上述指数衰减，任何有限段上都绝对可积。因此
```math
 \left|\int_h^\infty Y(t)\,dt\right|
 \lesssim \int_h^\infty\min(t,t^{-1/2})\,|g(t)|\,dt. \qquad (12)
```

## 5. 全轴的端点响应

双尺度稿 (1)、(2) 给 $`B_x'=qB_x-\mathrm i(f+D)/c`$。同[对数稿 §4](ring-edge-log.md)，取
```math
 \widetilde B_x(t)=-f(t)F'(x+\mathrm i t).
```
$`Y=B_x-\widetilde B_x`$ 在 (12) 中的源项是
```math
 g=-\mathrm iD/c+f'F'+\mathrm i B_x \widetilde B_x/(c\eta).
```
上式若把 $`f'F'`$ 的积分直接取绝对值，会有 $`O(L^{-3}\log L)`$ 的损失。但 (6) 中只要**积分的实部**，可以去掉这个对数。以下也适用于下限 $`2h`$。

* 在 $`h\le t\le C_2s^2`$，用 §4 的 $`|W_h(t)|\lesssim1/s`$ 和 $`|F'|\lesssim1/s`$，再用 $`|f'|\lesssim(L+t)^{-3}`$，总积分为 $`O(L^{-3})`$。
* 在 $`t\gt C_2s^2`$，$`W_h(t)`$ 中来自 $`[h,t/2]`$ 的部分指数小，在 $`[t/2,t]`$ 分部积分，用 $`|q'|/|q|^2=O(t^{-3/2})`$ 和该段指数模的积分 $`O(t^{-1/2})`$，得到 $`W_h(t)=1/q(t)+O(t^{-2})`$。因 $`q=2\mathrm i S/c+O(t^{-1})`$，代入 (5) 后
  ```math
   W_h(t)f'(t)F'(x+\mathrm i t)=
   -\frac{c}{2(x+\mathrm i t)(L+\mathrm i t)^3}
   +O\big(t^{-5/2}(L+t)^{-3}\big).
  ```
  主项实部的模至多为常数乘 $`|x|/[t^2(L+t)^3]+1/(L+t)^4`$。这是先把 $`1/(x+\mathrm i t)`$ 换成 $`1/(\mathrm i t)`$，再取另一个因子的虚部。由 $`|x|\le s^2`$，实部的积分也是 $`O(L^{-3})`$。

另一项 $`\mathrm i B_x\widetilde B_x/(c\eta)`$ 乘 (12) 中的权后，绝对积分为 $`O(1/(\eta L^2))`$，因为小高度的 $`1/t`$ 已由权 $`t`$ 抵消。

对 $`D`$，先由 (3) 得
```math
 \sum_{j\le J}|a_j-a_{j+1}|^2\lesssim\frac1{A(A+t)^4}.
```
因为 $`x-x_{J+1}\gtrsim A`$。这部分乘 $`t^{-1/2}`$ 积分是 $`O(A^{-9/2})`$。其余段落用
```math
 |a_j-a_{j+1}|^2\le d_j\int_{x_j}^{x_{j+1}}\frac{du}{(t^2+(u-x)^2)^2}.
```
令 $`r=1/s`$ 于 $`x\lt0`$，$`r=1`$ 于 $`x\ge0`$。所有 $`j\gt J`$ 的步长不超过 $`C/(J\sqrt A)=o(r)`$，这里负轴用 $`s\le\sqrt{1+A}`$。和 $`[x-r,x+r]`$ 相交的步长更有 $`d_j\lesssim1/b`$，因为两端离 $`x`$ 都在 $`2r`$ 内，该范围中 $`\rho_c`$ 与中心可比：负轴用 §3 的对数导数估计，正轴用 $`\rho_c(t)\asymp\sqrt{1+t}`$（$`t\ge0`$）及固定紧区间的正下界。利用各段内部不交，得
```math
 \sum_{j>J}|a_j-a_{j+1}|^2
 \lesssim\frac1{b t^3}+\frac1{J\sqrt A(r+t)^3}.
```
乘 $`t`$ 从 $`h`$ 积到无穷至多为 $`O(1/R+1/J)`$。所以由 (12)，
```math
 \left|\Re\int_h^\infty(B_x-\widetilde B_x)\,dt\right|
 \lesssim A^{-3} .
```
高度换成 $`2h`$ 亦然，且 $`\int_0^{2h}|\widetilde B_x(t)|dt\lesssim h/L^2`$。综合 (6)、(10)，得到
```math
 i-\tfrac12-\eta M_c(x)
 =-\frac1\pi\Re\int_0^\infty\frac{F'(x+\mathrm it)}{(L+\mathrm i t)^2}\,dt
   +O(A^{-3}). \qquad (13)
```

## 6. 积分在过零时怎样变化？

先把 (13) 的 $`F'`$ 换成 $`S'`$。在上半平面，从 $`x`$ 沿竖线向上积分可转成从 $`x`$ 沿上侧实轴向右积分。因 $`-A\lt x`$，不会遇到分母的极点；原点只有可积的平方根奇性，无穷圆弧也消失。由 $`-S'=1/(2\sqrt{-z})`$，所得实部积分为
```math
 -\frac1\pi\Re\int_0^\infty\frac{S'(x+\mathrm it)}{(L+\mathrm i t)^2}\,dt
 =\frac1{2\pi}\int_{x_+}^\infty\frac{dv}{\sqrt v(A+v)^2}
 =\frac{\Phi(x/A)}{4a}.
```
确实，竖直参数积分的实部对应复线积分的虚部，负半轴段不贡献虚部，正半轴上 $`\sqrt{-v-\mathrm i0}=-\mathrm i\sqrt v`$。令 $`u=\sqrt{v_+}`$，还可写成 $`\Phi(v)=1-(2/\pi)(\arctan u+u/(1+u^2))`$。

再取 $`G=F-S`$，设 $`\Delta(v)=\rho_c(v)-\sqrt{v_+}/\pi`$。在正轴，(5) 的 $`c/(4v)`$ 为实，故 $`\Delta(v)=O(v^{-5/2})`$；负轴则指数衰减，$`\|\Delta\|_1`$ 一致有界。仍把竖线转回右侧实轴（$`G'`$ 在 0 只有可积奇性），再分部积分，
```math
 -\frac1\pi\Re\int_0^\infty\frac{G'(x+\mathrm i t)}{(L+\mathrm i t)^2}\,dt
 =-\frac{\Delta(x)}{L^2}+2\int_x^\infty\frac{\Delta(v)}{(A+v)^3}\,dv
 =-\frac{\Delta(x)}{A^2}+O(A^{-3}).
```
最后一步用 $`L\gtrsim A`$，以及 $`|x|\cdot|\Delta(x)|`$ 一致有界。
最后 $`Q_i=i-1/2+O(1/i)`$、$`Q_iZ_2(i)=1+O(1/i)`$，在当前 $`i\ge\eta^{1/20}`$ 内均可无损接到 §1。这就证明了 (2)。

## 7. 最坏首系数为什么恰好是 1/4？

还需确认最初几项不会越界。事实上 $`Q_iZ_2(i)`$ **严格增加到 1**。令 $`T`$ 服从速率为 $`i`$ 的指数分布，$`\varphi(t)=t/(1-e^{-t})`$。有
```math
 Z_2(i)=\int_0^\infty e^{-it}\varphi(t)\,dt
       =\frac1i\mathbb E\varphi(T)>
        \frac1i\varphi(1/i)=\frac1{i^2(1-e^{-1/i})}.
```
此式的 $`i`$ 是正整数编号。严格不等号来自凸性：$`\varphi''`$ 的符号为 $`t-2+(t+2)e^{-t}`$ 的符号，后者在零点为零且在正半轴严格递增。由 $`Q_{i+1}=Q_i e^{1/i}`$，上述不等式等价于所需的严格增加。极限用 $`Z_2(i)=i^{-1}+O(i^{-2})`$ 和 $`\mathcal H_{i-1}-\gamma_{\mathrm{E}}=\log i-1/(2i)+O(i^{-2})`$ 即可；后一式也可将相邻整数区间上 $`1/t`$ 的梯形误差 $`O(i^{-3})`$ 从 $`i`$ 累加到无穷。

现在比较 (2) 中的前两项修正。由于 $`0\le\Phi\le1`$，第二个修正的分子一致有界，正向偏差至多 $`O(A^{-2})`$，比 $`1/(4a)`$ 小。要证负向偏差至多为 (1) 右边，因 $`Q_iZ_2(i)\le1`$，只需证明
```math
 \frac{1-\Phi(x/A)}{4a}
 +\frac{\rho_c(x)-\sqrt{x_+}/\pi}{A^2}\ge0
 \qquad(A\text{ 充分大}).
```
在负轴上显然成立。在正轴上，第一项至少为常数乘 $`\min(\sqrt x,\sqrt A)/A^2`$，故由第二项分子的一致有界性，只须再看固定紧区间。此时第一项为 $`\sqrt x/(\pi A^2)+O(A^{-3})`$，与第二项合并后由 $`\rho_c`$ 的一致正下界得到所需符号。下界取 $`i=\lfloor\eta^{1/40}\rfloor`$，此时 $`\Phi=1`$，$`Q_iZ_2(i)=1+O(1/i)`$，直接用 §1 即得。

**边界。** 这给的是每个粒子自身位置上的累计量误差，而不是整条阶梯计数在任意实位置上的一致趋零。后者每次跳一个单位，与连续函数比较必然有至少半个单位的上确界误差。这里也没有把无限刻度族换成有限粒子行；在两者之间转移这一精度需要另证。
