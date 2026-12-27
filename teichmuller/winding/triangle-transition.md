# 三洞临界点：小洞的完整相图

沿用[三洞主稿](triangle.md)。本页证明 $`0\lt\varepsilon\le10^{-6}`$ 时 $`b=u`$ 在全间距范围有且只有一个解，给出它的展开，以及固定指数时的最优误差。记
```math
 L=\log(1/\varepsilon),\quad t=\varepsilon^{1/4},\quad
 r=\varepsilon/d,\quad A=1/a,\quad B=1/(a+3b).
```
$`A,B`$ 分别是逆电容矩阵在常向量和零和向量上的特征值。数值常量会用到 $`L\gt13.8,\ t\lt.032,\ tL\lt.44`$，最后一条由 $`L e^{-L/4}`$ 的单调性得到。

## 1. 两个电位和一个扇区

考虑两个调和函数
```math
 U=A(H_1+H_2+H_3),\qquad V=B(H_3-(H_1+H_2)/2).
```
其内圈归一化通量向量分别为 $`(1,1,1)`$ 和 $`(-1/2,-1/2,1)`$，每一内圈上法导都严格定号。令
```math
 W=-\int_{S_3}\partial_n V\,dm=B(a-3u),\qquad
 F=(1+W)A-2B=3AB(b-u). \qquad (1)
```
$`0\lt W\lt1`$：在 $`S_3`$ 上 $`g_3`$ 大于另两者，而 $`B a\lt1`$。按主稿，$`F\gt0`$ 当且仅当混合支 M 严格胜出。

把 $`U,V`$ 在洞内延为常数。记任一组对应内圈有符号通量测度为 $`\nu_j`$，总质量为 $`m_j`$，因符号固定，总变差之和分别恰为 3 和 2。单位盘格林核及扇区调和测度记为
```math
 g(z,\zeta)=\log\left|\frac{1-\bar\zeta z}{z-\zeta}\right|,\qquad
 P(z)=\frac13+\frac2\pi\Re\sum_{n\ge1}\frac{\sin(n\pi/3)}n z^n.
```
对 $`Z=U,V`$ 各用自己的测度，格林表示给出 $`Z=\sum_j\int g(\cdot,\zeta)\,d\nu_j`$；在 $`z_3`$ 处读值得 $`A`$ 或 $`B`$。对 $`V`$ 在外圆取法导、积过 $`S_3`$，即 $`W=\sum_j\int P(\zeta)\,d\nu_j`$。原理同[双洞主稿 §3](README.md)。

把光滑核换为洞心值，保留本洞的自作用 $`-\log\varepsilon`$，定义
```math
 \begin{aligned}
 X&=L+\log(1-d^2),&
 Y&=\tfrac12\log\frac{1+d^2+d^4}{3d^2},\\
 A_0&=X+2Y,& B_0&=X-Y,\\
 W_0&=P(d)-P(d\omega)
 =\frac3\pi\arctan\frac{\sqrt3 d}{2-d},&
 F_0&=(1+W_0)A_0-2B_0.
 \end{aligned}
```
最后一个反正切用 $`P(d\omega)=(1-P(d))/2`$ 和扇区级数求和可得。还有
```math
 W_0'=\frac{3\sqrt3}{2\pi(1-d+d^2)},\qquad
 A_0=L-2\log(\sqrt3 d)+\log(1-d^6).
```

## 2. 先排除窗口之外的零点

**内侧。** 当 $`d\le d_{\mathrm{in}}`$，反演比较给 $`b\ge a\gt u`$，无需任何小洞近似。由精确式 $`d_{\mathrm{in}}\lt t/4`$。在 $`d_{\mathrm{in}}\le d\le.8`$ 内，
$`r\lt.00174`$，$`0\lt A_0\le2L`$。取 $`\zeta=z_j+\varepsilon\eta,\ |\eta|=1`$。像项对数偏差至多 $`d\varepsilon/(1-d^2-d\varepsilon)`$，异洞距离项偏差至多 $`r/(\sqrt3-r)`$。三圈合计，且用 $`|\nabla P(z)|\le2/(\pi(1-|z|))`$，得
```math
 |A-A_0|, |B-B_0|<.004,\qquad |W-W_0|\le7\varepsilon,\qquad
 |F-F_0|<.02. \qquad (2)
```
最后用 $`\varepsilon L\le10^{-6}\log(10^6)`$。在 $`d_{\mathrm{in}}\le d\le t/4`$，
```math
 F_0=-X+4Y+W_0 A_0\ge-4\log(\sqrt3 d/t)>3.
```

**从 $`t`$ 到 $`.8`$。** 对 $`t\le d\le.2`$，$`W_0\le d`$，故
```math
 F_0\le-4\log(\sqrt3 d/t)+4d^2+2Ld.
```
右侧对 $`d`$ 凸，只查端点。代入 $`d=t`$ 用 $`tL\lt.44`$，代入 $`d=.2`$ 用 $`L\gt13.8`$，均小于 $`-1`$。对 $`.2\le d\le.8`$，有 $`X\gt12.7`$，$`1-W_0\ge.8(1-d)`$。又 $`Y`$ 在 $`[.2,1]`$ 凸，$`Y(1)=0`$、$`Y(.2)\lt1.09`$。具体地
```math
 -Y'=\frac{1-d^4}{d(1+d^2+d^4)}
```
递减，故 $`Y\le1.37(1-d)`$，于是 $`F_0=-(1-W_0)X+(4+2W_0)Y\lt-.38`$。由 (2) 两段均有 $`F\lt0`$。

**贴近外壁。** $`d\ge.8`$ 时中心近似不再均匀，直接使用 $`H_3`$。记
```math
 M_0=\int_{\Gamma_3}(1-|\zeta|^2)\partial_n H_3\,dm.
```
外通量密度 $`g_3(\xi)`$ 等于盘泊松核 $`(1-|\zeta|^2)/|\xi-\zeta|^2`$ 对三个内圈有符号通量的积分。取 $`\xi=\omega`$，核在 $`\Gamma_1`$ 上至少为 $`(1+d-\varepsilon)/(1-d+\varepsilon)\gt8.99`$，在 $`\Gamma_3`$ 上至多为 $`(1-|\zeta|^2)/(\sqrt{1+d+d^2}-\varepsilon)^2`$。另一个洞的贡献为负。由 $`g_3(\omega)\gt0`$ 得 $`b\lt.046M_0`$。

再取 $`S_1\cup S_2`$。该弧上均匀的 $`\xi`$ 满足 $`\mathbb E|\xi-\zeta|^2\le 2+3\sqrt3/(2\pi)\lt3`$，故 Jensen 不等式给该弧调和测度至少为 $`2(1-|\zeta|^2)/9`$。负测度质量绝对值共 $`2b`$，从而 $`2u\ge2M_0/9-2b\gt2b`$。这排除了任意贴壁时的额外交点。

## 3. 窗口内唯一性：先控制通量分布，再求导

在 $`t/4\le d\le t`$ 内，$`d\le.032,\ r\le4t^3\lt.00013`$。通量方程和 (4)–(5) 只需这两个小量界；最后的单调性另用 $`d\le t`$，从而 $`dL\lt.44`$。把每个内圈的通量测度拉回 $`\zeta=z_j+\varepsilon\eta`$ 上的固定单位圆。记 $`\ell`$ 为圆上均匀概率，$`\Pi_p`$ 为点 $`p`$ 的泊松概率。向量测度取各分量总变差之和为范数。

**通量方程。** 令
```math
 \alpha_{ij}=\frac{\varepsilon\bar\zeta}{1-z_i\bar\zeta},\qquad
 \beta_{ij}=\frac{\varepsilon}{\zeta-z_i}\quad(j\ne i).
```
把前节格林表示取在 $`z=z_i+\varepsilon v,\ |v|=1`$。非常数项是本洞奇核 $`-\log|v-\eta|`$、所有像项 $`\log|1-\alpha_{ij}v|`$、其余各洞的 $`-\log|1-\beta_{ij}v|`$。左侧为常数，比较非零傅里叶系数即得
```math
 \begin{aligned}
 \nu&=m\ell+K\nu,\\
 (K\nu)_i&=\sum_j\int(\Pi_{\bar\alpha_{ij}}-\ell)\,d\nu_j
     -\sum_{j\ne i}\int(\Pi_{\bar\beta_{ij}}-\ell)\,d\nu_j . \qquad (3)
 \end{aligned}
```
这里 $`m\ell`$ 表示各分量 $`m_i\ell`$。具体地 $`\int\bar v^n\,d\Pi_{\bar\alpha}=\alpha^n`$，奇核的系数可用径向极限取得；各圈常数项由通量总质量给定。另见[双洞的同类方程](transition.md)。

固定 $`\varepsilon,\eta`$ 求 $`d`$ 导数。直接对分式估计：
```math
 |\alpha|\le2\varepsilon d,\quad |\alpha'|\le2\varepsilon,\qquad
 |\beta|\le.59r,\quad |\beta'|\le.59 r/d.
```
例如 $`|\beta'|\le \sqrt3\varepsilon/(\sqrt3 d-\varepsilon)^2`$。泊松核减 1 的一致界为 $`2|p|/(1-|p|)`$，导数界为 $`2|p'|/(1-|p|)^2`$。每列三个像项、两个异洞项，故
```math
 \|K\|\le3r,\quad\|K'\|\le3r/d,\quad
 \|\nu-m\ell\|\le3r\|\nu\|,\quad
 \|\nu'\|\le10r/d. \qquad (4)
```
例如前两界只需 $`2(6d^2+2\cdot.59)/(1-r)^2\lt3`$。核和导数一致连续，(3) 的逆算子由收敛级数给出，所以可在范数意义下求导；最后一界用 $`\|\nu\|\le3`$。

**代回三个观测量。** 洞心值的每个核减去其中心近似后，剩余的光滑项为
```math
 R_j=\log\left|1-\frac{d\varepsilon\bar\eta}{1-d\bar z_j}\right|
 -\mathbf1_{j\ne3}\log\left|1+\frac{\varepsilon\eta}{z_j-d}\right|,
```
其中 $`j=3`$ 时第二项省略。由对数界 $`|\log|1+w||\le |w|/(1-|w|)`$ 和导数界 $`|w'|/(1-|w|)`$，有 $`|R_j|\le r,\ |R_j'|\le2r/d`$。它对 $`\ell`$ 积分为零。$`P(z_j+\varepsilon\eta)-P(z_j)`$ 也均值为零，梯度界给其绝对值不超过 $`\varepsilon`$。故
```math
 \boxed{|A-A_0|\le9r^2,\quad |B-B_0|\le6r^2,\quad
 |W-W_0|\le6\varepsilon r.} \qquad (5)
```
利用 (4) 求导，$`|A'-A_0'|,|B'-B_0'|\le7r/d`$。对 $`W`$ 直接求导，测度导数项可减各圈常数 $`P(z_j)`$，其余用 $`\|\nu\|=2`$，得 $`|W'|\le4/(\pi(1-d-\varepsilon))+10\varepsilon r/d\lt2`$。

**严格单调。** 由 $`A_0=L-2\log(\sqrt3d)+\log(1-d^6)`$ 得 $`A_0'\le-2/d`$，且 $`d B_0'\ge1-5d^2`$（代入 $`X',Y'`$ 即可）。所以 $`d A'\lt-1.99,\ d B'\gt.99`$，又 $`A\lt2L`$。由 (1)
```math
 dF'=d(1+W)A'-2dB'+dW'A
 <-1.99-1.98+4tL<-2 .
```
结合 §2 得唯一的 $`d_{\mathrm{out}}\in(t/4,t)`$，小于它时 M 严格胜，大于它时 S 严格胜。没有假设 $`F`$ 在窗口外仍然单调。

## 4. 第一个分界的偏移

令 $`x=\sqrt3 d/t`$，在本窗口有 $`r=O(t^3)`$。利用 (5)，
```math
 \begin{aligned}
  A_0&=\tfrac32L-2\log x+O(t^6),\\
  -X+4Y&=-4\log x+3d^2+O(t^4),\\
  W_0&=\frac{3\sqrt3}{2\pi}(d+d^2/2)+O(t^3),\\
  F&=-4\log x+t^2x^2+
 \frac3{2\pi}\left(tx+\frac{t^2x^2}{2\sqrt3}\right)
   \left(\tfrac32L-2\log x\right)+O(t^3L).
 \end{aligned}
```
在根处依次消去 $`tL,t^2L^2,t^2L,t^2`$ 的系数。记 $`\alpha=9/(16\pi)`$，得到
```math
 \frac{\sqrt3 d_{\mathrm{out}}}{t}
 =1+\alpha tL+
 t^2\left[
 \tfrac32\alpha^2L^2+
 \left(\frac{3\sqrt3}{32\pi}-\frac{27}{64\pi^2}\right)L+\frac14
 \right]+O(t^3L^3).
```
代回 $`F`$ 的余项为 $`O(t^3L^3)`$，而 $`\partial_x F\lt-2/x`$，故根的误差也确实是该阶。首个修正来自外圆扇区通量 $`W`$，若只看两个中心势的高低就会漏掉它。

## 5. 为什么极限会有平台？

令 $`d=\varepsilon^\tau`$，固定 $`0\lt\tau\lt1`$。此时 $`d,r`$ 都趋于零，§3 的 (4)–(5) 最终适用，不要求 $`d`$ 落在第一切换窗口里。对固定非零 $`p`$ 有
```math
 E(p)=\tfrac12\mathrm{range}\{0,w_1,w_2,w_3\}+o(1),
 \qquad w_i=(X-Y)p_i+Y\sum_j p_j, \qquad (6)
```
其中 range 表示最大值减最小值。

上界：用 $`-\sum p_i g(z,z_i)`$ 加一个实常数作为误差函数，周期正是 $`p`$，外圆上原值为零，内圈原值为 $`-w_i+O(r)`$。把极差居中即得。

下界：令净内圈通量为向量 $`q`$，对应的对偶电位为 $`\lambda=C^{-1}q`$。可以由 $`U`$ 和 $`V`$ 的三种旋转线性组合得到此电位：取 $`U`$ 的系数为 $`\sum q_i/3`$，取第 $`j`$ 个洞为特例的 $`V`$ 的系数为 $`2q_j/3`$。由 (4)，各内圈测度合计与 $`q_j\ell`$ 的差为 $`O(r\|q\|_1)`$；对各圈测度用盘泊松核，因所有源距原点 $`O(d)`$，外圈通量密度为 $`-\sum q_i+O(d\|q\|_1)`$。由 (5) 和 $`C^{-1}`$ 的两个特征值，
```math
 D(\lambda)=\sum|q_j|+\left|\sum q_j\right|+O((r+d)\|q\|_1),
 \qquad \lambda\cdot p=q\cdot w+O(r^2\|q\|_1).
```
在四个数 $`0,w_1,w_2,w_3`$ 最大、最小处各放 $`+1,-1`$ 的通量，外圈那项由守恒补齐。分母主项为 2，且 $`(r+d)L\to0`$。这证明了 (6)。不依赖等边对称性的另一证明见[任意多个洞一起收拢](cluster.md)。

于是
```math
 E_S=(X+2Y)/4+o(1),\qquad
 E_M=\max\{(X-Y)/2,\,X/4\}+o(1).
```
在 M 上三个洞对应的势为 $`X/2,X/2,Y-X/2`$。当第三个势超过外圈的零值时，最小值不再由第三洞决定，因此极差的主项不再随间距缩小。这就是平台。用 $`X=L+o(1),\ Y=\tau L-\log\sqrt3+o(1)`$ 得主稿所列极限。恰取 $`\tau=1/4`$ 时 S 胜，$`E_M-E_S\to\log\sqrt3`$；恰取 $`\tau=1/2`$ 时仍处于外圆变号的一侧，均指充分小的 $`\varepsilon`$。

## 6. 可复算的有限例子

[verify_triangle.py](verify_triangle.py) 与 [verify_winding.py](verify_winding.py) 放在同一目录，运行：

~~~text
python -B verify_triangle.py
~~~

用 (5) 对 $`F`$ 作向外包围。只选下界严格为正、上界严格为负的端点，分别二分细化；中间区间含零时不猜符号。根唯一性由 §§2–3 保证。开方用整数平方根包围，对数与反正切的有理计算见[双洞计算说明](transition.md)。临界指数统一指 $`\log(1/d)/L`$。

| 半径 | 外临界指数约值 | 内临界指数约值 |
|---|---:|---:|
| $`10^{-6}`$ | 0.28356041 | 0.53976004 |
| $`10^{-8}`$ | 0.27796495 | 0.52982008 |
| $`10^{-12}`$ | 0.26970009 | 0.51988005 |
| $`10^{-16}`$ | 0.26489212 | 0.51491004 |

例如 $`\varepsilon=10^{-6}`$，严格有
```math
 0.019890125463<d_{\mathrm{out}}<0.019890126108,\qquad
 0.00057735075031<d_{\mathrm{in}}<0.00057735075032 .
```
表格是有限精度的数值展示，不负责证明整段参数的相图。
