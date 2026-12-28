# 用欧拉常数重定标：完整线性响应里两项消失

[双尺度主稿](ring-edge-double.md) · [第一版对数修正](ring-edge-log.md) · [最左点定标](ring-edge-euler.md) · [核验](verify_ring_edge_response.py)

这里保留最左点的**完整线性响应**，而不是逐点乘上平移导数。两者的前两项相同，再下一项却不同。

沿用上述三稿，令 $`\eta_n`$ 是 $`U_n(\eta_n)=0`$ 的临界额外权重。记
```math
 \Lambda_n=\log(3n/\pi)+\gamma_{\mathrm{E}},\qquad
 C_*=3(2/3)^{4/3}\rho_2(0)=0.44237559605\ldots .
```
则
```math
 \boxed{\displaystyle
 \eta_n=3n-1-\frac1{2\Lambda_n}
       +\frac{C_*}{\Lambda_n^{4/3}}+O(\Lambda_n^{-3}).} \qquad (1)
```
这里 $`\gamma_{\mathrm{E}}`$ 是欧拉常数。这个写法把最左点的绝对定标吸收进 $`\Lambda_n`$。若仍按 $`\ell_n=\log(3n)`$ 展开，则 $`\ell_n^{-2}`$ 的系数为 $`(\gamma_{\mathrm{E}}-\log\pi)/2`$，并不是 0。消失的是中间计算中关于最左距离 $`A`$ 的两项。

[再下一步](ring-edge-high.md)已识别这里余项的首个系数；[任意固定阶证明](ring-edge-powers.md)解释了幂次结构。

## 1. 把三类误差分别控制

取 $`\eta=\eta_n`$，$`c=2-1/\eta`$，$`x_j=\eta^{-2/3}U_j(\eta)`$，$`x_n=0`$，$`A=-x_1`$，$`h=\eta^{-3/4}`$。记 $`H,F=F_c,u_c,D`$ 如[双尺度稿 (1)–(4)](ring-edge-double.md)，$`B(t)=\eta(H-F)(\mathrm i t)`$。设
```math
 R(z)=(A+z)^{-2},\qquad
 p(z)=\frac1{c\,u_c(z)^2}\int_z^{\mathrm i\infty}u_c(w)^2 R(w)\,dw .
```
先在正虚轴上取定义，$`p`$ 满足
```math
 c p'=2Fp-R .
```
这里撇号对 $`z`$ 求导。$`p`$ 不只是 $`-R F'`$：$`R`$ 随位置变化，导数误差要算。由 $`-\Im F(\mathrm i t)\gtrsim\sqrt{1+t}`$，有
```math
 |p(\mathrm i t)|\lesssim (A+t)^{-2}(1+t)^{-1/2}\quad(t\ge0).
```
事实上，$`|u_c(\mathrm i v)/u_c(\mathrm i t)|^2`$ 对 $`v\ge t`$ 至多为 $`\exp(-c_0(v-t)\sqrt{1+t})`$，用对数导数即可。

与[第一版 (5)、(6)](ring-edge-log.md)相同，令 $`\omega_0(t)=\min(t,(1+t)^{-1/2})`$。这次用 $`2\mathrm i F/c`$ 作方程的线性系数，则
```math
 \frac d{dt}(B-p(\mathrm i t))
 =\frac{2\mathrm i F}c(B-p(\mathrm i t))
  +\frac{\mathrm i}c\left(B^2/\eta-D(\mathrm i t)\right).
```
从无穷远回推再积分，右端第二部分只须乘上 $`\omega_0`$ 作绝对积分。$`|B(t)|\lesssim1/t`$，故平方项的代价为 $`O((1+|\log h|)/\eta)`$。

对 $`D`$，沿用第一版 §3 在 $`-T_0,-1`$ 分成的三段，$`T_0^{3/2}=(3c/8)\log\eta`$。中段和原点附近照旧，只需改最左段。当 $`x_j\lt-T_0`$ 时，$`-x_j,-x_{j+1}\gtrsim A`$，由[欧拉稿 (9)](ring-edge-euler.md)有 $`d_j=x_{j+1}-x_j\lesssim1/(j\sqrt A)`$。因此
```math
 \sum_{x_j<-T_0}|a_j(\mathrm i t)-a_{j+1}(\mathrm i t)|^2
 \lesssim\sum_{j\ge1}\frac1{A j^2(A+t)^4}
 \lesssim \frac1{A(A+t)^4}.
```
乘 $`t^{-1/2}`$ 由 0 积到无穷是 $`O(A^{-9/2})`$。另两段的积分总误差为 $`O(\eta^{-1/2}+1/(\eta h))`$。合并后
```math
 \int_h^\infty|B(t)-p(\mathrm i t)|\,dt=O(A^{-9/2}).
```
补回 $`p`$ 的 $`[0,2h]`$ 只用 $`O(h/A^2)`$。由于 $`A\asymp(\log\eta)^{2/3}`$，所有带 $`\eta`$ 负幂的误差都足够小。由双尺度稿 (8)、(9)，
```math
 n-\tfrac12=\eta/3-\tfrac16+\mathcal I(A,c)+O(A^{-9/2}),
 \qquad \mathcal I(A,c)=\frac1\pi\Im\int_0^{\mathrm i\infty}p(z)\,dz. \qquad (2)
```
等号中的符号来自 $`\Im(\mathrm i p)=\Re p`$。

## 2. 旋转路径，直接得到实核

令 $`\omega=e^{\mathrm i\pi/3}`$。在 $`\pi/3\le\arg z\le\pi/2`$ 内，$`u_c`$ 的 Airy 自变量辐角只在 $`[0,\pi/6]`$。所以积分的无穷端可以沿当前射线取，既无极点，也不会遇到增长支。对 $`s\ge r\ge0`$，在同一射线上，[衰减渐近式](https://dlmf.nist.gov/9.7#E5)给出
```math
 \left|\frac{u_c(s e^{\mathrm i\theta})}{u_c(r e^{\mathrm i\theta})}\right|^2
 \le C e^{-c_0(s-r)\sqrt{1+r}} .
```
小半径区间用紧性与无零点性调整常数。故 $`|p(r e^{\mathrm i\theta})|\lesssim(1+r)^{-1/2}(A+r)^{-2}`$，外圆弧积分消失。把 (2) 旋到 $`\omega`$ 射线，交换绝对收敛的两重积分，得
```math
 \mathcal I(A,c)=\frac1\pi\Im\left[\omega^2
 \int_0^\infty\frac{K(r)}{(A+\omega r)^2}\,dr\right],\quad
 K(r)=\frac{f(r)^2}c\int_0^r\frac{dt}{f(t)^2},\quad
 f(r)=\mathrm{Ai}(r/c^{2/3}). \qquad (3)
```
由 [Airy 朗斯基公式](https://dlmf.nist.gov/9.2#E7)及[原点值](https://dlmf.nist.gov/9.2#ii)，写 $`v=r/c^{2/3}`$，
```math
 K(r)=\pi c^{-1/3}\left[
 \mathrm{Ai}(v)\mathrm{Bi}(v)-\sqrt3\mathrm{Ai}(v)^2\right].
```
这里的 $`K`$ 是两个解之积的线性组合，故由 $`f''=rf/c^2`$ 及 (3)，
```math
 c^2 K'''=4r K'+2K,\qquad K(0)=0,\quad K'(0)=1/c,\quad
 K''(0)=2c^{-5/3}\mathrm{Ai}'(0)/\mathrm{Ai}(0). \qquad (4)
```

## 3. 一次靠方向消去，一次靠矩本身消去

置 $`E(r)=K(r)-1/(2\sqrt r)`$，$`m_j=\int_0^\infty r^j E(r)\,dr`$。由 [Ai](https://dlmf.nist.gov/9.7#E5) 与 [Bi](https://dlmf.nist.gov/9.7#E7) 的正轴渐近，两者相乘后首个 $`r^{-3/2}`$ 相对修正正负相消，故 $`E=O(r^{-7/2})`$ 于无穷远。估计可在正轴附近的小扇区使用，因而导数每阶再降一次幂。在 0 附近 $`E=O(r^{-1/2})`$，前三个矩绝对收敛。

由于 $`4rE'+2E=c^2 K'''`$，乘以 $`r^j`$ 后积分，得
```math
 -(4j+2)m_j=c^2\int_0^\infty r^j K'''(r)\,dr\qquad(j=0,1,2).
```
右边依次用 $`K''`$、$`rK''-K'`$、$`r^2K''-2rK'+2K`$ 取边界值。大端全为 0，小端用 (4)，故
```math
 m_0=c^{1/3}\mathrm{Ai}'(0)/\mathrm{Ai}(0),\qquad
 m_1=-c/6,\qquad m_2=0. \qquad (5)
```

先把 $`1/(2\sqrt r)`$ 代进 (3)，积分结果为 $`1/(4A^{3/2})`$：用 $`w=\omega r/A`$，复系数为 $`\omega^{3/2}=\mathrm i`$，将射线转回正轴后 $`\int_0^\infty w^{-1/2}(1+w)^{-2}dw=\pi/2`$。

再把 $`E`$ 代进去，前三项为
```math
 \frac1\pi\Im\left(
 \frac{\omega^2 m_0}{A^2}
 -\frac{2\omega^3 m_1}{A^3}
 +\frac{3\omega^4 m_2}{A^4}\right)
 =-\frac{\rho_c(0)}{A^2}.
```
一次矩不为零，但 $`\omega^3=-1`$ 没有虚部；二次矩则恰好为 0。不能假定三次矩也收敛。以 $`r=A`$ 分段，在内段用泰勒余项，在外段直接界住原核与前三项，损失至多
```math
 C A^{-5}\int_0^A r^3|E(r)|\,dr+C A^{-4}\int_A^\infty r^2|E(r)|\,dr
 =O(A^{-9/2}).
```
于是
```math
 \boxed{\displaystyle
 \mathcal I(A,c)=\frac1{4 A^{3/2}}-\frac{\rho_c(0)}{A^2}
                 +O(A^{-9/2}).} \qquad (6)
```

## 4. 把端点距离换成编号

由 (2)、(6)，$`\eta=3n-1+o(1)`$。再由[欧拉稿 (1)](ring-edge-euler.md)，
```math
 A^{3/2}=\tfrac32(\log(\eta/\pi)+\gamma_{\mathrm{E}})+O(1/\log\eta)
        =\tfrac32\Lambda_n+O(1/\Lambda_n).
```
因此在 $`A^{-3/2}`$ 一项中换元损失 $`O(\Lambda_n^{-3})`$，在 $`A^{-2}`$ 一项中更小。又 $`\rho_c(0)=\rho_2(0)+O(1/n)`$。代回 (2) 得到 (1)。这里没有识别 $`\Lambda_n^{-3}`$ 那一项的系数。

[响应核复核](verify_ring_edge_response.py)与[第一版竖线积分复核](verify_ring_edge_log.py)检查的不是同一个积分。后者单独算的是局部近似 $`-R F'`$ 的积分，它含有 $`A^{-3}`$ 项；(6) 才是保留响应微分方程之后的结果。两份数值复算不替代 (1) 的解析证明。
