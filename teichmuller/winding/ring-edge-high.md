# 临界权重的高阶项：最左点和相邻间隙同向修正

[穿越与双尺度](ring-edge-double.md) · [完整线性响应](ring-edge-response.md) · [最左点的高阶定标](ring-edge-zeta.md) · [有理复核](verify_ring_edge_high.py) · [更高阶的统一结构](ring-edge-powers.md)

记 $`\eta_n`$ 为第 $`n`$ 个绝对位置 $`U_n(\eta)`$ 恰好穿过 0 时的**额外**近邻权重，记
```math
 \Lambda=\log(3n/\pi)+\gamma_{\mathrm{E}},\qquad
 \zeta_k=\sum_{j\ge1}j^{-k},\qquad
 \rho=\rho_2(0),\qquad C_*=3(2/3)^{4/3}\rho=0.44237559605\ldots .
```
对先取得的无限前沿，让穿越编号 $`n\to\infty`$，则
```math
 \boxed{\begin{aligned}
 \eta_n={}&3n-1-\frac1{2\Lambda}
                 +C_*\Lambda^{-4/3}\\
 &-\frac{20+\zeta_2}{18}\Lambda^{-3}
   +C_*\left(\frac{646}{189}+\frac{2\zeta_2}{9}\right)\Lambda^{-10/3}\\
 &-\frac{49\zeta_3}{72}\Lambda^{-4}
   +C_*\frac{194\zeta_3}{81}\Lambda^{-13/3}
   +O(\Lambda^{-5}).
 \end{aligned}} \qquad (1)
```
这次不能再把相邻差的平方和一概算入误差。在最左点距离 $`A`$ 的坐标里，$`A^{-9/2}`$ 这一阶有两个来源：最左点自身的响应核尾部给 $`35/32`$，其余相邻间隙给 $`5\zeta_2/32`$，**两者同号**。还原到编号时还须计入 $`A`$ 的定标误差。下面先把这三件事拆开。

## 1. 保留哪些源项

取 $`\eta=\eta_n`$，沿用[双尺度稿](ring-edge-double.md)和[响应稿](ring-edge-response.md)的记号：
```math
 \begin{gathered}
 x_j=U_j(\eta)/\eta^{2/3},\quad x_n=0,\quad A=-x_1,\quad s_j=-x_j,
 \quad d_j=x_{j+1}-x_j,\quad b_j=1/d_j,\\
 c=2-1/\eta,\qquad q=A^{-3/2},\qquad h=\eta^{-3/4},\\
 D(z)=\sum_{j\ge1}
 \frac{d_j^2}{(z+s_j)^2(z+s_{j+1})^2},\qquad
 B(t)=\eta(H-F_c)(\mathrm i t).
 \end{gathered}
```
这里 $`D`$ 是复数平方和，不是模平方和。真实方程给
```math
 \frac{dB}{dt}=\frac{2\mathrm i F_c(\mathrm i t)}c B
 +\frac{\mathrm i}c\big[B^2/\eta-(A+\mathrm i t)^{-2}-D(\mathrm i t)\big].
```
用 $`\widehat D`$ 近似 $`D`$，把线性方程的源项取为
$`R(z)=(A+z)^{-2}+\widehat D(z)`$，写
```math
 p_R(z)=\frac1{c\,u_c(z)^2}\int_z^{\mathrm i\infty}u_c(w)^2R(w)\,dw,\qquad
 \mathcal I[R]=\frac1\pi\Im\int_0^{\mathrm i\infty}p_R(z)\,dz .
```
只对本页使用的有限个有理源项及其实线性组合取此积分。由[响应稿 §1](ring-edge-response.md)的终端积分界，令 $`\omega_0(t)=\min(t,(1+t)^{-1/2})`$，有
```math
 \int_h^\infty |B(t)-p_R(\mathrm i t)|\,dt
 \lesssim \frac{1+|\log h|}{\eta}
 +\int_h^\infty\omega_0(t)|D(\mathrm i t)-\widehat D(\mathrm i t)|\,dt. \qquad (2)
```
因为 $`|B(t)|\lesssim1/t`$，第一项已经包含非线性余项。由 $`A^{3/2}\asymp\log\eta`$，带有 $`\eta`$ 固定负幂的误差即使乘固定对数幂也比这里保留的各项都小。

## 2. 相邻间隙：为什么有两个不同的 zeta 值

取 $`T_0^{3/2}=(3c/8)\log\eta`$。沿虚轴，$`x_j\ge-T_0`$ 那一段代入 (2) 的加权积分至多 $`O(\eta^{-1/2}+1/(\eta h))`$，见[对数修正稿 §3](ring-edge-log.md)。只须计算 $`x_j\lt-T_0`$ 的项。这里 $`s_j,s_{j+1}\gtrsim A`$，且由[欧拉稿 (9)](ring-edge-euler.md)有 $`d_j\lesssim 1/(j\sqrt A)`$。因 $`N_\eta(-T_0)\asymp\sqrt\eta`$，取 $`J=\lfloor\eta^{1/10}\rfloor-1`$，前 $`J+1`$ 点都在这一区域。$`j\gt J`$ 的这段余尾至多为
```math
 O\left(\frac1{J A(A+t)^4}\right)\quad(z=\mathrm i t,\ t>0).
```

记 $`\mathcal H_j=\sum_{l=1}^j 1/l,\ \mathcal H_0=0`$，$`l_j=1+\log(j+1)`$。引用[高阶定标稿 (8)](ring-edge-zeta.md)中前 $`J+1`$ 点的估计（该稿的 $`e`$ 即这里的 $`q`$）：
```math
 y_j=\sqrt A(A+x_j),\qquad
 \frac{b_j}{j\sqrt A}=1-\tfrac12q\mathcal H_j+O(q^2l_j^2),\quad
 y_j=\mathcal H_{j-1}+O(ql_j^2).
```
置 $`w=A+\mathrm i t`$。因 $`s_j=A(1-qy_j)`$，有
```math
 \begin{aligned}
 d_j^2&=\frac{1}{j^2A}\left(1+q\mathcal H_j+O(q^2l_j^2)\right),\\
 (s_j+\mathrm i t)^{-2}
 &=w^{-2}\left(1+2q(A/w)\mathcal H_{j-1}+O(q^2l_j^2)\right).
 \end{aligned}
```
即便在截断附近，这也不要求 $`ql_j`$ 一致趋于 0：它有界，而 $`b_j/(j\sqrt A)`$ 与 $`|(s_j+\mathrm i t)/w|`$ 有固定正下界。用 $`(1-y)^{-2}-1-2y=y^2(3-2y)/(1-y)^2`$ 即可统一控制余项。

乘开后，每个 $`1/(j^2Aw^4)`$ 所乘的一次修正为
```math
 q\left[\mathcal H_j+2(A/w)(\mathcal H_{j-1}+\mathcal H_j)\right].
```
用到的恒等式是
```math
 \sum_{j\ge1}\frac{\mathcal H_j}{j^2}=2\zeta_3,\qquad
 \sum_{j\ge1}\frac{\mathcal H_{j-1}}{j^2}=\zeta_3.
```
事实上将正项和 $`\sum_{a,b\ge1}1/[ab(a+b)]`$ 先按 $`a`$ 固定分组，得左边第一个和；按 $`a+b`$ 分组得第二个和的两倍。两个和又恰差 $`\zeta_3`$。

因此可取
```math
 \boxed{\displaystyle
 \widehat D(z)=\frac{\zeta_2+2q\zeta_3}{A(A+z)^4}
                         +\frac{6q\zeta_3}{(A+z)^5}.} \qquad (3)
```
这里补回的系数尾为 $`O((1+q\log J)/J)=O(1/J)`$。由 $`\sum l_j^2/j^2\lt\infty`$，最左段真实贡献与 (3) 之差为 $`O(q^2/[A(A+t)^4])`$。用 $`\omega_0(t)\le t^{-1/2}`$ 积分，这给 $`O(q^2A^{-9/2})=O(q^5)`$。注意这里只在虚轴逼近真正的 $`D`$，下一节旋转的是**显式有理源项**。

写 $`\mathcal I_m=\mathcal I[(A+z)^{-m}]`$。对 $`m=2,4,5`$，补回 $`p_R`$ 在 $`[0,2h]`$ 所对应的积分至多损失 $`O(h/A^2)`$，由[响应稿 §1](ring-edge-response.md)的同一个衰减界即可。将 (2) 代入[双尺度稿 (8)、(9)](ring-edge-double.md)的两高度组合，两个积分的主项取 $`2-1=1`$ 份，得到
```math
 n-\tfrac12=\eta/3-\tfrac16
 +\mathcal I_2+\frac{\zeta_2+2q\zeta_3}{A}\mathcal I_4
 +6q\zeta_3\mathcal I_5+O(q^5). \qquad (4)
```

## 3. 半整数次幂：从响应核尾部减去一项

由[响应稿 (3)–(5)](ring-edge-response.md)，取 $`\omega=e^{\mathrm i\pi/3}`$，有
```math
 \begin{gathered}
 \mathcal I_m=\frac1\pi\Im\left[\omega^2
              \int_0^\infty\frac{K(r)}{(A+\omega r)^m}\,dr\right],
 \qquad c^2 K'''=4rK'+2K,\\
 E(r)=K(r)-\frac1{2\sqrt r},\qquad m_j=\int_0^\infty r^j E(r)\,dr,\\
 m_0=c^{1/3}\mathrm{Ai}'(0)/\mathrm{Ai}(0),\qquad
 m_1=-c/6,\qquad m_2=0.
 \end{gathered}
```
旋转证明对 $`m=4,5`$ 不变，分母的衰减反而更快。$`E(r)=O(r^{-7/2})`$ 于无穷远，且在正轴附近小扇区内可逐阶求导。将 $`1/(2\sqrt r)`$ 单独积分，令 $`w=\omega r/A`$ 再转回正实轴，$`\omega^{3/2}=\mathrm i`$，所得项为
```math
 C_m A^{1/2-m},\qquad
 C_m=\frac1{2\pi}\int_0^\infty\frac{w^{-1/2}}{(1+w)^m}\,dw,\qquad
 (C_2,C_4,C_5)=\left(\tfrac14,\tfrac5{32},\tfrac{35}{256}\right).
```
用 $`C_1=1/2`$ 和分部积分 $`C_{m+1}=(2m-1)C_m/(2m)`$ 可直接核对。

$`E`$ 的前三个矩在旋转后合计只给 $`-\rho_c(0) A^{-m}`$：一次矩乘 $`\Im\omega^3=0`$，二次矩本身为零。以 $`A`$ 为界分段，将泰勒余项的内段按 $`C r^3 A^{-m-3}`$、外段按 $`C r^2 A^{-m-2}`$ 控制，得到
```math
 \mathcal I_m=C_m A^{1/2-m}-\rho_c(0) A^{-m}+O(A^{-m-5/2}). \qquad (5)
```
它对 $`\mathcal I_4,\mathcal I_5`$ 已经够用；但对 $`\mathcal I_2`$，这里的余项正是要找的下一项。

**不能直接加取第三个矩。** 由微分方程，
```math
 4rE'+2E=c^2 K'''=-\frac{15c^2}{16} r^{-7/2}+O(r^{-13/2}).
```
故令
```math
 \kappa=\frac{5c^2}{64},\qquad E_1(r)=E(r)-\kappa r^{-7/2},
```
则 $`4rE_1'+2E_1=c^2 E'''`$，在无穷远 $`E_1=O(r^{-13/2})`$。最后的界可将方程除以 $`4\sqrt r`$，对 $`(\sqrt r E_1)'`$ 从无穷远积分。

将 $`\mathcal I_2`$ 中已取前三个矩的余核记作
```math
 P_A(r)=(A+\omega r)^{-2}-A^{-2}+2\omega r A^{-3}-3\omega^2 r^2 A^{-4}.
```
在 $`\int E P_A`$ 中才能安全分出 $`\kappa r^{-7/2}`$：$`P_A`$ 在 0 恰有三阶零点。它对相位的贡献为
```math
 \frac{\kappa A^{-9/2}}{\pi}\Im\left[
 \omega^{9/2}\int_0^\infty w^{-7/2}
 \big[(1+w)^{-2}-1+2w-3w^2\big]\,dw\right].
```
这里仍用 $`w=\omega r/A`$，小端被积函数为 $`O(|w|^{-1/2})`$，大端为 $`O(|w|^{-3/2})`$，故能转回正实轴。方括号中的实积分是
```math
 -\int_0^\infty\frac{w^{-1/2}(4+3w)}{(1+w)^2}\,dw=-7\pi/2 .
```
而 $`\omega^{9/2}=-\mathrm i`$，两个负号相消，得到正的 $`\tfrac72\kappa A^{-9/2}`$。

## 4. 减去尾部后还剩哪三个矩

由于 $`E_1`$ 在 0 处为 $`O(r^{-7/2})`$，在无穷远为 $`O(r^{-13/2})`$，恰可用
```math
 m_j^*=\int_0^\infty r^j E_1(r)\,dr,\qquad j=3,4,5 .
```
用 $`4rE_1'+2E_1=c^2 E'''`$，乘以 $`r^j`$ 后分部积分，得
```math
 m_j^*=\frac{c^2 j(j-1)(j-2)}{4j+2}m_{j-3},
 \qquad
 (m_3^*,m_4^*,m_5^*)=\left(\tfrac{3c^2}{7}m_0,-\tfrac{2c^3}{9},0\right).
```
两端的 $`r^{j+1}E_1`$ 以及 $`r^j E'',r^{j-1} E',r^{j-2}E`$ 都趋于零。把这三项代入 $`P_A`$ 的三至五次展开，所得虚部除以 $`\pi`$ 为
```math
 \frac1\pi\Im\left(-4\omega^5 m_3^* A^{-5}
       +5\omega^6 m_4^* A^{-6}-6\omega^7 m_5^* A^{-7}\right)
 =-\frac{12c^2}{7}\rho_c(0) A^{-5}.
```
又有一次相位消去和一次矩消去。余项绝对值至多
```math
 C A^{-8}\int_0^A r^6|E_1(r)|\,dr
       +C A^{-7}\int_A^\infty r^5|E_1(r)|\,dr=O(A^{-15/2}).
```
因此，利用 $`c=2+O(\eta^{-1})`$、$`\rho_c(0)=\rho+O(\eta^{-1})`$，有
```math
 \mathcal I_2=\tfrac14 A^{-3/2}-\rho A^{-2}
       +\tfrac{35}{32}A^{-9/2}-\tfrac{48}7\rho A^{-5}
       +O(A^{-15/2}). \qquad (6)
```

## 5. 合并两种贡献，再换回编号

由 (4)–(6)，在最左距离 $`A`$ 给定时，
```math
 \begin{aligned}
 n-\tfrac12={}&\eta/3-\tfrac16+\tfrac14q-\rho q^{4/3}\\
 &+\frac{5(7+\zeta_2)}{32}q^3
    -\left(\tfrac{48}{7}+\zeta_2\right)\rho q^{10/3}\\
 &+\frac{145}{128}\zeta_3 q^4-8\zeta_3\rho q^{13/3}+O(q^5).
 \end{aligned} \qquad (7)
```
例如 $`q^4`$ 项来自两个相邻间隙修正的合计 $`2C_4+6C_5=145/128`$，而 $`q^3`$ 项是 $`35/32+\zeta_2 C_4`$。两项都不能从最左粒子的孤立响应读出。

最后引用[最左点高阶定标 (1)](ring-edge-zeta.md)，避免将 $`A`$ 和编号当作独立参数。令 $`T=\tfrac23 A^{3/2}`$，只需用到该稿的前两个修正。则
```math
 T=\log(\eta/\pi)+\gamma_{\mathrm{E}}
         +\frac{\pi^2-10}{24}q-\frac{\zeta_3}{24}q^2+O(q^3).
```
由 (7) 已有 $`\eta=3n-1+o(1)`$，故 $`\log(\eta/(3n))=O(1/n)`$。用 $`q=2/(3T)`$ 和 $`\zeta_2=\pi^2/6`$，得
```math
 T=\Lambda+\frac{\mu}{\Lambda}+\frac{\nu}{\Lambda^2}+O(\Lambda^{-3}),
 \quad \mu=\frac{3\zeta_2-5}{18},\qquad \nu=-\frac{\zeta_3}{54}. \qquad (8)
```
因为先有 $`T=\Lambda+O(\Lambda^{-1})`$，在两个修正项的分母里直接以 $`\Lambda`$ 代 $`T`$ 已足够。

将 (7) 解成 $`\eta`$，第一个修正为 $`-1/(2T)`$，第二个为 $`C_*T^{-4/3}`$。只有这两项需要保留 (8) 的修正；从 $`T^{-3}`$ 起，直接换成 $`\Lambda^{-3}`$ 等同次幂的误差为 $`O(\Lambda^{-5})`$。具体地，四个新系数依次为
```math
 \begin{aligned}
 [\Lambda^{-3}] &: \ \mu/2-5(7+\zeta_2)/36,\\
 [\Lambda^{-10/3}] &: \ C_*\big[4(48/7+\zeta_2)/9-4\mu/3\big],\\
 [\Lambda^{-4}] &: \ \nu/2-145\zeta_3/216,\\
 [\Lambda^{-13/3}] &: \ C_*\big[64\zeta_3/27-4\nu/3\big].
 \end{aligned}
```
化简即为 (1)。其中 $`\Lambda^{-3}`$ 的系数为 $`-1.202496337\ldots`$，没有消失。

## 6. 复核范围

[有理检查](verify_ring_edge_high.py)复用[响应核脚本](verify_ring_edge_response.py)的初始斜率与收敛幂级数区间，在 $`c=1`$、上限为 9 和 16 时夹住减尾后的三个有限积分，检查它们与目标矩的差是否符合下一项的大小。另核对旋转符号、半阶积分系数、调和双和的两种分组，以及将 $`\zeta_2,\zeta_3,C_*`$ 作为独立变量的换元代数。

~~~text
python -B verify_ring_edge_high.py
python -B -O verify_ring_edge_high.py
~~~

这不是从几个临界权重样本拟合出来的公式。有限复算不能独立证明无穷远渐近式，也不给出小 $`n`$ 的显式误差界。这里没有把原始有限行的点数与权重同时送到无穷大。
