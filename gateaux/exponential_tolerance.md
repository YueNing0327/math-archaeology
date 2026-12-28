# 指数精度的完整曲线：扇形一边付误差，另一边付延拓

[次指数精度与几何下界](subexponential_tolerance.md) · [固定数据的旋转](phase_rotation.md) · [端点多项式检验](endpoint_jets.md)

对四正四负，容许误差 $`0.9^k`$，答案既不是原价 $`\sqrt2`$，也不是任意次指数误差都能到的 $`4-2\sqrt2`$。这里把中间一整段补齐。另见[容差尺程序](tolerance_cost.py)与[有理夹界](tolerance_cost.txt)。主要工具是多项式的**两个同时有效的上界**：一份由逐阶误差给出，在所有角度有效；另一份由希望达到的延拓代价给出，只管虚轴。把它们放到一个扇形的两边。

## 1　结论

按[次指数文 §1](subexponential_tolerance.md)，$`M_k=\sum_{n\ge1} n^k/n!`$，$`J(c)`$ 对应的零点导数为 $`k!M_k c_k`$。给定非空有限相位和

```math
 s_k=\sum_{j=1}^p a_j e^{ik\theta_j},\quad a_j\ne0,\qquad
 \vartheta=\min_j\arcsin|\sin\theta_j|\in[0,\pi/2].
```

相同相位先合并。允许有限前缀例外。设非负 $`\epsilon_k`$ 最终为正且

```math
 \epsilon_k\to0,\qquad \lim_{k\to\infty}\epsilon_k^{1/k}=\rho\in[0,1].
```

则

```math
 \boxed{\quad
 \min_{|c_k-s_k|\le\epsilon_k\ \forall k} J(c)
 = D(\rho,\vartheta)
 :=\frac{2\cos\tau}{1+\sin(\vartheta-\tau)},\qquad
 \tau=\min\{\arccos\rho,\ \vartheta,\ \pi/2-\vartheta\}.
 \quad}                                                           \tag{1}
```

初项可任意指定为原值。实串的改动和函数都可取实。最低值由一条在固定双侧邻域达到此统一率的函数给出，可进一步使它在零点之外实解析。若原导数统一另乘 $`d^k`$，$`d>0`$，答案乘 $`d`$。

**已有部分。** 取 $`t=\tan\tau`$，[次指数文 §5 式 (4)](subexponential_tolerance.md)的下界就是 (1)，因

```math
 \sqrt{1+t^2}+\sin\vartheta-t\cos\vartheta
 =\frac{1+\sin(\vartheta-\tau)}{\cos\tau}.
```

$`\rho=1`$ 用该文的次指数构造。$`\rho\le\max(\cos\vartheta,\sin\vartheta)`$ 时，(1) 正是[零误差的原价](vertical_boundary.md)，直接选 $`c=s`$。下文只需证严格中间档的上界。

固定 $`\rho`$ 时，$`D(\rho,\vartheta)`$ 随 $`\vartheta`$ 非增：在 $`\tau`$ 固定段分母递增，另两段分别是 $`2\cos\vartheta`$ 和 $`1/\sin\vartheta`$，交界处相接。所以只需对一个相位证上界，给各项分配 $`\epsilon_k/(p|a_j|)`$ 再相加；有限前缀可用多项式改回。利用共轭和 $`x\mapsto-x`$，只须考虑 $`s_k=e^{ik\theta}`$，

```math
 0<\theta<\pi/2,\qquad 0<\tau=\arccos\rho<\min(\theta,\pi/2-\theta).
```

## 2　两个预算和一个临界角

记 $`s(r)=\sqrt{r\log(e+r)}`$（区别于序列 $`s_k`$），

```math
 \gamma=\theta-\tau>0,\quad \omega=\pi/2-\gamma,\quad
 A=\sqrt{2/\rho},\quad \sigma=A\cos(\omega/2)=\sqrt{2/D(\rho,\theta)}.
```

则 $`0<2\tau<\omega`$。将有限个零误差先改成正数，最后再还原对应的导数。对多项式 $`P(z)=\sum p_kz^k`$，取两项约束

```math
 U(P)=\sum_k |p_k| k!M_k\frac{\epsilon_k}{(k+1)^2}\le1,
 \qquad V(P)=\sup_{t\in\mathbb R} e^{-\sigma s(|t|)+b(|t|)}|P(it)|\le1,      \tag{2}
```

其中连续 $`b(r)=o(s(r))`$ 稍后选定，不依赖 $`P`$。要证有统一常数

```math
 \left|\mathcal L(P)\right|=\left|\sum_k p_k k!M_k e^{ik\theta}\right|\le C. \tag{3}
```

由 $`U`$ 得到每个方向都有的界

```math
 \log|P(z)|\le (A+o(1))s(r),\qquad r=|z|\to\infty.                        \tag{4}
```

确实，对任意固定 $`0<q<\rho`$ 有 $`\epsilon_k\ge c_q q^k`$。取任意正整数 $`n`$，用 $`M_k\ge n^k/n!`$，则

```math
 |P(z)|\le c_q^{-1} n!\sum_{k\ge0}\frac{(k+1)^2}{k!}
 \left(\frac r{qn}\right)^k
 = c_q^{-1} n!\,(x^2+3x+1)e^x,\qquad x=r/(qn).
```

取 $`n=\lfloor\sqrt{2r/(q\log r)}\rfloor`$，$`n\log n`$ 和 $`x`$ 的主项都是 $`s(r)/\sqrt{2q}`$。先取上极限再令 $`q\uparrow\rho`$，即得一致的 (4)。在任意固定圆盘亦有与次数无关的常数界。

## 3　用很慢的解析修正同时照顾两条边

将 (4) 写成 $`\log |P(z)|\le(A+e_0(r))s(r)`$，其中非负 $`e_0(r)\to0`$，对满足 $`U\le1`$ 的所有多项式统一。取正数 $`R_j\uparrow\infty`$，置

```math
 q(w)=\sum_{j\ge1}\frac{2^{-j}}{1+(w/R_j)^{1/8}},
 \qquad 0\le\arg w\le\omega .
```

取主支。可使对充分大的 $`r`$，

```math
 q(r)\ge \frac{e_0(r)}{\sin(\tau/2)}+\frac1{\sqrt{\log(e+r)}}.              \tag{5}
```

因为右边趋零，先选递增的 $`r_j`$ 使 $`r\ge r_j`$ 时右边至多 $`2^{-j-1}`$，再选 $`R_j\ge r_{j+1}`$，第 $`j`$ 项单独就覆盖 $`[r_j,r_{j+1}]`$。逐项估计实部、模和辐角，有

```math
 q(r)\to0,\qquad \tfrac12 q(r)\le |q(re^{i\eta})|\le2q(r),\qquad
 -\eta/8\le\arg q(re^{i\eta})\le0,\quad 0\le\eta\le\omega.
```

令 $`\alpha=\pi/2-\tau/2`$，定义

```math
 F(w)=(A+e^{i\alpha}q(w))\sqrt w\sqrt{\log(e+w)}.
```

扇形位于右半平面，根号和对数取主支，顶点处连续。对 $`w=re^{i\eta}`$ 一致有

```math
 \operatorname{Re}F(w)
 =s(r)\left[A\cos(\eta/2)+
  \operatorname{Re}\{e^{i(\alpha+\eta/2)}q(w)\}\right]
   +O\left(\sqrt{r/\log r}\right),                                      \tag{6}
```

因为 $`\log(e+w)-\log(e+r)`$ 一致有界。在 $`\eta=0`$ 时余项恰为零。

* 在第一条边 $`\eta=0`$，第二项是 $`\sin(\tau/2)q(r)`$，由 (5) 足够盖住 (4) 的误差。
* 在另一条边 $`\eta=\omega`$，主项系数是 $`\sigma`$。取 (2) 中 $`b(r)=4q(r)s(r)`$，它仍是次阶量。由 (5)(6)，$`\log |P(e^{i\gamma}w)|\le \sigma s(r)-b(r)\le\operatorname{Re}F(w)`$ 对充分大 $`r`$ 成立。
* 在目标射线 $`\eta=2\tau`$，第二项的相位落在 $`[\pi/2+\tau/4,\pi/2+\tau/2]`$，实部至多 $`-\frac12\sin(\tau/4)q(r)`$。因此这次有**严格负余量**，至少是常数乘 $`\sqrt r`$。

在扇形两边，$`P(e^{i\gamma}w)e^{-F(w)}`$ 有共同常数界。在大圆弧上，对每个固定多项式，它一致趋零，因为 $`A\cos(\eta/2)`$ 有正下界而 $`q(r)\to0`$。用最大模原理（小圆弧可由固定圆盘界控制）即得全扇形的统一界，常数不依赖多项式。代入目标射线，$`A\cos\tau=\sqrt{2\rho}`$，某个固定 $`\kappa>0`$ 使

```math
 |P(re^{i(\theta+\tau)})|
 \le C\exp\{\sqrt{2\rho}\,s(r)-\kappa\sqrt r\}.                         \tag{7}
```

修正的必要性在于：$`\epsilon_k^{1/k}\to\rho`$ 没有规定速度，不能把 (4) 的余项直接当成 $`O(\sqrt r)`$。

## 4　转动积分射线并拆分泛函

对每个多项式，按 $`k!=\int_0^\infty e^{-u}u^kdu`$ 写出泛函，积分射线转过 $`\tau<\pi/2`$：

```math
 \mathcal L(P)=e^{i\tau}\sum_{n\ge1}\frac1{n!}
 \int_0^\infty e^{-u e^{i\tau}}P(nu e^{i(\theta+\tau)})\,du.
```

绝对可和性见下。由 (7)，积分模按常数倍估计的指数为

```math
 -\rho u+\sqrt{2\rho}\,s(nu)-\kappa\sqrt{nu}.
```

对充分大的固定 $`K`$、充分大的 $`n`$，$`u\ge Kn\log n`$ 时前两项合计至多 $`-\rho u/2`$，因 $`s(nu)/u`$ 递减且在左端趋于 $`\sqrt{2/K}`$。其余部分令 $`H_n=\log(e+Kn^2\log n)=2\log n+O(\log\log n)`$，对 $`\sqrt u`$ 作二次配方，指数至多

```math
 \frac n{4\rho}(\sqrt{2\rho H_n}-\kappa)^2
 \le n\log n-c n\sqrt{\log n}
```

（只在括号为正的充分大 $`n`$ 上用）。除以 $`n!`$ 连同 $`Kn\log n`$ 的长度也能求和。固定小 $`n`$ 用 $`s(nu)=o(u)`$。这就证明 (3)，包含主指数恰抵消的临界点。

令 $`W(t)=\exp[-\sigma s(|t|)+b(|t|)]`$，$`\lambda_k=k!M_k\epsilon_k/(k+1)^2`$。由齐次性，$`\mathcal L`$ 在

```math
 P\longmapsto \big((\lambda_k p_k)_k,\ W(t)P(it)\big)
 \in\ell^1\oplus_\infty C_0(\mathbb R,\mathbb C)
```

的像空间上有界。用复 Hahn–Banach 延拓，再分别限制到两个直和分量，得到有界串 $`z_k`$ 和有界泛函 $`\Lambda`$，使

```math
 \mathcal L(P)=\sum_k z_k\lambda_k p_k+\Lambda(W(t)P(it)).
```

于是 $`f(x)=\Lambda(W(t)e^{itx})`$ 满足

```math
 f^{(k)}(0)=k!M_k\left(e^{ik\theta}-z_k\,\epsilon_k/(k+1)^2\right).
```

这就是所需的改动；$`(k+1)^{-2}`$ 使未知的泛函常数最终不再影响逐阶精度。有限个超限项改回原值，只需加多项式。

对每个 $`\sigma'<\sigma`$ 且 $`\sigma'>0`$，$`W\le C_{\sigma'} e^{-\sigma' s}`$，因此可在一致范数下逐阶求导。[端点多项式检验 §2](endpoint_jets.md)的同一矩估计给 $`D_{\mathbb R}(f)\le2/\sigma^2=D(\rho,\theta)`$。有限项多项式校正不改变任何固定紧区间的增长率。合并各相位，最后可用[离点解析引理](analytic_smoothing.md)保留全部导数、让零点以外处处实解析。证明完成。

## 5　哪些误差表不在结论里

若 $`\epsilon_k^{1/k}`$ 没有极限，分别用严格低于下极限的指数作允许的子预算、用上极限作几何阻碍，可得

```math
 D(\limsup\epsilon_k^{1/k},\vartheta)\le\inf J(c)
 \le D(\liminf\epsilon_k^{1/k},\vartheta)
```

（仍假设 $`\epsilon_k\to0`$，两端按连续性取值）。但没有证明这时哪一边取等。特别是有无穷多项不许改动时，不能仅靠其余项的误差上限直接套用 (1)。

## 6　不只最低值：所有可出现的代价恰好填成闭区间

在第 1 节条件下设 $`J_0=J(s)=D(0,\vartheta)`$，则

```math
 \boxed{\quad \{J(c): |c_k-s_k|\le\epsilon_k\ \forall k\}
  =[D(\rho,\vartheta),\ \max(J_0,2\rho)].\quad}                       \tag{8}
```

该公式是对给定的逐项误差表，不是把许多误差表的答案合并。

**两条简单性质。** 将两份局部实现相加，取略大于各自下确界的增长率，再缩小到共同邻域，可知

```math
 J(u+v)\le\max(J(u),J(v)).
```

当 $`J(u)\ne J(v)`$ 时必取等，因为能反过来相减。再者，若 $`r=\limsup |v_k|^{1/k}`$ 有限，则 $`J(v)\le2r`$，由[两侧延拓](jet_extension.md)各自构造；复串分别取实虚部。若 $`v_k\ge0`$ 则恰为 $`2r`$，由[同号判据](endpoint_jets.md) §5（$`r=0`$ 直接用上界）。

**证明。** 上界由上述性质应用于 $`s`$ 和 $`c-s`$，最低值已由 (1) 取到。若 $`J_0>2\rho`$，所有允许的改动都不改变代价，区间退化。其余情形中，先只花 $`\epsilon_k/2`$ 的预算取到最低值 $`J(c^*)`$；这个新表的根极限仍是 $`\rho`$，且此时 $`\rho>0`$。任取 $`D(\rho,\vartheta)<u\le2\rho`$，令

```math
 v_k=\tfrac12\epsilon_k\left(\frac{u}{2\rho}\right)^k .
```

则 $`J(v)=u`$，$`c^*+v`$ 没有超预算，且代价为 $`u`$。所有这些见证都能用达到对应统一率的函数相加，再按[离点解析](analytic_smoothing.md)处理。因此 (8) 中的每档都可放回真实区间；若 $`s_k=\pm1`$，将容差另截到 $`1/2`$ 只影响有限阶，可让全部符号不变。

**一个更简洁的例子。** 固定两正两负循环，要求对所有 $`k`$，

```math
 |c_k-s_k|\le 10^{-100} e^{-\sqrt{k}}.
```

无改动时代价为 1。对任意 $`1<u\le2`$，直接取 $`c_k=s_k+10^{-100}e^{-\sqrt{k}}(u/2)^k`$，代价即为 $`u`$。这不需要扇形插值或选窗构造。故上轮的离散取值依赖于每一位的绝对值**恰好固定**，而不是仅仅足够接近。
