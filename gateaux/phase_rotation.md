# 转动积分射线：相位型端点数据的尖锐上界

[多项式判据](endpoint_jets.md) · [配套下界](vertical_boundary.md)

同一串正数 $`k!M_kd^k`$，把第 $`k`$ 项乘 $`e^{ik\theta}`$。若不转相位，要把它做成一条光滑曲线在零点的全部导数，双侧增长率至少是 $`2d`$；每步转直角时只需 $`d`$。中间并非按同一个简单分式变化。比如每步转 $`30^\circ`$，精确答案是 $`\sqrt3\,d`$，不是 $`4d/3`$。

关键是在两个不同的平面里分清角度。端点检验只控制多项式在**虚轴**上的大小。我们先把这个界推入半平面，再转动积分变量来利用更好的方向。转到一半会碰到虚轴，那时应当停下。以下为本线推演。

## 1　结论：上界由一条双侧函数达到

设

```math
 M_k=\sum_{n\ge1}\frac{n^k}{n!},\qquad a_k=k!M_kd^k e^{ik\theta},\qquad d>0.
```

令 $`J(a)`$ 为所有双侧光滑复函数 $`f`$ 满足 $`f^{(k)}(0)=a_k`$ 时，局部增长率

```math
 d(f;0)=\inf_{\delta>0}
 \limsup_{k\to\infty}\left(\frac{\|f^{(k)}\|_{[-\delta,\delta]}}{k!M_k}\right)^{1/k}
```

的下确界。对复数列，[端点判据 §2](endpoint_jets.md)的证明只需在最后不取实部。记 $`\vartheta\in[0,\pi/2]`$ 满足 $`\sin\vartheta=|\sin\theta|`$，$`\cos\vartheta=|\cos\theta|`$，置

```math
 D_*=
 \begin{cases}
 2d\cos\vartheta,&0\le\vartheta\le\pi/4,\\
 d/\sin\vartheta,&\pi/4\le\vartheta\le\pi/2 .
 \end{cases}                                                      \tag{1}
```

**本篇证明**存在同一个 $`f\in C^\infty(\mathbb R,\mathbb C)`$，给出全部指定导数，且

```math
 \limsup_k\left(\frac{\sup_{\mathbb R}|f^{(k)}|}{k!M_k}\right)^{1/k}
 \le D_*.
```

因此 $`J(a)\le D_*`$，**不必把等号换成任意稍大的数**。[配套下界](vertical_boundary.md)给出反向，故 $`J(a)=D_*`$，并且下确界取到。在 $`d=0`$ 时，零阶为 $`M_0=e-1`$，其余取零，常数函数即可。

实部、虚部以及有限个这种数据的线性组合，可直接对构造的函数作同样操作，得到不超过相应各 $`D_*`$ 最大值的界。取实值导数列时最后取实部即可。若同一相位的同一列互相抵消，要先合并；本篇的上界本身不需非抵消假设。

## 2　半平面的权重：为什么出现半角

置 $`s(t)=\sqrt{|t|\log(e+|t|)}`$。对 $`\sigma>0`$、$`b\ge0`$ 定义

```math
 L_{\sigma,b}(P)=\sup_{t\in\mathbb R}
              e^{-\sigma s(t)+b\sqrt{|t|}} |P(it)|.
```

$`b=0`$ 就是前轮检验。先把 $`P\ne0`$ 除以 $`L_{\sigma,b}(P)`$。对 $`z=R e^{i\phi}`$，$`R\ge1`$，$`|\phi|\le\pi/2`$，有

```math
 \log |P(z)|\le
 \sqrt2\cos(\phi/2)\big(\sigma s(R)-b\sqrt R\big)
       +C\sigma\sqrt{\frac R{\log(e+R)}} .                        \tag{2}
```

常数与次数、系数无关。

**证明。** 对 $`\operatorname{Re}z=x>0,\ \operatorname{Im}z=y`$ 用右半平面 Poisson 测度

```math
 d\omega_z(t)=\frac{x\,dt}{\pi(x^2+(t-y)^2)} .
```

有 $`\log|P(z)|\le\int\log|P(it)|\,d\omega_z(t)`$。例如用圆盘映射 $`w\mapsto iy+x(1+w)/(1-w)`$，将多项式乘 $`(1-w)^{\deg P}`$ 清分母，在圆心用对数均值不等式；$`\log|1-w|`$ 的边界平均为零。另有

```math
 \int \sqrt{|t|}\,d\omega_z(t)=\sqrt2\,\operatorname{Re}\sqrt z .
```

这是主支根号的实部均值公式：圆盘内先在半径 $`\rho<1`$ 上平均，趋近 1 时以常数乘 $`1+|1-e^{iu}|^{-1/2}`$ 控制即可。

换 $`t=Ru`$，利用

```math
 s(Ru)\le \sqrt{|u|}\,s(R)+
   \sqrt{\frac R{\log(e+R)}}\sqrt{|u|}\,\log^+ |u| .
```

右侧第二项除去 $`R`$ 因子后，对 $`\omega_{e^{i\phi}}`$ 的积分一致有界：$`|u|\le2`$ 上函数有界，外侧密度至多 $`4/(\pi u^2)`$。即得 (2)，边界直接用原假设。$`|z|\le1`$ 时同样得到与 $`P`$ 无关的常数上界。左半平面只需换 $`P(-z)`$。

## 3　由积分矩得到角度的最优选择

用共轭、换 $`P(-z)`$ 可将 $`\theta`$ 化到第一象限，以下直接写 $`\theta=\vartheta`$。对 $`P(z)=\sum c_kz^k`$，

```math
 \mathcal L(P)=\sum_k c_k a_k
 =\sum_{n\ge1}\frac1{n!}\int_0^\infty e^{-t}P(dn e^{i\theta}t)\,dt .
```

对每个 $`n`$ 将积分射线转过 $`\beta`$，$`0\le\beta<\pi/2`$。多项式乘 $`e^{-t}`$ 在该扇形远弧上消失，故

```math
 \mathcal L(P)=e^{i\beta}\sum_{n\ge1}\frac1{n!}\int_0^\infty
    e^{-u e^{i\beta}}P(dn e^{i(\theta+\beta)}u)\,du .             \tag{3}
```

先取 $`\phi=\theta+\beta\le\pi/2`$，记 $`q=\cos\beta>0`$、$`A=\sqrt2\,\sigma\cos(\phi/2)`$。在主尺度 $`u=n\log n\,v`$ 上，(2) 与 $`\log n!=n\log n+O(n)`$ 给出的主指数除以 $`n\log n`$ 为

```math
 -1-qv + A\sqrt{2dv}.
```

关于 $`v\ge0`$ 的最大值为 $`-1+A^2d/(2q)`$。所以要使允许的 $`\sigma`$ 最大，应把

```math
 R(\beta)=\frac{\cos^2((\theta+\beta)/2)}{\cos\beta}
 =\frac{\sec\beta+\cos\theta-\sin\theta\tan\beta}{2}
```

降到最小。求导得

```math
 R'(\beta)=\frac{\sin\beta-\sin\theta}{2\cos^2\beta}.
```

于是 $`\beta_*=\min(\theta,\pi/2-\theta)`$，最小值在两段分别是 $`\cos\theta`$ 和 $`1/(2\sin\theta)`$。端点 $`\theta=0,\pi/2`$ 均取 $`\beta_*=0`$；$`\theta=\pi/4`$ 两式相接，值皆为 $`1/\sqrt2`$。若允许负角或穿过虚轴，半平面估计中的分子要用 $`(1+|\cos(\theta+\beta)|)/2`$。负转角不会比同量正转角好，穿过虚轴后分子不减、分母减小，故上述也已是全体 $`|\beta|<\pi/2`$ 的最优值。

因此 $`D_*=2d R(\beta_*)`$。取

```math
 \sigma_*=\sqrt{2/D_*},\qquad \beta=\beta_*,\quad
 A=\sqrt2\,\sigma_*\cos((\theta+\beta_*)/2),
```

恰有 $`A^2d=2q`$。下面不用主指数猜测积分是否收敛，直接处理这个临界等式。

## 4　临界处只放一笔次阶余量

固定任意 $`b>0`$，按 $`L_{\sigma_*,b}(P)=1`$ 归一。由 (2)，对所有 $`u\ge0`$，$`R=dnu`$，有

```math
 |P(R e^{i\phi})|\le C_b\exp\{A s(R)-b_0\sqrt R\},
 \qquad b_0=b\cos(\phi/2)/\sqrt2>0 .
```

因为 (2) 最后一项为 $`o(\sqrt R)`$，其余有界 $`R`$ 由常数吸收。选充分大的固定 $`K`$，当 $`u\ge K n\log n`$、$`n`$ 充分大时，$`A s(dnu)\le qu/2`$：左边除以 $`u`$ 随 $`u`$ 递减，在起点趋于 $`A\sqrt{2d/K}`$。故这段在 (3) 绝对值之和中可和。

在 $`0\le u\le K n\log n`$ 上，记 $`L_n=\log(e+dK n^2\log n)=2\log n+O(\log\log n)`$。将 $`\sqrt u`$ 视作变量，得到

```math
 \begin{aligned}
 -qu+A s(dnu)-b_0\sqrt{dnu}
 &\le -qu+(A\sqrt{L_n}-b_0)\sqrt{dn u}\\
 &\le \frac{dn}{4q}(A\sqrt{L_n}-b_0)^2\\
 &\le n\log n-c_b n\sqrt{\log n}.
 \end{aligned}
```

最后用 $`A^2 d=2q`$，并且 $`\log\log n=o(\sqrt{\log n})`$。减去 $`\log n!`$ 后，区间长度 $`K n\log n`$ 不影响求和。有限多个小 $`n`$ 直接用 $`s(R)=o(R)`$。证明了

```math
 |\mathcal L(P)|\le C_b L_{\sigma_*,b}(P)\qquad(b>0).             \tag{4}
```

故对每个 $`\sigma<\sigma_*`$，无修正的 $`L_{\sigma,0}`$ 检验都通过，因为 $`(\sigma_*-\sigma)s(t)`$ 最终超过 $`b\sqrt{|t|}`$。

**为什么这足以把同一条函数放到临界率上？** 固定一个 $`b>0`$，令 $`w(t)=e^{-\sigma_*s(t)+b\sqrt{|t|}}`$。借 (4) 将 $`w(t)P(it)\mapsto\mathcal L(P)`$ 延拓为 $`C_0(\mathbb R,\mathbb C)`$ 上的有界复线性泛函 $`\Lambda`$，并置

```math
 f(x)=\Lambda(w(t)e^{itx}).
```

因为每个 $`|t|^k w(t)`$ 都趋零，可在一致范数下任意次求导，$`f^{(k)}(0)=a_k`$。对所有 $`0<\sigma<\sigma_*`$，**这同一个 $`f`$** 满足

```math
 \|f^{(k)}\|_\infty\le C_{\sigma,b}\sup_t |t|^k e^{-\sigma s(t)} .
```

按[端点判据 §2](endpoint_jets.md)的矩估计，除以 $`k!M_k`$ 后取 $`k`$ 次根上极限不超过 $`2/\sigma^2`$。令 $`\sigma\uparrow\sigma_*`$ 得 $`D_*`$，证毕。

**区分两个临界问题。** (4) 给出了实际取到增长率的双侧延拓，并证明无修正检验的上确界至少为 $`\sigma_*`$；结合配套下界才知恰等于它。仅由 (4) 不能说去掉 $`b\sqrt{|t|}`$ 后恰在 $`\sigma_*`$ 也通过。两者不是同一命题；用于原来的 $`J`$ 或开带可实现性时，不需要后者。
