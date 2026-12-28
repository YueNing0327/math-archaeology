# 两个积分各转一半：连续阶乘矩的双侧延拓

[上一轮的单射线方法](phase_rotation.md) · [端点多项式检验](endpoint_jets.md)

例如每步转 $`30^\circ`$。把正整数上的阶乘和换成连续积分，就能把双侧增长率从离散例的 $`\sqrt3\,d`$ 压到 $`4d/3`$。这里有一条**写得出公式**的延拓：两个积分各转 $`30^\circ`$，刚好把 $`30^\circ+30^\circ+30^\circ`$ 送到虚轴。两边都能用同一条函数，不必在零点另作拼接。

以下只证明上界和临界取到。关键差别是连续积分中的 $`u`$ 也可以转动；不能只凭矩的大小相近，把这一步搬回整数求和。

## 1　结论

置

```math
 N_k=\int_0^\infty\frac{u^k}{\Gamma(1+u)}\,du,\qquad
 a_k=k!N_k d^k e^{ik\theta},\qquad d>0,\ \theta\in\mathbb R .
```

按[端点判据 §2](endpoint_jets.md)的记号，$`J(a)`$ 是实现全部零点导数 $`f^{(k)}(0)=a_k`$ 的双侧光滑函数的局部增长率下确界，允许复函数。用 $`W_k=N_k`$ 或沿用原来的 $`W_k=M_k=\sum_{n\ge1}n^k/n!`$ 均有

```math
 \boxed{\quad J(a)\le
 \limsup_{k\to\infty}\left(
 \frac{\sup_{x\in\mathbb R}|f^{(k)}(x)|}{k!W_k}
 \right)^{1/k}
 \le D_*:=\frac{2d}{1+|\sin\theta|}.\quad}                      \tag{1}
```

这里 $`f`$ 是下面**同一条固定函数**，在 $`\mathbb R\setminus\{0\}`$ 还实解析。两个归一化分别成立；这里只需各矩的根下界，不需预设 $`N_k/M_k\to1`$。$`d=0`$ 时取常数 $`N_0`$，约定零次幂为 1。

## 2　显式延拓：把两个自由角度平分

选 $`\varepsilon\in\{1,-1\}`$ 和 $`|\beta|\le\pi/4`$ 使

```math
 e^{i(\theta+2\beta)}=i\varepsilon,\qquad q=\cos\beta.
```

即转到较近的虚半轴，等距时任选。于是 $`\cos(2\beta)=|\sin\theta|`$，
$`q^2=(1+|\sin\theta|)/2`$，特别地 $`q\ge 1/\sqrt2`$。定义

```math
 \begin{aligned}
 f(x)
 &=e^{2i\beta}\int_0^\infty\int_0^\infty
 \frac{\exp(-v e^{i\beta}+i\varepsilon d x u v)}
      {\Gamma(1+u e^{i\beta})}\,dv\,du\\
 &= e^{2i\beta}\int_0^\infty
 \frac{du}{\Gamma(1+u e^{i\beta})(e^{i\beta}-i\varepsilon d u x)} .
 \end{aligned}                                                   \tag{2}
```

**先定义转后的积分**，不需要假定转前带有 $`\exp(d e^{i\theta}xuv)`$ 的双积分在实轴两侧收敛。

用闭扇形内的 Stirling 公式，对 $`|\psi|\le\pi/4`$ 一致有

```math
 \log\left|\frac1{\Gamma(1+u e^{i\psi})}\right|
 =-u\cos\psi\log u
   +u(\cos\psi+\psi\sin\psi)-\tfrac12\log u+O(1)
 \qquad(u\to\infty).                                            \tag{3}
```

因此 (2) 及对实 $`x`$ 逐阶求导后的积分均绝对收敛，控制函数与 $`x`$ 无关。第二行的分母因子在实轴模至少为 $`q`$；在复平面仅须避开闭射线 $`\{-i\varepsilon e^{i\beta}t:t\ge0\}`$，各紧集上分母模关于 $`u\ge0`$ 有正下界。这证出所述离零解析性。

逐个固定 $`k`$，将 $`u^k/\Gamma(1+u)`$ 和 $`v^k e^{-v}`$ 的积分路径各转过 $`\beta`$。两个被积函数均为整函数，前者远弧由 (3) 控制，后者由 $`\cos\psi\ge1/\sqrt2`$ 控制。于是

```math
 \int_0^\infty\frac{u^k}{\Gamma(1+u e^{i\beta})}\,du
   = e^{-i(k+1)\beta} N_k,\qquad
 \int_0^\infty v^k e^{-v e^{i\beta}}\,dv
   =e^{-i(k+1)\beta}k!.
```

代入 (2)，得

```math
 f^{(k)}(0)=e^{2i\beta}(i\varepsilon d)^k e^{-2i(k+1)\beta}k!N_k
            =k!N_k d^k e^{ik\theta}.
```

**为何平分？** 若两条射线各转 $`\psi_1,\psi_2\in(-\pi/2,\pi/2)`$，且总和把原方向送到任一虚半轴，则

```math
 \cos\psi_1\cos\psi_2
 =\tfrac12[\cos(\psi_1+\psi_2)+\cos(\psi_1-\psi_2)]
 \le\tfrac12(1+|\sin\theta|).
```

下节的逐项模估计中，两次转角各付一个余弦倒数。选较近的虚半轴并平分，恰取上式等号。这只是双射线方法内的最优性，不代替针对任意双侧延拓的下界。

## 3　先直接验增长率

令 $`R_k(\beta)=\int_0^\infty u^k/|\Gamma(1+u e^{i\beta})|\,du`$。由 (2) 第一行，

```math
 \sup_{\mathbb R}|f^{(k)}|\le d^k R_k(\beta)\,\frac{k!}{q^{k+1}} .
```

给定 $`0<p<q`$，由 (3)，倒 Gamma 的模至多为
$`C_p\exp(-p u\log u-u)`$。对大 $`k`$ 取
$`\lambda=p(\log k-2\log\log k)>0`$，有

```math
 R_k(\beta)\le C_p\left(\frac{k}{e\lambda}\right)^k
                 \exp\big(p e^{\lambda/p-1}\big).
```

这是先用 $`u^k e^{-\lambda u}\le(k/(e\lambda))^k`$，再取
$`\lambda u-pu\log u`$ 的最大值，余下只积 $`e^{-u}`$。最后一个指数的对数为 $`o(k)`$。

另一方面，$`t_k=k/\log k`$，在 $`[t_k,t_k+1]`$ 上
$`\log\Gamma(1+u)=k+o(k)`$ 一致成立；取该段作积分下界，或取 $`\lceil t_k\rceil`$ 一项作离散下界，均给
$`W_k^{1/k}\ge(1-o(1))k/(e\log k)`$。所以

```math
 \limsup_k\left(\frac{R_k(\beta)}{W_k}\right)^{1/k}\le 1/p .
```

令 $`p\uparrow q`$，得 (1)，因为 $`d/q^2=D_*`$。取极限时只改变估计参数，没有改变延拓函数。

## 4　加强：临界带次阶补权的多项式检验

取 $`s(t)=\sqrt{|t|\log(e+|t|)}`$，$`\sigma_*=\sqrt{2/D_*}=\sqrt{2q^2/d}`$。对每个固定 $`b>0`$ 和任意复多项式 $`P(z)=\sum c_k z^k`$，都有

```math
 \left|\sum c_k a_k\right|
 \le C_b \sup_{t\in\mathbb R} e^{-\sigma_*s(t)+b\sqrt{|t|}}|P(it)| .
 \tag{4}
```

事实上，记 $`\nu`$ 为 (2) 第一行中

```math
 e^{2i\beta}\frac{e^{-v e^{i\beta}}}{\Gamma(1+u e^{i\beta})}\,dv\,du
```

在 $`t=\varepsilon d u v`$ 下的复测度推前。那么 $`f(x)=\int e^{itx}d\nu(t)`$，$`\sum c_k a_k=\int P(it)d\nu(t)`$。只需证明

```math
 \int e^{\sigma_*s(t)-b\sqrt{|t|}}\,d|\nu|(t)<\infty .
```

在推前之前按绝对值估计。对有界 $`u`$，由 $`s(d u v)=o(v)`$ 一致控制 $`v`$ 尾。对大 $`u`$，由 (3) 只需处理指数

```math
 -q u\log u + O(u)-q v+\sigma_*s(d u v)-b\sqrt{d u v}.
```

当 $`v\ge K u\log u`$，取充分大的固定 $`K`$ 可使 $`\sigma_*s(d u v)\le qv/2`$：左边除以 $`v`$ 随 $`v`$ 递减，在起点趋于 $`\sigma_*\sqrt{2d/K}`$。当 $`0\le v\le K u\log u`$，记
$`L_u=\log(e+dK u^2\log u)=2\log u+O(\log\log u)`$，配方得

```math
 \begin{aligned}
 -qv+\sigma_* s(d u v)-b\sqrt{d u v}
 &\le -qv+(\sigma_*\sqrt{L_u}-b)\sqrt{d u v}\\
 &\le \frac{du}{4q}(\sigma_*\sqrt{L_u}-b)^2\\
 &\le q u\log u-c_b u\sqrt{\log u}.
 \end{aligned}
```

最后一步用 $`d\sigma_*^2=2q^2`$，且 $`\log\log u=o(\sqrt{\log u})`$。首项与倒 Gamma 的主项正好抵消，剩余严格衰减压住 $`O(u)`$ 以及积分区间长度 $`K u\log u`$，故 (4) 成立。

这样还显式给出了临界次阶补权的代表测度。对任意 $`\sigma<\sigma_*`$，无补权的检验也通过，因为 $`b\sqrt{|t|}-(\sigma_*-\sigma)s(t)`$ 有上界。本篇不从这里推出 $`\sigma=\sigma_*, b=0`$ 时的有界性；这与增长率能否由同一条函数取到是两个问题。

## 5　有限叠加

给定有限组复数 $`z_j`$ 和系数 $`C_j`$，写

```math
 a_k=k!N_k\sum_j C_j z_j^k.
```

先合并相同的 $`z_j`$，去掉零系数。$`z_j=0`$ 的贡献是常数 $`C_jN_0`$。其余项按 $`z_j=d_j e^{i\theta_j}`$ 用 (2)，再以 $`C_j`$ 叠加。设

```math
 D_{\max}=\max_{z_j\ne0}\frac{2|z_j|^2}{|z_j|+|\operatorname{Im}z_j|}
```

（空集按 0）。这条函数离零解析，且在全实轴上满足 (1) 中 $`D_*`$ 换成 $`D_{\max}`$ 的界：有限和取模后只是对各项的上界相加，再取 $`k`$ 次根。$`D_{\max}>0`$ 时，(4) 同样成立，用共同的最小 $`\sigma_*=\sqrt{2/D_{\max}}`$ 和任意共同的 $`b>0`$ 即可。若导数列是实数，最后取函数的实部，不损失任何界。
