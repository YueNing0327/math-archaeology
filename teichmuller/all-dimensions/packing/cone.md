# 四环只限制一对相对坐标：一份末端投影与保留位移的首步

**结论。** 取 $`1\lt p\le19/2`$（覆盖 $`p\le R_5`$），四轴定向 $`x\to y\to z\to w\to x`$。若有限网格并 $`S\subset(0,1)^4`$ 满足 $`x\ge z`$ 几乎处处，则
```math
\boxed{\mathcal B_y(D_x)-\mathcal T_{xy}
       + A^*_{yz}+ A_{zw}+ B_{wx}\ \ge\ 4|S|.}\qquad (1)
```
这里沿用[位置行](../../binary-transfer/rank-chain.md)的记号：$`D_i`$ 为非空 $`i`$ 线底集，$`E_i`$ 为非空且不是从零起单段的坏线底集；$`A_{ij}=\mathcal B_j(D_i)+\mathcal B_j(E_i)-\mathcal T_{ij}`$，星号表示把原核换成折扣核，$`B_{ij}`$ 表示不扣核。坐标可整体循环换名。

所以在 $`x=x_2,y=x_3,z=x_4,w=x_1`$ 且 $`x_2\ge x_4`$ 时，[混合四环问题 (4)](../independent/homogeneous.md) 通过，完全不限制 $`x_1,x_3`$ 的相对大小。$`x`$ 行的第二份投影没用。若**同一根轴始终最大**，取它为 $`x`$，则 $`\mathcal T_{wx}=0`$，四条边都可以扣折扣核。不要求投影无孔。这里不把一般形状切成几块求和：切割会改变真实截线，可能重复使用同一份投影。

本证明的核心是下面的三维不等式 (2)。通常最大坐标层的末端会要求两份投影；这里仅留一份，另一笔由首步保留真实位置来代替。关键是尾部不只给 $`2\sqrt r`$，还同时支付至少一半的中间角度费。

## 1. 三维不等式如何接回四环

一维上写
```math
 B(I)=\int_I v\,dv+|I|^2/2=|I|^2+\Delta(I),\qquad
 \Delta(I)=\int_I d_I(v)\,dv,\qquad d_I(v)=|(0,v)\setminus I|.
```
$`\mathcal B_j`$ 是在底集上逐 $`j`$ 线计算 $`B`$ 后积分。令 $`\gamma=1-1/p`$，
```math
\omega_p(q)=\gamma[1-(1-q)^p],\qquad T_p(q)=(1-q)\omega_p(q),\qquad
K^t(I)=\int_{(0,t)\setminus I}\omega_p(|I\cap(u,t)|/t)\,du.
```
$`\mathcal T_{ij}`$ 在每个 $`x_i=t`$ 的真实 $`j`$ 线上收取 $`K^t`$ 后积分。折扣核 $`K_*^t`$ 的定义和占据点上界见[位置行 §5](../../binary-transfer/rank-chain.md)，用到它的地方将在 §4 标出。

取任意有界三维网格并 $`U`$，坐标为 $`y,z,w\gt0`$，只要求 $`z\le1`$。定义
```math
 \phi(q)=\begin{cases}q,&q\le1,\\1+\log q,&q\ge1,\end{cases}
 \qquad
 \psi(h)=\begin{cases}1/h,&h\le1,\\1-\log h,&h\ge1.\end{cases}
```
$`I_{z,w}`$ 为 $`y`$ 向真实行，$`h`$ 为 $`w`$ 向真实截长，$`\mathcal K_y(U)=\int K^1(I_{z,w})\,dz\,dw`$。定义保留位置的行价
```math
 C(I)=\int_I\phi(|I|+d_I(v))\,dv .
```
当 $`I\subset(0,1)`$ 时，$`C(I)=B(I)`$。在 $`U`$ 上要证
```math
\begin{aligned}
 &\int C(I_{z,w})\,dz\,dw
 + A^*_{yz}+\mathcal B_w(D_z)+\mathcal B_w(E_z)+\int_U\psi(h)\\
 &\hspace{12mm}\ge 4|U|+\mathcal K_y(U).
\end{aligned}\qquad (2)
```
$`\int_U\psi(h)`$ 在 $`h\le1`$ 的每条非空 $`w`$ 线上给出一份投影，长线则按第二支修正。

先假定 (2)。对 (1) 的原四维 $`S`$，记真实 $`x,w`$ 截长为 $`l,h`$。将 $`B(J)`$ 写成 $`\int_J(v+|J\cap(v,\infty)|)\,dv`$，于是 $`\mathcal B_y(D_x)+\mathcal B_x(D_w)`$ 是在 $`S`$ 上积分 $`R_y/l+R_x/h`$，其中 $`R_y`$ 是 $`y`$ 加 $`D_x`$ 相应 $`y`$ 线在本点右侧的长度，$`R_x`$ 同理。$`R_y\ge q:=|I|+d_I(y)`$，$`I`$ 为真实 $`y`$ 线；$`R_x\ge\max(x,l)`$。置 $`u=\max(1,l/x)`$，则
```math
 \frac{R_y}l+\frac{R_x}h
 \ge\left[\frac{q/x}u+\log u\right]+\left[\frac u{h/x}-\log u\right]
 \ge\phi(q/x)+\psi(h/x).
```
两个方括号分别在 $`u\ge1`$ 上取下确界即可。此处只合计两笔主投影，不对每条边各自作替换。

固定 $`x`$，将其余三轴各除以 $`x`$，取所得截片为 $`U`$。由 $`z\le x`$，归一化的 $`z`$ 不超过 1。右边两项沿相应真实线积分，归一化后正好给出 (2) 左边的首末项。$`\mathcal B_x(E_w)`$ 只用一阶矩 $`\int_{E_w}x`$ 即足付 $`\mathcal T_{zw}`$，因为只有坏 $`w`$ 线需付，且 $`K^z\le z\le x`$。其余项均是固定 $`x`$ 后的真实截片价格。将 (2) 乘 $`x^3`$ 并对 $`x`$ 积分即得 (1)。

## 2. 尾部多支付一笔角度费

固定 $`y\gt0`$，在 $`(z,w)`$ 平面把真实 $`z`$ 行记作 $`J_w`$，长度 $`r=r(w)`$。$`D,E`$ 在本节暂指这些行的非空、坏行底集，长度分别为 $`a,b`$。全片在 $`z`$ 轴投影为 $`P_0`$，长 $`P`$，其中最长贴底初段长 $`t`$，记 $`e=P-t`$。定义
```math
 c(r)=\begin{cases}0.50,&r<0.38,\\0.85,&r\ge0.38.\end{cases}
```
则
```math
 B(D)+B(E)+P\ \ge
 \int_D[2\sqrt r+c(r)K^y(J_w)]\,dw+(a-1)_+^2. \qquad (3)
```
注意这里是**原核**。若 $`y\gt1`$，因 $`J_w\subset(0,1)`$，有 $`K^y(J_w)\le K^1(J_w)`$；证明 (3) 时可将核的尺度截到 1，以下按 $`y\le1`$ 写。由 $`B(D)+B(E)\ge a^2+b^2`$，只需对好行、坏行分别估计。

好行至多要求 $`2\sqrt t`$。对坏行，位于 $`P_0`$ 内的空点收费至多 $`\gamma(P-r)\le2(\sqrt P-\sqrt r)`$。外部空点的收费 $`K_{\mathrm{out}}`$ 显然至多 $`\gamma(1-P)`$。若 $`y\gt t`$，令 $`v=|P_0\cap(t,y)|\le e`$，则
```math
 K_{\mathrm{out}}\le (y-t-v)\omega_p(v/y)
 \le(1-t-v)\omega_p(v)
 \le (1-t)T_p(v)\le1.62(1-t)\sqrt e .
```
第二步因固定 $`t,v`$ 时首个表达式对 $`y\ge t+v`$ 非减，用 $`\omega_p(q)\ge q\omega'_p(q)`$ 即得。$`y\le t`$ 时外部费用为零。最后的标量界见 §6。

* 若 $`t\ge P/2`$，则 $`c(r)K_{\mathrm{out}}\le 2(2-\sqrt2)\sqrt e`$。低段用 $`0.50\cdot1.62`$；高段 $`t\ge0.19`$，用 $`0.85\cdot0.81\cdot1.62`$。因 $`t\ge e`$，有 $`\sqrt P-\sqrt t\le(\sqrt2-1)\sqrt e`$，故坏行至多要求 $`2\sqrt t+2\sqrt e`$。合计 $`2a\sqrt t+2b\sqrt e`$，从 $`a^2+b^2+P`$ 扣除后剩余 $`(a-\sqrt t)^2+(b-\sqrt e)^2\ge(a-1)_+^2`$。
* 若 $`t\le P/2`$，好行至多要求 $`\sqrt{2P}`$，坏行至多要求 $`2\sqrt{2P}`$。验证后者只须 $`cK_{\mathrm{out}}\le2(\sqrt2-1)\sqrt P`$；低段用 $`0.81\sqrt e`$，高段用 $`0.85\gamma(1-P)`$ 和 $`P\ge0.38`$。合计 $`(a+b)\sqrt{2P}`$，同样配方后剩余至少 $`(a-\sqrt{P/2})^2\ge(a-1)_+^2`$。

在本平面上 $`h=h(z)\le a`$，且 $`h\gt1`$ 时 $`1-h\psi(h)=1-h+h\log h\le(h-1)^2`$。故将 $`P`$ 换成 $`\int_{P_0}h\psi(h)\,dz`$ 至多损失 $`P(a-1)_+^2\le(a-1)_+^2`$，由 (3) 的最后一项足付。

## 3. 首步需要支付什么

将修正后的 (3) 对 $`y`$ 积分，左侧正是 (2) 左边末三项之和。现在逐张固定 $`w`$ 的 $`(y,z)`$ 平面处理。**以下 $`D,E`$ 改指 $`y`$ 行 $`I_z`$ 的非空、坏行底集**，写 $`L=|D|,\ b=|E|`$，$`s=|I_z\cap(0,1)|,\ e=|I_z\cap(1,\infty)|`$，$`J_y`$ 为 $`z`$ 列，$`r=|J_y|`$。空平面略去。由 (3) 及 $`K_*^y\le K^y`$，只要证明
```math
\begin{aligned}
 B(D)+B(E)
 &+\int_D[C(I_z)-4(s+e)-K^1(I_z)]\,dz\\
 &+\int_0^\infty [2\sqrt r-(1-c(r))K_*^y(J_y)]\,dy\ \ge\ 0 .
\end{aligned}\qquad (4)
```

令 $`q=r/L`$。对 (4) 的列角度，先处理 $`D`$ 内的空点，原核费用已不超过 $`(L-r)\omega_p(q)`$。确实，若 $`v=|J_y\cap(0,y)|`$ 满足 $`v/y\le q`$，只用内空点总长；否则连全部费用也至多 $`v\,T_p(v/y)/(v/y)\le r\,T_p(q)/q`$，因为 $`T_p(u)/u`$ 非增。空列不收费。由
```math
 2\sqrt r-\frac{2r}{\sqrt L}
 =(L-r)\frac{2\sqrt q}{(1+\sqrt q)\sqrt L},
```
这笔差额足以支付内空点的 $`(1-c)`$ 倍。在 $`q\le0.1`$ 用 $`\omega_p(q)\le8.5q`$，在 $`q\ge0.1`$ 用 $`\omega_p(q)\le17/19`$。且 $`r\ge0.38`$ 时，由 $`q\ge0.38`$ 和 $`1-c=0.15`$，**还剩至少 $`0.6(L-r)`$**。

将 $`2r/\sqrt L`$ 移回逐行计，设 $`\lambda=2-1/\sqrt L`$。扣除内空点后，每根真实行要求
```math
 2\lambda(s+e)-C(I_z)+K^1(I_z). \qquad (5)
```
外空点费用另用 $`\Delta(D),\Delta(E)`$ 支付，净额与 (5) 合并后可用的是 $`L^2+b^2`$ 及所留的列余额。将 $`I_z`$ 截到 $`(0,1)`$ 后记为 $`I_0`$。每个前段空点右侧若有 $`v`$ 长的前段占据，则它在 $`\Delta(I_0)`$ 中正贡献 $`v`$，所以
```math
 K^1(I_z)-\Delta(I_0)
 \le(1-s)\max_{0\le v\le s}(\omega_{19/2}(v)-v)
 \le0.6(1-s). \qquad (6)
```
好行左侧为零。

**去掉 $`y\le1`$ 的限制。** 对 $`I_0`$ 上的点，$`\phi`$ 的自变量由不超过 1 的 $`s+d_{I_0}`$ 增加 $`e`$，故增量至少 $`\log(1+e)`$。对 $`I_z`$ 在 1 以后的点，自变量至少 $`1+e`$。所以
```math
 C(I_z)\ge s^2+\Delta(I_0)+e+(s+e)\log(1+e).
```
对任意 $`\alpha\le2`$ 还有
```math
 (\alpha-1)e-(s+e)\log(1+e)
 \le \tfrac12(\alpha-1-s)_+^2 . \qquad (7)
```
左边关于 $`e\ge0`$ 凹，在 $`e=1-s`$ 的导数为 $`\alpha-1-\log(2-s)-1/(2-s)\le0`$，故只看 $`e\le1-s`$。此时用 $`\log(1+e)\ge e-e^2/2`$、$`s+e\le1`$ 再配方即可。因此凡每行向高段索取 $`\alpha e`$（含 (5) 的 $`2\lambda e`$），扣除 $`C`$ 的高段增量后只需 (7) 的右侧。好行有 $`e=0`$ 或 $`s=1`$，所以好行无须补此项。

## 4. 短投影 $`L\le0.5`$

只在这里需要折扣核。按[位置行 §8.2](../../binary-transfer/rank-chain.md)对 $`D`$ 外的空点放开封顶，交换空点与占据点积分，费用（含 $`1-c\le1/2`$）至多为
```math
 \frac12\int_D d_D(z)J_z(I_z)\,dz,\qquad
 J_z(I)=\int_{I\cap(z,\infty)}\frac{\omega_p(1-z/y)}{y-z}\,dy .
```
因 $`d_E\ge d_D`$，扣两份投影位移后，每行额外要求至多 $`z[J_z/2-1-\mathbf1_E(z)]_+`$。定义
```math
 H(u)=\frac{17}{19}\int_0^u\frac{1-(1+v)^{-19/2}}v\,dv.
```
若好行的 $`s+e\gt z`$，有 $`J_z\le H((s+e)/z-1)`$，否则好行 $`J_z=0`$。坏行将积分窗口移到 $`z`$ 之后（被积函数非增），得 $`J_z\le H((s+e)/z)`$。由 §6 的上切线
```math
 H(u)\le 2.4+0.4u,\qquad H(u)\le4+0.07u,
```
故好行额外要求不超过 $`0.2(s+e)`$，坏行不超过 $`0.035(s+e)`$。

写 $`W(s)=(17/19)[1-2(1-s)^{10}/(2-s)]\ge\omega_{19/2}(s)`$。令 $`T=T_{19/2}`$。好行取 $`\alpha=2\lambda+0.2\le2`$，含额外费用的总要求至多
$`G=(2.1-1/\sqrt L)_+^2`$；坏行取 $`\alpha=2\lambda+0.035`$，由 (5)–(7) 总要求至多
```math
 \tfrac12(\alpha-1-s)_+^2+\begin{cases}
 T(s)+(3.035-2/\sqrt L)s,&s\le0.2,\\
 0.6+(3.435-2/\sqrt L)s-s^2,&s\ge0.2 .
 \end{cases}\qquad (8)
```
当 $`L\le0.32`$ 时 $`\alpha\lt1`$，高段补项为零。第一段用了 $`\omega'_{19/2}(0.2)\ge1`$，故 (6) 中最大值在 $`s`$ 取到。

**$`L\le0.225`$。** 此时 $`G=0`$。由 $`\inf_{L\gt0}(2L+2s/\sqrt L)=6(s/2)^{2/3}`$，要使 (8) 不超过 $`2L`$，只需依次验证
```math
 s\left[(1-s)W(s)/s+3.035\right]^3\le54,\qquad
 (0.6+3.435s-s^2)^3\le54s^2.
```
这两段见 §6，首式 $`s=0`$ 按右极限取值。总要求不超过 $`2Lb\le L^2+b^2`$。

**$`0.225\le L\le0.5`$。** 令
```math
 J=\begin{cases}
 0.44+0.2(4.16-2/\sqrt L)_+,&0.225\le L\le0.32,\\
 0.6+(1.72-1/\sqrt L)_+^2,&0.32<L\le0.5 .
 \end{cases}
```
第一段用 $`T`$ 在 $`0.15`$ 的切线得到 $`T(s)\le0.44+1.16s`$；(8) 的第二支在 $`s\ge0.2`$ 非增，取 $`s=0.2`$ 也不超 $`J`$。第二段直接用 (6)，要求不超过 $`0.6+(\alpha-0.6)s-s^2+(\alpha-1-s)_+^2/2`$。因 $`\alpha\le1.4`$，有 $`\alpha-1\le(\alpha-0.6)/2`$，故最后的正部可由配方余量 $`[s-(\alpha-0.6)/2]^2`$ 支付；若 $`\alpha\lt0.6`$，则直接用 $`0.6`$。由此坏行至多要求 $`J`$，总要求不超过 $`LG+b(J-G)`$。故只需
```math
 L(L-G)\ge(J-G)_+^2/4 .\qquad (9)
```
两段均由 §6 的有理证书核对。

## 5. 长投影 $`L\ge0.5`$

以下连原核都成立。低列 $`y\le1`$ 仍按 §3 为内空点结账。**高列 $`y\gt1`$ 另作整体处理**，不再从这些列领取内空点余额。令 $`d=1-\lambda=1/\sqrt L-1`$。高列有 $`K^y(J_y)\le K^1(J_y)\le T_p(r)`$，并且
```math
 2\sqrt r-(1-c(r))T_p(r)\ge (1+1/\sqrt L)r=2r/\sqrt L-dr .
```
当 $`r\ge0.38`$，用 $`\sqrt r/(1+\sqrt r)\ge0.15\gamma`$ 得左边至少 $`\sqrt r+r`$。当 $`r\le0.2`$，由 $`T_p(r)\le1.62\sqrt r`$，左边至少 $`1.19\sqrt r\ge(1+\sqrt2)r`$。中间段用 $`T_p(r)\le\gamma(1-r)`$，只需检查凹函数 $`2\sqrt r-\gamma(1-r)/2-(1+\sqrt2)r`$ 在两端非负。于是 (5) 高段系数从 $`2\lambda`$ 改成 $`\alpha=2\lambda+d=1+\lambda`$ 就已经覆盖了高列的全部费用。

对低列外空点，仿照[位置首步 §2](../../recursive-transfer/rank-first.md)，对 $`u\in(0,1)\setminus D`$ 写 $`a=|D\cap(u,1)|`$，$`v=u+a`$。每个 $`y\in(u,1)`$ 所见右侧占据长至多 $`\min(a,y-u)`$。其原核费用至多
```math
 \int_u^v\omega_p(1-u/y)\,dy+(1-v)\omega_p(a/v)
 =a+(\gamma-v)[1-(1-a/v)^p].
```
实际仅需该上界的一半。$`\Delta(D)`$ 在此空点可付 $`a`$，若 $`v\ge\gamma`$ 即无净额。否则由 $`v\ge L\ge0.5`$ 有 $`v\ge\gamma-v`$。置 $`t=1-a/v`$，扣款后净额至多 $`(\gamma-v)(t-t^p)/2\le0.36(\gamma-v)`$，因为 $`t-t^{10}\le0.72`$（最大点 $`10^{-1/9}\lt0.8`$）。在外空点上 $`v=L+d_D(u)`$ 遍历 $`[L,1]`$，故总净额至多 $`0.18(0.895-L)_+^2`$。

由 (5)–(7) 及高段系数修正，好行要求至多 $`\lambda^2-(s-\lambda)^2`$；坏行则至多
```math
 \lambda^2-\tfrac12(s-\lambda)^2+0.6(1-s)
 \le\lambda^2+0.6d+0.18.
```
于是 $`0.5\le L\le0.78`$ 时，对 $`b`$ 配方后只须
```math
 L(L-\lambda^2)\ge (0.6d+0.18)^2/4+0.18(0.895-L)_+^2. \qquad (10)
```
由 §6 核对。

**$`L\ge0.78`$。** 由 $`d\le0.14`$ 和 $`1-L\le2d`$，
```math
 L(L-\lambda^2)-0.18(0.895-L)_+^2\ge [L^2(2-d^2)-0.72]d^2\ge0.48d^2.
```
若 $`b\ge0.27`$，则 $`b^2\ge b(0.6d+0.18)`$，已足够。若 $`b\le0.27`$，记 $`j=|\{y\in(0,1):r(y)\lt0.38\}|`$，包括空列。对 $`r\ge0.38`$ 的低列，§3 留下的 $`0.6(L-r)`$ 可以支付 (6) 在这些列上的空点费用：每个空点只要求 $`\omega_p(v)-v\le0.6`$。其余低列仅坏行可能需要费用，至多为 $`0.6bj`$。坏行剔除 (6) 后的要求不超过 $`\lambda^2`$。

另一方面，每个 $`r\lt0.38`$ 的低列至少有 $`L-b-0.38\ge0.13`$ 长的好行缺席。若 $`j\gt0`$，对每个 $`\varepsilon\gt0`$ 都有这样的列 $`y\lt1-j+\varepsilon`$。因好行是初段，缺席的好行全部满足 $`s\le y`$。令 $`\varepsilon`$ 降到零得
```math
 \int_{D\setminus E}(s-\lambda)^2\,dz\ \ge\ 0.13(j-d)_+^2.
```
$`j=0`$ 时显然也成立。该平方本来就在好行的 $`\lambda^2-(s-\lambda)^2`$ 中。最终只需
```math
 0.48d^2+b^2+0.13(j-d)_+^2\ \ge\ 0.6bj.
```
这由 $`j\le d+(j-d)_+`$，再用 $`0.6^2(1/0.48+1/0.13)\le4`$ 即得。至此证明 (4)，也就证明了 (2) 和 (1)。

## 6. 连续标量证书

[复算文件](verify_cone.py) 用 Python 标准库的有理数与整数平方根。运行 `python -B verify_cone.py`。这不是在离散点上试验。

* $`\omega_p\le\omega_{19/2}\le W`$，因为 $`\sqrt{1-s}\ge2(1-s)/(2-s)`$。$`W`$ 递增且凹（$`u^{10}/(1+u)`$ 在 $`u\ge0`$ 递增凸），故 $`h(s)=(1-s)W(s)/s`$ 递减，于零点补 $`8.5`$。对闭区间 $`[a,b]`$，$`b h(a)^2`$ 上界 $`T_p(s)^2/s`$，$`W(b)-a`$ 上界 $`\omega_p(s)-s`$；§4 两个立方不等式分别取 $`b[h(a)+3.035]^3`$ 和 $`(0.6+3.435b-a^2)^3`$ 为左侧上界，右侧用下界。
* 按[前缀证明 §5](../../recursive-transfer/prefix.md)，令 $`z=1/(1+u)`$。由 $`1-(1+u)^{-1/2}\le u/2`$ 将 $`H`$ 放大为凹函数
```math
 F(u)=\frac{17}{19}\left[\log(1+u)+\sum_{j=1}^8\frac{1-z^j}j+\frac{1-z^8}{16}\right],\qquad
 F'(u)=\frac{17}{19}\left[\frac{1-z^9}u+\frac{z^9}2\right].
```
在 $`u=2.4,13`$ 处作上切线得到 §4 两式。对数用 $`q=u/(2+u)`$ 的正项展开，保留至 $`q^{99}`$，余项至多 $`2q^{101}/[101(1-q^2)]`$。$`T`$ 的切线斜率及 $`\omega'_{19/2}(0.2)`$ 用正数平方比较。
* 对 (9)–(10)，在 $`[a,b]`$ 内以 $`1/\sqrt b`$ 向下、$`1/\sqrt a`$ 向上保留到 $`10^{-12}`$，同时包住 $`1/\sqrt L`$。各单调因子分别取不利端点，如 $`L^2-LG`$ 用 $`a^2-bG(b)`$，$`(J-G)_+`$ 用 $`(J(b)-G(a))_+`$。未能证实时对半分割。所有十进小数均为精确有理数。

| 检验 | 通过闭区间数 | 最大深度 |
|---|---:|---:|
| $`T_p(s)\le1.62\sqrt s`$ | 61 | 10 |
| $`\omega_p(s)-s\le0.6`$ | 19 | 7 |
| §4 两个立方不等式 | 214、17 | 11、6 |
| (9) 两段 | 12、26 | 4、7 |
| (10) | 92 | 8 |

本篇没有证明任意四维面片的混合四环不等式。特别是 $`x\lt z`$ 时，(2) 不再直接适用于固定 $`x`$ 的整张归一化截片。
