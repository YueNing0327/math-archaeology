# 贴壁反例：第三洞不靠近，也能达到最佳系数

[最佳线性系数稿](interior.md)末尾证明：若三个洞心都留在单位盘内的固定紧子集中，达到最佳系数就迫使第三洞与近对的距离为 $`\varepsilon^{1/2+o(1)}`$，近对总周期为零。这里证明**固定紧子集的条件不能直接删掉**。即使外壁按洞半径计仍趋于无穷远，也能出现另一种达到等号的布局。

## 1. 构型与结论

固定 $`\lambda\ge12`$（取 12 就够了），令
```math
 a=\cosh\lambda,\qquad b=\sinh\lambda,\qquad \kappa=2a-2,\qquad
 \varepsilon=e^{-L},\quad h=\varepsilon^{3/4},\quad Z=1-h,\quad \eta=-\log Z .
```
从单位盘挖去半径均为 $`\varepsilon`$、圆心依次为
```math
 z_0=0,\qquad z_1=Z+a\varepsilon,\qquad z_2=Z-a\varepsilon
```
的三个闭圆盘。洞 1 更靠外壁。令 $`L\to\infty`$，以下所有常数和充分大阈值可依赖固定的 $`\lambda`$，但不依赖于所选最优解。此时 $`h/\varepsilon\to\infty`$，布局最终可行，且
```math
 |z_1-z_2|=(2+\kappa)\varepsilon,\qquad
 \min_i(1-|z_i|)/\varepsilon=h/\varepsilon-a\longrightarrow\infty .
```

在余域中取单值无零点全纯函数 $`f`$，记
```math
 U=\log|f|-\tfrac12\sum_{i=0}^2\log|z-z_i|,\qquad
 E_*=\inf_f\|U\|_\infty,\qquad p_i=n_i-\tfrac12 ,
```
其中 $`n_i`$ 是绕第 $`i`$ 洞逆时针一周的绕数。由[周期变分式](README.md)，最优解存在；$`p_i`$ 是 $`U`$ 的共轭周期除以 $`2\pi`$，反过来任何周期均为半奇整数的有界实调和函数都可用。允许加常数将极差居中，也允许整体取补 $`n\mapsto\mathbf1-n`$，即把误差反号。

**定理。** 当 $`L`$ 充分大时，每个真最优解取补后都有
```math
 \boxed{\displaystyle n=(0,-m,m),\qquad m=\frac{L}{4\lambda}+O_\lambda(1).} \qquad (1)
```
并且
```math
 \boxed{\displaystyle 2E_*=\frac L2+\eta-\frac{b}{2\lambda Z}L\varepsilon
                   +O_\lambda(\varepsilon).} \qquad (2)
```
因此 $`\max_i|p_i|/L\to1/(4\lambda)`$，恰好达到[一般上界](interior.md)。但 $`|z_0-z_1|\to1`$，距离的对数指数为 **0**；在 $`p_0=-1/2`$ 的方向上，$`p_1+p_2=-1`$，不是 0。

为什么选 $`3/4`$？把误差下端移到零后，孤立洞决定的总振幅约为 $`L/2`$。近对借一整圈净通量，在距外壁 $`h`$ 的地方获得 $`\log(h/\varepsilon)=L/4`$ 的背景，正好位于振幅中间。难点是证明真最优解必须这样做，而且会把余下的振幅用在近对的反向绕数上。

## 2. 一个精确到偶极项的竞争者

用盘格林函数和两个近对场
```math
 \begin{aligned}
 G(z,t)&=\log\left|\frac{1-\bar t z}{z-t}\right|,\\
 \Phi(z)&=\tfrac12[G(z,z_1)+G(z,z_2)],\\
 \Psi(z)&=G(z,Z+b\varepsilon)-G(z,Z-b\varepsilon).
 \end{aligned}
```
三个场在外圆上均为零。因为 $`a-b=e^{-\lambda}\lt1`$，$`\Psi`$ 的两个极点各在相应的洞内。局部坐标为 $`w=(z-Z)/\varepsilon`$；取固定 $`B=a+2`$。对 $`|w|\le2B`$、$`s\in\{\pm a,\pm b\}`$，在两洞外有
```math
 G(Z+\varepsilon w,Z+\varepsilon s)
 =\log\frac{1-Z^2}{\varepsilon}-\log|w-s|
 +\log\left|1-\frac{Z\varepsilon(w+s)+\varepsilon^2 sw}{1-Z^2}\right|.
```
末项一致为 $`O_\lambda(\varepsilon/h)`$。于是
```math
 \begin{aligned}
 \Phi(Z+\varepsilon w)
 &=\frac L4+\log(1+Z)-\tfrac12\log|w^2-a^2|
      +O_\lambda(\varepsilon/h)=\frac L4+O_\lambda(1),\\
 \Psi(Z+\varepsilon w)
 &=\chi(w)+O_\lambda(\varepsilon/h),\qquad
 \chi(w)=\log\left|\frac{w+b}{w-b}\right|.
 \end{aligned} \qquad (3)
```
这里 $`|w\pm a|\ge1`$。特别地，$`\Phi`$ 在近对各给周期 $`-1/2`$，相减时能去掉净周期而不在缝隙中引入假极点。由[双极坐标](dipole.md)，$`\chi`$ 在右、左洞分别为 $`\lambda,-\lambda`$。

取足够大的固定常数 $`C_\lambda`$ 和整数 $`J=\lfloor L/(4\lambda)-C_\lambda\rfloor`$，令
```math
 v=\tfrac12G(z,0)+\Phi(z)+J\Psi(z).
```
其周期为 $`(-1/2,-1/2-J,-1/2+J)`$。近对上 $`G(z,0)=O_\lambda(h)`$，且 $`L\varepsilon/h=o(1)`$，所以由 (3) 可让两圈上均有 $`0\lt v\lt L/2`$。

**孤立洞上要先作核差，再估波动。** 对实数 $`1/2\le t\lt1`$、$`|z|\le\varepsilon`$，
```math
 G(z,t)=-\log t+R_t(z),\qquad
 R_t(z)=\log|1-tz|-\log|1-z/t|.
```
两对数的自变量都远离零，直接求导给 $`|R_t|+|\partial_tR_t|=O(\varepsilon)`$。因此在孤立洞边界，
```math
 \begin{aligned}
 \Phi(z)&=\eta+O_\lambda(\varepsilon),\\
 \Psi(z)&=\log\frac{Z-b\varepsilon}{Z+b\varepsilon}
             +O_\lambda(\varepsilon^2)
          =-2b\varepsilon/Z+O_\lambda(\varepsilon^2).
 \end{aligned}
```
后一行的余项乘 $`J`$ 后仍为 $`o(\varepsilon)`$；分别估两个核会丢掉主项精度。外圆上 $`v=0`$，孤立洞上 $`v=L/2+\eta+O_\lambda(L\varepsilon)\gt L/2`$，因为 $`\eta\sim h\gg L\varepsilon`$。由最大值原理，极差居中给
```math
 2E_*\le L/2+\eta-\frac{b}{2\lambda Z}L\varepsilon+O_\lambda(\varepsilon).
 \qquad (4)
```

## 3. 把真实最优场拆成外圆背景和两个局部主部

取任一最优误差 $`U`$，令 $`u=U+E_*`$，于是 $`0\le u\le2E_*`$。在 $`\varepsilon\lt|z|\lt1/2`$ 内，圆均值对对数半径的斜率为 $`p_0`$。由 (4)，$`|p_0|(L-\log2)\le2E_*`$，故取补后可令 $`p_0=-1/2`$。记
```math
 q=-(p_1+p_2)\in\mathbb Z.
```
在 $`B\varepsilon\lt|z-Z|\lt h/2`$ 内读均值，得 $`|q|(L/4-\log(2B))\le2E_*`$，所以 $`q=O_\lambda(1)`$。

先在人工圈 $`|z-Z|=B\varepsilon`$ 外考虑
```math
 u-\tfrac12G(z,0)-q\Phi(z).
```
它在孤立洞和整个人工圈上的周期均为零，模为 $`O_\lambda(L)`$（各洞心的格林函数介于 0 与 $`L+\log2`$ 之间）。零周期使它成为单值全纯函数的实部。按[主部分解](dipole.md)拆下两个内圈的负次幂，余项在整个单位盘调和。写两个主部为
```math
 R(z)=\Re\sum_{j\ge1}d_j(\varepsilon/z)^j,\qquad
 V(w)=\Re\sum_{j\ge1}\gamma_jw^{-j},\qquad P=\Re\gamma_1 .
```
两者在各自的无穷远为零，且
```math
 |d_j|+|\gamma_j|/B^j\le C'_\lambda L\qquad(j\ge1). \qquad (5)
```
事实上，在上面两个领圈中，非零角频率的复振幅均为 $`A_j r^j+\bar D_j r^{-j}`$，模为 $`O_\lambda(L)`$。用内外半径 $`r_-,r_+`$ 消去正次项，便有 $`|D_j|r_-^{-j}\le O_\lambda(L)/(1-(r_-/r_+)^j)`$；两个半径比都趋于零。这里只用系数的径向极限，不需要边值连续。

**把外圆上的残值还给盘内调和函数。** 令
```math
 R^*(z)=R(1/\bar z),\qquad V^*(z)=V((1/\bar z-Z)/\varepsilon).
```
在单位盘内反射点始终在人工圈和孤立洞外，因为 $`|1/\bar z-Z|\ge h\gt B\varepsilon`$。两个反射项在 0 均可延成零，且调和至外圆附近。将它们加进上面的盘内余项，记结果为 $`H`$，则
```math
 u=\tfrac12G(z,0)+q\Phi(z)+H(z)
       +R(z)-R^*(z)+V(w)-V^*(z). \qquad (6)
```
除 $`H`$ 外，右端各组在趋近外圆时一致趋零。故 $`H`$ 在整个单位盘满足 $`0\le H\le2E_*`$：先在半径趋于 1 的圆上用 $`u`$ 的上下界，再用最大值原理。这一步不假设 $`u`$ 有逐点外圆边值。

**把 $`V`$ 延拓回两个真洞之间。** 在 $`|w|\lt2B`$ 的局部余域中，用 (6) 反解 $`V(w)`$。此处 $`\Phi`$ 用 (3) 中的两个真洞心，不用单个中点对数；其余被减掉的场都在局部正则。新旧定义在 $`B\lt|w|\lt2B`$ 上相合，故 $`V`$ 在
```math
 \mathcal D=\{w:|w-a|>1,\ |w+a|>1\}\cup\{\infty\}
```
上调和，$`V(\infty)=0`$，右、左洞周期分别为 $`p_1+q/2,\ p_2+q/2`$。二者和为零。

在孤立洞上取从域内趋近的圆均值。$`R`$ 的均值为零，两个反射项在 0 为零，$`H,\Phi,V((z-Z)/\varepsilon)`$ 各取中心值。由 (5)，
```math
 \Phi(0)=-\tfrac12\log(Z^2-a^2\varepsilon^2)=\eta+O_\lambda(\varepsilon^2),
 \qquad V(-Z/\varepsilon)=-P\varepsilon/Z+O_\lambda(L\varepsilon^2).
```
因此
```math
 2E_*\ge L/2+q\eta+H(0)-P\varepsilon/Z+O_\lambda(L\varepsilon^2).
 \qquad (7)
```

## 4. 为什么近对必须保留一整圈？

由 $`P=O_\lambda(L)`$、$`H(0)\ge0`$ 与 (4)、(7)，
```math
 q\le1,\qquad 0\le H(0)\le(1-q)\eta+O_\lambda(L\varepsilon).
```
这里用到 $`q`$ 为整数以及 $`L\varepsilon=o(\eta)`$。盘内 Harnack 不等式给
```math
 0\le H(Z)\le\frac{1+Z}{1-Z}H(0)\le 2(1-q)+o(1). \qquad (8)
```
在 $`|w|\le2B`$ 内，以 $`Z`$ 为心、半径 $`h`$ 的圆盘再用一次 Harnack 不等式，得到 $`H(z)=H(Z)+O_\lambda(\varepsilon/h)`$。此外，(5) 给 $`R,R^*=O_\lambda(L\varepsilon)`$，$`V^*=O_\lambda(L\varepsilon/h)`$。由于 $`G(z,0)=O_\lambda(h)`$，式 (6) 在整个局部余域 $`|w|\le2B`$ 上化为
```math
 u(Z+\varepsilon w)=H(Z)+q\Phi(Z+\varepsilon w)+V(w)+o(1), \qquad (9)
```
余项一致。取 $`|w|=3B/2`$ 上的均值，$`V`$ 的均值为零，$`\Phi=L/4+O_\lambda(1)`$。由 $`u\ge0`$、$`H(Z)=O_\lambda(1)`$，排除 $`q\lt0`$。

**若 $`q=0`$，一个非负双洞场在无穷远所需的高度超过预算。** 由 (9) 可取 $`\delta_L\ge0`$、$`\delta_L=o(1)`$，使
```math
 W(w)=V(w)+H(Z)+\delta_L\ge0
```
在局部余域 $`|w|\le2B`$ 成立。由最大值原理，这在整个 $`\mathcal D`$ 上成立；而 (8) 给 $`W(\infty)\le2+o(1)`$。

用[双极坐标](dipole.md)
```math
 e^{x+iy}=\frac{w+b}{w-b},\qquad -\lambda<x<\lambda,\quad y\bmod 2\pi .
```
无穷远对应 $`(0,0)`$。将 $`W`$ 拉回条带得到 $`\mathcal W(x,y)`$，记角均值为 $`\bar W(x)`$。它是仿射函数，斜率绝对值为 $`|p_1|\ge1/2`$，因为 $`q=0`$。由两端非负性，$`\bar W(0)\ge\lambda/2`$。在展开的条带中，以 $`(0,0)`$ 为心、半径趋于 $`\lambda`$ 的圆盘上用 Harnack 不等式，得到
```math
 \mathcal W(0,y)\le\frac{\lambda+\pi}{\lambda-\pi}W(\infty)\quad (|y|\le\pi),
 \qquad
 W(\infty)\ge\frac{\lambda-\pi}{\lambda+\pi}\frac{\lambda}{2}> 3 .
```
末步用 $`\lambda\ge12`$，与上界矛盾。因此只能有 **$`q=1`$**。

## 5. 从孤立洞上的微小优势读出大绕数

将 $`q=1`$ 代回 (4)、(7)，利用 $`H(0)\ge0`$ 得
```math
 P\ge \frac{b}{2\lambda}L-O_\lambda(1). \qquad (10)
```
另一方面，由 (3)、(8)、(9) 和 $`0\le u\le L/2+o(1)`$，有 $`|V|\le T:=L/4+O_\lambda(1)`$，这里可取一个固定正的加法常数。该界先在 $`|w|\le2B`$ 的局部余域成立，再由 $`V(\infty)=0`$ 和最大值原理推广到整个 $`\mathcal D`$。

取虚轴反射奇部
```math
 g(w)=\tfrac12[V(w)-V(-\bar w)] .
```
它保留水平偶极矩 $`P[g]=P`$。由于反射交换两洞的径向通量，且 $`V`$ 的两周期互为相反数，$`g`$ 的右洞周期仍为 $`p_1+1/2=n_1`$。记 $`m=-n_1`$，于是 $`J[g]=m`$。由[偶极矩引理](dipole.md)式 (3)，存在固定 $`\kappa_\lambda\gt0`$ 使
```math
 0\le 2b\kappa_\lambda(T/\lambda-m)
 \le 2bT/\lambda-P=O_\lambda(1).
```
这就给出 $`m=L/(4\lambda)+O_\lambda(1)`$。又 $`q=1`$ 等价于 $`n_1+n_2=0`$，故 (1) 成立。最后将 $`P\le2bT/\lambda`$ 代入 (7)，与 (4) 夹出 (2)。

这里的 $`\lambda\ge12`$ 只是排除零净周期的充分范围，并非相变阈值。反例没有改变最佳线性系数；它改变的是达到该系数时，近对与第三洞可以如何摆放、总绕数可以怎样分配。
