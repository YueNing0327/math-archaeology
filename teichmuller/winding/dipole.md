# 近对相隔固定个半径：最优绕数与对数尺度成正比

[三个半圈的逃逸例子](escape.md)中，近对距离与洞半径之比至少为 $`L=\log(1/\varepsilon)`$。这里把这个比值固定为任意常数 $`c\gt2`$。仍然只要三个半圈，仍让近对在距原点 $`\sqrt\varepsilon`$ 的位置附近，不必调节其位置使某两个误差打平。这次最优绕数按 $`L`$ 而不是 $`L/\log L`$ 增长。

另见[可调中点、对贴缝一致的上下界](gap.md)和[内域最佳系数](interior.md)。

## 1. 构型与结论

令 $`\varepsilon=e^{-L}`$，$`R=\sqrt\varepsilon`$，$`d=c\varepsilon`$。在单位盘内挖去三个半径均为 $`\varepsilon`$ 的闭圆盘，圆心为
```math
 z_0=0,\qquad z_1=R,\qquad z_2=R-d.
```
洞 0 是孤立洞，洞 1 是近对中更靠外的那个。记三条内圈为 $`\Gamma_0,\Gamma_1,\Gamma_2`$，单位外圆另记为 $`\Gamma_{\mathrm{out}}`$。固定 $`c`$ 后，$`L`$ 充分大时各闭盘互不相交并在单位盘内。置
```math
 a=c/2,\qquad b=\sqrt{a^2-1},\qquad
 \lambda=\mathrm{arcosh}a=\log(a+b),\qquad Z=R-a\varepsilon .
```
近对以 $`Z`$ 为中点。对域内单值无零点全纯函数 $`f`$，记
```math
 U=\log|f|-\tfrac12\sum_{i=0}^2\log|z-z_i|,\qquad E_*=\inf_f\|U\|_\infty .
```
沿各洞逆时针取绕数 $`n_i`$，则 $`U`$ 的归一化共轭周期为 $`p_i=n_i-1/2`$。依据[周期变分式及其证明](README.md)，最小值能达到；任一有这些周期的有界实调和函数均可作误差函数。特别地，允许加常数，把极差居中后范数是极差的一半。整体取补 $`n\mapsto\mathbf1-n`$ 是用 $`\prod_i(z-z_i)/f`$ 替换 $`f`$，对应 $`U\mapsto-U`$。

**定理。** 对每个固定的 $`c\gt2`$，当 $`L`$ 充分大时，所有最优绕数向量在整体取补后均为 $`(0,-m,1+m)`$，其中
```math
 \boxed{\displaystyle
 \left\lfloor\frac L{4\lambda}-\frac12-\frac b{\lambda^2}LR\right\rfloor
 \le m\le
 \left\lfloor\frac L{4\lambda}-\frac12-\frac b{8\lambda^2}LR\right\rfloor.} \qquad (1)
```
同时
```math
 \boxed{\displaystyle E_*=\frac L4-\frac b{4\lambda}LR+O_c(R).} \qquad (2)
```
特别地，$`m/L\to1/(4\lambda)`$。两端取整相等时只有一对互补的最优绕数向量；不等时至多还需判定两个相邻整数。本稿不判定这个窄窗口内的精确分界。

所有 $`O_c`$ 常数和充分大阈值都可依赖 $`c`$，不依赖于选取哪一个最优解。特别地，这不是 $`c\downarrow2`$ 或 $`c\to\infty`$ 时的一致估计。

## 2. 局部工具：偶极矩与周期的定量关系

局部坐标 $`w=(z-Z)/\varepsilon`$ 将近对化为圆心 $`\pm a`$、半径 1 的两洞。先在它们的整个外域
```math
 \mathcal D=\{w:|w-a|>1,\ |w+a|>1\}\cup\{\infty\}
```
上工作。考虑有界实调和函数 $`g`$，关于虚轴反射为奇，即 $`g(-\bar w)=-g(w)`$。于是 $`g(\infty)=0`$。用 $`-J[g]`$ 表示右洞的逆时针归一化共轭周期，左洞周期为 $`J[g]`$。定义水平偶极矩 $`P[g]`$ 为无穷远首项系数：
```math
 g(w)=P[g]\Re(1/w)+O_c(T/|w|^2),\qquad |g|\le T.
```
有界调和函数在无穷远可去，奇性消去竖直的一次项。余项对所有这些 $`g`$ 一致：在 $`|w|=B:=a+2`$ 上取傅里叶展开，每个 $`w^{-j}`$ 的复系数模至多 $`2TB^j`$，在 $`|w|\ge2B`$ 对二次以上各项求和即可。

双极函数
```math
 \chi(w)=\log\left|\frac{w+b}{w-b}\right|
```
在右、左洞边界依次为 $`\lambda,-\lambda`$，且 $`J[\chi]=1,\ P[\chi]=2b`$。这是因为 $`b`$ 在右洞内，$`-b`$ 在左洞内，而坐标 $`\xi=(w+b)/(w-b)`$ 将右半外域保角映到环 $`1\lt|\xi|\lt e^\lambda`$。虚轴连同无穷远对应单位圆，右洞对应外圈；可由 $`b\coth\lambda=a,\ b/\sinh\lambda=1`$ 直接核对。

**偶极矩引理。** 存在仅依赖 $`\lambda`$ 的 $`\kappa_\lambda\gt0`$，使得
```math
 D:=T/\lambda-J[g]\ge0,\qquad
 \boxed{\displaystyle 2bT/\lambda-P[g]\ \ge\ 2b\kappa_\lambda D.} \qquad (3)
```
对 $`-g`$ 也可用，特别地 $`|J[g]|\le T/\lambda,\ |P[g]|\le2bT/\lambda`$。

证明：在右半外域上取 $`H=T\chi/\lambda-g`$。它在虚轴为零，靠近右洞时下极限非负，故 $`H\ge0`$。在环坐标中写 $`\xi=e^{x+iy}`$，$`0\lt x\lt\lambda`$，$`y`$ 按 $`2\pi`$ 周期。$`H`$ 在 $`x=0`$ 为零，沿 $`y`$ 的均值恰为 $`Dx`$：均值对 $`x`$ 的斜率是共轭周期，而 $`\xi`$ 圈逆时针对应右洞顺时针。于是 $`D\ge0`$。

在中线 $`x=\lambda/2`$ 上，Harnack 不等式给 $`H\ge\kappa_\lambda D\lambda/2`$。例如从中线最大值点沿最短弧到任一点，在展开的条带中以半径 $`\lambda/4`$ 的圆盘作链，步长不超过 $`\lambda/8`$，每步的下界因子为 $`1/3`$；故可取
```math
 \kappa_\lambda=3^{-\lceil8\pi/\lambda\rceil}.
```
恒零情形亦成立。与线性函数比较，$`0\le x\le\lambda/2`$ 上 $`H\ge\kappa_\lambda Dx`$。沿 $`y=0`$ 令 $`x\downarrow0`$，此时 $`1/w=\tanh(x/2)/b`$，故
```math
 \lim_{x\downarrow0} H(x,0)/x=T/\lambda-P[g]/(2b).
```
这就证明了 (3)。这里 $`J[g]`$ 不要求是半整数；只有把局部场装回原问题时才要求周期量子化。

## 3. 将局部场装回原域

留出一点边界余量：
```math
 T'=\frac L4-\frac b\lambda LR,\qquad
 J_0=\left\lfloor T'/\lambda-\frac12\right\rfloor+\frac12 .
```
当 $`L`$ 充分大时 $`0\lt J_0\le T'/\lambda`$。对任意满足 $`|g|\le T'`$、$`J[g]\in\mathbb Z+1/2`$ 的上述奇场，构造
```math
 U_g(z)=-\tfrac12\log|z|+g((z-Z)/\varepsilon).
```
三个周期为 $`(-1/2,-J[g],J[g])`$。写 $`P=P[g]`$，考察极差：

* 外圆上 $`|w|\asymp1/\varepsilon`$，故 $`U_g=O_c(LR^2)`$。
* 孤立洞上 $`w=-1/R+a+e^{i\theta}`$，故 $`U_g=L/2-PR+O_c(LR^2)`$。
* 近对两圈的极限值受 $`L/4\pm T'`$ 向外再放宽 $`O_c(R)`$ 控制，因为 $`z=R+O_c(\varepsilon)`$。下端为正，上端严格小于 $`L/2-PR`$，这里用了 $`P\le 2bT'/\lambda\le bL/(2\lambda)`$。余量为 $`LR`$ 量级，足以盖过 $`O_c(R)`$。

允许只取边界上、下极限，或在内缩领圈上用最大值原理后取极限。极差居中即得
```math
 2E_*\le L/2-P[g]R+O_c(LR^2). \qquad (4)
```
先取 $`g=J_0\chi`$，于是
```math
 2E_*\le L/2-2bJ_0R+O_c(LR^2)<L/2 . \qquad (5)
```
稍后还会对另一个奇场使用同一条 (4)。

## 4. 把近对当作一个洞，提取真实最优场的偶极矩

固定任一最优误差函数 $`U`$，记 $`E=E_*`$，$`s=\sum n_i`$。外环 $`2R\lt|z|\lt1`$ 与孤立洞同心环 $`\varepsilon\lt|z|\lt R/2`$ 上，圆均值对对数半径的斜率分别为 $`s-3/2`$ 和 $`n_0-1/2`$。两环对数宽都为 $`L/2-\log 2`$，故由 (5)
```math
 |s-3/2|,\ |n_0-1/2|\le\frac{2E}{L/2-\log 2}<1.1.
```
整体取补后可令 $`s=1`$，且 $`n_0=0`$ 或 1。

用人工圈 $`|z-Z|=B\varepsilon`$ 包住近对（$`B=a+2`$）。在人工圈外的两洞区域，令 $`p_{12}=p_1+p_2`$，则
```math
 U=C+p_0\log|z|+p_{12}\log|z-Z|
   +\Re(F_{\mathrm{out}}(z)+F_0(z))+G((z-Z)/\varepsilon),
```
其中
```math
 F_{\mathrm{out}}(z)=\sum_{j\ge1} A_j z^j,\qquad
 F_0(z)=\sum_{j\ge1} D_j(\varepsilon/z)^j,\qquad
 G(w)=\Re\sum_{j\ge1}\gamma_j w^{-j}.
```
这里 $`C`$ 为外圆均值，$`F_{\mathrm{out}}`$ 在整个单位盘全纯，$`F_0`$ 在孤立洞外全纯。这一分解先减去两个团的对数项，再对零周期余项的单值解析函数分拆洛朗主部，见[环领估计](escape.md)。

**不让大绕数进入余项。** 直接对 $`U`$ 在外环及两个圆心分别为 $`0,Z`$、外半径均为 $`R/3`$ 的领圈上估计傅里叶系数。若某环内非零频率的复振幅为 $`A r^j+\bar D r^{-j}`$，其模至多 $`4E/\pi`$；在内外半径 $`r_-,r_+`$ 消元便得
```math
 |A|r_+^j,\ |D|r_-^{-j}\le
 \frac{4E}{\pi(1-(r_-/r_+)^j)} .
```
外环各对数项除径向项外只贡献负次幂；内领圈本团对数径向，另一团对数只贡献正次幂。因此取端半径极限，便有
```math
 |A_j|,\ |D_j|,\ |\gamma_j|/B^j\le 2E\qquad(j\ge1)
```
对充分大的 $`L`$ 成立。特别是在 $`|z-Z|\le(B+1)\varepsilon`$ 上，
```math
 |F_{\mathrm{out}}|+|F_0|=O_c(ER),\qquad
 |F_{\mathrm{out}}'|+|F_0'|=O_c(E).
```
后一式对 $`F_0`$ 用了 $`\varepsilon/|z|^2=O(1)`$。这些估计不要求 $`U`$ 连续到边界。

若 $`n_0=1`$，则 $`p_0=1/2,\ p_{12}=-1`$。人工圈均值减外圆均值为
```math
 \tfrac12\log Z-\log(B\varepsilon)+O_c(ER)
 =3L/4-\log B+O_c(LR),
```
超过 $`2E`$，矛盾。故 $`n_0=0`$，$`p_{12}=0`$，可写 $`n=(0,-m,1+m)`$，记 $`J=m+1/2`$。

现在 $`G`$ 在整个局部双洞外域 $`\mathcal D`$ 上有调和延拓：在 $`|w|\lt B+1`$ 的域内令
```math
 G(w)=U(z)-\left[C-\tfrac12\log|z|+\Re(F_{\mathrm{out}}(z)+F_0(z))\right],
 \qquad z=Z+\varepsilon w .
```
在 $`B\lt|w|\lt B+1`$ 与原定义一致。这里先排除 $`p_{12}\ne0`$ 很重要，否则人工中心 $`Z`$ 处还会引入额外的对数奇点。

令 $`P=\Re\gamma_1`$，则 $`|P|=O_c(E)`$。孤立洞均值为 $`C+L/2+G(-Z/\varepsilon)`$，因为 $`F_{\mathrm{out}}(0)=0`$，本洞主部均值为零。由 $`\varepsilon/Z=R/(1-aR)`$ 和上述系数界，
```math
 2E\ge L/2-PR-O_c(LR^2). \qquad (6)
```

取关于虚轴的奇部
```math
 g(w)=\tfrac12\bigl(G(w)-G(-\bar w)\bigr).
```
反射交换两洞，归一化共轭周期也随洞交换（可用沿同心圆的径向通量看符号），故 $`J[g]=J`$；奇部恰好保留水平偶极矩 $`P[g]=P`$。在 $`|w|\lt B+1`$ 内，上式定义 $`G`$ 时减去的方括号项在两个反射点之间变化至多
```math
 O_c\bigl(\varepsilon/R+E\varepsilon\bigr)=O_c(R).
```
这是估计**变化量**而非绝对值。故可固定只依赖 $`c`$ 的常数 $`C_c\gt0`$，使 $`|g|\le T:=E+C_cR`$ 在局部两洞附近成立。由最大值原理及 $`g(\infty)=0`$，同一界在整个 $`\mathcal D`$ 上成立。

## 5. 误差展开与整数锁定

由 (3)、(6) 和 $`T\le L/4+C_cR`$，
```math
 E\ge L/4-\frac b\lambda TR-O_c(LR^2)
 \ge L/4-\frac b{4\lambda}LR-O_c(LR^2).
```
而 (5) 和 $`J_0=L/(4\lambda)+O_c(1)`$ 给对应上界，合得 (2)。又
```math
 J\le T/\lambda
 =\frac L{4\lambda}-\frac b{4\lambda^2}LR+O_c(R)
 \le\frac L{4\lambda}-\frac b{8\lambda^2}LR .
```
由 $`m=J-1/2`$ 是整数，向下取整就得到 (1) 的上界。

**最后一步不能只比两个中心对数。** 真实奇场 $`g`$ 的周期较小时，它仍可能通过变动洞边界上的取值来提高偶极矩。为证明下界，直接改造这个未知的最优场。

反设 $`J\lt J_0`$。令 $`\sigma=T'/T=1+O_c(R)`$，其中 $`T'`$ 见 §3。因为 $`|J|\le T/\lambda`$，且 $`J_0-J`$ 是正整数，
```math
 \sigma J<J_0\le T'/\lambda,\qquad
 J_0-\sigma J\ge 1-O_c(LR).
```
令
```math
 \theta=\frac{J_0-\sigma J}{T'/\lambda-\sigma J},\qquad
 \widetilde g=(1-\theta)\sigma g+\theta (T'/\lambda)\chi .
```
于是 $`0\lt\theta\le1`$，$`|\widetilde g|\le T'`$，且 $`J[\widetilde g]=J_0`$。中间场不必有量子化周期，最后的 $`\widetilde g`$ 确实有。由 (3)，
```math
 \begin{aligned}
 P[\widetilde g]-P
 &=(\sigma-1)P+\sigma\theta(2bT/\lambda-P)\\
 &\ge -O_c(LR)+2b\kappa_\lambda(J_0-\sigma J)\\
 &\ge 2b\kappa_\lambda-O_c(LR).
 \end{aligned}
```
因 $`c`$ 固定，最后一行最终大于一个固定正数。将 $`\widetilde g`$ 装回原域，用 (4) 与 (6) 比较，却得到
```math
 (P[\widetilde g]-P)R\le O_c(LR^2).
```
矛盾。因此 $`J\ge J_0`$，得到 (1) 的下界。

**适用范围。** 证明中只有近对这一块在放缩后保留固定形状。它的精确双极长度是 $`\mathrm{arcosh}(c/2)`$，而不是把[远距离公式](escape.md)中的 $`t`$ 直接替换成 $`\log c`$。当 $`c`$ 逼近 2 时，(3) 的比较常数可能很小；本证明没有给出随 $`L`$ 一同贴缝的统一阈值。
