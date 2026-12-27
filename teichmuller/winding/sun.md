# 太阳形布局：指数多条缝同时命中同一大绕数

[单缝构造](gap.md)只用三个洞就能指定任意大的最优绕数。这里把近对沿不同半径摆成一圈，共享同一个中央洞。各条缝耦合，不能只验证旋转对称的竞争者。排除所有不对称竞争者的工具是 §5 的**单位根对数能量界**。

## 1. 结论

设洞半径 $`\varepsilon=e^{-L}`$。取整数 $`m\ge1`$、$`N\ge5`$，要求
```math
 \boxed{L\ge64,\qquad 6\log m+16\le L.} \qquad (1)
```
特别地，$`L\ge64`$ 时可取任何 $`m\le e^{L/16}`$；实际证明允许 $`m\le e^{L/6-8/3}`$。以下常数为方便验证的充分条件，不主张最优。

**定理。** 存在单位圆盘中 $`2m+1`$ 个半径均为 $`\varepsilon`$ 的不交闭圆盘，均不碰外圆。挖去这些闭盘，在余域上用单值无零点全纯函数 $`f`$ 最小化
```math
 E_*=\inf_f\left\|\log|f|-\frac12\sum_i\log|z-z_i|\right\|_\infty ,
```
其中 $`z_i`$ 遍历洞心。全部最优绕数向量只有下列一组及其整体互补 $`n\mapsto\mathbf1-n`$：
```math
 \boxed{n_0=0,\qquad(n_{j,+},n_{j,-})=(1-N,N),\qquad 1\le j\le m.} \qquad (2)
```
洞 0 居中，$`+`$ 指每对中较远的洞，$`-`$ 指较近的洞。不同的缝不能独立翻转。$`m,L`$ 固定后，$`N`$ 无上界；每换一个 $`N`$，允许重新选近对中点到原点的公共距离和公共缝宽。例如 $`L=64`$ 时 (1) 允许 $`m=2980`$，即一次指定 5961 个洞的最优绕数。

这是任意多条**有限**缝的结论。若希望不同缝命中不同的整数，见[一排窄缝](comb.md)；在同一个区域中直接挖去可数无穷个洞，是[另一问题](infinite.md)。

## 2. 圆心与全参数盒

令
```math
 \begin{aligned}
 &r=e^{-L/2},\quad \gamma=e^{-7L/16},\quad \delta=48m^2\gamma,\quad
 \omega_j=e^{2\pi i j/m},\\
 &|x|\le2L\delta,\quad a=r e^x,\quad
 0<\sigma\le L/16,\quad b=\varepsilon\cosh\sigma,\quad c=\varepsilon\sinh\sigma,\\
 &z_0=0,\qquad y_j=a\omega_j,\qquad z_{j,\pm}=(a\pm b)\omega_j
 \qquad(1\le j\le m).
 \end{aligned} \qquad (3)
```
每条缝的净宽为 $`2\varepsilon(\cosh\sigma-1)\gt0`$。$`y_m=a`$ 在正实轴上。用 (1) 有
```math
 \begin{aligned}
 m^2\gamma&\le e^{-5L/48-16/3}\le e^{-12}<6.15\cdot10^{-6},\\
 \delta&<.000296,\qquad 2L\delta<.038,\qquad .96<a/r<1.04,\\
 r&<1.27\cdot10^{-14},\qquad \gamma<7\cdot10^{-13},\qquad
 b\le r\gamma,\qquad c\le\min(b,\sigma b).
 \end{aligned} \qquad (4)
```
第二行的 $`2L\delta`$ 用 $`Le^{-5L/48}`$ 在 $`L\ge64`$ 递减。每对闭洞均在距 $`y_j`$ 不超过 $`2r\gamma`$ 处。若 $`m\ge2`$，不同中点相隔至少 $`2a\sin(\pi/m)\ge4a/m`$；中点离中央洞心均为 $`a`$。故布局可行。其他团也不挡住从原点经过 $`y_j`$ 的射线：$`y_k`$ 到这条射线的距离至少是 $`|y_k-y_j|/2`$，由反三角不等式即得。

## 3. 为何只有整体翻转能取等

记各内圈为 $`\Gamma_i`$，外圆为 $`\Gamma_o`$。法向朝区域外，$`d\mu=ds/(2\pi)`$，$`H_i`$ 为第 $`i`$ 圈取 1、其余取 0 的调和测度。令
```math
 Q_i(v)=\int_{\Gamma_i}\partial_n v\,d\mu,\quad
 P_j=H_{j,+}+H_{j,-},\quad P=\sum_{j=1}^m P_j .
```
若 $`u`$ 为实际调和误差，则其沿内圈逆时针的共轭增量除以 $`2\pi`$ 为 $`p_i=n_i-1/2=-Q_i(u)`$。一般有界调和函数的周期从域内同心圈读取。记 $`E(p)`$ 为指定周期向量的最低范数。按[周期变分式](README.md)，最低范数可以达到，任一有这些半整数周期的有界调和函数都能还原为真实误差，并且
```math
 |\ell\cdot p|\le D(\ell) E(p),\qquad
 D(\ell)=\int_{\partial\Omega}\left|\partial_n\sum_i\ell_i H_i\right|d\mu. \qquad (5)
```

取调和函数 $`U`$，在中央洞和所有 $`+`$ 洞上取 $`+1`$，在外圆和所有 $`-`$ 洞上取 $`-1`$。另取
```math
 \lambda=\frac{H_0(a)}{1-P(a)}\in(0,1),\qquad F=H_0+\lambda P.
```
分母为 $`H_0(a)+H_o(a)`$。由旋转对称性，$`F(y_j)=\lambda`$。每条缝的中点和面向缝隙的两个端点上 $`F`$ 取相同的值。两半段分别用 Rolle 定理，加上沿该射线的反射对称性，得到两个不同的内部临界点。

这些点恰好用完全部重数。分圈常值的调和函数在此区域满足
```math
 2N_{\mathrm{int}}+N_\partial=4m ,
```
其中零点按复梯度的重数计。复梯度可跨各圆反射，沿边界乘正向复切向后为纯虚数。边界总转角为 $`2\pi(1-(2m+1))=-4m\pi`$，每个 $`s`$ 阶边界零点向域内凹避贡献 $`-s\pi`$，用辐角原理即得。故法导在各圈严格定号。从中央洞到 $`-`$ 洞、从 $`+`$ 洞到外圆的径向段上没有别的临界点，$`F`$ 都严格递减；中央洞与外圆也可直接用 Hopf 引理。因此
```math
 U|_{\partial\Omega}=\mathrm{sgn}\partial_nF .
```

记 $`A=Q_0(U)\gt0,\ B=Q_{j,+}(U)\gt0`$，后者与 $`j`$ 无关。下一节要调到
```math
 \sum_j\bigl(Q_{j,+}(U)+Q_{j,-}(U)\bigr)=0,\qquad
 J:=B/(2A)=N-\tfrac12 . \qquad (6)
```
第一式按旋转对称性等价于**每一对**合计通量为零。若 (6) 成立，则 $`E_cU`$，其中 $`E_c=1/(2A)`$，有周期 $`p_0=-1/2`$、$`(p_{j,+},p_{j,-})=(-J,J)`$，正是 (2)。取 $`\ell=(1,\lambda,\ldots,\lambda)`$，格林互易给
```math
 D(\ell)=\int_{\partial\Omega}U\,\partial_n F\,d\mu
 =\int_{\partial\Omega}F\,\partial_n U\,d\mu=A .
```
所以只要 $`p_0=-1/2`$ 且所有近对的净周期为零，(5) 就给 $`E(p)\ge E_c`$。并且等号时周期向量唯一：$`D`$ 是调和周期单位球的支撑函数，$`\partial_n F`$ 在边界无零点使 $`D`$ 在 $`\ell`$ 处可微，故其支撑点唯一。具体地，取等时 $`-p/E_c`$ 必为 $`\nabla D(\ell)`$。这里并未假设竞争者旋转对称；但尚须排除净周期非零的竞争者。

## 4. 两个公共参数足以命中全部缝

令
```math
 U_0(z)=-1-\frac2L\log|z|,\qquad
 V_j(z)=\frac1\sigma\log\left|
 \frac{\bar\omega_jz-a+c}{\bar\omega_jz-a-c}\right|,\qquad
 W=U-U_0-\sum_jV_j .
```
$`U_0`$ 在中央洞与外圆上取 $`+1,-1`$，$`Q_0(U_0)=2/L`$。$`V_j`$ 在本对两圈取 $`+1,-1`$，本对通量为 $`1/\sigma,-1/\sigma`$，其余各洞通量为零。可直接用 $`c\coth\sigma=b,\ c/\sinh\sigma=\varepsilon`$ 及两个对数极点核对。

在非本对的任一边界，$`|z-y_j|-c\ge.9r/m`$。由 (4)，
```math
 |V_j|\le\frac{2c}{\sigma(|z-y_j|-c)}\le 3m\gamma .
```
一圈上所有非本对场之和的绝对值至多 $`3m^2\gamma=\delta/16`$。本对两圈上，$`|U_0(z)-U_0(a)|\le4\gamma/(.95L)`$，因为 $`||z|-a|\le2r\gamma`$。故
```math
 \begin{array}{ll}
 |W|<.1\delta&\text{在中央洞与外圆上},\\
 |W+U_0(a)|<.1\delta&\text{在所有近对上}.
 \end{array}
```
由 $`U_0(a)=-2x/L`$ 和最大值原理，$`\|W\|_\infty\le4.1\delta`$。

**总平衡的符号。** 记 $`\mathcal B`$ 为 (6) 左式中的总通量，$`C_P=\sum_{j,\pm}Q_{j,\pm}(P)\gt0`$。$`P`$ 在所有近对的法导为正，另两圈上为负，总积分为零。因 $`U_0`$ 和每个 $`V_j`$ 在所有近对的合计通量都是零，互易给
```math
 \left|\mathcal B/C_P+U_0(a)\right|
 =\left|\frac1{C_P}\int_{\partial\Omega} W\partial_nP\,d\mu+U_0(a)\right|
 \le .2\delta .
```
故 $`\mathcal B`$ 在 $`x=-2L\delta`$ 严格为负，在 $`x=2L\delta`$ 严格为正。

**通量相对界。** 在 $`\varepsilon\lt|z|\lt r/2`$ 读 $`W`$ 的圆均值斜率。对远洞 $`i=(j,+)`$ 另记 $`C_i=Q_i(H_i)\gt0`$，用互易得到
```math
 \left|A-2/L\right|\le\frac{8.2\delta}{L/2-\log2},
 \qquad
 1/\sigma=\int_{\partial\Omega}V_j\,\partial_n H_i\,d\mu
 \ge(1-.1\delta)C_i .
```
后一式用本对另一圈贡献非负，其他圈上 $`|V_j|\le\delta/16`$，而 $`\partial_nH_i`$ 在本圈之外负通量的绝对值总计 $`C_i`$。再用 $`|B-1/\sigma|=|Q_i(W)|\le 8.2\delta C_i`$，于是
```math
 |LA/2-1|\le9\delta,\qquad |\sigma B-1|\le9\delta,\qquad
 \left|\frac{4\sigma J}{L}-1\right|\le20\delta,\qquad
 \frac{L}{4(1+9\delta)}\le E_c\le\frac{L}{4(1-9\delta)}<.251L. \qquad (7)
```
估计在整个参数盒内成立，与 $`\sigma`$ 的正下界无关。

**同时求两个零点。** 写 $`M=N-1/2\ge4.5`$，取闭矩形
```math
 |x|\le2L\delta,\qquad
 \frac{(1-21\delta)L}{4M}\le\sigma\le\frac{(1+21\delta)L}{4M}.
```
由 (4) 其完全落在 $`0\lt\sigma\le L/16`$。函数 $`M-J`$ 在下边严格为负、上边严格为正。两通量函数在此矩形连续：在任一不接触构型附近，用各圆的局部截断平移把邻域拉回固定域，分圈常边值的最小狄利克雷能量双向相差 $`1+o(1)`$ 的乘法因子，极化即得通量矩阵的连续性。对矩形上的点减去向量 $`(\mathcal B,M-J)`$ 后逐坐标截回矩形。Brouwer 不动点定理给出不动点；严格的各边符号排除边界不动点，内部即为两个函数的共同零点。下文固定这个布局。

## 5. 单位根对数能量引理

对任意实数 $`q_1,\ldots,q_m`$ 有
```math
 \boxed{\displaystyle
 \sum_{j\ne k}q_jq_k\log|\omega_j-\omega_k|
 \le (\log m)\sum_jq_j^2.} \qquad (8)
```
求和遍历有序对。常向量取等，因为 $`\prod_{k\ne j}|\omega_j-\omega_k|=m`$。关键在于右侧是 $`\log m`$，而不是把各项绝对值相加产生的 $`m`$ 量级。

证明：设 $`K=\sum_jq_j^2`$，取 $`0\lt v\lt1`$，由绝对收敛级数
```math
 -\sum_{j,k}q_jq_k\log|1-v\omega_j\bar\omega_k|
 =\sum_{n\ge1}\frac{v^n}{n}\left|\sum_jq_j\omega_j^n\right|^2 .
```
每连续 $`m`$ 项中，模平方之和由单位根正交性恰为 $`mK`$。按 $`n=(l-1)m+1,\ldots,lm`$ 分块，将权重替换为块末最小值，得下界
```math
 \sum_{l\ge1}\frac{v^{lm}}{lm}\,mK=-K\log(1-v^m).
```
去掉对角项，便有 $`\sum_{j\ne k}q_jq_k\log|1-v\omega_j\bar\omega_k|\le K\log((1-v^m)/(1-v))`$。令 $`v\uparrow1`$ 即得 (8)。

## 6. 合并每一对，但保留非对称整数竞争者

设 $`u`$ 是任意误差函数，$`E=\|u\|_\infty\le E_c\lt.251L`$。记 $`q_0=p_0`$，$`q_j=p_{j,+}+p_{j,-}\in\mathbb Z`$，$`S=q_0+\sum_{j=1}^m q_j`$。在 $`2r\lt|z|\lt1`$ 与 $`\varepsilon\lt|z|\lt r/2`$ 上读圆均值斜率，有
```math
 |S|,\ |q_0|\le\frac{2E}{L/2-\log2}<1.1 .
```
二者为半整数，故绝对值均为 $`1/2`$。整体取补令 $`q_0=-1/2`$，于是
```math
 s:=\sum_{j=1}^m q_j=S+1/2\in\{0,1\}.
```

令 $`y_0=0,\ \eta_0=\varepsilon`$，以 $`y_j`$ 为中心取人工圈半径 $`\eta_j=3r\gamma`$，$`1\le j\le m`$。这些圈两两不交，每条人工圈恰好包住一对洞。由 (4)，环
$`\eta_j\lt|z-y_j|\lt r/(4m)`$ 中没有别的洞。其对数宽
```math
 7L/16-\log(12m)
 \ge 13L/48+8/3-\log12>.27L.
```
所以 $`|q_j|\le2E/(.27L)\lt2`$，即 $`q_j\in\{-1,0,1\}`$。此处没有限制一对中两个绕数各自的大小。

**洛朗主部的统一误差。** 在中央洞和所有人工圈之外减去各团的对数项，余项零周期。把它的解析原函数按各内圈的洛朗主部分拆：
```math
 u(z)=C+\sum_{i=0}^m q_i\log|z-y_i|
   +\Re\left(F_{\mathrm{out}}(z)+\sum_{i=0}^m F_i(z)\right),
```
```math
 F_{\mathrm{out}}(z)=\sum_{n\ge1}A_n z^n,\qquad
 F_i(z)=\sum_{n\ge1}D_{in}\left(\frac{\eta_i}{z-y_i}\right)^n .
```
这里 $`C`$ 是外圆均值的域内极限。直接对 $`u`$ 而不是对减去对数项的函数作傅里叶估计。若某个非零角频率的复振幅为 $`A\rho^n+\bar D\rho^{-n}`$，其模至多 $`4E/\pi`$。在内、外半径 $`\rho_-,\rho_+`$ 取极限消元即得
```math
 |A|\rho_+^n,\ |D|\rho_-^{-n}
 \le\frac{4E}{\pi(1-(\rho_-/\rho_+)^n)}.
```
外环各对数项只给径向项和负次幂；在每个内领圈，本团对数为径向项，其他对数只有正次幂和常数。上述三个类型领圈的半径比分别为 $`2r,2r,12m\gamma`$，均小于 $`.001`$，故 $`|A_n|,|D_{in}|\le2E`$。这与[单个近对的分解](dipole.md)一样，不要求原始域的边界连续性。

在人工圈 $`j`$ 上读均值 $`M_j`$。自身主部均值为零，其余正则项取中心值。记 $`D_*=7L/16-\log3`$。由 $`|y_j|=a`$ 和 $`|y_j-y_k|=a|\omega_j-\omega_k|`$，
```math
 M_j=C-\tfrac L2 S-D_*q_j+x(S-q_j)
      +\sum_{\substack{k=1\\k\ne j}}^m q_k\log|\omega_j-\omega_k|+e_j . \qquad (9)
```
其中 $`e_j`$ 只来自正则项，几何级数给出
```math
 |e_j|\le 2E\left(\frac{|y_j|}{1-|y_j|}
 +\sum_{\substack{0\le i\le m\\i\ne j}}
 \frac{\eta_i}{|y_j-y_i|-\eta_i}\right)
 \le 2E(2r+4m^2\gamma)<.001L . \qquad (10)
```
确实，$`\eta_i\le3r\gamma`$，不同中心相隔至少 $`.96r/m`$，所以每个分式至多 $`4m\gamma`$。最后的不等式用 (4) 和 $`E\lt.251L`$。这样即使缝内绕数无界，外面的均值仍有统一控制。

## 7. 净绕数归零

反设 $`K=\sum_{j=1}^m q_j^2\gt0`$。因 $`q_j\in\{-1,0,1\}`$，$`K=\sum_j|q_j|`$。将 (9) 乘 $`q_j`$ 后求和，用 (8)、(10) 和 $`Ss=s/2`$、$`s\le K`$，得
```math
 \begin{aligned}
 \sum_j q_j(M_j-C+LS/2)
 &\le -D_*K+x(Ss-K)+K\log m+.001LK\\
 &\le(-D_*+|x|+\log m+.001L)K\\
 &<-.269LK .
 \end{aligned}
```
最后一行用 $`\log m\le L/6-8/3`$、$`|x|\lt.038`$，以及 $`7/16-1/6-.001\gt.269`$。另一方面，$`|M_j|,|C|\le E`$，故同一量至少为
```math
 -EK-Cs+LSs/2\ \ge\ -EK+(L/4-E)s\ \ge\ -.252LK .
```
矛盾。故所有 $`q_j=0`$。由 §3 的支撑等号，$`E_*=E_c`$，且取补后只剩 (2)。证明完毕。

这里真正利用旋转对称的是构造公共平衡点、锁定全部边界法导的符号，以及单位根能量估计。没有先把整数竞争者平均成对称向量；那样做会丢失原有的半整数约束。
