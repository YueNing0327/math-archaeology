# 一排窄缝：任意多对洞的最优绕数可以分别指定

[三个洞的净隙定理](gap.md)让一条缝承担任意大的绕数。能不能把这样的缝排成一列，让每一条都承担事先指定的不同整数？**可以，且只需一个公共的孤立洞。** 难处在于各对洞会影响彼此的通量，不能把单缝答案独立拼接。

后续：[显式界：$`L\ge256m`$ 就够](comb-bound.md) · [各缝指定同一整数时的指数数量界](sun.md) · [可数多洞的并列最优](infinite-choice.md)。

## 1. 结论与周期单位

在单位圆盘里挖去 $`2m+1`$ 个半径均为 $`\varepsilon=e^{-L}`$ 的不交闭圆盘，均不碰外壁。实轴上有一个洞心 $`z_0=0`$，其余洞心为
```math
 z_{j,\pm}=a_j\pm\varepsilon\cosh\sigma_j,\qquad
 0<a_1<\cdots<a_m,\qquad 0<\sigma_j\le1 .
```
各对按次序排列，不交错，全部在中央洞右侧。每对的 $`+`$ 号指离原点较远的洞，$`-`$ 号指较近的洞。误差为
```math
 u=\log|f|-\tfrac12\sum_i\log|z-z_i|,\qquad E_*=\inf_f\|u\|_\infty ,
```
其中 $`i`$ 遍历所有洞，$`f`$ 在余域内单值全纯无零点。沿各洞逆时针的绕数记为 $`n_i`$。如[周期变分式](README.md)所示，$`u`$ 的共轭增量除以 $`2\pi`$ 恰为 $`p_i=n_i-1/2`$；反过来，具有这些半整数周期的有界实调和函数都能还原成误差函数。

**定理。** 对每个固定整数 $`m\ge1`$，存在 $`L_m`$。固定任意 $`L\ge L_m`$ 后，可独立指定各个整数 $`N_j`$，只需
```math
 M_j=N_j-\tfrac12\ge L,\qquad 1\le j\le m .
```
存在上述布局，全部最优绕数恰为
```math
 \boxed{n_0=0,\qquad (n_{j,+},n_{j,-})=(1-N_j,N_j)\quad(1\le j\le m)} \qquad (1)
```
和它的整体互补 $`n\mapsto\mathbf1-n`$。互补由 $`f\mapsto\prod_i(z-z_i)/f`$ 实现。**只能整体翻转，不能单独翻转某一对。** 最优误差为 $`E_*=L/4+o_m(1)`$，各缝参数满足 $`\sigma_j=(1+o_m(1))L/(4M_j)`$。

所有渐近量都指固定 $`m`$、$`L\to\infty`$，界对各 $`M_j`$ 一致，不要求它们彼此可比。定理说的是任意有限对，不是把无限个固定半径的洞塞入单位盘。阈值 $`M_j\ge L`$ 是充分条件，不主张最优。

## 2. 每条缝正好用掉两个临界点

设 $`H_i`$ 是第 $`i`$ 洞的调和测度，$`H_o`$ 是外圆的调和测度，记
```math
 P_j=H_{j,+}+H_{j,-},\qquad
 Q_i(v)=\frac1{2\pi}\int_{\Gamma_i}\partial_n v\,ds,\qquad
 Q^{\mathrm{pair}}_j(v)=Q_{j,+}(v)+Q_{j,-}(v).
```
法向总朝域外，所以在内圈 $`p_i(v)=-Q_i(v)`$。有界调和函数可在域内的同心圈上读周期；下文直接写边界通量的函数都光滑到边界。

令 $`U`$ 为分圈常值的调和函数，在中央洞取 $`+1`$，在每对的近洞、远洞依次取 $`-1,+1`$，在外圆取 $`-1`$。要说明为何这种边值能严格最优，构造另一个调和函数
```math
 F=H_0+\sum_{k=1}^m\lambda_k P_k,\qquad F(a_j)=\lambda_j .
```
系数满足 $`\lambda_j=H_0(a_j)+\sum_k P_k(a_j)\lambda_k`$。矩阵 $`(P_k(a_j))_{jk}`$ 非负，各行和都严格小于 1，故 $`I-(P_k(a_j))_{jk}`$ 可逆，逆矩阵是非负的收敛几何级数。右端常项是正向量 $`(H_0(a_j))_j`$；对 $`\mathbf1-\lambda`$，同一矩阵对应的常项为 $`(H_o(a_j))_j`$。于是 $`0\lt\lambda_j\lt1`$。

在每一条缝的两端及中点，$`F`$ 都取同一个值。分别在左右半段用 Rolle 定理，再用实轴反射对称，得到两个不同的内部临界点。这已经用完了全部重数：
```math
 2N_{\mathrm{int}}+N_{\partial}=4m .
```
事实上，复梯度 $`F_x-iF_y`$ 跨各圈反射全纯，乘正向边界的复切向后为纯虚数。总切向转角为 $`2\pi(1-(2m+1))=-4m\pi`$，每个 $`s`$ 阶边界零点向域内凹避贡献 $`-s\pi`$，辐角原理即给此式。所有已知的 $`2m`$ 个零点都简单，边界上没有零点，各圈法导恒定号。

从中央洞到第一个近洞，$`F`$ 沿实轴严格下降，故该近洞左端的外法导数为负。它在近洞右端也为负，所以缝内靠左处 $`F_x\gt0`$。缝内两个简单零点使 $`F_x`$ 改变两次符号，靠右处又有 $`F_x\gt0`$，故远洞法导为正。从远洞右端到下一近洞又严格下降。归纳并结合中央洞、外圈的极值，得到
```math
 U|_{\partial\Omega}=\mathrm{sgn}\partial_n F . \qquad (2)
```

记
```math
 A=Q_0(U)>0,\qquad B_j=Q_{j,+}(U)>0,\qquad
 J_j=B_j/(2A),\qquad Q=(Q^{\mathrm{pair}}_j(U))_{j=1}^m.
```
若能调到 $`Q=0`$，则 $`U/(2A)`$ 的周期为 $`p_0=-1/2`$、$`(p_{j,+},p_{j,-})=(-J_j,J_j)`$。在约束
```math
 p_0=-1/2,\qquad p_{j,+}+p_{j,-}=0\quad(1\le j\le m) \qquad (3)
```
下，即便允许实周期，这一周期向量也是唯一最优点。理由是由 (2) 和格林互易，
```math
 \frac1{2\pi}\int_{\partial\Omega}|\partial_n F|\,ds
 = A+\sum_j\lambda_j Q^{\mathrm{pair}}_j(U)=A .
```
而 (3) 在方向 $`(1,\lambda_1,\lambda_1,\ldots,\lambda_m,\lambda_m)`$ 上的投影恒为 $`-1/2`$，故[周期上界](README.md)迫使范数至少为 $`1/(2A)`$，且上述构造取等。支撑函数在这个方向可微，因为各圈法导都无零点。可微意味着支撑点唯一：任一支撑点沿任意方向的投影都被正反两个方向导数夹成同一值。周期球对称，所以负投影这一侧也唯一。

还须同时做到两件事：让 $`Q=0`$ 且 $`J_j=M_j`$；排除 (3) 以外的半整数向量。

## 3. 中点的尺度与加权排斥平衡

把所有中点放在 $`\sqrt{\varepsilon}`$ 附近，但不放在同一处。取
```math
 r=\sqrt{\varepsilon},\qquad
 \ell=\sqrt{L\varepsilon r},\qquad
 \alpha=\ell/r=\sqrt{Lr},\qquad
 \beta=\varepsilon/\ell=\sqrt{r/L}=\alpha/L,\qquad
 a_j=r+\ell x_j . \qquad (4)
```
因此 $`\varepsilon\ll\ell\ll r`$，且 $`L\beta=\alpha\to0`$。令
```math
 d_j=\frac{\sinh\sigma_j}{\sigma_j}\in[1,\sinh1],\qquad
 G_j(x;d)=x_j-\sum_{k\ne j}\frac{d_k}{x_j-x_k}.
```
先取一组有序且彼此分开的 $`x_j`$，让 $`G_j`$ 能在每个坐标方向上独立变号。考虑开集 $`x_1\lt\cdots\lt x_m`$ 上的函数
```math
 \Phi_d(x)=\frac12\sum_j d_jx_j^2
 -\sum_{j<k}d_jd_k\log(x_k-x_j).
```
它在无穷远趋于无穷大，因二次项支配所有负的对数项；有界范围内任意两点碰撞时也趋于无穷大。其二次变分为
```math
 \sum_jd_jv_j^2+\sum_{j<k}d_jd_k
 \frac{(v_j-v_k)^2}{(x_j-x_k)^2}>0\qquad(v\ne0).
```
故有唯一极小点 $`\xi(d)`$，且 $`\partial_j\Phi_d=d_jG_j`$ 给出 $`G_j(\xi;d)=0`$。前述强制有界与排除碰撞的估计对整个权重盒一致（用固定试探点 $`(1,2,\ldots,m)`$ 给极小值统一上界）。所以极小点落在有序开集的一个紧子集内，取子列再用唯一性即知 $`\xi`$ 连续。

取只依赖 $`m`$ 的小常数 $`\delta\gt0`$，写
```math
 x_j=\xi_j(d)+y_j,\qquad |y_j|\le\delta.
```
全盒内 $`|x_j|=O_m(1)`$，不同 $`x_j`$ 间距有统一的正下界。于是 $`L`$ 充分大后，中央洞到每对的距离与 $`r`$ 同阶，不同对的间距与 $`\ell`$ 同阶，每对都严格位于人工圈 $`|z-a_j|=3\varepsilon`$ 内，所有洞满足 §1 的顺序和不相交条件。

在 $`y_j=+\delta`$ 这一面，所有差 $`x_j-x_k`$ 都不小于 $`\xi_j-\xi_k`$ 且没有跨过零。利用 $`-1/s`$ 在零的每一侧都递增，可得
```math
 G_j\ge\delta\quad(y_j=\delta),\qquad
 G_j\le-\delta\quad(y_j=-\delta). \qquad (5)
```
当 $`m=1`$ 时空和为零，取 $`\xi_1=0`$ 即可。

## 4. 排斥项怎样进入通量方程

令
```math
 U_0(z)=-1-\frac2L\log|z|,\qquad
 V_j(z)=\frac1{\sigma_j}\log\left|\frac{z-a_j+c_j}{z-a_j-c_j}\right|,
 \qquad c_j=\varepsilon\sinh\sigma_j .
```
$`U_0`$ 在中央洞、外圈取 $`+1,-1`$。由 $`c_j\coth\sigma_j=\varepsilon\cosh\sigma_j`$ 与 $`c_j/\sinh\sigma_j=\varepsilon`$，双极场 $`V_j`$ 在本对的远、近两圈取 $`+1,-1`$，通量依次为 $`1/\sigma_j,-1/\sigma_j`$，在其他洞的通量都为零。

置 $`W=U-U_0-\sum_jV_j`$。在第 $`j`$ 对的两圈上，写 $`z=a_j+\varepsilon w`$，则 $`|w|\le3`$，一致有
```math
 \begin{aligned}
 U_0(z)&=-\frac2L\log|1+\alpha x_j+rw|
       =-2\beta x_j+O_m(r),\\
 V_k(z)&=\frac1{\sigma_k}\log\left|
 \frac{x_j-x_k+\beta w+\beta\sinh\sigma_k}
      {x_j-x_k+\beta w-\beta\sinh\sigma_k}\right|
 =\frac{2\beta d_k}{x_j-x_k}+O_m(\beta^2)\qquad(k\ne j).
 \end{aligned}
```
第一行用 $`\alpha^2/L=r`$；第二行先对 $`\beta\sinh\sigma_k/(x_j-x_k+\beta w)`$ 展开对数之差，余项含有因子 $`\sinh\sigma_k`$，故除以 $`\sigma_k`$ 后仍一致。中央洞和外圈上各 $`V_k=O_m(r)`$，因为 $`c_k/\sigma_k=O(\varepsilon)`$ 而距 $`a_k`$ 至少为 $`r/2`$。因此
```math
 W=
 \begin{cases}
 2\beta G_j(x;d)+O_m(r),&\text{在第 }j\text{ 对两圈},\\
 O_m(r),&\text{在中央洞及外圈}.
 \end{cases} \qquad
 \|W\|_\infty=O_m(\beta). \qquad (6)
```
这解释了 (4) 的尺度：远场的恢复项是 $`\ell/(Lr)`$ 量级，其他缝的排斥项是 $`\varepsilon/\ell`$ 量级，令二者相等恰给出 $`\ell`$。

**先消去各对之间的通量耦合。** 定义矩阵
```math
 C_{jk}=Q^{\mathrm{pair}}_j(P_k)=\frac1{2\pi}\int_\Omega\nabla P_j\cdot\nabla P_k\,dA .
```
它是把每对两洞保持同一电位时的电容矩阵。全盒内
```math
 C_{jj}=O_m(1/L),\qquad \|C^{-1}\|=O_m(L). \qquad (7)
```
第一式用狄利克雷原理：在以 $`a_j`$ 为心、内半径 $`3\varepsilon`$ 与外半径 $`\delta_0\ell`$ 之间作从 1 降到 0 的对数插值，内外分别延为常数。取固定小 $`\delta_0\gt0`$ 使外半径内没有别的洞。试探能量除以 $`2\pi`$ 是 $`1/\log(\delta_0\ell/(3\varepsilon))=O_m(1/L)`$。

第二式取任意实向量 $`v`$，把 $`\sum_jv_jP_j`$ 在各洞按边值填成常数，在单位盘外填零。选取电位绝对值最大的一个洞，以其圆心为心、外半径取 2，比较这个圆环上同边值的最小能量，得到
```math
 v^\top Cv\ge\frac{\|v\|_\infty^2}{L+\log2}
 \ge\frac{\|v\|_2^2}{m(L+\log2)} .
```
这也证明了可逆性。

所有显式场在每对上的合计通量都为零。格林互易给
```math
 Q_j^{\mathrm{pair}}(U)=\frac1{2\pi}\int_{\partial\Omega}W\partial_nP_j\,ds .
```
这里 $`\partial_nP_j`$ 在本对为正，其余圈为负，故绝对值积分除以 $`2\pi`$ 为 $`2C_{jj}`$。把 (6) 的分圈常数项投影到各通量上，用 (7) 得
```math
 Q=2\beta CG+O_m(r/L),\qquad
 \boxed{\frac{C^{-1}Q}{2\beta}=G+O_m(\alpha).} \qquad (8)
```
最后一步用 $`r/\beta=\alpha`$。于是 (5) 中各面的严格符号传给了左边。不能直接把 $`Q_j^{\mathrm{pair}}`$ 当作只受第 $`j`$ 个中点控制的量。

## 5. 同时命中全部半整数

先在整个参数盒上估计 $`A,B_j`$，不预设 $`Q=0`$。$`W`$ 在 $`\varepsilon\lt|z|\lt r/2`$ 的圆均值对对数半径斜率是 $`-Q_0(W)`$，由 (6) 和环宽 $`L/2-\log2`$ 得
```math
 A=\frac2L+O_m(\beta/L).
```
对远洞，记 $`C^+_j=Q_{j,+}(H_{j,+})`$。它不是矩阵 $`C`$ 的对角元，因为这里没有把两洞保持在同一电位。由[两极比较](gap.md)，
```math
 C^+_j\le\frac1{2\sigma_j}+O_m(1/L).
```
事实上，同对两洞的两极电容为 $`1/(2\sigma_j)`$；到其他洞的距离至少是 $`\ell`$ 的一个固定正倍数，且外壁远离，故其余两极电容各为 $`O_m(1/L)`$。于是 $`|Q_{j,+}(W)|\le2C^+_j\|W\|_\infty`$ 给出
```math
 B_j=\frac{1+O_m(\beta)}{\sigma_j},\qquad
 J_j=\frac L{4\sigma_j}(1+O_m(\beta)). \qquad (9)
```
即使有的缝远窄于其他缝，相对误差仍然一致。

现在对每个 $`j`$ 取独立区间
```math
 \frac{L}{8M_j}\le\sigma_j\le\frac{L}{2M_j}.
```
它们均包含在 $`(0,1]`$ 内。由 (9)，$`M_j-J_j`$ 在对应区间下、上两面分别严格负、正。在 $`2m`$ 维闭矩形 $`(y,\sigma)`$ 上考虑映射
```math
 \left(\frac{C^{-1}Q}{2\beta},\ (M_j-J_j)_{j=1}^m\right).
```
前 $`m`$ 个坐标在相应的 $`y_j`$ 两面由 (5)、(8) 也分别严格负、正。

**连续性。** 中点由连续的 $`\xi(d)`$ 和 $`y`$ 给出。任一不接触的布局附近，可用各圆周附近支集不交的光滑截断平移，把原域变到邻域参数对应的新域，映射及其逆的导数都趋于恒等。分圈常值边界问题的狄利克雷能量由拉回和反向拉回得到 $`1+o(1)`$ 的双向比较。最小能量连续，极化即知各通量矩阵元连续，故 $`C,Q,A,B_j`$ 及上述映射连续。只需逐点连续，不要求变形估计在缝宽趋零时一致。

由矩形介值定理，映射有共同零点。简证：把自变量减去映射值，再逐坐标截回闭矩形。所得连续自映射有 Brouwer 不动点；各面的严格符号排除边界不动点，内部不动点就是零点。

在此布局，$`Q=0`$ 且 $`J_j=M_j`$，所以 $`U/(2A)`$ 的周期精确为 $`(-1/2,(-M_j,M_j)_{j=1}^m)`$，对应 (1)。其范数为
```math
 E_c=\frac1{2A}=\frac L4+O_m(L\beta)=\frac L4+o_m(1). \qquad (10)
```
这里没有把接近某个整数的实数直接取整。

也能读出命中时的中点位置。此时 (8) 给 $`\|G\|_\infty=O_m(\alpha)`$。选取 $`|y_j|=\|y\|_\infty`$ 的坐标，与 (5) 同理有 $`|G_j|\ge|y_j|`$。故
```math
 a_j=r+\ell\,\xi_j(d)+O_m(L\varepsilon).
```
例如有两条缝时，平衡方程的解是 $`\xi_1=-d_2/\sqrt{d_1+d_2}`$、$`\xi_2=d_1/\sqrt{d_1+d_2}`$。两条缝的中点相距约 $`\ell\sqrt{d_1+d_2}`$，而不是各自都能放在 $`r`$。

## 6. 最后半个 $`\log L`$：排除在不同对之间转移整圈

固定上一步命中的布局。令 $`u`$ 是任意半整数周期的调和误差，$`E=\|u\|_\infty\le E_c`$。记
```math
 q_j=p_{j,+}+p_{j,-}\in\mathbb Z,\qquad q=\sum_jq_j,\qquad S=p_0+q .
```
在外环 $`2r\lt|z|\lt1`$ 和中央环 $`\varepsilon\lt|z|\lt r/2`$ 内，圆均值对对数半径的斜率分别为 $`S`$ 与 $`p_0`$。两环对数宽都是 $`L/2-\log2`$，故由 (10) 和半整数性，二者绝对值都只能为 $`1/2`$。整体取补后令 $`S=-1/2`$。各对在 $`3\varepsilon\lt|z-a_j|\lt\delta_0\ell`$ 内的均值斜率是 $`q_j`$，故 $`|q_j|=O_m(1)`$。这些界不要求单个 $`p_{j,\pm}`$ 有界。

**只拆各对的合并主部。** 记 $`C_*`$ 为外圆均值的径向极限，$`T_j`$ 为 $`|z-a_j|=3\varepsilon`$ 上的均值。以下证明
```math
 T_j-C_*=
 -\frac L2 p_0-Lq_j+
 \left(-\frac{3L}4+\frac12\log L\right)(q-q_j)+O_m(1). \qquad (11)
```

在各人工圈之外减去 $`p_0\log|z|+\sum_jq_j\log|z-a_j|`$，余项零周期，是单值全纯函数的实部。分拆洛朗主部得
```math
 u=C_*+p_0\log|z|+\sum_j q_j\log|z-a_j|
   +\Re\left(F_o(z)+F_0(z)+\sum_j F_j(z)\right),
```
其中 $`F_o`$ 在单位盘内全纯且 $`F_o(0)=0`$，$`F_0`$ 是中央洞的负次主部，$`F_j`$ 是以 $`a_j`$ 为心的负次主部，各主部在无穷远为零。分拆可先取各环领上的负次级数，向外延拓后从全纯函数减掉，剩下的部分就能填回各圈。近对连同边界都在半径 $`3\varepsilon`$ 以内，故可在略小的人工圈外先作此分解。外圆极限中各主部和对数项均值为零，常数确为 $`C_*`$。

这里的系数界只用 $`u`$，不使用各条缝内的绕数。任一同心环内，第 $`k\ge1`$ 次角傅里叶系数乘 2 形如 $`D_k s^k+\overline{R_k}s^{-k}`$，模至多 $`2E`$，其中 $`s`$ 是半径。在环端半径 $`s_-\lt s_+`$ 处消元可得
```math
 |D_k|s_+^k,\quad |R_k|s_-^{-k}
 \ \le\ \frac{2E}{1-(s_-/s_+)^k}.
```
若需要，先在开环内取半径再趋于端点；不要求边界连续。在外环，各对数项除径向项外只贡献负次幂，故正次项读出 $`F_o`$；在各内环，本团对数径向，其余对数只贡献正次幂，故负次项读出相应主部。上述三个类型的环都有 $`s_-/s_+\to0`$。于是 $`F_o`$ 的 $`z^k`$ 系数、$`F_0`$ 的 $`(\varepsilon/z)^k`$ 系数及 $`F_j`$ 的 $`(3\varepsilon/(z-a_j))^k`$ 系数都为 $`O(E)`$，与 $`k`$ 无关。

求 $`T_j`$ 时本团主部的均值为零，其他正则项取洞对中点值。对级数求和得
```math
 |F_o(a_j)|+|F_0(a_j)|+\sum_{k\ne j}|F_k(a_j)|
 =O_m(E(r+\beta))=o_m(1).
```
所以
```math
 T_j-C_*=p_0\log a_j+q_j\log(3\varepsilon)
       +\sum_{k\ne j}q_k\log|a_j-a_k|+o_m(1).
```
代入 $`\log a_j=-L/2+O_m(\alpha)`$、$`\log|a_j-a_k|=\log\ell+O_m(1)`$ 和 $`\log\ell=-3L/4+\tfrac12\log L`$，用 $`q_k=O_m(1)`$ 即得 (11)。

**整数排除。** 两个均值之差不超过 $`2E_c=L/2+o_m(1)`$。

* 若 $`p_0=1/2`$，则 $`q=-1`$，必有 $`q_j\le-1`$。由 (11)，$`T_j-C_*\ge3L/4-O_m(1)`$，矛盾。
* 若 $`p_0=-1/2`$，则 $`q=0`$。如有任何一对的总周期非零，也必有 $`q_j\le-1`$。这时 (11) 给
  ```math
  T_j-C_*\ge\frac L2+\frac12\log L-O_m(1),
  ```
  仍然矛盾。仅看 $`L`$ 的系数会留下平局，真正排除这种转移的是中点间距 $`\ell`$ 里额外的因子 $`\sqrt L`$。

于是所有不比构造差的周期，取补后都满足 (3)。由 §2 的唯一支撑点，(1) 和其整体互补正是全部最优绕数，且 $`E_*=E_c`$。定理得证。

## 7. 缝要多窄？

由 (9) 和精确命中，$`\sigma_j=(1+O_m(\beta))L/(4M_j)`$。第 $`j`$ 对的净隙为 $`g_j=2\varepsilon(\cosh\sigma_j-1)`$。若 $`L\to\infty`$ 且 $`M_j/L\to\infty`$，则
```math
 \frac{g_j}{\varepsilon}\sim\frac{L^2}{16M_j^2}.
```
固定充分大的 $`L`$ 时，仍可把任意一条缝对应的整数单独增大而保持其他目标整数不变；此时上式只作量级估计。独立指定的是**最终绕数**，不是说改动一条缝时其他洞的位置可以保持不动。
