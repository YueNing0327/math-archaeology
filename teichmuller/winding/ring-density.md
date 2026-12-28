# 奇数环的同号边：渐近比例至少为 4.5%

[较短的缺口证明](ring-defects.md)给出对每个奇数环都适用的显式线性界。这里问另一件事：**当环越来越长，任意最优排列至少有多大比例的同号边？** 下面的渐近界更强，但不把渐近常数当作小环的保证。

记 $`k=2m+1`$，把少数颜色 1 的位置记为 $`A`$，多数颜色 0 的位置记为 $`B`$，故 $`|A|=m,\ |B|=m+1`$。位置从 0 开始，按模 $`k`$ 循环。令 $`\omega=e^{2\pi i/k}`$，沿用[正多边形主稿](ring.md)的记号
```math
 d_j=2\sin(\pi j/k)\quad(1\le j<k),\qquad
 D_C(i)=\prod_{l\in C,\ l\ne i}|\omega^i-\omega^l|,\qquad
 D_C=\min_{i\in C}D_C(i).
```
令 $`F`$ 为同号边数，包括末点到起点的边。下述结论适用于下列两种赢家：

* 在这些定重词中使 $`D_A D_B`$ 最大的任意一个词。
* [主稿 §4](ring.md)的真实圆域中，任取 $`t\ge8k`$，洞心在半径 $`d=e^{-t}`$ 的正多边形上，公共洞半径为 $`\varepsilon=e^{-3t}`$。取真实最优绕数，必要时整体取补。这里允许 $`t`$ 随 $`k`$ 改变。

**定理。** 沿任意趋向无穷的奇数序列，每次任选一个赢家，均有
```math
 \boxed{\displaystyle
 \liminf\frac{D_A D_B}{k^2}\ge\frac1{16},\qquad
 \liminf\frac Fk\ge c_* >0.04501047.} \qquad (1)
```
这只是下界，未证明最优比例收敛，也未声称 $`c_*`$ 最佳。证明分三步：先造一列具体的词保住弦长积；再用正缺口数限制 $`D_B`$，这两步已经给出 $`1/32`$；最后更细地分析两种颜色各自的限制，把比例提高到 (1)。

## 1. 未居中的二次取整

令 $`\sigma_i=1`$ 表示 $`i\in B`$，$`\sigma_i=-1`$ 表示 $`i\in A`$。这一节只构造参考词，并不假定它就是赢家。取 $`b=m\bmod 2`$，置
```math
 \theta_j=\frac{j(j-b)}k,\qquad
 B_j=\left\lfloor\theta_j+\frac12\right\rfloor,\qquad
 s_r=2(B_r-B_{r-1})-1,\qquad
 \sigma_0=1,\quad(\sigma_{2r-1},\sigma_{2r})=(s_r,-s_r)
 \quad(1\le r\le m).
```
$`B_j`$ 是整数，不是颜色集合 $`B`$。这里直接对 $`\theta_j`$ 取最近整数，**没有**使用[短证](ring-defects.md)的居中修正。因 $`0\le\theta_r-\theta_{r-1}\lt1`$，$`s_r`$ 只取 $`\pm1`$。显然 $`\sum\sigma_i=1`$。

令
```math
 U_l=\sum_{0\le i<l}\sigma_i-l/k,\qquad
 c=(m-b)/k,\qquad V_h=\sum_{l=1}^h(U_l-c),\quad V_0=0 .
```
把相邻两项配对求和，有
```math
 V_{2j}=2(B_j-\theta_j),\qquad
 V_{2j+1}=V_{2j}+\frac{m+b-2j}{k}. \qquad (2)
```
由于 $`\theta_m=(m-b)/2-(m-b)/(2k)`$，$`B_m=(m-b)/2`$，所以 $`V_k=0`$。$`U_k=U_0=0`$，将 $`U,V`$ 作周期延拓，得到
```math
 |V_i|\le5/3,\qquad V_{i+1}+V_{i-1}-2V_i=\sigma_i-1/k .
```

### 1.1. 二次取整不会在两个方向同时吃满误差

以下取奇数 $`k\ge65`$，令 $`h=\lfloor(k/8)^{1/4}\rfloor`$，$`a=2h+1`$。把 $`\theta_j,B_j`$ 的取整公式暂时用于**所有整数** $`j`$，不先模 $`k`$。对 $`1\le p\le h`$ 和任意整数 $`j`$，有
```math
 \boxed{-1\le C_p(j):=B_{j+p}+B_{j-p}-2B_j\le1.} \qquad (3)
```
令 $`x=\theta_j+1/2-B_j\in[0,1)`$，$`y=p(2j-b)/k`$，$`z=p^2/k`$。则
```math
 C_p(j)=\lfloor x+y+z\rfloor+\lfloor x-y+z\rfloor.
```
下界立得。若和至少为 2，必有整数 $`l`$ 使 $`x+z\ge1+|y-l|`$：例如取 $`l=\lfloor x+y+z\rfloor-1`$。于是 $`\theta_j`$ 距半整数格至多 $`p^2/k`$，且整数 $`D=p(2j-b)-lk`$ 满足 $`|D|\le p^2`$。然而
```math
 \theta_j=\frac{l^2k+2lD}{4p^2}+\frac{D^2-b^2p^2}{4p^2k}.
```
第一项不可能是半整数。确实，$`g=\gcd(l,p)`$ 也整除 $`D`$。约去 $`g^2`$ 后，若 $`l/g`$ 为奇数，分子为奇数；若 $`l/g`$ 为偶数，$`p/g`$ 为奇数，分子被 4 整除。两情形均与半整数的分子应为 $`2(p/g)^2`$ 的奇数倍矛盾。因此第一项到半整数格的距离至少为 $`1/(4p^2)`$。第二项的绝对值至多 $`(p^4+p^2)/(4p^2k)`$。由 $`k\ge8p^4\gt5p^4+p^2`$，两项之和到半整数格的距离严格大于 $`p^2/k`$，矛盾。

### 1.2. 不能直接假设接缝处继续成对

把 (2) 右边对所有整数下标定义出的值暂记为 $`\widetilde V`$。它在 $`0,\ldots,k`$ 与 $`V`$ 相同。对 $`|r|\le h+1`$ 有
```math
 B_r=0,\qquad B_{m+r}=(m-b)/2+r.
```
事实上 $`h+1\le k^{1/4}`$ 且 $`(h+1)^2+2(h+1)\lt k/4`$，用
```math
 \theta_{m+r}=(m-b)/2+r-(m-b)/(2k)
       +[r^2-(1+b)r]/k
```
即可逐项核对取整。故
```math
 \widetilde V_{2m+2r}=\widetilde V_{2r-1},\qquad
 \widetilde V_{2m+2r+1}=\widetilde V_{2r}
```
在所需下标上成立：第一式取 $`-h\le r\le h+1`$，第二式取 $`-h\le r\le h`$。这正是跨过奇数长度 $`k`$ 时的奇偶交换，保证 $`\widetilde V`$ 与周期延拓的 $`V`$ 在 $`[-a,k-1+a]`$ 上相同。

### 1.3. 偶偏移与奇偏移

写 $`\Delta B_r=B_r-B_{r-1}`$，$`C_0(j)=0`$。凡用到的 $`\Delta B_r`$ 都属于 $`\{0,1\}`$，因为原段上如此，左端外延为常数，右端外延的斜率为 1。置
```math
 Z_l(i)=V_{i+l}+V_{i-l}-2V_i.
```
对 $`0\le i\lt k`$，按 $`i=2j`$ 或 $`2j+1`$ 分开写，$`1\le l\le a`$ 时直接用 (2) 得
```math
 \begin{aligned}
 Z_{2p}(i)&=2C_p(j)-(2p)^2/k,\\
 Z_{2p+1}(2j)&=2C_p(j)+1-2\Delta B_{j-p}-(2p+1)^2/k,\\
 Z_{2p+1}(2j+1)&=2C_p(j)+2\Delta B_{j+p+1}-1-(2p+1)^2/k.
 \end{aligned}
```
例如第二行的奇数下标对应 $`j+p`$ 与 $`j-p-1`$，故要从对称的 $`j\pm p`$ 中再减一次左端增量；第三行则是右端多一次。结合 (3) 得
```math
 |Z_l(i)|\le 2+\mathbf1_{l\ {\mathrm{odd}}}+l^2/k\quad(1\le l\le a),\qquad
 |Z_l(i)|\le20/3\quad(l>a). \qquad (4)
```

## 2. 用对称偏移估计对数势

定义周期核与势
```math
 g_0=\log(d_1/2),\qquad g_l=\log d_l\ (1\le l<k),\qquad
 u_i=\sum_{j=0}^{k-1}g_{i-j}\sigma_j,\qquad
 \bar u=\frac1k\sum_{i=0}^{k-1}u_i .
```
这里 $`g_0`$ 是人为补入的有限对角值，求同组积时要减掉。由全弦积为 $`k`$，
```math
 \log(D_A D_B)=\log k-g_0+
       \tfrac12\left(\min_{i\in B}u_i-\max_{i\in A}u_i\right). \qquad (5)
```

对 $`1\le l\le m`$ 置 $`w_l=2g_l-g_{l-1}-g_{l+1}`$。由周期分部求和及 $`g_{m+1}=g_m`$，
```math
 u_i-\bar u=-\sum_{l=1}^m w_l Z_l(i),\qquad
 \sum_{l=1}^m w_l=g_1-g_0=\log2.
```
具体地，
```math
 w_1=-\log\cos(\pi/k),\qquad
 w_l=-\log\left(1-\frac{\sin^2(\pi/k)}{\sin^2(l\pi/k)}\right)\quad(l\ge2).
```
令 $`f_1=0`$，$`f_l=\log(l^2/(l^2-1))`$（$`l\ge2`$）。因 $`\sin(l\pi/k)\le l\sin(\pi/k)`$，有 $`w_l\ge f_l`$。望远镜乘积与 Wallis 乘积给
```math
 \sum_{l\ge1} f_l=\log2,\qquad
 \sum_{\substack{l\ge1\\l\ {\mathrm{odd}}}} f_l=\log(4/\pi).
```
第二式也可将奇数部分的乘积截到 $`2n+1`$，乘以 $`\prod_{r=1}^n(2r)^2/((2r-1)(2r+1))`$，恰得 $`(2n+1)/(n+1)`$，再用 Wallis 极限 $`\pi/2`$。于是 $`\sum_{l\le m}(w_l-f_l)=\log(1+1/m)\le1/m`$。另有
```math
 \sum_{l=j+1}^{m}w_l=g_{j+1}-g_j\le1/j\quad(1\le j\le m),\qquad
 \sum_{l=1}^a l^2w_l\le\log2+\sum_{j=1}^{a-1}(2j+1)/j\le3a .
```
第一式用 $`\sin x/x`$ 递减，第二式把 $`l^2`$ 拆成从 1 开始的奇数之和。代入 (4)，尾部在已经计入的 2 之外至多多付 $`20/3-2=14/3`$，得到
```math
 \|u-\bar u\|_\infty\le 2\log2+\log(4/\pi)+\eta_k,\qquad
 \eta_k=\frac1m+\frac{3a}{k}+\frac{14}{3a}.
```
由 (5) 与 $`\sin(\pi/k)\le\pi/k`$，本构造对所有奇数 $`k\ge65`$ 满足
```math
 \boxed{\displaystyle
 D_A D_B\ge\frac{k^2}{16}\exp(-\eta_k).} \qquad (6)
```
$`\eta_k=O(k^{-1/4})`$。对离散赢家此界直接适用；对 $`t\ge8k`$ 的真实圆域赢家，[主稿式 (5)](ring.md)只需在右边再乘 $`\exp(-1/(100k^2))`$，因为 $`\mathcal S=\log(k/(D_A D_B))`$。这就得到 (1) 的第一部分，且不必知道参考词自身是否最优。

## 3. 第一层密度界：先得到 $`1/32`$

以下换回任意定重词，不沿用参考词的取整规则。以
```math
 e_i=(\sigma_i+\sigma_{i+1})/2
```
表示一条边：$`e_i=1`$ 是正缺口（00），$`e_i=-1`$ 是负缺口（11），不同色时为零。令正、负缺口的集合分别为 $`\mathcal P,\mathcal Q`$，$`p=|\mathcal P|`$，因 $`\sum e_i=1`$，有 $`|\mathcal Q|=p-1`$，$`F=2p-1`$。置
```math
 P(z)=\prod_{l\in\mathcal P}(z-\omega^l),\qquad
 Q(z)=\prod_{l\in\mathcal Q}(z-\omega^l).
```
对每个 $`i\in\mathcal P`$，把 $`D_B(i+1)`$ 的下标平移一个单位，与 $`D_B(i)`$ 相乘时，弦 $`|\omega^i-\omega^l|`$ 的指数为 $`\mathbf1_{l\in B}+\mathbf1_{l+1\in B}=1+e_l`$。所以
```math
 D_B(i)D_B(i+1)
 =k\prod_{l\ne i}|\omega^i-\omega^l|^{e_l}
 =k\left|\frac{P'(\omega^i)}{Q(\omega^i)}\right|.
```
因此，记 $`u_i'=Q(\omega^i)/P'(\omega^i)`$，则 $`|u_i'|\le k/D_B^2`$。对首一的 $`p-1`$ 次多项式 $`Q`$ 在 $`P`$ 的根上作拉格朗日插值，比较最高次系数得 $`\sum_{i\in\mathcal P}u_i'=1`$，从而 $`D_B^2\le kp`$。

由范德蒙德行列式的 Hadamard 界，$`D_A\le m`$。合并两个上界与 (6)，即得两类赢家都满足
```math
 \frac1{16}\le\liminf\frac{m\sqrt{kp}}{k^2},\qquad
 \boxed{\displaystyle\liminf F/k\ge1/32.}
```
到这里已经完成第一层改进。再往下，重点是利用拉格朗日插值中复数项的方向，而不只看它们的模。

## 4. 多数组：有正贡献的缺口不能太密

若 $`p\le k/6`$，则
```math
 \boxed{\displaystyle D_B^2\le k\,\frac{\sin(2\pi p/k)}{\sin(2\pi/k)}.} \qquad (7)
```
只在 $`p`$ 小时需要它；否则 $`F/k`$ 已经很大。

**方向和间距。** 展开 $`\omega^i-\omega^l=2\mathrm i\exp(\pi \mathrm i(i+l)/k)\sin(\pi(i-l)/k)`$，其中 $`\mathrm i`$ 表示虚数单位。分子分母各有 $`p-1`$ 个因子，故 $`u_i'`$ 的辐角模 $`\pi`$ 等于
```math
 \phi+\pi i/k,\qquad
 \phi=\frac\pi k\left(\sum_{l\in\mathcal Q}l-\sum_{l\in\mathcal P}l\right).
```
沿圆周切开，把全部下标提升到一段连续的 $`k`$ 个整数，使 $`\phi+\pi i/k\in[-\pi/2,\pi/2)`$。此处用原来的 $`\phi`$ 作选择；提升后按新下标重算的 $`\phi`$ 只会相差 $`\pi`$ 的整数倍。记上述区间中的角为 $`\alpha_i`$。

此时每个正弦因子的符号就是 $`i-l`$ 的符号。故 $`\Re u_i'`$ 的符号由 $`i`$ 右侧**全部缺口**的个数奇偶决定，另有一个全体共用的符号，余弦为零者除外。于是两处实部为正的正缺口不可能在全部缺口的有序列表中紧挨着。

设实部为正的正缺口共 $`n`$ 个。若其中相邻两处相距不足 4，二者之间必有被舍掉的正缺口。否则中间至少有一条负缺口，而从 00 到 11、从 11 到 00 都至少要走两步。故这种短间隔至多 $`p-n`$ 个。同时删去每个短间隔的右端点，剩下的 $`r`$ 处彼此间隔至少为 4，且 $`n-r\le p-n`$，即 $`n-r\le(p-r)/2`$。只用切开后的线性顺序，无须跨接缝比较。

**保留实部再求和。** 剩下的角依次记为 $`\alpha_1',\ldots,\alpha_r'`$，间距至少 $`4\pi/k`$。它们的余弦之和至多为同间距且关于 0 对称的排列的余弦之和：
```math
 \sum_{l=1}^r\cos\alpha_l'\le
 \sum_{l=1}^r\cos\left(\frac{4\pi}{k}(l-(r+1)/2)\right)
 =:S(r)=\frac{\sin(2\pi r/k)}{\sin(2\pi/k)}.
```
确实，设中间一式里的角为 $`\beta_l`$。由余弦在该半圆上凹，取 $`\beta_l`$ 处的切线作上界；$`\sin\beta_l`$ 与 $`\alpha_l'-\beta_l`$ 都不减，且前者和为零，所以两者乘积之和非负。又 $`S'(x)\ge1/2`$ 对 $`0\le x\le p\le k/6`$ 成立。故所有正贡献角的余弦之和至多为 $`S(r)+n-r\le S(p)`$。对 $`\sum u_i'=1`$ 取实部，舍去非正项，再用 $`|u_i'|\le k/D_B^2`$，即得 (7)。

## 5. 少数组：用四次方消掉未知的相位

考虑任何满足 $`D_A\ge c_0m`$ 的奇数环序列，其中 $`c_0\gt0`$ 固定。两类赢家最终都满足这一条件，因为 (6) 与 $`D_B\le m+1`$ 已给线性下界。本节证明
```math
 \boxed{\displaystyle
 \limsup D_A/m\le C,\qquad
 C=\frac1{\sqrt2}\int_0^{2\pi}
        \frac{d\theta}{2\pi\,|1-e^{\mathrm i\theta}|^{1/2}}
 <0.835.} \qquad (8)
```

**少数点在大尺度上均匀。** 写 $`\xi_j=\omega^j`$。对 $`0\lt\rho\lt1`$ 展开对数，得
```math
 \begin{aligned}
 -\sum_{n\ge1}\frac{\rho^n}{n}
        \left|\sum_{j\in A}\xi_j^n\right|^2
 &=\sum_{i,j\in A}\log|1-\rho\,\xi_i/\xi_j|\\
 &\ge m\log(1-\rho)+m\log D_A+
              \tfrac12m(m-1)\log\rho .
 \end{aligned}
```
不等式来自 $`|1-\rho z|^2=(1-\rho)^2+\rho|1-z|^2`$（$`|z|=1`$）。取 $`\rho=1-1/m`$，右端不低于 $`-O_{c_0}(m)`$。于是每个固定正整数 $`n`$ 都有 $`m^{-1}\sum_{j\in A}\xi_j^n\to0`$。由三角多项式一致逼近连续函数，少数点的平均收敛到圆周平均，且对整体旋转一致（旋转仅给每个频率乘一个模为 1 的因子）。共轭以后同样成立。

**带权的拉格朗日公式。** 令 $`P_A(z)=\prod_{j\in A}(z-\xi_j)`$。逐因子展开弦的辐角，有一个公共实数 $`\phi_A`$，使
```math
 \frac{\xi_j^{m-1}}{P_A'(\xi_j)}
 =\frac{\epsilon_j\,e^{\mathrm i\phi_A}\,
      e^{\mathrm i m\theta_j'/2}}{D_A(j)},\qquad
 \theta_j'=2\pi j/k,\quad \epsilon_j\in\{-1,1\}.
```
具体地，$`\phi_A=-(m-1)\pi/2-\frac12\sum_{l\in A}\theta_l'`$，符号来自正弦因子。因 $`m=(k-1)/2`$，令 $`w_j=e^{\mathrm i\phi_A-\mathrm i\theta_j'/4}`$，则分子相位恰为 $`\epsilon_j\mathrm i^j w_j`$。除了 $`w_j`$ 外，不确定性只剩四个方向，且 $`w_j^4=e^{4\mathrm i\phi_A}/\xi_j`$。

任取多项式 $`H`$，使 $`H(0)=1,\ \deg H\le m-1`$。对首一多项式 $`z^{m-1}H(e^{4\mathrm i\phi_A}/z)`$ 比较插值最高次系数：
```math
 1=\sum_{j\in A}\frac{\epsilon_j\mathrm i^j w_j H(w_j^4)}{D_A(j)}.
```
定义圆上的连续函数
```math
 \Psi_H(w^4)=\max\{|\Re(wH(w^4))|,\ |\Im(wH(w^4))|\}.
```
换另一支四次根只旋转整数个直角，故定义无歧义。取实部上界，再用前面的均匀分布结论，对每个固定的 $`H`$ 都有
```math
 \limsup\frac{D_A}{m}
 \le\lim_{k\to\infty}\frac1m\sum_{j\in A}\Psi_H(w_j^4)
 =\int_0^{2\pi}\Psi_H(e^{\mathrm i\theta})\frac{d\theta}{2\pi}.
```
这里要先固定多项式再让 $`m`$ 增长，不能直接拿次数随环长发散的多项式套均匀分布。

对固定 $`0\lt r\lt1`$，$`H_r(z)=(1-rz)^{-1/2}`$ 在闭盘上一致可由常数项为 1 的泰勒多项式逼近，故上界也适用于 $`H_r`$。最后令 $`r\uparrow1`$。当 $`w^4\ne1`$ 时，
```math
 \lim_{r\uparrow1}(wH_r(w^4))^2=\frac1{w^{-2}-w^2}
```
为纯虚数，所以极限中实、虚部绝对值相等。由 $`|1-rz|^2\ge r|1-z|^2`$，对 $`r\ge1/2`$ 有可积控制函数 $`2^{1/4}|1-z|^{-1/2}`$。用控制收敛得到 (8) 的积分式。这里**没有**把奇点处的函数直接放到离散点集上。

## 6. 合并两种颜色的限制

取一个使 $`F/k`$ 收敛的子列，记极限为 $`f`$。若 $`f\ge1/3`$ 已足够；否则子列最终有 $`p\le k/6`$。因 $`p/k\to f/2`$，由 (7)、(8) 及 (6)，
```math
 \frac1{16}\le \frac C2\sqrt{\frac{\sin(\pi f)}{2\pi}}.
```
因此
```math
 \boxed{\displaystyle
 \liminf\frac Fk\ge c_*:=\frac1\pi
 \arcsin\!\left(\frac{\pi}{32C^2}\right).} \qquad (9)
```
这是任意选取的赢家都必须满足的下界。特别地，它意味着所有充分大的奇数环中，至少 $`4.5\%`$ 的边同号；没有给出这一比例开始成立的最小环长。

## 7. 常数的有理包围与构造复算

为避免数值积分端点奇性，置
```math
 a_0=1,\qquad a_{n+1}=a_n\left(\frac{4n+1}{4n+4}\right)^2 .
```
展开 $`(1-rz)^{-1/4}`$，在单位圆上取模平方积分，不同频率互相消去。令 $`r\uparrow1`$，左边用 §5 的可积上界，右边用非负级数单调收敛，得到 $`\sqrt2 C=\sum_{n\ge0}a_n`$。取 $`N\ge1`$，
```math
 (2N+3/4)a_N\le \sum_{n\ge N}a_n
 \le\left(2N+\frac{18N+18}{24N+15}\right)a_N.
```
证明是望远镜求和：令 $`b_n=(2n+c)a_n`$，则
```math
 b_n-b_{n+1}-a_n=
 a_n\,\frac{(24c-18)n+15c-18}{16(n+1)^2}.
```
对两种常数 $`c`$，右边分别非正、非负（$`n\ge N`$）；而 $`a_n`$ 递减可和，故 $`na_n\to0`$。

[复核脚本](verify_ring_density.py)使用 Python 3.11 以上版本的标准库，并复用同目录的 [verify_winding.py](verify_winding.py) 和 [verify_ring.py](verify_ring.py) 的有理区间工具。取 $`N=512`$，逐端用正弦交错级数比较 (9) 得
```math
 0.834626840<C<0.834626843,\qquad
 0.0450104750<c_*<0.0450104753.
```
在本目录运行：

~~~text
python -B verify_ring_density.py
~~~

脚本在 225 个奇数环长上复核周期接缝、对称取整和奇偶偏移公式；在 $`k=65,67,129,257`$ 上直接计算两组弦长积的对数区间核验 (6)；并在 $`3\le k\le15`$ 的 8,787 个有编号定重词上检查缺口乘积指数与实部筛选。有限复算不是一般证明，不负责找真实赢家，也不意味着赢家的实际比例趋于 $`c_*`$。
