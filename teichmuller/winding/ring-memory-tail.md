# 读到一次，就能读到整条尾部：两种阶乘增长的微分法

[旧的主项增长证明](ring-depth-growth.md) · [隐式换元引理](ring-memory-composition.md) · [应用到 Airy 四列](ring-memory-transfer.md) · [精确检查](verify_ring_memory_tail.py)

以前把一个有限权的检测器传播到高阶，要先找出增长最快的变量，再单独证明它的系数不为零。这里跟踪**整套**阶乘渐近展开，允许最高的若干阶全部抵消。

核心结论是：下文两个 Airy 级数 $`S,T`$ 在一整类形式级数上代数独立。这里的对象是**形式级数，不是某个点的取值**。由此一个非零多项式只要没有 $`S,T`$ 总次数零项，就不可能把整数次的阶乘尾全部消掉；这个结论还能经过原来两支的隐式换元。

## 1. 两种正规尾

记 $`\theta=z\partial_z`$，取[增长稿](ring-depth-growth.md)中的两列，第二列在该稿记为 $`V_n`$：
```math
 h_0=R_0=1,\qquad
 \frac{h_n}{h_{n-1}}=\frac{(6n-5)(6n-3)(6n-1)}{24n},
 \qquad
 \frac{R_n}{R_{n-1}}=\frac{(3n)(3n-1)(3n-2)}{3n+1/2}.
```
两式均以 $`9n^2`$ 为首项，后者除以前者为 $`1+1/(3n)+O(n^{-2})`$，因此 $`R_n/h_n\sim c n^{1/3}`$，其中 $`c\gt0`$。这由取对数并求和即得。

对实系数形式 Laurent 级数 $`f`$，只容许有限多个负幂。称它有正规尾，如果存在两个 $`n^{-1}`$ 的形式 Laurent 级数 $`L_0,L_1`$，使
```math
 [z^n]f \ \sim_{\mathrm{all}}\ h_n L_0(n)+R_n L_1(n).
```
意思是对每个整数 $`M\gt0`$，保留第一列中指数大于 $`-M`$、第二列中指数加 $`1/3`$ 后大于 $`-M`$ 的项，误差为 $`O_M(h_n n^{-M})`$。每个 $`L_i`$ 中幂次向上有界。两族的主幂永不重合，因此展开唯一；**任一族不为零，就意味着从某处起每一项都非零。** 两族都为零则不保证级数为零。

把两族分别称为整数尾与偏移尾，写 $`\delta_h f,\delta_R f`$。一族的基准记为 $`b_n=h_n`$ 或 $`R_n`$。形式级数 $`g`$ 作用在尾上是卷积：
```math
 \frac{[g\cdot (b_\bullet L)]_n}{b_n}
 =\sum_j [z^j]g\,\frac{b_{n-j}}{b_n}L(n-j). \qquad (1)
```
右端对每个固定 $`j`$ 按 $`n=\infty`$ 展开。首幂从 $`d=\deg_n L`$ 变为 $`d-2j`$，首系数乘 $`9^{-j}`$，故任何目标幂都只涉及有限项。由移位的复合律，这给出 $`\mathbb R((z))`$ 的模作用。特别地，非零 $`g`$ 作用后，首幂精确移动 $`-2\mathrm{ord}_z g`$。在尾上 $`\theta`$ 就是乘当前下标 $`n`$，有 $`\theta(g\cdot L)=(\theta g)\cdot L+g\cdot\theta L`$，因为 $`n=j+(n-j)`$。这里略去尾记号中的基准因子。

## 2. 乘积为什么只剩两端

正规尾级数构成域，$`\theta`$ 保持该域。对 $`\delta=\delta_h`$ 或 $`\delta_R`$ 都有
```math
 \delta(fg)=f\cdot\delta g+g\cdot\delta f,\qquad
 \delta(\theta f)=\theta\,\delta f . \qquad (2)
```
加法和对 $`n`$ 乘有理函数逐项处理即可，后者只需该函数在充分大的整数上有定义。移有限格由 (1) 保证。以下先消去有限负幂。

取整数 $`M\ge0`$ 足够大，使两个级数的系数模都至多是常数乘 $`\Omega_j=h_j(j+1)^M`$。由 [阶乘卷积界](ring-depth-growth.md)的比值单调性，$`h_j h_{n-j}/h_n\le\binom nj^{-2}`$。当 $`K\le j\le n/2`$ 时，
```math
 \binom nj=\binom nK\binom{n-K}{j-K}/\binom jK
 \ge\binom nK 2^{j-K}/\binom jK .
```
故固定 $`K`$，在两端各去掉 $`K`$ 项后，中段卷积绝对值为 $`O_K(h_n(n+1)^M n^{-2K})`$，因为 $`\sum_j(j+1)^M\binom jK^2 4^{-j}`$ 收敛。余下两端都可按 (1) 逐项展开。任意提高 $`K`$ 就得到任意精度，证明 (2)。这里不是只把第一项、末一项当成全部渐近式。

若 $`f=1+zB`$，正负有理次幂按二项式展开。对任意固定有理数 $`\beta`$，由 $`\Omega*\Omega\le C\Omega`$，第 $`r`$ 项对第 $`n`$ 个系数的贡献至多为
```math
 C_1^{r+1} h_{n-r}(n-r+1)^M
 \le C_1 h_n(n+1)^M(C_2/n^2)^r .
```
这里增大 $`M`$ 使 $`B`$ 受控，使用 $`h_i/h_{i-1}\ge c_1 i^2`$ 及 $`n!/(n-r)!\ge(n/\exp(1))^r`$。截去 $`r\ge K`$ 后的误差可控制到任意阶。其余项用 (2)；形式尾中 $`(zB)^{r-1}`$ 至少右移 $`r-1`$ 格，故可逐阶求和，得到 $`\delta(f^\beta)=\beta f^{\beta-1}\cdot\delta f`$。取 $`\beta=-1`$ 并提取首项即证非零 Laurent 级数的逆也留在该域中。

## 3. 两把相差一幂的读数

取
```math
 S=\sum_{n\ge0}h_nz^n,\qquad T=(3\theta+1/2)S,
 \qquad (1-2\theta)\phi=1/S .
```
这里 $`T`$ 是[输入稿](ring-edge-jets.md)的 $`S_1`$。$`\phi`$ 由各系数除以 $`1-2n`$ 得到，三者均有正规尾。以下只取 $`\delta=\delta_h`$。令
```math
 \xi=S^{-1}\cdot\delta S,\qquad M=\delta T-T\cdot\xi=3S\cdot\theta\xi .
```
$`\delta S/h_n`$ 的形式展开为 1，$`\delta T/h_n`$ 为 $`3n+1/2`$。因此 $`\xi,M`$ 的整数尾首幂分别为 0、1，首系数分别为 1、3。任何非零 Laurent 标量只会让首幂移动偶数，故
```math
 u\cdot\xi+v\cdot M=0,\quad u,v\in\mathbb R((z))
 \quad\Longrightarrow\quad u=v=0 . \qquad (3)
```

**换元项恰好只占第二个方向。** 由 [Airy 乘积的朗斯基恒等式 (4)](ring-edge-capacity.md)，
```math
 6zS\theta T+3zST=zT^2+S^2-1 .
```
两边取 $`\delta`$，代入 $`\delta S=S\xi,\ \delta T=T\xi+M`$。减去原式的两倍乘 $`\xi`$，再用 $`3S\theta\xi=M`$ 消去交叉项，得
```math
 3zS(\theta+1/2)M=\xi .
```
另一方面 $`(2\theta-1)\delta\phi=\xi/S`$，故
```math
 \boxed{\delta\phi=\tfrac32 z\cdot M.} \qquad (4)
```
这是尾模中的恒等式，因为 $`2\theta-1`$ 在其中乘 $`2n-1`$，核为零。恰好没有 $`\xi`$ 项，这一点让后面的隐式换元不可能把所有信息消掉。

## 4. 对一整类系数同时有效的代数独立性

设 $`\mathscr C`$ 是所有有正规尾且 $`\delta_h=0`$ 的形式 Laurent 级数。由 (2) 它是域，含全部有理函数和
```math
 J_i(z)=\sum_{n\ge0}R_n\binom{3n+i}{i}z^n,\qquad i=0,1,\ldots .
```
尽管这些 $`J_i`$ 增长很快，它们只有偏移尾，故仍是这里的常量。这里“常量”只指整数尾导子，$`\theta J_i`$ 不必为零。

**定理。** $`S,T`$ 在 $`\mathscr C`$ 上代数独立。对任意多项式 $`P(X,Y)\in\mathscr C[X,Y]`$，记 $`\mathcal E=X\partial_X+Y\partial_Y`$。由 (2)，
```math
 \delta_h P(S,T)=(\mathcal E P)(S,T)\cdot\xi
                     +P_Y(S,T)\cdot M . \qquad (5)
```
若有关系，取总次数最低的非零关系。由 (3) 得 $`P_Y(S,T)=0`$ 以及 $`SP_X(S,T)+TP_Y(S,T)=0`$，故 $`P_X(S,T)=0`$。两个偏导至少一个是次数更小的非零多项式，矛盾。这个论证**不要求**各 $`J_i`$ 之间独立。

## 5. 传播判据

取 $`P\in\mathscr C[X,Y]`$，$`P(0,0)=0`$，并设 $`J=P(S,T)`$ 是非零普通形式幂级数。则：

1. $`[z^n]J`$ 对充分大的 $`n`$ 全非零。
2. 取任意固定有理数 $`a`$，按 $`x=z/\phi^2`$ 反解 $`z=z(x)`$，则 $`[x^n]\phi(z(x))^a J(z(x))`$ 对充分大的 $`n`$ 也全非零。

事实上，正总次数的每个单项式在 $`\mathcal E`$ 下只乘上它的次数，故 $`\mathcal E P\ne0`$。由 §4 及 (5)，第一种情形的整数尾不为零。对第二种情形，由[隐式换元引理 (2)](ring-memory-composition.md)，若整数尾消失，则
```math
 0=\delta_h J+S(a+2\theta)J\cdot\delta_h\phi
   =(\mathcal E P)(S,T)\cdot\xi+
    \left(P_Y(S,T)+\tfrac32 z S(a+2\theta)J\right)\cdot M .
```
仍由 (3) 矛盾。两种情形的偏移尾即使有更大的首幂，也无法和整数尾同阶相消，故结论成立。

**不必要求常数项恰在第零阶非零。** 只要找到任意一个非零系数，即可知道 $`J`$ 不恒为零。反过来，此证明不提供进入无例外尾段的有效门槛，也不允许把所有充分高阶直接改写为所有阶。

~~~text
python -B verify_ring_memory_tail.py
~~~

[脚本](verify_ring_memory_tail.py)逐项核对输入递推、朗斯基式、两类尾的移位以及 (4) 的有理 Laurent 系数。无穷结论依赖上面的估计与代数论证。
