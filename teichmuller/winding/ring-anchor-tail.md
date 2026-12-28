# 括号切完还有余数：有乘积时的传播与两条临界列的联系

[物理点读出](ring-anchor-transfer.md) · [一次导子版](ring-memory-transfer.md) · [尾演算](ring-memory-tail.md) · [有限复核](verify_ring_anchor_tail.py)

这一步不要求把检测器做成“切完恰好留下一个有理数”。设 $`X`$ 是权 $`w`$ 的齐次李导子，属于非平凡括号子空间。取任意有理线性泛函 $`\ell:\mathcal H_{n-w}\to\mathbb Q`$，$`n\ge w`$，令
```math
 D=\ell\,\mathrm{pr}_{n-w}X .
```
$`\mathcal H_j`$ 是权 $`j`$ 的动机多重 ζ 空间，$`\mathrm{pr}`$ 取指定权重。$`D`$ 只读输入的权 $`n`$ 部分。**用来排除代数关系的是 $`X`$，不是 $`D`$。** 例如余下一个偶 ζ 时，$`\ell`$ 可以直接在这一有限维空间上把该 ζ 送到 1，无须把它当成本原元。

记 $`Y_W`$ 是 $`C_{W-1},s_{W-1},a_W,b_W`$ 中任意一列。结论如下。

1. $`(DY_{n+2j})_{j\ge0}`$ 只要有一项非零，便最终逐项非零。
2. 对同一个 $`D`$，若 $`Da_{n+2j}`$ 有一次非零，则 $`Db_{n+2j}`$ 最终逐项非零。**不要求两支第一次非零在同一阶。**
3. 固定一列、一种权重奇偶，把不同 $`X,n,\ell`$ 的有限个读数列按相同 $`W`$ 对齐，作任意实线性组合。若组合不恒零，除去各列的公共指数因子后，它有非零的全阶阶乘渐近展开。这比对每条读数分开应用第 1 条更强。

## 1. 先不切割，按动机权重记账

用 $`\sigma=2/3,\ z=e^2,\ \theta=z\partial_z`$，以及[原输入的齐次化](ring-edge-jets.md)和[两支响应 (6)](ring-depth-growth.md)。令
```math
 S=S_0,\quad T=S_1,\quad S_i=\frac{(3\theta+1/2)_i}{i!}S,
 \qquad X_i=S^{i-1} S_i,\qquad \mathcal A=\mathbb Q[z,z^{-1},S,T].
```
小括号下标为升阶乘。$`X_i`$ 是输入变量，和导子 $`X`$ 不同。由[输入递推](ring-memory-transfer.md)，$`X_i\in\mathcal A`$，且 $`i\ge3`$ 时 $`X_i\in S\mathcal A`$。还有
```math
 3\theta S=T-S/2,\qquad
 6zS\theta T=zT^2+S^2-1-3zST . \qquad (1)
```
因此 $`S\theta`$ 保持 $`\mathcal A`$，也保持理想 $`(S)`$；不需要 $`\theta`$ 单独保持这两个空间。

令 $`F_j=\widetilde C_{j-1}(X_i)`$，$`G_{j,u}=\widetilde P_{j-2,u}(X_i)`$，先保留全部动机系数，不投影到不可分解商。这些多项式的动机权重恰为 $`j`$。原换元和临界响应是
```math
 \begin{aligned}
 e'&=\sigma t\Phi(e'),&
 \Phi(e)&=\phi(z)-\sigma^{-1}\sum_{j\ge2}e^j F_j(z),&
 (1-2\theta)\phi&=1/S,\\
 I_a(e)&=T/2+\tfrac12\sum_{j\ge2}e^j\sum_{u=0}^{j-2} X_{u+3} G_{j,u},\\
 I_b(e)&=J_1+\sum_{j\ge2}e^j\sum_{u=0}^{j-2} S^{u+2}J_{u+3}G_{j,u},&
 J_i&=\frac{(3\theta+1)_i}{i!}R .
 \end{aligned} \qquad (2)
```
$`R=\sum R_l z^l`$ 是[偏移尾级数](ring-memory-tail.md)。两支输出分别为 $`c(e'/(\sigma t))^\alpha I(e')`$，其中 $`(c,\alpha)=(-2,1),(1,4/3)`$。首点和 $`s`$ 在权 $`j\gt0`$ 的整列生成函数都是 $`e^{j-1}F_j`$。

**首点额外有一因子 $`S`$。** 对每个 $`j`$ 都有 $`XF_j\in (S)`$，这里和下文的理想允许所处动机权重的系数。事实上令 $`S=0`$ 后，仅余 $`X_0=1,\ X_1=T,\ X_2=(T^2-1/z)/4`$。任意二次输入 $`f(q)=1+cq+dq^2`$ 下，$`\dot q=f(q)`$ 的 Schwarzian 为 $`2d-c^2/2`$，故对称核只依赖两端之差。一步固定动量、按动量平移位置，所有步进交换。按[常 Schwarzian 的证明](ring-order-geometry.md)，非平凡切割括号在这一输入上的本权首点读数为零；所有余权也为零：交换化后 $`P_X=Q_X=0`$，因基本奇切割的首尾相同且变分为零，取括号后两端皆为零，故插入公式 $`P_XP_{\mathrm{rem}}+\mathcal V_X P_{\mathrm{rem}}`$ 也为零。这里只用常系数平移算子的交换。**令 $`S=0`$ 时没有把 $`T`$ 也设为零。**

## 2. 将隐式换元的所有乘积一起保留

令 $`e=\sigma t\phi(e^2)`$ 为权零解。引入 $`s=s(\lambda)`$（与列 $`s_r`$ 无关）和 $`\Lambda`$：
```math
 \frac{ds}{d\lambda}=s^2 S(zs^2),\qquad s(0)=1,\qquad
 \Lambda=-\sigma^{-1}\sum_{j\ge2}e^j
       s(\Lambda)^{j-1}F_j(zs(\Lambda)^2). \qquad (3)
```
这是按正动机权重递推的唯一解。因为
```math
 \partial_\lambda\big(\phi(zs^2)/s\big)=-1 ,
```
代入 (2) 恰得 $`e'=e\,s(\Lambda)`$。这里 $`s(\Lambda)`$ 中包含任意多个低权量的乘积，不是只取第一次变分。

对 $`B\in\mathcal A`$ 以及有理数 $`v`$，有
```math
 \partial_\lambda\big(s^v B(zs^2)\big)=
 s^{v+1}\big(S(v+2\theta)B\big)(zs^2). \qquad (4)
```
所以所有 $`\lambda`$ 系数仍在 $`\mathcal A`$，若 $`B`$ 有因子 $`S`$ 则始终保留。把系数域扩大到[整数尾常量域](ring-memory-tail.md) $`\mathscr C`$ 也可以；它在 $`\theta`$ 下封闭并包含所有 $`J_i`$。由 (3) 的递推和 $`XF_j\in(S)`$，$`\Lambda`$ 的权 $`j`$ 项为 $`e^j`$ 乘 $`\mathcal A`$ 中带动机系数的多项式，而 $`X\Lambda`$ 对应的每个系数都有因子 $`S`$。归纳时 $`X`$ 或落在 $`F_j`$ 上，或落在代入的某个较低权 $`\Lambda`$ 上。

定义
```math
 H_{\alpha,n}=e^{-n}\mathrm{pr}_n
        \left(s(\Lambda)^\alpha I(e\,s(\Lambda))\right).
```
(2) 中两支的每个正权显式响应项剥去 $`e^j`$ 后也都有因子 $`S`$，权零响应则只能通过 $`\Lambda`$ 受 $`X`$ 影响。因此 (4) 给出
```math
 H_{D,\alpha}:=\ell X H_{\alpha,n}\ \in\ S\,\mathscr C[S,T].\qquad (5)
```
所有这些系数在原级数中均无负幂；$`\mathcal A`$ 中的 $`z^{-1}`$ 只是消去高阶输入的写法。令 $`x=(\sigma t)^2=z/\phi(z)^2`$，则精确地
```math
 \frac{D Y_{n+2j}}{c\,\sigma^{n+2j}}
 =[x^j]\left(\phi(z)^{n+\alpha}H_{D,\alpha}(z)\right)_{z=z(x)}
       \qquad(Y=a,b). \qquad (6)
```
这是在整个分次代数中完成换元后才取线性读数，未对 $`D`$ 使用导子法则。

## 3. 为什么第一支非零就足够覆盖第二支？

这里须证明一次线性替换是良定义的。置 $`K_0=\mathbb Q(z)`$，令
```math
 \mathcal M=K_0\langle 1,R,\theta R,\theta^2R\rangle,\qquad B=3\theta .
```
由相邻项比值得
```math
 (B+1/2)R=\tfrac12+z(B+1)(B+2)(B+3)R,\qquad
 BS=z(B+1/2)(B+3/2)(B+5/2)S . \qquad (7)
```
故 $`\mathcal M`$ 在 $`\theta`$ 下封闭。所列四个元素在 $`K_0`$ 上线性无关：清去分母后，若有关系，则对充分大 $`l`$ 有
```math
 \sum_{i=0}^d p_i(l-i)\,R_{l-i}/R_l=0,\qquad \deg p_i\le2 .
```
这是有理函数恒等式。若最大非零移位 $`d\ge1`$，对应比值的最后一因子取 $`j=l-d+1`$，为 $`(3j+1/2)/((3j)(3j-1)(3j-2))`$。在 $`l=d-1,d-1+1/3,d-1+2/3`$ 有三个独占的单极点，更早的因子没有零点抵消它们。于是 $`p_d`$ 有三个不同根，矛盾。只剩移位零时显然也不可能。最后常数项的有理函数系数亦为零。

定义 $`K_0`$-线性映射
```math
 \mathcal L(1)=0,\qquad
 \mathcal L(\theta^j R)=(\theta-1/6)^j S,\quad j=0,1,2 .
```
由 (7) 第一式在 $`B\mapsto B-1/2`$ 后正好成为第二式，得
$`\mathcal L\theta=(\theta-1/6)\mathcal L`$，特别地 $`\mathcal L J_i=S_i`$。因 $`\mathcal M\subset\mathscr C`$ 且 $`S,T`$ 在 $`\mathscr C`$ 上代数独立，可按 $`S,T`$ 多项式系数将该映射线性延拓到 $`\mathcal M[S,T]`$，必要时局部化于 $`S`$。它固定**外乘**的 $`\mathcal A`$ 因子，准确地说是 $`\mathcal A`$-线性的，不是环同态。由 Leibniz 法则，导数移位仍成立。

(3) 不含 $`R`$，故在 (2) 第二支中只需替换那一个 $`J_i`$。经 (4) 每次微分的算子 $`v+2\theta`$ 被送到 $`v-1/3+2\theta`$，恰好和两支初始指数之差吻合。逐项可得
```math
 \boxed{\mathcal L H_{D,4/3}=2H_{D,1}.} \qquad (8)
```
这里没有把 $`\phi`$ 送入 $`\mathcal L`$，也没有逐个数值系数替换。因而第一支在 (6) 左边只要有一项非零，第二支的 $`H`$ 也不可能恒零；不推断其常数项非零。

## 4. 跨多把检测器仍不会丢掉全部尾信息

由 (5)、(6) 和[尾传播判据 §5](ring-memory-tail.md)，每个非零 $`H_{D,\alpha}`$ 都给出非零全阶尾。首点两列用 $`\ell XF_n\in(S)`$ 直接应用不换元的判据。这证明结论 1 和 2。

对同一列同奇偶的有限个读数，取最小输入权 $`n_0`$，在 $`W\lt n`$ 的位置补零。首点对齐时乘 $`z^{(n-n_0)/2}`$。临界列除去公共 $`c\sigma^W`$ 后，在 (6) 中有
```math
 x^{(n-n_0)/2}\phi^{n+\alpha}
     = z^{(n-n_0)/2}\phi^{n_0+\alpha}.
```
于是实线性组合仍是同一类型，系数仍有因子 $`S`$。若组合在某阶不为零，其全阶尾不可能为零，证毕。这里的对齐没有把未知的低阶有限段删掉；后面的[独立性论证](ring-anchor-rank.md)正要用这个区别。

~~~text
python -B verify_ring_anchor_tail.py
python -B -O verify_ring_anchor_tail.py
~~~
