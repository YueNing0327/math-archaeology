# 隐式换元的全阶尾公式：指数随取项阶数增长也不丢主项

[尾演算](ring-memory-tail.md) · [原始响应与拉格朗日反演](ring-depth-growth.md) · [有限复核](verify_ring_memory_composition.py)

旧的[阶乘卷积估计](ring-depth-growth.md)只需判断最大幂是否抵消。这里不预设最大幂有非零系数：先把**所有**阶乘尾统一放进一条换元公式，再判断整条尾是否为零。关键是不能把随 $`n`$ 变化的指数当作固定数，也不能在卷积的各个位置分别改写它。

## 1. 结论

用 $`z=e^2,\ \theta=z\partial_z`$，令 $`S,\phi,J`$ 是具有[两族正规尾](ring-memory-tail.md)的普通形式幂级数，$`S(0)=\phi(0)=1`$，且
```math
 \phi-2\theta\phi=1/S .
```
固定有理数 $`a`$。以 $`x=z/\phi(z)^2`$ 定义唯一的反函数 $`z=z(x)=x+O(x^2)`$，令
```math
 U(x)=\phi(z(x))^a J(z(x)).
```
用 $`\delta`$ 表示尾映射，可以同时保留 $`h_n`$ 与 $`R_n`$ 两个分量，也可只看其中一族。下式的括号 $`[\ ]_n`$ 在尾模中取第 $`n`$ 项的形式渐近展开；乘以 $`z^j`$ 表示把尾右移 $`j`$ 项。
```math
 \boxed{\displaystyle
 (\delta U)_n=
 \Big[\phi^{2n+a-1}
 \Big(\frac{\delta J}{S}+\delta\phi\,(a+2\theta)J\Big)\Big]_n .} \qquad (1)
```
这里从左至右比较的都是以同一对阶乘基准归一化的尾；左边的系数变量为 $`x`$，右边为 $`z`$。$`\theta`$ 在最后一项只作用于 $`J`$。**先固定外层 $`n`$，再作全部卷积**。若内层尾非零，乘 $`\phi^{2n+a-1}`$ 的操作逐族保持最高幂及其系数。故
```math
 \delta U=0\quad\Longleftrightarrow\quad
 \delta J+S(a+2\theta)J\,\delta\phi=0 . \qquad (2)
```
若任一族非零，则 $`[x^n]U`$ 对充分大的 $`n`$ 均非零：$`R_n/h_n\sim c\,n^{1/3}`$，$`c\gt0`$，故两族非零最高幂不能互相抵消。反过来，尾为零本身不推出原级数为零或为多项式。

## 2. 随阶增长的指数如何作用于尾

取 $`b_n=h_n`$ 或 $`R_n`$，两者的相邻项之比都是有理函数，且 $`b_n/b_{n-1}\sim9n^2`$，见[增长稿 §§1、4](ring-depth-growth.md)（该稿以 $`V_n`$ 记 $`R_n`$）。写一族尾为 $`b_n L(n)`$，其中 $`L(n)`$ 是 $`n^{-1}`$ 的形式 Laurent 级数，正向幂有上界。记 $`q=2n+a-1`$，则
```math
 \frac1{b_n}[\phi^q\, b_\bullet L(\bullet)]_n
 =\sum_{j\ge0} [z^j]\phi^q\,
       \frac{b_{n-j}}{b_n}\, L(n-j). \qquad (3)
```
这是形式式子，每项先按固定 $`j`$ 在 $`n=\infty`$ 展开。因为 $`[z^j]\phi^q`$ 是 $`q`$ 的次数不超过 $`j`$ 的多项式，且阶乘比以 $`n^{-2j}`$ 开始，若 $`\deg_n L=d`$，则第 $`j`$ 项最高次至多 $`d-j`$。所以任一给定幂都只涉及有限项，且 $`j=0`$ 完整保留最高项。特别地，该操作是单射。这里 $`q`$ 不因 $`L(n-j)`$ 中的移位而变成 $`2(n-j)+a-1`$。

对任意固定的普通级数 $`H`$（同样具有上述正规尾），有
```math
 \mathrm{Tail}\!\left([z^n]\phi^{2n+a-1}H\right)
 =
 \left[\phi^q\left(\delta H+q H\,\delta\phi/\phi\right)\right]_n . \qquad (4)
```
左边表示对这条随 $`n`$ 取系数的数列取尾，而不是对固定指数的幂级数取尾。

**实际余项。** 记 $`B=\phi-1`$。对任意给定的 $`K\ge1`$，将二项式展开截在 $`k\lt K`$。每个固定 $`k`$ 可以用尾的乘积法则：
```math
 \delta(HB^k)=B^k\delta H+kHB^{k-1}\delta\phi ,
```
其中 $`k=0`$ 时略去第二项。再乘次数至多 $`k`$ 的外部多项式 $`\binom qk`$，仍有任意阶展开，因为只处理有限多个 $`k`$。

为控制舍去部分，选足够大的非负整数 $`M`$，使 $`H`$ 和 $`B/z`$ 都受 $`\Omega_i=h_i(i+1)^M`$ 控制。正规尾保证可以这样选，对 $`B/z`$ 而言左移一格至多增加两次增长幂。由[增长稿 (2)](ring-depth-growth.md)的卷积界，对 $`0\le k\le n`$ 有
```math
 |[z^n]HB^k|\le C^{k+1}h_{n-k}(n-k+1)^M.
```
又 $`h_i/h_{i-1}\ge c_1 i^2`$，$`n!/(n-k)!\ge(n/\exp(1))^k`$，且 $`|\binom qk|\le(C_2 n)^k/k!`$。从而
```math
 \sum_{k=K}^n\left|\binom qk[z^n]HB^k\right|
 \le C\,h_n(n+1)^M\sum_{k\ge K}\frac{(C_3/n)^k}{k!}
 =O_K(h_n n^{M-K}).
```
$`K`$ 可随所需精度选取，但在令 $`n\to\infty`$ 前固定。

**形式余项。** 对一族而言，$`B^k`$ 的右移至少为 $`k`$；$`HB^{k-1}`$ 的右移至少为 $`k-1`$。和 (3) 同理，外乘 $`\binom qk`$ 后，两部分的最高增长幂分别至多为 $`\deg_n(\delta H)-k`$ 和 $`\deg_n(\delta\phi)+2-k`$，次数在该族除去 $`b_n`$ 后计。因此舍去部分在形式尾中也随 $`K`$ 降到任意指定次数以下。把全部项合并，用 $`k\binom qk=q\binom{q-1}{k-1}`$ 即得 (4)。这一步同时证明所取数列确有两族全阶展开。

## 3. 反函数产生的两项恰好合并

对 $`x=z/\phi^2`$ 作形式留数换元，$`dx/x=(1-2\theta\phi/\phi)\,dz/z`$，故
```math
 [x^n]U=[z^n]\phi^{2n+a}J(1-2\theta\phi/\phi)
       =[z^n]\phi^q H,\qquad H=J/S . \qquad (5)
```
形式留数换元只需检查单项式：$`x^m dx/x`$ 在 $`m\ne0`$ 时为全微分，$`m=0`$ 时换元后留数仍为 1。没有用到解析反函数或级数收敛性。

在尾模中 $`\theta`$ 作用为乘当前项下标，满足对普通级数乘尾的 Leibniz 法则，且与取尾交换。对任意固定尾 $`g`$，将 $`\theta(\phi^q g)`$ 展开，并在第 $`n`$ 项取值，得
```math
 \begin{aligned}
 [q\phi^q(1-2\theta\phi/\phi)g]_n
 &= [\phi^q(q+2\theta)g-2\theta(\phi^q g)]_n\\
 &= [\phi^q(a-1+2\theta)g]_n .
 \end{aligned}\qquad (6)
```
求导时 $`q`$ 是固定的外部参数，最后才用 $`q-2n=a-1`$。在 (4) 代入
```math
 \delta H=\frac{\delta J}{S}+J(1-2\theta)\delta\phi,
 \qquad H/\phi=J(1-2\theta\phi/\phi),
```
对含 $`q`$ 的项用 (6)，取 $`g=J\delta\phi`$。出现的 $`2J\theta\delta\phi`$ 与前项抵消，留下 (1)。这也解释了为什么不能直接删掉 $`\phi^q`$ 后再处理与 $`q`$ 相乘的项：若较高幂全部抵消，导数修正会影响首个非零幂。

## 4. 对应到两列临界响应

此处区分两种操作：$`D`$ 是在多重 ζ 系数上先用权 $`w`$ 的李导子再取权零分量，$`\delta`$ 是对得到的有理数序列取阶乘尾。先做 $`D`$，后做 $`\delta`$。记 $`\varepsilon`$ 为权零投影、$`\sigma=2/3`$，用[增长稿 §§4、5](ring-depth-growth.md)的 $`F_w,X,f,g`$，令
```math
 (A_k,C,\alpha,I)=(a_k,-2,1,f)
 \quad\text{或}\quad (b_k,1,4/3,g),
 \qquad
 J=e^{-w}DI-\sigma^{-1}S F_w(X)(\alpha+2\theta)\varepsilon I .
```
由于同奇偶分次，$`J`$ 是 $`z=e^2`$ 的普通幂级数。则
```math
 \boxed{\displaystyle
 \frac{D A_{w+2n}}{C\sigma^{w+2n}}
     =[x^n]U,\qquad a=w+\alpha,\quad x=(\sigma t)^2,\quad
 U=\phi(z)^a J(z),\quad x=z/\phi(z)^2 .} \qquad (7)
```
这里 $`\phi`$ 只取原换元的权零部分。确实，设隐式关系为 $`e=\sigma t\,\Phi(e)`$，取权零后 $`\varepsilon\Phi(e)=\phi(e^2)`$，而在固定 $`e`$ 上 $`D\Phi=-\sigma^{-1}e^w F_w(X)`$。对隐式关系取一阶变分，得到
```math
 \frac{De}{e}=\frac{D\Phi}{\phi-2\theta\phi}=S D\Phi ,
```
式中分母的 $`e`$ 和右边的自变量都取权零解。再对 $`(e/(\sigma t))^\alpha I(e)`$ 变分，得到 $`\phi^\alpha e^w J`$，即 (7)。因此适用 (1)–(2)，无需预先知道原响应的最高增长幂。

~~~text
python -B verify_ring_memory_composition.py
python -B -O verify_ring_memory_composition.py
~~~

[有限复核](verify_ring_memory_composition.py)以两族阶乘系数和有理指数构造测试级数，对比直接反函数代入、带参数的留数换元及线性变分，另检查 (6) 的移位约定。这些是有限恒等式交叉检查；全阶余项由 §2 给出。
