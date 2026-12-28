# 固定 Airy 输入：前 $`N`$ 阶的深度纪录至少按 $`N/9`$ 增长

[有限阶的深度下界](ring-edge-depth-finite.md) · [进一步提高到 9/77](ring-slope-deficit.md) · [每一项的渐近问题](ring-slope-growth.md) · [切割通式](ring-slope-commutator.md) · [有理数复核](verify_ring_slope_record.py)

设 $`K_h`$ 是深度不超过 $`h`$、权重任意的所有收敛多重 ζ 在代数数上生成的域，$`K_0=\overline{\mathbb Q}`$。定义
```math
 \Delta(Y)=\min\{h\ge0:Y\text{ 在 }K_h\text{ 上代数}\},\qquad
 M_A(N)=\max_{1\le n\le N}\Delta(A_n).
```
$`\Delta(Y)\ge d`$ 意味着即使允许分式和代数扩张，所有不到 $`d`$ 重的值仍不足以表示 $`Y`$。$`M_A`$ 只问一列截至某阶**曾经达到过**的深度，不要求后面的每项都守住它。

**定理。** 对原来固定的 Airy 输入和任意整数 $`d\ge4`$，可在下列范围各找到至少一个深度不低于 $`d`$ 的系数：

| 系数 | 展开阶范围 | 展开阶奇偶性 |
|---|---|---|
| $`C_r,s_r`$，同一个 $`r`$ | $`3d-1\le r\le 9d-1`$ | $`r\equiv 3d-1\pmod 2`$ |
| $`a_k`$ | $`3d\le k\le 9d-2`$ | $`k\equiv3d\pmod 2`$ |
| $`b_k`$ | $`3d\le k\le 9d`$ | $`k\equiv3d\pmod 2`$ |

两列临界系数的 $`k`$ 不必相同，$`b_k`$ 已去掉整列外的 $`C_*`$。首行上界还可收紧至 $`9d-5`$，见 §3 末。取 $`d=\lfloor N/9\rfloor`$ 就有
```math
 \boxed{\displaystyle M_A(N)\ge\lfloor N/9\rfloor,\qquad
 N\ge36,\quad A=C,\ s,\ a,\ b.} \qquad (1)
```
[进一步按词的深度扣除次数](ring-slope-deficit.md)，可将这个下界提高到 $`\lfloor9N/77\rfloor`$（$`N\ge35`$）。

这是对全部深度的线性纪录下界，不是证明每三阶就必升一重，也没有给出首次达到深度 $`d`$ 的展开阶。以下先证动机版本；传递到实际数值时用[动机稿 §1](ring-edge-motivic.md)的外部 Hoffman 基结果，不采用该输入则只作动机结论。证明中的模 7 操作全部针对**有理读数**，不对实数 ζ 取模。

## 1. 要控制的是一个级数开头能连续消失几项

取[交换子稿](ring-slope-commutator.md)的 $`D_d`$，降权 $`w=3d`$。首点和位置两列在 $`d\equiv1\pmod7`$ 时改用[矩阵稿](ring-depth-matrix.md)中的 $`T_{d-1}`$，此时 $`w=3d+2`$。用 $`L`$ 统一表示这两个导子，$`\varepsilon`$ 取权重零部分，记 $`D=\varepsilon L`$。两种 $`L`$ 都消去深度小于 $`d`$ 的全部动机多重 ζ。由乘法、商法则和特征零下最小多项式的可分性，$`L`$ 也消去在它们所生成的域上代数的元素，详见[增长稿 §6](ring-depth-growth.md)。所以 $`D(Y)\ne0`$ 就足以推出 $`\Delta(Y)\ge d`$。这里的 $`D`$ 只读权重 $`w`$，不把低权乘积或更高权混入。

令 $`z=e^2`$。以 $`X_i`$ 暂时表示独立变量，赋次数 $`i`$。按[齐次稿 §§1–2](ring-edge-jets.md)定义
```math
 F_w=D\widetilde C_{w-1},\qquad
 G_{w,u}=D\widetilde P_{w-2,u}\quad(0\le u\le w-2).
```
两式分别齐次于 $`w-1`$ 和 $`w-2-u`$。由[整性引理](ring-slope-integral.md)，这些多项式的系数均在 $`\mathbb Z_{(7)}`$，即化简后分母不含 7。这一步不能直接假定：原递推的积分本身可以含分母 7。

现在代入真实的形式输入
```math
 \begin{gathered}
 h_j=\frac{(6j)!}{192^j(3j)!\,j!},\qquad
 S_i(z)=\sum_{j\ge0}h_j\frac{(3j+1/2)_i}{i!}z^j,\qquad
 X_i=S_0^{i-1}S_i\quad(i\ge1).
 \end{gathered}
```
这里 $`(a)_i`$ 是升阶乘；$`h_j`$ 的相邻比值正是[增长稿 §1](ring-depth-growth.md)的递推。齐次化给出
```math
 \begin{aligned}
 \sum_{r\ge1}D(C_r)e^r
   &=\sum_{r\ge1}D(s_r)e^r=e^{w-1}F_w(X),\\
 \sum_{r\ge u}D(P_{r,u})e^r
   &=e^{w-2}S_0^{u+2}G_{w,u}(X).
 \end{aligned} \qquad (2)
```
第一行用到了 $`s_r-C_r`$ 为有理数。第二行在 $`u\gt w-2`$ 时为零。

下面反复用一个简单原则：若有理级数乘某个非零常数后在 $`\mathbb Z_{(7)}[[z]]`$ 中，约化后是非零且次数至多 $`m`$ 的多项式，则原级数在 $`z=0`$ 的消失阶至多为 $`m`$。可以先除去常数项为 1 的因子，再看剩余次数。用别的点验证多项式不为零，并不需要在该点求原无穷级数的和。

## 2. 模 7 后，所有泰勒变量在同一个点退化

由阶乘中的倍数计数，
```math
 v_7(h_j)=\sum_{q=7,7^2,\ldots}
 \left(\left\lfloor\frac{6j}{q}\right\rfloor
 -\left\lfloor\frac{3j}{q}\right\rfloor
 -\left\lfloor\frac{j}{q}\right\rfloor\right).
```
每项非负。$`2\le j\le3`$ 时直接看 $`q=7`$ 一项即严格为正；$`j\ge4`$ 时该项至少为 $`\lfloor2j/7\rfloor\ge1`$。又
```math
 \frac{(3j+1/2)_i}{i!}=[y^i](1-y)^{-3j}(1-y)^{-1/2}
```
只有 2 的幂作分母，因为第二个因子的第 $`i`$ 项是 $`4^{-i}\binom{2i}{i}`$。故各 $`S_i`$ 都可以逐系数模 7，约化后只剩 $`j=0,1`$ 两项。下文在 $`\mathbb F_7[z]`$ 中沿用原符号，写
```math
 x=S_0=1+5z,\qquad S_1=4,\qquad S_3=-1,\qquad
 \deg_z S_i\le1,\quad \deg_z X_i\le i . \qquad (3)
```
这里 $`h_1=5/8`$；$`S_1,S_3`$ 的一次项都因 $`(7/2)_i`$ 含 7 而消失。于是 $`z=4`$ 时 $`x=0`$，$`X_1=4`$，其余 $`X_i=0`$。以下所有在 $`z=4`$ 的代入都在消去公共因子后的**有限多项式**上进行。

## 3. 首点与位置：先除去二次输入留下的零

在独立变量下，$`F_w`$ 没有只含 $`X_1,X_2`$ 的单项式。[二次稿 §1](ring-edge-quadratic.md)说明这部分只出现同权单 ζ，而 $`L`$ 会把它消去。每个剩余的单项式都至少含一个 $`X_i`$，$`i\ge3`$。代入 $`X_i=x^{i-1}S_i`$ 后，$`x^2`$ 整除 $`F_w(X)`$，恰含两次 $`x`$ 的可能性只有一个 $`X_3`$ 和其余全部为 $`X_1`$。于是
```math
 \frac{F_w(X)}{x^2}\equiv
 c_w\,4^{w-4}S_3\pmod{x},\qquad
 c_w=[X_1^{w-4}X_3]F_w .
```
[交换子稿 (1)](ring-slope-commutator.md)和[矩阵稿 (3)](ring-depth-matrix.md)分别给出
```math
 c_w=
 \begin{cases}
 691\cdot2^{d-4}(d-1)/36,
       &L=D_d,\ w=3d,\ d\not\equiv1\pmod7,\\
 -2^{d-3}\big(7(d-1)+22\big),
       &L=T_{d-1},\ w=3d+2,\ d\equiv1\pmod7 .
 \end{cases}
```
两种选择模 7 都非零。这个论证也说明：即使某个 $`D_d`$ 的三次项在模 7 下消失，$`x^2`$ 的整除性仍然成立，后两列会用到这一点。

由 (3) 及齐次性，$`F_w(X)`$ 的次数至多为 $`w-1`$。除去 $`x^2`$ 后次数至多为 $`w-3`$，并且在 $`z=4`$ 非零。因此原有理级数 $`\mathrm{ord}_z F_w(X)\le w-3`$，由 (2) 可取
```math
 r=w-1+2\mathrm{ord}_z F_w(X)
 \le 3w-7\le9d-1 .
```
该 $`r`$ 同时适用于 $`C_r`$ 和 $`s_r`$，且有表中所列的下界和奇偶性。

**再收紧四阶。** 只需考虑 $`w=3d+2,\ d\equiv1\pmod7`$，因为另一种选择已经给出 $`9d-7`$。由 $`(1-y)^7=1-y^7`$，取常数项为 1 的形式平方根可得
```math
 \sum_{i\ge0}S_i(z)y^i
 \equiv\frac{(1-y)^3+5z}{\sqrt{1-y^7}}\pmod7 .
```
故 $`X_i`$ 在 $`i\equiv4,5,6\pmod7`$ 时为零，而在 $`i\equiv1,2,3\pmod7`$ 时次数至多为 $`i-1`$。由于 $`w-1=3d+1\equiv4\pmod7`$，任意保留下来的单项式中至少有两个下标不是 7 的倍数（按重数计）。所以总次数至多 $`w-3`$，除去 $`x^2`$ 后至多 $`w-5`$，得 $`r\le3w-11=9d-5`$。

## 4. 临界两列：在取模前消掉隐式换元

从现在起一律取 $`L=D_d,\ w=3d`$。设 $`\sigma=2/3`$，沿用[两列展开](ring-depth-growth.md)的变量
```math
 e=\sigma t\Phi(e),\qquad
 \Phi(e)=1-\sigma^{-1}\sum_{r\ge1}s_r e^{r+1},
 \qquad U=\frac e{\sigma t}.
```
这里先在有理数上工作。不能直接把 $`\Phi`$ 当作可模 7 的级数。用 $`\delta^2=0`$，逐系数作代数同态 $`Y\mapsto\varepsilon Y+\delta D(Y)`$；这是因为 $`D`$ 是导子再取权重零。记 $`e=e_0+\delta e_1`$ 为变换后的解，$`\Phi_0=\varepsilon\Phi`$、$`\Phi_1=D\Phi`$ 只作用于系数，右边暂视 $`e`$ 为独立变量。由[传播稿 §3](ring-edge-propagation.md)及 (2)，
```math
 \begin{aligned}
 \Phi_0(e)-e\Phi_0'(e)
 &=1+\sigma^{-1}\sum_{r\ge1}r(s_r-C_r)e^{r+1}
   =\frac1{S_0(e^2)},\\
 \Phi_1(e)&=-\sigma^{-1}e^w F_w(X(e^2)).
 \end{aligned}
```
用 $`e_0=\sigma t\Phi_0(e_0)`$ 解出一次变分，得到
```math
 \frac{e_1}{e_0}
 =\frac{\Phi_1(e_0)}{\Phi_0(e_0)-e_0\Phi_0'(e_0)}
 =-\sigma^{-1} e_0^w S_0(e_0^2)F_w(X(e_0^2)). \qquad (4)
```

把两列统一写成 $`\sum_k A_k t^k=c U^\alpha P(e)`$。设
```math
 J_i(z)=\sum_{j\ge0}\frac{2^j(3j)!}{\prod_{l=1}^j(6l+1)}
                 \binom{3j+i}{i}z^j .
```

| $`A_k`$ | $`c`$ | $`\alpha`$ | $`P`$ | $`B_i`$ |
|---|---:|---:|---|---|
| $`a_k`$ | $`-2`$ | $`1`$ | $`f`$ | $`S_i/2`$ |
| $`b_k`$ | $`1`$ | $`4/3`$ | $`g`$ | $`J_i`$ |

由[增长稿 §4](ring-depth-growth.md)的响应式和 (2)，对独立变量 $`e`$ 有
```math
 \varepsilon P(e)=B_1(z),\qquad
 DP(e)=e^w\sum_{u=0}^{w-2}B_{u+3}(z)S_0^{u+2}G_{w,u}(X).
```
变分时，$`U^\alpha`$ 与 $`P`$ 的自变量变化合计给出
$`(e_1/e_0)(\alpha+2z\partial_z)B_1`$，再加 $`P`$ 本身的系数变化。代入 (4) 得
```math
 \begin{aligned}
 \sum_k D(A_k)t^k
 &=c\left(\frac{e_0}{\sigma t}\right)^\alpha e_0^w R_A(e_0^2),\\
 R_A(z)&=\sum_{u=0}^{w-2}B_{u+3} S_0^{u+2}G_{w,u}(X)
       -\sigma^{-1}S_0 F_w(X)(\alpha+2z\partial_z)B_1 .
 \end{aligned} \qquad (5)
```
$`e_0=\sigma t+O(t^3)`$ 是奇级数，因为 $`\Phi_0`$ 为偶级数。外面的幂是常数项为 1 的偶级数。因此只要 $`R_A\ne0`$，第一次出现 $`D(A_k)\ne0`$ 的位置**恰好**是
```math
 k=w+2\mathrm{ord}_z R_A.
```
这个等式在特征零下成立。我们只需对 $`R_A`$ 的显式表达式取模，不对 $`e_0`$ 或分数次幂取模。

## 5. 在退化点留下唯一的间隙项

**第一支。** 模 7 后 $`B_i=S_i/2`$，由 §3 的整除性，(5) 两项都可除以 $`x^2`$：
```math
 \frac{R_a}{x^2}
 =\sum_{u=0}^{w-2}\frac{S_{u+3}}2 x^u G_{w,u}(X)
 -\frac32\,\frac{F_w(X)}{x}(1+2z\partial_z)\frac{S_1}2 .
```
求和项次数至多 $`1+u+(w-2-u)=w-1`$；校正项次数也至多 $`w-1`$，且还含一个 $`x`$。故在 $`z=4`$ 只剩 $`u=0`$，由[交换子稿 (1)](ring-slope-commutator.md)及齐次性得到
```math
 \left.\frac{R_a}{x^2}\right|_{z=4}
 =-\frac12\,4^{w-2}G_{w,0}(1,0,\ldots)
 =-\frac12\,4^{w-2}\frac{-691\cdot2^{d-4}}9
 \ne0\quad\text{于 }\mathbb F_7 .
```
因此 $`\mathrm{ord}_z R_a\le w-1`$，可取 $`k\le3w-2=9d-2`$。

**第二支。** 这里 $`B_i=J_i`$ 的系数可能有分母 7，不能照搬第一支的约化。[第二支分母引理](ring-slope-second.md)恰对 (5) 的 $`R_b`$ 适用：其假设的整性、齐次性、$`x^2`$ 整除性和 $`G_{w,0}`$ 的读数已分别由 §§1–3 和上式给出。该引理证明 $`7R_b`$ 可模 7，除去 $`x^2`$ 后为次数至多 $`w`$ 的多项式，在 $`z=4`$ 的值为 $`4\cdot2^{d-4}\ne0`$。故 $`\mathrm{ord}_z R_b\le w`$，可取 $`k\le3w=9d`$。这就证明了表和 (1)。

**复核。** [切割脚本](verify_ring_slope_commutator.py)重建小权读数和矩阵，[纪录脚本](verify_ring_slope_record.py)复核有限的级数运算。线性界来自取模后多项式的次数和退化点读数，不来自这些有限算例的外推。整个论证没有给渐近参数赋实数值，也没有假设无穷展开收敛。

~~~text
python -B verify_ring_slope_commutator.py
python -B verify_ring_slope_record.py
~~~
