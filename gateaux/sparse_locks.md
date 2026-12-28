# 锁住第 1、2、4、8、16……阶，其他导数还能降价吗？

[无锁的指数精度曲线](exponential_tolerance.md) · [次指数精度](subexponential_tolerance.md) · [端点多项式检验](endpoint_jets.md) · [精确旋转代价](vertical_boundary.md)

四正四负循环。把第 $`1,2,4,8,\ldots`$ 阶导数写死，一点都不许改；其余各阶只准改动原来大小的 $`e^{-\sqrt k}`$。这样仍能把最低双侧代价从 $`\sqrt2`$ 降到 **$`4-2\sqrt2`$**，而且真能达到。把其余容差压到 $`e^{-k/\log\log k}`$（取充分大的 $`k`$），结论也不变。

甚至可以把每个 $`2^j`$ 后面连续 $`\lfloor 2^{j/2}\rfloor`$ 项一并锁住。关键在于前 $`n`$ 项中锁住的个数是 $`o(n)`$，不要求相邻两把锁越离越远。反过来，若改锁全部偶数阶，四正四负就完全降不了价。以下为本线推演。

## 1　零密度的硬锁不改变整条精度曲线

令 $`M_k=\sum_{n\ge1}n^k/n!`$，$`A_k=k!M_k`$。一列归一化数据 $`c=(c_k)_{k\ge0}`$ 规定 $`f^{(k)}(0)=A_k c_k`$。记

```math
 D_I(f)=\limsup_k\left(\frac{\sup_I|f^{(k)}|}{A_k}\right)^{1/k},
 \qquad J(c)=\inf_{f^{(k)}(0)=A_kc_k}\ \inf_{a>0}D_{[-a,a]}(f).
```

只取双侧光滑且定义在相应闭段邻域的函数。允许复数，实数据可用实函数。

设锁集 $`E\subset\mathbb Z_{\ge0}`$ 满足

```math
 \#(E\cap[0,n])=o(n).
```

目标 $`s_k=\sum_{j=1}^p a_j e^{ik\theta_j}`$ 为有限相位和，合并相同相位、删去零系数后仍有 $`p\ge1`$ 项，允许有限前缀例外。要求

```math
 c_k=s_k\quad(k\in E),\qquad
 |c_k-s_k|\le\epsilon_k\quad(k\notin E).                              \tag{1}
```

只沿**未锁**下标假定 $`\epsilon_k\ge0,\ \epsilon_k\to0,\ \epsilon_k^{1/k}\to\rho\in[0,1]`$。记

```math
 \vartheta=\min_j\arcsin|\sin\theta_j|,\qquad
 \tau=\min\{\arccos\rho,\vartheta,\pi/2-\vartheta\},\qquad
 D(\rho,\vartheta)=\frac{2\cos\tau}{1+\sin(\vartheta-\tau)}.
```

那么

```math
 \boxed{\quad
 \{J(c):c\text{ 满足 (1)}\}
 = [D(\rho,\vartheta),\,\max\{D(0,\vartheta),2\rho\}].
 \quad}                                                               \tag{2}
```

这与[无锁公式 (8)](exponential_tolerance.md)完全相同。每档都能选一条真函数，在一个固定双侧邻域达到该统一率，且可令零点之外实解析。若导数整体再乘 $`d^k`$（$`d>0`$），由换元 $`x\mapsto dx`$，区间两端同乘 $`d`$。

**要解决的困难。** 不可以直接把一条近似方案在锁点上的系数改回去：稀疏出现的同号误差也可能单独要付两倍。我们会在锁点精确补差，同时允许校正项在未锁点留下一点可控的误差。这样校正只需付 $`\rho`$，不高于 (2) 的最低值。

## 2　一个与目标串无关的校正引理

先固定任意零密度 $`E`$，给未锁处指定任意 $`\eta_k>0`$，只要求沿未锁处 $`\eta_k^{1/k}\to1`$。存在一张仅由 $`E,\eta`$ 决定的正表 $`\delta_k`$（$`k\in E`$），满足

```math
 \delta_k\le (k+1)^{-2},\qquad \delta_k^{1/k}\to1
       \quad(k\to\infty,\ k\in E).
```

若锁集有限，最后的极限条件略去。对锁处**任意** $`|d_k|\le\delta_k`$，都存在一条同时满足全部阶约束的 $`g\in C^\infty(\mathbb R)`$ 满足

```math
 \boxed{\quad D_{\mathbb R}(g)\le1,\qquad
 \frac{g^{(k)}(0)}{A_k}=d_k\ (k\in E),\qquad
 \left|\frac{g^{(k)}(0)}{A_k}\right|\le\eta_k\ (k\notin E).\quad}      \tag{3}
```

引理的关键是下列**系数界**。令 $`s(t)=\sqrt{|t|\log(e+|t|)}`$（与有下标的串 $`s_k`$ 不同）。考虑所有复多项式 $`P(z)=\sum p_k z^k`$ 满足

```math
 U(P)=\sum_{k\notin E}|p_k|A_k\eta_k\le1,\qquad
 V(P)=\sup_{t\in\mathbb R}e^{-\sqrt2 s(t)}|P(it)|\le1 .              \tag{4}
```

尽管 $`U`$ 完全不管锁处，对 $`k\in E`$ 仍有

```math
 C_k:=\max\{1,\sup_{P\text{ 满足 (4)}}|p_k|A_k\}<\infty,
 \qquad \log C_k=o(k).                                                \tag{5}
```

第 3 节证明它。先看怎样推出引理。

取 $`\delta_k=1/[2(k+1)^2 C_k]`$。对满足 (4) 的多项式，

```math
 \left|\sum_{k\in E}p_k A_k d_k\right|
 \le\sum_{k\ge0}\frac1{2(k+1)^2}<1 .
```

按[端点检验](endpoint_jets.md)的办法，把这个泛函看成定义在

```math
 P\longmapsto \big((A_k\eta_k p_k)_{k\notin E},\,W(t)P(it)\big),
 \qquad W(t)=e^{-\sqrt2 s(t)}
```

的像上。第二分量保证表示唯一。用复 Hahn–Banach 以范数至多 1 延拓到 $`\ell^1(E^c)\oplus_\infty C_0(\mathbb R)`$，分开两个分量即有

```math
 \sum_{k\in E}p_k A_k d_k
 =\sum_{k\notin E}z_k A_k\eta_k p_k+\Lambda(W(t)P(it)),
 \qquad \|z\|_\infty,\|\Lambda\|\le1 .
```

故 $`g(x)=\Lambda(W(t)e^{itx})`$ 的归一化导数在锁处是 $`d_k`$，其余是 $`-z_k\eta_k`$。求导可在一致范数下进行。由[端点判据 §2 的矩估计](endpoint_jets.md)，

```math
 \|g^{(k)}\|_\infty\le\sup_t |t|^k e^{-\sqrt2 s(t)},\qquad
 D_{\mathbb R}(g)\le 2/(\sqrt2)^2=1 .
```

锁处数据为实时，取实部即可。这一拆分并未把未知常数留给逐项误差表。

## 3　证明系数界：先截断，再取出一个系数

**有限项的提取。** 对有限整数集 $`F\subset\mathbb Z_{\ge0}`$、$`k\in F`$，

```math
 |a_k|\le
 \sqrt{2k+1}\prod_{j\in F\setminus\{k\}}\frac{k+j+1}{|k-j|}
 \ \sup_{0\le x\le1}\left|\sum_{j\in F}a_j x^j\right|.               \tag{6}
```

确实，$`L^2[0,1]`$ 中幂函数的 Gram 矩阵为 $`G_{ij}=1/(i+j+1)`$，正定。提取第 $`k`$ 项的泛函范数平方是 $`(G^{-1})_{kk}`$。求逆的这一项无需整张矩阵：有理函数 $`\sum_{j\in F}(G^{-1})_{jk}/(z+j+1)`$ 在各 $`i\in F`$ 的值为 $`\mathbf1_{i=k}`$，故等于

```math
 \prod_{j\in F\setminus\{k\}}\frac{z-j}{k-j}\prod_{j\in F}\frac{k+j+1}{z+j+1}.
```

两侧清分母后是次数至多 $`|F|-1`$ 的多项式。在 $`z=-k-1`$ 取留数即得 (6)。

固定充分大的整数 $`C`$，取 $`F=E\cap[0,Cm]`$。对每个 $`k\in F`$，(6) 的因子一致不超过某个 $`L_m=e^{o(m)}`$。理由是 $`b=|F|-1=o(m)`$，$`b`$ 个正整数距离每个最多重复两次，故乘积至多为

```math
 \frac{(2Cm+1)^b}{\lfloor b/2\rfloor!^2}.
```

取对数为 $`O(b\log(em/b)+\log m)=o(m)`$，空积按 1 处理。空集时取 $`L_m=1`$。这里**只截到 $`Cm`$**；若直接把 (6) 乘到任意高次，零密度并不足以使无限乘积收敛。

**虚轴上的大小。** 以下整数 $`m\ge3`$，置 $`T_m=m^2/\log m`$，$`P_E(z)=\sum_{k\in E}p_k z^k`$。由 (4)，

```math
 \sup_{0\le t\le T_m}|P_E(it)|\le \exp[2m+o(m)]                         \tag{7}
```

对所有测试多项式统一成立。因为 $`\sqrt2 s(T_m)=2m+o(m)`$，总多项式已有此界。未锁部分对任意固定 $`0<q<1`$ 有 $`\eta_k\ge c_q q^k`$。取 $`n=\lfloor m/\log m\rfloor`$，由 $`M_k\ge n^k/n!`$ 得

```math
 |P(it)-P_E(it)|\le c_q^{-1} n!\exp(T_m/(qn)),\qquad 0\le t\le T_m .
```

右边对数至多 $`(1+1/q)m+o(m)`$，先取上极限再令 $`q\uparrow1`$ 即得 (7)。

**高次尾怎么吸收。** 对每个测试多项式单独置 $`B=\max_{k\in E}|p_k| A_k e^{-k}`$，空集取零。这是有限数，但还不知道能否统一控制。由

```math
 A_j^{1/j}\sim \frac{j^2}{e^2\log j}
```

（见[端点延拓 §1](jet_extension.md)和 Stirling 公式），取固定大整数 $`C`$，可使 $`m`$ 充分大时

```math
 \sum_{j>Cm}\frac{e^j T_m^j}{A_j}\le e^{-m}.
```

的确，$`e T_m/A_j^{1/j}\le 2e^3(m/j)^2\log j/\log m\le1/2`$，最后一步用 $`\log j/j^2`$ 递减并先取 $`C`$ 足够大。于是把 $`P_E`$ 截到 $`Cm`$ 时在 (7) 的范围内只损失 $`B e^{-m}`$。将 (6) 用于 $`t=T_m x`$，得到

```math
 |p_k|A_k\le \frac{A_k}{T_m^k} L_m
                 \big(\exp[2m+o(m)]+B e^{-m}\big)\qquad(k\in F).     \tag{8}
```

为排除循环估计，先只求 $`B`$ 的统一常数界。$`k\le m`$ 时 $`A_k/T_m^k`$ 一致有界，因为 $`A_k^{1/k}\le T_k`$ 对充分大 $`k`$ 成立，$`T_k`$ 递增；特别地 $`A_m/T_m^m=\exp[-2m+o(m)]`$。若 $`B>0`$，取达到 $`B`$ 的 $`k`$，令 $`m=\max(k,m_0)`$，其中固定 $`m_0`$ 充分大。用 (8) 乘 $`e^{-k}`$，右边含 $`B`$ 的系数一致小于 $`1/2`$，可吸回。其余项在 $`k=m`$ 时为 $`\exp[-m+o(m)]`$，在 $`k<m_0`$ 时有固定常数界。故 $`B`$ 统一有界。最后再用 (8) 取 $`m=k\to\infty`$，即得 (5)。小下标也由 $`B`$ 的统一界覆盖。

## 4　怎样用一张无锁方案补齐所有硬锁

若 $`\rho=0`$，直接把锁处和所有零容差暂补成正数 $`(k+1)^{-k-1}`$，无锁公式给单点区间 $`\{J(s)\}`$，取 $`c=s`$ 即可。

设 $`0<\rho\le1`$，先把未锁处至多有限个零容差并入 $`E`$。取

```math
 \eta_k=\min\{1,\epsilon_k/(2\rho^k)\}\quad(k\notin E).
```

其根极限为 1，故有第 2 节的 $`\delta_k`$。现在**故意先让锁点也有一点容差**，用无锁表

```math
 \epsilon'_k=
 \begin{cases}
 \epsilon_k/2,& k\notin E,\\
 \rho^k\delta_k,& k\in E .
 \end{cases}
```

这张表全正、趋零、根极限为 $`\rho`$。对 (2) 中任一 $`u`$，由[指数精度公式 (8)](exponential_tolerance.md)可取 $`J(c^*)=u`$，全部满足 $`|c^*_k-s_k|\le\epsilon'_k`$，并有达到该统一率的双侧函数。

在锁点令 $`d_k=(s_k-c^*_k)/\rho^k`$，恰有 $`|d_k|\le\delta_k`$。对第 2 节的校正函数 $`g`$，将 $`g(\rho x)`$ 加到刚才的双侧函数。校正代价至多 $`\rho`$，锁点精确补齐；未锁点多花的误差至多 $`\rho^k\eta_k\le\epsilon_k/2`$。所得 $`c`$ 因而满足 (1)。

还要验证代价**正好是** $`u`$。任一满足 (1) 的串，放宽锁处为 $`\rho^k\delta_k`$、其余保持原容差，再用无锁定理，代价都在 (2) 中。又 $`J(v+w)\le\max(J(v),J(w))`$，当两价不等时必取等（反向相减）。若 $`u>\rho`$，故加校正不改代价；若 $`u=\rho`$，由 $`u\ge D(\rho,\vartheta)\ge1\ge\rho`$，它已是最低值，也不能再降。相加给出的函数在共同闭邻域已达到该率，再用[离点解析引理](analytic_smoothing.md)即可。至此证明 (2)。

## 5　四正四负：换一种锁法看看

令 $`s_k`$ 从下标 0 起循环 $`+,+,+,+,-,-,-,-`$。频率恰为 $`\pi/4`$ 的四个奇数倍，$`\vartheta=\pi/4`$，原价 $`\sqrt2`$。未锁处任意次指数容差都给 $`\rho=1`$，故 (2) 的整段为 $`[4-2\sqrt2,2]`$。若只要求未锁处误差趋零而不指定表，取 $`\epsilon_k=1/(k+2)`$ 即可达到最低值，反向由[右极限公式](right_limits.md)保证。若要保持每一项符号，可把容差先截到 $`1/2`$。若给的未锁容差仅有根极限 1 而不一定趋零，也可先截到 $`1/(k+2)`$，得到兼有逐项合规和误差趋零的解。

改为锁住**全部偶数阶**，不限制奇数阶。任一实现函数的偶部在偶数阶仍有原导数，奇数阶为零，且统一增长率不会增加。相应归一化串是

```math
 (+,0,+,0,-,0,-,0)\quad\text{循环}.
```

它的四个奇数频率都非零：相应 Fourier 系数是 $`(1+e^{-2i\theta})/4`$。由[有限旋转公式](vertical_boundary.md)，仅偶部就需 $`\sqrt2`$，原串又正好可取。故这种锁法连一点都降不了。这个例子说明密集硬锁确会改变答案，但仅有密度还不能决定结果。

## 6　同样锁一半，换四个余数却能降到底

还是四正四负。现在改锁

```math
 E=\{k:k\bmod 8\in\{0,1,6,7\}\}.
```

这与偶数阶一样，每八项恰锁四项。设未锁处容差最终正、趋零且根极限为 1。最低代价却是 $`4-2\sqrt2`$，而不是上节的 $`\sqrt2`$。关键在于可以找到一条代价更低的串，在这四个余数上恰好相同：

| $`k\bmod8`$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| $`s`$ | + | + | + | + | − | − | − | − |
| $`v`$ | + | + | − | − | + | + | − | − |
| $`s-v`$ | 0 | 0 | 2 | 2 | −2 | −2 | 0 | 0 |

两正两负的 $`v`$ 只含 $`\pm\pi/2`$，故 $`J(v)=1`$。用[次指数文 §§2–4](subexponential_tolerance.md)中的**共同乘子**取

```math
 c_k=v_k+(s_k-v_k)\,\widetilde M_k/M_k.                              \tag{9}
```

在锁处差项恰为零。未锁处选乘子的误差表为 $`\epsilon_k/4`$，锁处暂填 $`1/(k+2)`$，有限个零容差可先放宽。该文保证对这张表 $`\eta`$ 有 $`|\widetilde M_k/M_k-1|=o(\eta_k)`$，故最终逐项合规。有限个不合规处用多项式改回原值。

这里不能只引用“存在一份近似”：需要该文给每个相位用**同一个** $`\widetilde M_k/M_k`$，使原有的零项仍为零。其旋转构造使 $`e^{ik\theta}\widetilde M_k/M_k`$ 可按统一率至多 $`2/(1+|\sin\theta|)`$ 实现。因此 (9) 的后项代价至多 $`4-2\sqrt2`$，前项只要 1；下界仍由右极限给出。

同理，对任一有限相位目标，设 $`L`$ 为无锁次指数最低价。只要另一有限相位串 $`v`$ 的**精确**代价不超过 $`L`$，且 $`v=s`$ 在锁集上最终成立，就能达到 $`L`$：把上面的 4 换成 $`1+\sup_k|s_k-v_k|`$ 即可。这个充分条件不限制锁集密度，但用到了次指数容差，不能由此声称对固定指数率也成立。

两种半数锁法的全部可取值分别是 $`[\sqrt2,2]`$ 和 $`[4-2\sqrt2,2]`$。事实上，先把未锁预算减半取得最低价。对任一更高的 $`u\le2`$，再加上锁处为零、未锁处等于 $`\epsilon_k(u/2)^k/2`$ 的非负串。其绝对值的根上极限是 $`u/2`$，由[同号判据](endpoint_jets.md)代价恰为 $`u`$，严格高于刚才取得的最低价，相加后仍为 $`u`$；任一合规串有界，代价不超过 2。
