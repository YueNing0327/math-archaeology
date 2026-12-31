# 另一条边界：互信息能不能一分不差地用完？

[双钟定理](Duality.md) · [图熵](coloring/README.md) · [整盒拼接](product/Saturation.md) · [总论](README.md)

[双钟定理](Duality.md)回答了最坏情形。现在反过来问：如果可以挑选最有利的记录，输出边际 $`p`$ 和记录带来的互信息 $`t`$ 都不许改变，保留原联合律的最低费用 $`H^*`$ 能不能恰好就是 $`t`$？

答案不是一个连续区间，而是由**图和它的补图**共同决定的有限集合。还可以看出，在每个可取等的点附近，往右走一步和往左走一步的费用完全不同。

## 1. 有限谱与两种尖角

删去零质量标号，设 $`p`$ 有 $`n\ge2`$ 项，$`H=H(p)`$。在所有有限记录、$`X\sim p`$、$`I(C;X)=t`$ 的系统上定义

```math
 B_p(t)=\inf [H^*-t],\qquad 0\le t\le H .
```

每个预算都可行，例如以概率 $`t/H`$ 原样给出 $`X`$，否则只给一枚空白。

对标号集上的简单图 $`G`$，记图熵为 $`H_G(p)`$。定义

```math
 \mathcal S(p)=
 \{H_G(p):\ H_G(p)+H_{\bar G}(p)=H\}.
```

$`\bar G`$ 是补图。这里要求的是给定 $`p`$ 下的等号，不要求给所有边际都取等。集合有限，含 $`0,H`$。

**定理。**

```math
 \boxed{\quad B_p(t)=0\quad\Longleftrightarrow\quad t\in\mathcal S(p)
        \quad\Longleftrightarrow\quad H^*=t\text{ 可由有限表实现}.\quad} \tag{1}
```

对任意 $`\tau\in\mathcal S(p)`$，只写留在定义域内的一侧。当 $`x\downarrow0`$，

```math
 \boxed{\begin{aligned}
 B_p(\tau+x)&\asymp_p x\log(1/x),\\
 x-B_p(\tau-x)&\asymp_p x/\log(1/x).
 \end{aligned}} \tag{2}
```

所以最低总费用 $`t+B_p(t)`$ 在点的左边只比 $`\tau`$ 低 $`\Theta_p(x/\log(1/x))`$，而在右边则比 $`\tau`$ 高 $`\Theta_p(x\log(1/x))`$。这里不声称算出了两笔等价常数。

证明不必生成图。给一张实际做到了零余费的表，直接从它的行支撑就能读出一张见证图。更重要的是，记录与种子的数量都没有上限时，表仍不能绕开这些点偷偷把余费做成零。

## 2. 零余费为什么恰好对应一份矩形分割？

用有限独立种子 $`U`$ 表示 $`X=f(C,U)`$。行列都只留正质量。记

```math
 t=I(C;X),\quad u=I(U;X),\qquad
 \eta=H-t-u=I(C;U\mid X)\ge0 .
```

最后的等式来自 $`C,U`$ 独立且 $`X`$ 为二者的函数。此表实际支付的 $`H(X\mid U)-t`$ 就是 $`\eta`$。取最省的种子，才有 $`\eta=H^*-t`$。

$`\eta=0`$ 当且仅当给定每个输出后，行和列仍条件独立。在一个原本为乘积律的空间中，这恰好说每个标号的全部格子构成一个矩形。等价地，令 $`S(C)`$ 为该行出现的标号集，$`T(U)`$ 为该列出现的标号集，则

```math
 |S\cap T|=1\quad\text{对每一对可能出现的行集与列集}.
 \tag{3}
```

输出就是交点。写
$`\alpha_i=\Pr(i\in S),\ \beta_i=\Pr(i\in T)`$，
则 $`p_i=\alpha_i\beta_i`$。固定一行，输出 $`i`$ 的概率恰是 $`\beta_i\mathbf1_{\{i\in S\}}`$，故

```math
 t=-\sum_i p_i\log\alpha_i,\qquad
 u=-\sum_i p_i\log\beta_i .
 \tag{4}
```

用图把这份表压下来。按[图熵的独立集多面体表示](https://www.renyi.hu/~simonyi/kst.pdf#page=2)，记

```math
 H_G(p)=\min_{\alpha\in\mathcal I(G)}
            \sum_i p_i\log(1/\alpha_i),
```

其中 $`\mathcal I(G)`$ 是独立集指示向量的凸包。这个表示也可由[调和篇的分数价格](Harmonic.md)直接得到。对 $`\alpha\in\mathcal I(G),\ \beta\in\mathcal I(\bar G)`$ 总有 $`\alpha\cdot\beta\le1`$，因为独立集与团最多交一点。因此

```math
 -\sum_i p_i\log\alpha_i-\sum_i p_i\log\beta_i-H
  =\sum_i p_i\log\frac{p_i}{\alpha_i\beta_i}\ge0 ,
```

等号恰为逐项 $`p_i=\alpha_i\beta_i`$。

给一份满足 (3) 的表，令两个标号在同一个列集 $`T`$ 出现过时相邻。于是行集全是独立集，列集全是团。(4) 两项已用尽 $`H`$，故各自就是相应的图熵。反过来，由一张取等图，取两侧的极小向量，独立抽取分别以它们为平均指示的独立集和团。交的大小不超过 1，均值又为 1，故 (3) 成立；输出律由逐项乘积给出，恰为 $`p`$。这证完了「精确可达」部分。

例如，若 $`X`$ 自身写成两个独立分量的有序对，把第一份交给记录，第二份交给种子，第一份的熵就在 $`\mathcal S(p)`$。它并不要求 $`p`$ 均匀。更一般的表允许不同标号的矩形取不同形状。

## 3. 一条近等定理，为什么比连续性多出一个对数？

以下证明存在只依赖 $`p`$ 的常数 $`K,\eta_0>0`$，使任何 $`0<\eta<\eta_0`$ 的表，都有某个 $`\tau\in\mathcal S(p)`$ 同时满足

```math
 \boxed{\qquad
 t-\tau\le K\frac{\eta}{\log(1/\eta)},\qquad
 u-(H-\tau)\le K\frac{\eta}{\log(1/\eta)} .
 \qquad} \tag{5}
```

注意是两个**单向**估计。二者左边之和恰为 $`-\eta`$，所以不能同时加上绝对值。

证明中有两种错误。两个名单重叠得太多，损失可能只有线性；两个名单根本不相遇，就必有一次极小概率的选择，它需额外支付一个对数。下文利用这个区别，不把它们粗略合成一个总变差。

### 3.1 两种漏损

令 $`q_i(C)=\Pr(X=i\mid C),\ v_i(U)=\Pr(X=i\mid U)`$，写

```math
 Z=\frac{q_X(C)v_X(U)}{p_X},\qquad \phi(z)=z-1-\log z .
```

因行列独立，$`\mathbb E\sum_i q_i v_i/p_i=1`$，故

```math
 \eta=\mathbb E[-\log Z]
      =\mathbb E\phi(Z)+\sum_i\mathbb E[\mathbf1_{\{X\ne i\}}q_i v_i/p_i].
 \tag{6}
```

取只与 $`n`$ 有关的充分小常数 $`c>0`$，例如 $`2^{-n}/1000`$。这次 $`S,T`$ 不再按正支撑，而是分别保留 $`q_i,v_i`$ 至少为 $`\eta^c`$ 的标号。设

```math
 e=\Pr(X\notin S\cap T),\qquad R=\eta^{1-2c}.
```

若输出不在交中，$`Z\le\eta^c/\min_i p_i`$，故 $`\phi(Z)\ge(c/2)\log(1/\eta)`$ 对充分小的 $`\eta`$ 成立。若交中有别的标号，(6) 的第二项在该格至少记 $`\eta^{2c}`$。于是

```math
 e\ll_p\frac{\eta}{\log(1/\eta)},\qquad
 \Pr(|S\cap T|\ne1)=O_p(R),\qquad
 |\alpha_i\beta_i-p_i|=O_p(R).
 \tag{7}
```

这里及下文 $`\alpha,\beta`$ 记截断后的两侧出现概率。最后一个估计来自比较事件 $`\{i\in S\cap T\}`$ 与 $`\{X=i\}`$。

### 3.2 把一列近等表对齐到一份精确分割

若 (5) 不成立，可取一列 $`\eta\downarrow0`$ 的表，使得对任何谱点，两个超额中较大者除以 $`\eta/\log(1/\eta)`$ 都趋于无穷。以下在子列上推出矛盾。记行、列的截断集合律为 $`\lambda,\nu`$。它们各自至多有 $`2^n`$ 类，不管原记录有多少。

沿子列使两份律收敛，并使每个类型的质量 $`w`$ 的指数 $`\log w/\log\eta`$ 在 $`[0,\infty]`$ 收敛，零质量记作 $`+\infty`$。取 $`1/10<b<1/5`$，它离所有有限极限都超过 $`5c`$；这样的选择存在，因为去掉的区间总长至多 $`10c\,2^{n+1}<1/10`$。于是两侧各有固定的常见类和稀有类。充分往后，每个常见类的质量至少为 $`\eta^b`$，稀有类总质量为

```math
 O(r),\qquad r=\eta^{b+4c}.
```

任意一对常见类的交恰为一点；否则仅这对就会以至少 $`\eta^{2b}`$ 的概率违反 (7)。

令 $`\alpha^0,\beta^0`$ 是两侧出现概率的极限。两份极限律只用常见类，且 $`\alpha_i^0\beta_i^0=p_i`$，故给出 §2 中的精确分割，记其谱点为 $`\tau`$。设

```math
 D=\|\alpha-\alpha^0\|_2+\|\beta-\beta^0\|_2 .
```

以下需要一份比直接取极限律更好的对齐：可在相同的常见类上选新的 $`\lambda^0,\nu^0`$，仍给出同一对 $`\alpha^0,\beta^0`$，而

```math
 \|\lambda-\lambda^0\|_1+\|\nu-\nu^0\|_1=O(D+r).
 \tag{8}
```

给出 (8) 的初等理由。先把稀有质量移到任一常见类，代价 $`O(r)`$。固定有限单纯形、平均映射 $`A`$ 与非空纤维 $`Ax=y`$。单纯形内一点 $`x`$ 到该纤维的距离至多为 $`C\|Ax-y\|`$。否则取违反所有常数的一列点，以 $`x_0`$ 表其到纤维的欧氏投影；沿子列让投影点的零坐标集合固定，并使 $`(x-x_0)/\|x-x_0\|`$ 收敛到单位向量 $`v`$。必有 $`Av=0`$，坐标和为零，在这些零坐标上非负。因此每个 $`x_0`$ 都可沿 $`v`$ 前进一小段留在纤维内。最近点条件却要求 $`(x-x_0)\cdot v\le0`$，与方向极限矛盾。两边分别应用即可。

### 3.3 双线性项的坏符号只能来自漏选

记 $`\delta\alpha=\alpha-\alpha^0,\ \delta\beta=\beta-\beta^0`$。由 (7) 逐坐标有
$`\beta_i\delta\alpha_i+\alpha_i^0\delta\beta_i=O(R)`$。
系数均有正下界，平方展开后得到

```math
 c_0 D^2\le -\delta\alpha\cdot\delta\beta+O(R^2)
```

其中 $`c_0>0`$。而另一边有精确的四角差式

```math
 \delta\alpha\cdot\delta\beta
 =\sum_{S,T}(\lambda_S-\lambda_S^0)(\nu_T-\nu_T^0)
                (|S\cap T|-1).
 \tag{9}
```

这里减去 1 是因为两份改动的总质量都为零。

若两类都常见，该项为零。若两类都稀有，系数非负，负贡献只可能来自空交，总额至多为 $`e`$。若一侧常见、一侧稀有而交数不是 1，后一类的总质量至多为 $`O(R/\eta^b)`$：它与至少一份质量不小于 $`\eta^b`$ 的常见类不相容，使用 (7)。再乘 (8) 给出的常见侧改动量，得到

```math
 c_0 D^2\le e+O\!\left(R^2+\eta^{-b}R(D+r)\right).
```

把一次项配方吸收。由于 $`(R/\eta^b)^2=o(\eta/\log(1/\eta))`$ 且 $`\eta^{-b}Rr=\eta^{1+2c}`$，故

```math
 D^2=O(\eta/\log(1/\eta)).
 \tag{10}
```

若直接把 (9) 中的交数误差全部按绝对值估算，就会丢掉这一阶。

### 3.4 最后回到账面熵

由 (4)，有

```math
 t-\tau=\mathbb E_C\sum_i q_i(C)\log\frac{q_i(C)}{\beta_i^0}.
```

设 $`e_C`$ 为给定行时输出不在 $`S\cap T`$ 的概率。逐行有

```math
 q_i(C)\le\beta_i+e_C,\qquad
 \sum_{i\notin S}q_i(C)\le e_C.
```

第一式用列与行独立。$`S`$ 外的对数贡献非正，因为 $`\eta^c<\min_i\beta_i^0`$。

若 $`S`$ 与所有常见列集都恰交一点，由 $`\nu^0`$ 的支撑知 $`\sum_{i\in S}\beta_i^0=1`$。此时 $`S`$ 中各项 $`q_i-\beta_i^0`$ 的正部和为 $`O(D+e_C)`$，负部和至多再多 $`e_C`$。用

```math
 x\log(x/y)\le (x-y)+(x-y)^2/y,\qquad x\ge0,\ y>0,
```

一次项之和非正，故这一行的总贡献至多为 $`O(D^2+e_C)`$。否则这行仅用正项也有上界 $`O(D+e_C)`$，且这种行的总质量为 $`O(R/\eta^b)`$。取平均并应用 (7)、(10)，就得到

```math
 t-\tau\le O(D^2+e+\eta^{-b}RD)=O(\eta/\log(1/\eta)).
```

换行列再做一次得到另一个估计。常数即使依赖这条子列，也已与 §3.2 的反设矛盾，故 (5) 成立。

## 4. 两侧的速度都能达到

由 (5)，任意一列 $`\eta\downarrow0`$ 的表都满足

```math
 -\eta-K\eta/\log(1/\eta)\le t-\tau\le K\eta/\log(1/\eta)
```

对某个谱点成立。由于谱有限，这已经证完 (1)。当 $`t\to\tau\in\mathcal S(p)`$、$`\eta\to0`$ 时，所用谱点也最终只能是 $`\tau`$。

因此，$`t=\tau+x`$ 时必须 $`\eta\gg_p x\log(1/x)`$：若 $`\eta\ge\sqrt x`$ 显然成立，否则 $`\log(1/\eta)>\tfrac12\log(1/x)`$。$`t=\tau-x`$ 时则 $`x-\eta\le O_p(x/\log(1/x))`$，只需看 $`\eta<x`$ 的情形。两式对下确界仍成立。

要给出另一侧，取谱点的一张精确矩形表。

**往右。** 假定 $`\tau<H`$。以概率 $`\epsilon`$ 换成一条新记录，它自带按 $`p`$ 抽出的标号，必须输出该标号，不看种子。这一选择与原种子独立。原边际完全保留，$`t`$ 增加 $`x=\epsilon(H-\tau)`$。给定种子后若另告知是哪一支，平均熵为 $`(1-\epsilon)\tau+\epsilon H`$，不告知至多再多一笔二元熵 $`h_2(\epsilon)`$。因此 $`\eta\le h_2(\epsilon)=O_p(x\log(1/x))`$。

**往左。** 假定 $`\tau>0`$。反过来，把上一步的操作放到种子侧：原记录不变，以概率 $`\epsilon`$ 从新种子直接读出一个按 $`p`$ 抽取的标号。$`u`$ 增加 $`\epsilon\tau`$，原表每行的条件律从 $`q`$ 变为
$`(1-\epsilon)q+\epsilon p`$。原来正的位置全部有固定正下界，熵变化为 $`O_p(\epsilon)`$；原来的零位置给出主项。故 $`t`$ 减少

```math
 x=\epsilon\log(1/\epsilon)\sum_i p_i(1-\alpha_i)+O_p(\epsilon).
```

系数为正，否则 $`\alpha_i`$ 都为 1，由 (4) 有 $`\tau=0`$。由连续性每个充分小的 $`x`$ 都能精确实现，且 $`\epsilon\asymp_p x/\log(1/x)`$。于是
$`\eta=x-\epsilon\tau`$，证明 (2)。

这就把上、下两条边界分开了。双钟给出的是必须为最难复现的系统预留多少；这里证明即使**自己挑最方便的系统**，在图熵分割点以外也有不能免掉的费用。
