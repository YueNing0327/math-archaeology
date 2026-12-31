# 一场冲突要占掉多少个边际自由度？

[一阶相消](TangentBoxes.md) · [原率与非零相消](FirstOrder.md) · [立方体等号](Cube.md)

[立方体篇](Cube.md)问的是 $`q`$ 份替换同时生效才出错，至少需要多少个标号。本篇换一个问题：即使标号数足够，能发生这种冲突的概率律，在整个单纯形里还有多少自由度？

**两个结论。**

- 在 $`n`$ 个标号的正概率单纯形里，能发生 $`q`$ 阶原率冲突的边际，余维至少为 $`2q-3`$，$`q\ge2`$。给出冲突表后，可以用各个二分展平的矩阵秩得到更强的界，见 (6)。这和 $`n\ge2^q`$ 是不同的限制。
- 对固定的两轴完美表，**原率冲突只看两个最小面，非零相消只看两个锥在反向后是否有公共非零方向**。当只缺一维时，后一个条件甚至只需一对空交的候选集合。这些是固定原表下的充要条件；要断言给定边际不可能出现某类冲突，还须排除它的其他表示。

全文把集合与其零一指示向量等同，向量的乘除均按坐标，$`\mathbf1`$ 表示全一向量。

## 1. 完美表留下的正交补

固定 $`q\ge2`$。第 $`j`$ 轴的原集合律支撑是 $`\mathcal A_j`$，新律支撑是 $`\mathcal B_j`$，只列正质量类型。沿用[多轴篇](Boxes.md)的原率条件：在同一条轴上，两律有相同的标号出现率向量 $`\alpha_j`$，

```math
            p=\prod_{j=1}^q\alpha_j,\qquad p_i>0 .
```

各轴独立。只要至少一轴用原律，抽到的各集合必恰交于一点；全部用新律则有可能不是一点。

用 $`\langle a,b\rangle_p=\sum_i p_i a_i b_i`$。定义

```math
 U_j=\operatorname{span}\{S/\alpha_j-\mathbf1:S\in\mathcal A_j\},\quad
 W=(\mathbb R\mathbf1+U_1+\cdots+U_q)^{\perp_p},\qquad
 d_j=\dim\operatorname{aff}\mathcal A_j .
```

因 $`\alpha_j`$ 是原集合的加权平均，$`\dim U_j=d_j`$。固定一条原轴的类型，其他轴仍按原律抽取，平均交数为 1，故 $`U_j\perp_p\mathbf1`$。固定两条原轴同理给出 $`U_j\perp_p U_\ell`$（$`j\ne\ell`$）。于是

```math
                 \dim W=n-1-\sum_j d_j .                          \tag{1}
```

这确实是在计数边际的自由度。只固定原支撑、任意改变正权重，各 $`\alpha_j`$ 独立地跑遍相应凸包的相对内部。乘积映射的微分是

```math
                \delta p=p\sum_j\frac{\delta\alpha_j}{\alpha_j}.
```

右侧相加的向量分属正交的 $`U_j`$，所以微分无核。这里的参数是出现率，不是可能带冗余的类型权重。由满秩性，这族边际局部有 $`\sum_j d_j`$ 个自由度，余维就是 (1)。

在正权部分，出现率到边际的映射甚至全局单射。若同一原支撑上 $`\alpha'_j`$ 也给出同一个 $`p`$，单换第 $`j`$ 轴并平均交数，得 $`\mathbb E_p(\alpha'_j/\alpha_j)=1`$。而 $`\sum_j\mathbb E_p\log(\alpha'_j/\alpha_j)=0`$，故每一项在 Jensen 不等式中都得取等，各比值均恒为一。

若新旧支撑都固定，设

```math
 e_j=\dim\big(\operatorname{aff}\mathcal A_j
                      \cap\operatorname{aff}\mathcal B_j\big).
```

这里取非空的仿射空间交的维数。只讨论确有正权重见证的支撑。两凸包的相对内部在交空间中有共同的相对开邻域，正是因为当前出现率有两份全正的表示。反之，这个交空间中只要仍在两者相对内部，就可分别用全正权重表示：从所求点向远离全部顶点重心的方向略走一步，再与重心混合即可。两种相容性要求只看支撑，不随正权重改变。因此这族冲突边际的余维为

```math
            n-1-\sum_j e_j=\dim W+\sum_j(d_j-e_j).                \tag{2}
```

固定支撑时也可理解为代数参数个数：交空间由有理系数方程给出，$`p_i`$ 是 $`\sum e_j`$ 个参数的多项式；反过来满秩子式使同样多个输出坐标的取值含一个开集。

## 2. 每一次二分都另占空间

全新交数的误差表为

```math
 F(T_1,\ldots,T_q)=\left|\bigcap_jT_j\right|-1,\qquad
 T_j\in\mathcal B_j .
```

对非空真子集 $`A\subsetneq[q]`$，将表按 $`A`$ 与 $`A^c`$ 两组下标展平成矩阵，记其实秩为 $`r_A`$。定义

```math
 h_A(T_A)=\prod_{j\in A}(T_j/\alpha_j)-\mathbf1,\qquad
 w_A(T_A)=\operatorname{proj}_W h_A(T_A).
```

这里 $`T_A`$ 表示这一组轴所取的类型元组。只有 $`A`$ 中的轴取指定新类型，其余仍用原律，交数恒为 1；再将外面任一轴固定成原类型也一样。展开这两句可得

```math
 h_A\perp_p\mathbf1,\qquad h_A\perp_p U_\ell\quad(\ell\notin A).
```

所以投影只去掉了 $`\bigoplus_{j\in A}U_j`$ 内的分量。若 $`A,B`$ 非空、不交，投影前后的内积相同。展开乘积得到关键等式

```math
 \boxed{\quad
 \langle w_A(T_A),w_B(T_B)\rangle_p=
 \begin{cases}
  0,&A\cup B\ne[q],\\
  F(T_A,T_B),&A\cup B=[q].
 \end{cases}\quad}                                               \tag{3}
```

也就是说，互不重叠的两份改动只在合起来覆盖全部轴时才能读出误差。

令

```math
 L_A=\operatorname{span}\{w_B(T_B):\varnothing\ne B\subseteq A\}.
```

在 $`L_A`$ 上用全部补侧向量测试，

```math
           v\longmapsto
       \big(\langle v,w_{A^c}(T_{A^c})\rangle_p\big)_{T_{A^c}} .
```

据 (3)，这个映射把所有严格子集产生的向量都送到零，而恰好取 $`A`$ 自身时得到展平矩阵的行。故其像维数恰为 $`r_A`$。若 $`A=A_1\sqcup A_2`$ 是非空两分，$`L_{A_1},L_{A_2}`$ 还彼此正交，都在核内。所以

```math
 \dim L_A\ \ge\ \dim L_{A_1}+\dim L_{A_2}+r_A,
 \qquad \dim L_{\{j\}}\ge r_{\{j\}}.                             \tag{4}
```

取任意 $`q-1`$ 条轴为根，递归将每个非单点结点分成两个不交的非空子集，直至单点。记这棵树的全部结点为 $`\mathscr T`$。由 (4)，

```math
             \boxed{\quad \dim W\ge\sum_{A\in\mathscr T}r_A.\quad} \tag{5}
```

根不能取全部 $`q`$ 条轴，因为每一个结点都需要一个非空补侧作测试。这也说明，机械地把所有真子集的秩都相加没有根据，交叠的两组未必正交。

结合 (2)，固定新旧支撑的边际族满足

```math
 \boxed{\qquad
 \operatorname{codim}\ \ge\
 \sum_j(d_j-e_j)+\sum_{A\in\mathscr T}r_A
 \ \ge\ 2q-3 .
 \qquad}                                                        \tag{6}
```

最后一步因为 $`F`$ 非零，每个展平秩至少为一；一棵有 $`q-1`$ 个叶子的满二叉树共有 $`2q-3`$ 个结点。这个证明也包含 $`q=2`$ 时只有一个结点的树。

固定 $`n,q`$ 后，支撑族只有有限多种，所以并集的维数也不超过 $`n-1-(2q-3)`$。特别地，能发生 $`q`$ 阶冲突的 $`p`$，其坐标在有理数域上的超越次数至多为 $`n-2q+2`$。这里没有假定某个支撑在全体边际中唯一。若 $`n=2^q`$，还可直接用[立方体等号篇](Cube.md)的分类：此时恰为 $`q`$ 个独立二值律的积，允许重排标号，余维正好是 $`2^q-q-1`$。这是最少标号情形的精确值，不是 (6) 对一般 $`n`$ 给出的下界。

## 3. 原率冲突只看两个最小面

以下回到两轴。**固定原表**，记原支撑为 $`\mathcal A,\mathcal B`$，出现率为 $`\alpha,\beta`$，故 $`\alpha\beta=p`$。令

```math
 \mathcal C=\{S:S\cdot T=1\ \text{对所有 }T\in\mathcal B\},\qquad
 \mathcal D=\{T:S\cdot T=1\ \text{对所有 }S\in\mathcal A\}.
```

这是各自允许的新行、列类型。取 $`\operatorname{conv}\mathcal C`$ 中包含 $`\mathcal A`$ 的最小面 $`P_0`$，以及 $`\operatorname{conv}\mathcal D`$ 中包含 $`\mathcal B`$ 的最小面 $`Q_0`$。允许整个多面体本身作面。

**两面判据。** 保持出现率完全不变时，能产生冲突，当且仅当

```math
       \exists\,S\in\mathcal C\cap P_0,\quad
                T\in\mathcal D\cap Q_0:\quad S\cdot T\ne1 .          \tag{7}
```

这个判据只看原支撑，连原来的具体正权重也不用知道。

证明：$`\alpha`$ 是 $`\mathcal A`$ 中全部原类型的严格正权平均。因此一个面含 $`\alpha`$ 当且仅当含整个 $`\mathcal A`$，即 $`\alpha`$ 在 $`P_0`$ 的相对内部。任何表示 $`\alpha`$ 的新律都只能用 $`P_0`$ 内的类型；反过来，对面内任一类型 $`S`$，可将 $`\alpha`$ 写成 $`S`$ 与面内另一点的凸组合，给 $`S`$ 严格正的质量。零维面直接取该点。列侧同理。两边独立抽取即得 (7)。

## 4. 非零的一阶相消要看两个锥

仍用第 1 节的 $`p`$ 内积，记两侧旧方向空间为 $`U,V`$，补空间为 $`W`$。对相容的新类型，记

```math
 r_S=S/\alpha-\mathbf1,\qquad s_T=T/\beta-\mathbf1,\qquad
 a_S=\operatorname{proj}_W r_S,\qquad b_T=\operatorname{proj}_W s_T.
```

如 (3) 的证明，$`r_S\in U\oplus W,\ s_T\in V\oplus W`$，且

```math
             \langle a_S,b_T\rangle_p=S\cdot T-1 .                \tag{8}
```

取正锥（有限个向量的非负线性组合）

```math
 P=\operatorname{cone}\{a_S:S\in\mathcal C\},\qquad
 Q=\operatorname{cone}\{b_T:T\in\mathcal D\}.
```

**反向锥判据。** 如果要求至少一侧出现率真的发生改变，则能有[一阶相消](TangentBoxes.md)且冲突，当且仅当

```math
                  \boxed{\quad P\cap(-Q)\ne\{0\}.\quad}           \tag{9}
```

事实上，$`\operatorname{cone}\{r_S\}=U\oplus P`$。包含于右边已知；反过来，原类型方向在 $`U`$ 中张成整个空间且以严格正权相加为零，故其正锥已含 $`U`$，可用它扣去任意 $`r_S`$ 的 $`U`$ 分量。列侧同理。每个正锥向量缩小一个充分小的正倍数后确能实现：用各项系数乘这个倍数作为类型权重，余下质量留给原律。

归一化出现率改变量 $`\Delta\alpha/\alpha`$ 与 $`\Delta\beta/\beta`$ 之和为零，两个改变量就只能各自在 $`W`$ 内，且互为相反数。这给出必要性。反之，取 $`0\ne h\in P\cap(-Q)`$，用同一充分小的 $`\delta>0`$ 实现改变量 $`\delta h,-\delta h`$。两侧同时替换时，平均交数为

```math
                 \sum_i p_i(1+\delta h_i)(1-\delta h_i)
                     =1-\delta^2\|h\|_p^2<1.
```

所以空交有正概率，无须额外检验冲突。这里 $`\|h\|_p^2=\langle h,h\rangle_p`$。

两面与两锥还可直接对照：$`S`$ 落在 $`P_0`$ 上，当且仅当 $`a_S\in P\cap(-P)`$。确实，若保持出现率的新律能以正权使用 $`S`$，投影后有含 $`a_S`$ 的正权零和。反过来，若 $`-a_S\in P`$，由上面的直和式有 $`-r_S\in\operatorname{cone}\{r_{S'}\}`$，加入 $`r_S`$ 并归一便给出原率表示。列侧同理。因此 (7) 也等价于

```math
             P\cap(-P)\quad\text{与}\quad Q\cap(-Q)
             \quad\text{不正交}.                                \tag{10}
```

这里用了正锥中的线性部分由落在该部分的生成元张成：将其中一个向量与其相反数的非负表示相加，参与的每个生成元都有一个含自身的正权零和。

**只缺一维时。** 若 $`\dim W=1`$，(8)–(9) 说明非零相消等价于存在一对相容类型空交，因为两个非零向量的内积为负恰好意味着方向相反。原率冲突则要求两侧的锥都是整条直线，等价于交差矩阵 $`(S\cdot T-1)_{S\in\mathcal C,T\in\mathcal D}`$ 中既有某一行取到正负两号，又有某一列取到正负两号。

例如[六标号分界篇 §2](FirstOrder.md)中 $`v\ge3`$ 的原表，行列支撑各有仿射维数 $`v-1`$，恰缺一维。新行可以在每对中任选一个，新列除了原列还可用全部 $`T`$。全选 $`S`$ 的新行与全部 $`T`$ 空交，所以有非零相消。但新列中只有全部 $`T`$ 能给出非零投影方向，列锥不含直线，原率冲突便不成立。这个判断只排除当前支撑下的原率冲突；若换掉原表仍要排除，须用该篇的全局论证。
