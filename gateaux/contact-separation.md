# 两个同号位置挤在一起，极值分组必须满足什么？

[加托研究入口](README.md) · [数学考古首页](../README.md)

[拆分导数与接触表](splitting-derivative.md) · [质量全域界](mass-deficit.md) · [有理程序](verify_contacts.py) · [输出](verify_contacts.txt)

七点分组中，若两个同号位置挨得极近，能不能在全局最坏情形下同时出现在同一份七点组？**足够近就不能。** 在加托单位模型里，若有限正质量局部极大值至少 $`0.001`$，每个最优组恰好有七个不同位置，组内任两处距离严格大于 $`0.00000172`$。组内质量归一后，每项都大于 $`0.000000299`$。这不是说整张长证据已经两两分离：挨得更近的两处可能永远被分到不同组。

下面给出组内间距、跨组近邻的退化检验以及不预设接触面的二阶局部判据。第 3、8 节还给出连续全段极值的接触分解与斜率平衡；第 4 至 7 节只用于有限配置。

## 1　接触与缺口

沿用[拆分导数第 1 节](splitting-derivative.md)。固定 $`n>m\ge2`$ 个线性无关的有符号向量 $`u_i`$，合成矩阵 $`U`$。$`C_m(p)`$ 是非负质量拆成每组至多 $`m`$ 项后的最低总模，$`F(p)=C_m(p)-\|Up\|`$。令 $`p`$ 为全正概率，记

```math
 B=\|Up\|,\quad g=Up/B,\quad
 \delta=F(p)>0,\qquad C=B+\delta .
```

若 $`p`$ 在质量单纯形上是局部极大，则 $`C_m`$ 的支撑泛函为

```math
 \beta_i=\langle g,u_i\rangle+\delta .
 \tag{1}
```

这是因为支撑泛函在 $`p`$ 处给出一条接触下界，沿任意质量切向量双向求导即可；常数由齐次性决定。接触组是满足 $`\beta^\top q=\|Uq\|`$、非负、总质量 1 且支撑不超过 $`m`$ 的 $`q`$，已有证明每组恰用满 $`m`$ 项。

固定接触组，写 $`S=\mathrm{supp}q`$，$`b=\|Uq\|`$，$`f=Uq/b`$。则 $`\langle f,u_i\rangle=\beta_i`$ 对 $`i\in S`$ 成立，而且

```math
 \delta=b(1-\langle f,g\rangle),\qquad b\ge\delta/2.
```

对每个 $`i\in S`$，取 $`T=S\setminus\{i\}`$，$`P_T`$ 投到这些列的张成空间。定义

```math
 r_i=(I-P_T)u_i,\qquad a_i=\|r_i\|>0,\qquad e_i=r_i/a_i .
```

对**任意**构形中的位置 $`j`$ 都有

```math
 \boxed{\ \beta_j-\langle f,u_j\rangle
 \le \frac{q_i a_i}{b}
       \big(\|(I-P_T)u_j\|-\langle e_i,u_j\rangle\big).\ }
 \tag{2}
```

证明：右端非负，故只看左端为正的情况；这要求 $`j\notin S`$。取 $`S\cup\{j\}`$ 上的开凸锥 $`\{z:\beta^\top z>\|Uz\|\}`$。从 $`q`$ 向第 $`j`$ 项添量的右导数就是正的左端，故锥中有全正点。若锥中还有非全正点，连线穿过非负正交锥的边界，在至多 $`m`$ 项上违反约束。故在 $`T\cup\{j\}`$ 上，**不论符号**都有 $`\beta^\top z\le\|Uz\|`$。因此可用单位球内某向量在 $`T`$ 和 $`j`$ 上精确实现 $`\beta`$。其 $`T`$ 投影只能为 $`P_T f`$，剩余模至多 $`\sqrt{1-\|P_T f\|^2}=q_i a_i/b`$，方向可沿 $`(I-P_T)u_j`$。比较它和 $`f=P_T f+q_i r_i/b`$ 在 $`j`$ 的值，得 (2)。

## 2　组内的确有正间距

对 (2) 按 $`p_j`$ 求和，左边是 $`\delta(1+B/b)`$。设 $`u_i=s_i v(x_i)`$，位置在长度 1 的区间上，$`\|v'\|\le L`$，$`\|v\|\le M`$。因 $`T`$ 非空，取其中任一列，复制或反号即可用它把 $`u_j`$ 逼近至 $`L`$。所以

```math
 \frac1{a_i}\le \frac{q_i(L+B)}{\delta(B+b)},\qquad
 q_i\ge\frac{\delta^2}{2LM}
 \tag{3}
```

（第二式用 $`\delta/2\le L`$、$`b\ge\delta/2`$、$`a_i\le M`$）。式 (3) 的第一项还可把 $`L+B`$ 换成 $`\sum_jp_j\|(I-P_T)u_j\|-B\langle e_i,g\rangle`$。

同一组两处异号的间距至少为 $`\delta/L`$：取这两处各半，用 (1) 的七项上界有 $`\delta\le2\|Uq_{\rm pair}\|`$。现在看同号 $`i,k\in S`$，记 $`h=|x_i-x_k|`$。显然 $`a_i,a_k\le Lh`$。若 $`b\ge L`$，由 (3) 已有 $`2/(Lh)\le1/\delta`$。否则

```math
 \frac{2}{Lh}\le \frac{(q_i+q_k)L}{\delta b}.
```

设 $`\inf\|v\|\ge m_0>0`$、$`|\langle v(x),v(y)\rangle|\le A\|v(x)\|^2`$。把 $`Uq`$ 与 $`u_i`$ 作内积，得

```math
 q_i+q_k\le\frac{A+(b+Lh)/m_0}{1+A}.
```

在上一式中代入，并用 $`b\ge\delta/2`$：

```math
 \boxed{\quad hL^2\big[A+(\delta/2+Lh)/m_0\big]\ge \delta^2(1+A).\quad}\tag{4}
```

在[加托单位模型](witness-size.md)里，[二阶聚类的核值证书](quadratic_clustering.md)已给 $`L=1.067,M=1.564,m_0=1.398,A=1.031`$。由[全段界](axis-bound.md)可用 $`\delta/2\le L`$。式 (4) 除以 $`\delta^2`$ 后，左侧随 $`\delta`$ 递减，代入以下下界即可。开头给出的数值和下一节的连续版本都用[同一程序](verify_contacts.py)的 spacing 作有理检查：

| $`\delta`$ 至少为 | 同一接触组内的间距严格大于 | 接触组内的各项归一质量严格大于 |
|---:|---:|---:|
| 0.0007946 | 0.00000109 | 0.000000189 |
| 0.001 | 0.00000172 | 0.000000299 |

**不要与[九个相隔位置](quadratic_clustering.md)混淆。** 那里是能从整个最大残差集选出九处，这里是每个接触组本身都不能挤得过密。也不保证所有支撑点都同在某一接触组中。

## 3　连续全段极值也有接触组

[最坏目标存在定理](active-set.md)保证全段worst-gap由某个真实连续目标达到。取这样的目标，令 $`\delta=\Delta_7`$，任取一个最佳拟合参数 $`g`$，把全部最大残差位置按其残差符号组成紧集 $`A`$。符号在这个集合上连续。按[活跃集最优性](nine-window-direction.md)有 $`A`$ 上的概率 $`p`$，使 $`Up=\int_A u_x\,dp(x)=Bg`$，其中 $`B=\|Up\|`$，且在所有至多七项的概率 $`q`$ 上

```math
 \beta(q):=\delta+\langle g,Uq\rangle\le\|Uq\|.
```

**每个这样的 $`p`$ 都是七点接触概率的混合。** 在 $`A`$ 上用有限概率 $`p_n`$ 弱逼近 $`p`$；因 $`u_x`$ 连续、取值集紧，可用有限维投影一致逼近，故 $`Up_n`$ 按范数收敛。令 $`\Lambda_n`$ 为 $`p_n`$ 的最优分组：它是以至多七项的概率 $`q`$ 为样本的概率分布，重心是 $`p_n`$。样本空间紧，因为是 $`A^7`$ 与概率单纯形乘积的连续像。取弱收敛子列得到 $`\Lambda`$，重心为 $`p`$。又由[分组公式](worst-gap.md)，

```math
 0\le\int(\|Uq\|-\beta(q))\,d\Lambda_n
 =C_7(p_n)-\delta-\langle g,Up_n\rangle
 \le\|Up_n\|-\langle g,Up_n\rangle\longrightarrow 0 .
```

因此 $`\Lambda`$ 的支撑只含接触概率。每个这样的 $`q`$ 恰有七项：若有空位，给任意 $`x\in A`$ 添微量，再用右导数不等式对 $`p`$ 积分，会推出 $`\delta+B\le B`$。前两节只须把对 $`p`$ 的求和改成积分，**组内间距与归一质量界仍成立**，甚至不需要排除 $`B=0`$；只用 $`\|g\|\le1`$ 和 $`Up=Bg`$。当 $`B=0`$ 时，$`\delta+B`$ 和各积分恒等式仍照旧。这里不同位置的有限列独立，见[模型](witness-size.md)。

### 一个无限支撑障碍

记 $`X=\mathrm{supp}p`$。$`\mathrm{supp}\Lambda`$ 中所有组的成员都属于 $`X`$：用非负连续函数检测 $`X`$ 外的质量，按重心恒等式积分即可。反过来每个 $`x\in X`$ 必在某组中，因为由组内质量下界，所有这些成员的并是闭集（取收敛子列时原成员不能消失），并且承载 $`p`$。

设 $`X`$ 无限，取上表可用的组内间距下界 $`h_0`$。则以下两件事至少一件成立：

1. $`X`$ 有相距至少 $`h_0`$ 的两个聚点；
2. 固定六个伙伴 $`T\subset X`$ 后，下面的单变量函数在 $`X`$ 的某个聚点处**所有阶导数都为零**，包含函数值。

证明：若聚点集直径小于 $`h_0`$，可用直径小于 $`h_0`$ 的相对开区间圈住整个聚点集，其外的 $`X`$ 只有有限点。取区间内趋向某聚点的不同位置 $`x_n`$ 及分别包含它们的组，另六个伙伴都在区间外。取子列可固定这六个伙伴 $`T`$ 和 $`x_n`$ 的符号 $`s`$。令 $`f_T`$ 为在 $`T`$ 上实现 $`\beta`$ 的最小模向量，即各组方向 $`f`$ 投到 $`T`$ 的张成空间后的公共值。由正质量和独立性有 $`\|f_T\|<1`$。在聚点附近定义

```math
 h_T(x)=\langle f_T-g,s v_x\rangle+
       \sqrt{1-\|f_T\|^2}\,\|(I-P_T)v_x\|-\delta .
```

沿用 (2) 的正向分解，$`h_T(x_n)=0`$。曲线 $`v_x`$ 可任意阶求导（逐阶用 $`\sum_{k\ge1}k^r/k!<\infty`$ 和指数频权控制），且余向量模在聚点附近非零，故反复用 Rolle 定理即得结论，端点同理。**此处不能把光滑直接当成实解析，尚未排除无限平坦。**

## 4　不预设接触面的二阶判据

回到有限 $`n`$。只预设 $`p`$ 全正、$`\delta=F(p)>0`$ 且满足 (1)，不假设 $`\delta`$ 已是极大值。令 $`E=\mathrm{ran}U`$，在 $`E`$ 内计算。对所有接触组 $`q\in\mathcal Q`$ 记

```math
 S_q=\mathrm{supp}q,\quad b_q=\|Uq\|,\quad f_q=Uq/b_q,\quad
 P_q=\mathrm{proj}_{\mathrm{ran}U_{S_q}}.
```

取 $`y=(U^*|_E)^{-1}\beta`$。在 $`z=0`$ 的一个邻域里，$`U^*(y+z)`$ 对全部非负稀疏组可行，当且仅当

```math
 2\langle f_q,z\rangle+\|P_q z\|^2\le0
 \qquad(q\in\mathcal Q).\tag{5}
```

这是一组球柱的交。没有接触的面上，由概率单纯形紧性，原先的严格余量足够。在有接触的面上，$`P_q y=f_q`$，而它在该面各列下的系数 $`q_i/b_q`$ 全正，小扰动后仍全正。故投影模若超过 1，用投影自身的系数即可违反稀疏约束；反之模不超过 1 显然足够。展开平方即得 (5)。

记 $`\Theta`$ 为最优分组多面体，即 $`\pi\ge0,\sum_q\pi_q q=p`$。定义

```math
 \mathcal K=\{w\in E:\ \langle g,w\rangle=0,\
   \langle f_q,w\rangle\le0\ (\forall q\in\mathcal Q)\},\qquad
 \mathcal M(w)=\max_{\pi\in\Theta}\sum_q \pi_q b_q\|P_q w\|^2 .
```

若 $`p`$ 是固定位置下的质量局部极大点，则

```math
 \boxed{\quad\mathcal M(w)\ge B\|w\|^2\quad(w\in\mathcal K).\quad}\tag{6}
```

若 (6) 对每个非零 $`w\in\mathcal K`$ 都严格成立，则 $`p`$ 为严格局部极大且有二次亏损。

### 必要性

若 $`p`$ 为局部极大，则所有足够小的可行 $`z`$ 都有 $`\|g+z\|\le1`$。否则把 $`U^{-1}(g+z)`$ 归一成概率 $`p'`$，它靠近 $`p`$ 且全正，由可行泛函及 (1) 可得

```math
 F(p')\ge\delta+\langle g+z,Up'\rangle-\|Up'\|>\delta .
```

给定 $`w\in\mathcal K`$，写 $`\mathcal Q_0=\{q:\langle f_q,w\rangle=0\}`$。所有最优分组只给 $`\mathcal Q_0`$ 内的组正权，因为 $`\sum_q\pi_q b_q f_q=Bg`$。考虑下列线性规划：

```math
 \max_v B\langle g,v\rangle,\qquad
 \langle f_q,v\rangle\le-\|P_q w\|^2\quad(q\in\mathcal Q_0).
```

$`v`$ 取 $`-y`$ 的充分大正倍数即可行。对偶的非负权满足 $`\sum\lambda_q f_q=Bg`$；因 $`U`$ 单射，它们恰是 $`\lambda_q=\pi_q b_q`$，$`\pi\in\Theta`$。所以最大值等于 $`-\mathcal M(w)`$。取一个最优 $`v`$，减去 $`\epsilon y`$ 使每条约束严格，$`\epsilon>0`$。于是

```math
 z=tw+\tfrac12 t^2(v-\epsilon y)
```

对充分小的正 $`t`$ 都满足 (5)：$`\mathcal Q_0`$ 内靠二阶余量，其余靠严格的一阶余量。将 $`\|g+z\|^2\le1`$ 展开，得 $`B\|w\|^2\le\mathcal M(w)+\epsilon C`$。令 $`\epsilon\downarrow0`$ 得 (6)。

### 充分性和亏损系数

令 $`\eta=\inf\{\mathcal M(w)-B:\ w\in\mathcal K,\ \|w\|=1\}`$，空集取 $`+\infty`$。若非零方向全为严格不等式，由紧性 $`\eta>0`$。定义 $`Q_*=\sum_{i,k}|[(U^*U)^{-1}]_{ik}|`$，则

```math
 \liminf_{p'\to p,\,p'\ne p}
 \frac{\delta-F(p')}{\|p'-p\|_1^2}
 \ \ge\ \frac{\eta}{8 B (B+\eta)Q_*} .\tag{7}
```

这里沿概率单纯形取极限，若 $`\eta=\infty`$ 则比值 $`\eta/(B+\eta)`$ 读作 1。

证明：将 (5) 以 $`\pi_q b_q`$ 加权，得 $`2B\langle g,z\rangle\le-\mathcal M(z)`$。对 $`0<c<\eta/B`$，足够小的可行 $`z`$ 必有

```math
 \|g+z\|^2\le1-c\|z\|^2.
```

否则取违反序列 $`z\to0`$，单位方向子列极限为 $`w`$；(5) 及违反条件分别给出 $`\langle f_q,w\rangle\le0`$ 与 $`\langle g,w\rangle\ge0`$，故 $`w\in\mathcal K`$。加权式却给出 $`\mathcal M(w)\le B(1+c)`$，矛盾。

取 $`p'`$ 处的支撑泛函为 $`U^*(y+z)`$。它在 $`p'\to p`$ 时必趋向 $`\beta`$：各分量由单点约束及 $`p'`$ 全正、一致远离边界而有界，每个子列极限都在 $`p`$ 处支撑，再用唯一性。记 $`B'=\|Up'\|,\ e'=Up'/B'`$。于是

```math
\begin{aligned}
 \delta-F(p')&=B'(1-\langle g+z,e'\rangle)\\
 &\ge (B'/2)(c\|z\|^2+\|g+z-e'\|^2)
 \ge \frac{B'c}{2(1+c)}\|g-e'\|^2.
\end{aligned}
```

对任意 $`d`$ 都有 $`\|d\|_1\le\sqrt{Q_*}\|Ud\|`$（用符号向量和逆 Gram 矩阵）。对 $`d=p-(B/B')p'`$ 使用，因 $`|\sum d_i|\le\|d\|_1`$，得 $`\|p-p'\|_1\le2B\sqrt{Q_*}\|g-e'\|`$。令 $`c\uparrow\eta/B`$ 即得 (7)。若某个非零方向取等，本判据不作决定。

## 5　八点复核

取[第十二轮第 2 节](insertion.md)的八点、交替号和最优质量。以下 $`J=\{1,4,8\}`$ 及 $`\lambda,Q,d_j,b,q^j`$ 用该节记号，特别地 $`q^j`$ **尚未归一**。令 $`v_j^*=UQe_j/d_j`$，$`j`$ 面指删去第 $`j`$ 列的面。仅有这三个面接触，且三者都可用，

```math
 f_j=(U\lambda-v_j^*)/\sqrt b,\qquad P_j=I-v_j^*(v_j^*)^\top .
```

因此 $`\mathcal K=\mathrm{span}\{f_j:j\in J\}^\perp`$，三个 $`v_j^*`$ 投到 $`\mathcal K`$ 后相同。设投影平方模为 $`R`$，则

```math
 R=1-r^\top H_f^{-1}r,\qquad
 (H_f)_{jk}=\langle Uq^j,Uq^k\rangle,\quad r_j=q^j_1/d_1 .
```

矩阵可逆性也由[有理核验](verify_contacts.py)验证。因 $`w\in\mathcal K`$ 时 $`\mathcal M(w)=C(\|w\|^2-\langle v_1^*,w\rangle^2)`$，所以

```math
 R<0.0164262068493040,\qquad
 \eta=\delta-C R>0.00075678445006437.
```

式 (7) 右侧严格大于 $`0.0000431`$。另有一条不依赖这里的局部判据、对这八处**所有带符号质量**都成立的[全域二次亏损界](mass-deficit.md)。

## 6　跨组近邻必伴随什么退化？

对任意两处同号位置 $`i,k`$，记 $`h=|x_i-x_k|`$，$`w=(U^*|_E)^{-1}(\mathbf e_i-\mathbf e_k)`$，其中 $`\mathbf e_i`$ 是坐标向量。令

```math
 W=\mathrm{span}\{f_q:q\in\mathcal Q\},\quad
 z=P_W w,\quad D=\max_q\|P_q w\|,\quad
 \sigma=\min_{\|a\|=1,\ a\in W}\max_q|\langle f_q,a\rangle|>0 .
```

若 $`p`$ 是质量局部极大，$`w-z\in\mathcal K`$，由 (6) 得

```math
 B(\|w\|^2-\|z\|^2)\le\mathcal M(w-z)\le C(D+\|z\|)^2.
```

又 $`\langle w,u_i-u_k\rangle=2`$，故

```math
 \boxed{\quad h\ \ge\ \frac{2}{L\sqrt{\|z\|^2+(C/B)(D+\|z\|)^2}}.\quad}\tag{8}
```

$`P_q w`$ 是该面内至多两支对偶基向量之差，每支的模就是 (3) 的 $`1/a_i`$。对组内所有项加总 (3)，有 $`D\le 2L/\delta^2`$（仍用 $`\delta/2\le L`$）。另一方面

```math
 \sigma\|z\|\le\max_q|\langle f_q,w\rangle|=
 \max_q |q_i-q_k|/b_q\le 2/\delta.
```

因此，只要 $`\delta,B,\sigma`$ 有一致正下界，整个支撑便有一致正间距，连同异号下界 $`\delta/L`$ 就给出支撑数上界。对 $`\delta>0.001`$，[双窗余量](two_windows.md)已给 $`B>0.0000123`$。如果仍有一列这类有限局部极大构形，同号最小间距趋于零，那么**全体接触方向的 $`\sigma`$ 必趋于零**。这不是无条件的支撑间距定理：目前还没控制这些方向会不会退化，也不能把第 4 节的有限线性规划直接移到无限支撑上。

## 7　不控制接触角度，仍有一个支撑数减秩的限制

若质量局部极大，令 $`b_*=\max(B,\delta/2)`$，$`W`$ 如上节，定义

```math
 \tau=\frac{\delta(B+b_*)}{L+B}\sqrt{\frac B{b_*}}.
```

则

```math
 \boxed{\quad \sum_i p_i |\langle w,u_i\rangle|^2
 \ge \tau^2\|w\|^2\qquad(w\in E\cap W^\perp).\quad}\tag{9}
```

特别地，$`n-\mathrm{rank}\{q:q\in\mathcal Q\}`$ 至多为质量二阶矩阵 $`\sum_i p_i u_i u_i^\top`$ 不小于 $`\tau^2`$ 的特征值个数，重数计入。这里用 $`\dim W=\mathrm{rank}\mathcal Q`$，来自 $`U`$ 单射。由极小极大原理即可，也可把左边子空间与小特征值子空间取交。

证明：在每个接触面内用对偶基展开 $`P_q w`$，再用 (3)，有

```math
 \|P_q w\|\le\sum_{i\in S_q}\frac{|\langle w,u_i\rangle|}{a_i}
 \le \frac{L+B}{\delta(B+b_q)}
   \left(\sum_i q_i|\langle w,u_i\rangle|^2\right)^{1/2}.
```

由于 $`b_q\ge\delta/2`$，$`b_q/(B+b_q)^2\le b_* /(B+b_*)^2`$。将上式平方乘上 $`\pi_q b_q`$ 求和，使用 $`\sum_q\pi_q q=p`$，再取最大值；联立 (6) 即得 (9)。

**加托单位模型中的数值推论**：

```math
 \boxed{\qquad
 \delta>0.001\quad\Longrightarrow\quad
 n-\mathrm{rank}\mathcal Q\le 48 .\qquad}
```

因 $`B>0.0000123`$，$`\tau>7.5\cdot10^{-8}`$。直接看分段公式即可：当 $`B\ge\delta/2`$ 时 $`\tau=2\delta B/(L+B)`$，否则 $`(B+\delta/2)/(B+L)`$ 非减，其余因子也非减；对 $`\delta`$ 同样单调。这里仍用 $`\delta/2\le L`$。

把 $`[1,2]`$ 四等分，每段取十二个 Chebyshev 根，令 $`V`$ 为四十八列张成的空间。曲线满足

```math
 \sup_x\|v_x^{(12)}\|\le
 \frac{\sqrt{24!}}{2^{12}}\sum_{n\ge1}\frac{n^{12}}{n!}
 =\frac{\sqrt{24!}}{2^{12}}\,e\cdot4213597 .
```

第一步用频率权重直接积分，第二步用 $`A_0=1,\ A_{k+1}=\sum_{j=0}^k\binom kj A_j`$，由指标平移得 $`\sum_{n\ge0}n^k/n!=eA_k`$（$`0^0=1`$）。每段节点的首一根多项式最大模为 $`2/16^{12}`$。对单位线性泛函使用标量插值余项，再取上确界，得

```math
 \sup_x\mathrm{dist}(v_x,V)\le
 \frac{2}{16^{12}}\frac{\sqrt{24!}}{2^{12}\,12!}\,e\cdot4213597
 <3.3\cdot10^{-8}.
```

若 $`n-\mathrm{rank}\mathcal Q>48`$，在 $`E\cap W^\perp`$ 内可找到单位向量同时正交 $`V`$，违反 (9)。数值不等式在[程序](verify_contacts.py)的 rankcheck 作平方后的有理核验。这里限制的是**超出接触秩的维数**；接触秩仍可随支撑数一起增加，不能把 48 说成总支撑上界。

## 8　连续极值也有同一份分组同时平衡全部位置

回到第 3 节的连续最坏目标。由[unique-witness](unique-witness.md)，$`p`$ 唯一，$`B>0`$。令 $`X=\mathrm{supp}p`$。则有**同一份**接触分解 $`\Lambda`$，使每个连续速度 $`h:X\to\mathbb R`$（端点属于 $`X`$ 时要求 $`h(1)\ge0,\ h(2)\le0`$）都满足

```math
 \iint h(x)d(x,q)\,dq(x)\,d\Lambda(q)\le0,\qquad
 d(x,q)=\langle f_q-g,s_x v'_x\rangle .\tag{10}
```

证明：先取 Lipschitz 速度。小正 $`t`$ 时 $`x\mapsto x+t h(x)`$ 严格保序且在区间内。仍用原标签，改用列 $`s_x v_{x+t h(x)}`$ 的合成算子 $`U_t`$。对 $`X`$ 上所有至多七项概率的分布中重心为 $`p`$ 的那些，取

```math
 J(t)=\min_\Gamma\left(\int\|U_t q\|\,d\Gamma(q)-\|U_t p\|\right).
```

最小化范围固定且紧凸。第 3 节的有限概率逼近及取极限得 $`J(t)\le\Delta_7`$，不要求移动后仍活跃。零时取等，最小者正是第 3 节的接触分解。因 $`\|Uq\|`$ 在紧的七项概率空间上处处非零，且 $`B>0`$，括号内一次展开关于 $`\Gamma`$ 一致。因此 $`J'(0+)`$ 等于 (10) 左端对所有接触分解的最小值，故非正。上界用零时最小者；下界取 $`t\downarrow0`$ 时最优分解的收敛子列，极限在零时最优，零阶项不小于 $`J(0)`$。

任取有限个速度，(10) 左端组成向量。全部接触分解对应的向量成紧凸集。若与非正象限不交，严格分离给出这些速度的非负线性组合，使右导数严格为正，矛盾。故有限个速度可同时满足。再用紧性得到一个分解对全部 Lipschitz 速度适用，一致逼近到连续速度（分段线性插值保留端点限制）。

对该分解定义联合概率 $`d\mathbb P(x,q)=dq(x)d\Lambda(q)`$，其位置边际为 $`p`$。设

```math
 \rho(x)=\inf\{|x-y|:\ y\in X,\ y\ne x,\ s_y=s_x\},
 \qquad K=3.12+1.067^2/\delta ,
```

空集下确界取正无穷。则

```math
 \boxed{\quad\mathbb E_{\mathbb P}(|d(x,q)|\mid x)\le2K\rho(x)
 \qquad(p\text{-几乎处处}).\quad}\tag{11}
```

(10) 使条件均值在内点为零、左端非正、右端非负。把接触组内 $`x`$ 的质量换到同号 $`y`$，仍是合法组。由[拆分导数第 4 节](splitting-derivative.md)的平方根切线估计，若 $`y>x`$ 则 $`d(x,q)\ge-K|y-x|`$，若 $`y<x`$ 则 $`d(x,q)\le K|y-x|`$。分别对两侧取下确界，借条件均值控制另一半绝对值，在端点只用相应那侧即可。

* 对 $`X`$ 的**每个聚点** $`x`$，至少有一份 $`\mathrm{supp}\Lambda`$ 中的接触组含 $`x`$ 且 $`d(x,q)=0`$。半径 $`r`$ 的小邻域内符号一致，$`\rho(y)\le r`$，邻域有正 $`p`$ 质量。故可取 $`|d(y,q)|\le2Kr`$ 的一对，令 $`r`$ 趋零取子列，组内质量下界保证该位置不丢失。
* 若 $`X`$ 无孤立点，$`\mathrm{supp}\Lambda`$ 中**每一组的每一项**都满足 $`d(x,q)=0`$。此时 $`\rho\equiv0`$，故联合概率上几乎处处为零，再用连续性。每个这样的 $`(x,q)`$ 都在联合概率支撑中，因为 $`q`$ 给 $`x`$ 正质量，附近的组仍给 $`x`$ 的任意指定开邻域正质量。

这里仅断言一份同时平衡的分解。精确见证支撑不一定等于整个活跃集，(11) 也未排除越来越小的孤立项在某处聚集。
