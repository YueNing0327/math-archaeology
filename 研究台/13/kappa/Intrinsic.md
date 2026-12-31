# 不先猜接触行：κ 的固定局部对偶问题

> 后续[形状定理 §8](Shape.md)针对原问题，将本篇的固定外层进一步缩成三个实变量，并证明临界时所有最大化见证都横穿。这里的一般内层定理、非临界平切反例和统一估计不要求该形状结论。

[终点双证书](Terminal.md) · [第七辑：尾相位](../../07/kappa/README.md) · [编号偏移](../../07/kappa/Offset.md)

[终点双证书](Terminal.md)要求候选势与局部取等行同时配对。这里把两者拆开。先**任意**给一个局部线性泛函，哪怕与真解的取等行毫无关系；仅凭这个泛函和型，就有一个唯一的尾带极值问题可解。局部七个数据、正反向行约束都不进入这个内层问题。

由此得到三个结论。

1. 在一个事先固定的紧参数集上取最大，得到连续标量函数 $`\Delta(a)`$，它在 $`\kappa`$ 左边严格正、右边严格负。参数中没有谱多项式、编号偏移或要求事先活跃的行。每一组局部参数单独就能充当下界检验；在零点处，任一最大化者反推出的都是原问题同一张极值势。
2. 内层问题不是把原来的无穷维可行性换个名字。除纯端点评价外，它的唯一解恰好用满所给型，且有**维数预先有界、无局部可行性条件**的相位证书。给定局部泛函和型，谱系数由这个证书唯一确定，连尾端点的附加乘子也有公式。
3. 固定非例外局部泛函后，内层的值随型严格增加且连续可微。导数等于尾权衰减的首项系数乘 $`2a`$。即便泛函只用四个被迫值，导数也可能在正型处为零，因而不能把所有交点都当成横穿。

这是实解析刻画，不是已算出 $`\kappa`$ 的闭式，也不保证某个非线性求解器找到内层证书。全篇不假设中间换形的先后。

## 1. 与原题分离的内层问题

记 $`m=25/2,\ b=7/2,\ B(u)=u-b`$。沿用 [Terminal §1](Terminal.md)，$`\mathcal H_a`$ 为满足

```math
 |F(z^2)|\le C_F(1+|z|^2)e^{2a|\operatorname{Im}z|}
```

的实整函数空间。这里用 $`F=p-m`$ 而不是 $`p`$ 作未知量。给定 $`a>0`$ 和任意支撑于 $`[0,4]`$ 的有限实线性泛函

```math
   \Lambda(H)=\sum_v\sum_{j=0}^{k_v}\lambda_{vj}H^{(j)}(v),
   \qquad r_\Lambda=\sum_v(k_v+1),
```

已合并同点，最高项非零。定义

```math
 \mathcal K_a=\{F\in\mathcal H_a: |F(u)|\le B(u),\ u\ge4\},
 \qquad h_\Lambda(a)=\max_{F\in\mathcal K_a}\Lambda(F).                \tag{1}
```

若 $`\Lambda=\alpha\delta_4`$，其中 $`\delta_4(H)=H(4)`$，则 $`h_\Lambda=|\alpha|/2`$，包括零泛函。以下称此情形为端点例外。

**内层定理。** 非端点例外时，每个 $`a>0`$ 都有唯一最大化势 $`F_a`$，其精确指数型为 $`2a`$（指 $`z\mapsto F_a(z^2)`$）。它有 §3 的有限证书，开尾部接触编号偏移满足

```math
                   -1\le c\le r_\Lambda-2.                         \tag{2}
```

且 $`h_\Lambda`$ 在 $`(0,\infty)`$ 严格增加。注意：这里没有要求 $`a\le\pi`$，没有给 $`F_a`$ 加七数据、紧方形行约束，也没有假设它直接来自原问题。

**存在性与连续性。** 对 $`F\in\mathcal K_a`$，在上半平面对
$`F(4+z^2)e^{2aiz}/[(1-iz)^2(1-i\varepsilon z)]`$ 用最大模原理再令 $`\varepsilon\downarrow0`$，下半平面对称，得到

```math
       |F(4+z^2)|\le(1+|z|)^2e^{2a|\operatorname{Im}z|}.              \tag{3}
```

这里 $`|\sqrt{4+z^2}-z|\le2`$ 可通过选支做到；逆向移回原增长条件也一样。故在有界型区间上有一致正规族估计，若 $`a_n\to a>0`$，极限势仍在 $`\mathcal K_a`$。由此有最大化者和上半连续性。另一方面 $`F\in\mathcal K_a`$ 可用
$`F(4+t(u-4))`$，$`t=\min(1,(a_n/a)^2)`$，逼近为 $`\mathcal K_{a_n}`$ 的元素。故值连续。非零泛函的值严格正：取小频率 sinc 的足够高偶次幂乘 Hermite 插值多项式即可在支撑上任取有限阶导数，再按比例压入尾带。

## 2. 最优尾带测度必有无限支撑

取一个最大化者 $`F`$。先在正轴 $`H=o(u)`$ 的 $`\mathcal H_a`$ 子空间上，把 $`H`$ 映到 $`H/B\in C_0[4,\infty)`$。按 (1)，$`\Lambda`$ 在这个映像上的范数至多 $`h_\Lambda(a)`$。由 Hahn–Banach 和测度表示，有有限实符号测度 $`\mu`$，总变差至多 $`h_\Lambda(a)`$，使

```math
          \Lambda(H)=\int_{[4,\infty)}\frac{H}{B}\,d\mu .             \tag{4}
```

其实 (4) 对整个 $`\mathcal H_a`$ 成立。令 $`t\uparrow1,\ \delta\downarrow0`$，$`2a\sqrt t+16\delta\le2a`$，用

```math
   H_t(u)=\operatorname{sinc}^{16}(\delta\sqrt{u-4})\,H(4+t(u-4))
```

逼近，$`\operatorname{sinc}x=\sin(x)/x`$，零处补 1。左端局部导数收敛，右端 $`H_t/B`$ 一致有界，可以支配收敛。代入 $`F`$ 就知 $`\|\mu\|=h_\Lambda(a)`$，测度只落在接触处，符号是 $`F/B`$。

**排除端点以外的有限支撑。** 若支撑有限，有限点 Hermite 插值乘以小频率 sinc 高偶次幂，可把 $`[0,4]`$ 上的局部数据和有限个外部点值独立指定。由 (4) 只能有 $`\Lambda=\alpha\delta_4`$，矛盾。

两边的开尾部支撑还必须都无穷。否则取实多项式 $`P`$，在 $`\Lambda`$ 的支撑消去所需各阶数据，在 4 和有限一侧的全部节点也为零，不再有别的实零点。用

```math
 P(u)^2\big[\operatorname{sinc}^{2k}(\eta\sqrt u)
         +\operatorname{sinc}^{2k}(\sqrt2\,\eta\sqrt u)\big]
```

试 (4)，先取 $`k`$ 大再取 $`\eta>0`$ 小。两项没有公共正零点，所以左边为零而右边严格同号。该论证也排除 $`F\equiv\pm B`$。因而接触为孤立点，紧集内有限，且两侧都无界。

把 4 的贡献记成 $`\alpha\delta_4`$，写 $`\Lambda^\circ=\Lambda-\alpha\delta_4`$。将所有不同的开尾部接触按递增顺序记作 $`\xi_i`$，$`\epsilon_i=F(\xi_i)/B(\xi_i)`$，即

```math
 \begin{split}
  &\Lambda^\circ(H)=\sum_i \nu_i\epsilon_i H(\xi_i)
                    \qquad(H\in\mathcal H_a),\\
  &\nu_i\ge0,\qquad \alpha F(4)=|\alpha|B(4),\qquad
    \tfrac12|\alpha|+\sum_i B(\xi_i)\nu_i=h_\Lambda(a).
 \end{split}                                                        \tag{5}
```

包括可能的零权点。$`\Lambda^\circ`$ 仍非零。

**消零。** 若非零实整函数 $`D`$ 满足
$`|D(z^2)|\le C(1+|z|)^M e^{2a|\operatorname{Im}z|}`$，且在所有正权开尾点为零，那么每个正权点扣去一重后，整个复平面只能剩有限多个零点（计重数）。否则，先从 $`D`$ 除掉 $`\Lambda^\circ`$ 支撑各点的全部零因子，再从剩余零点任选足够多重以抵消多项式增长，非实零成共轭对，正权点保留一重。所得整函数在 $`\Lambda^\circ`$ 支撑处非零；乘以次数 $`<r_{\Lambda^\circ}`$ 的 Hermite 插值多项式就能令左边非零，而仍属 $`\mathcal H_a`$ 且 (5) 右边为零。矛盾。

## 3. 没有七数据时，相位证书照样封闭

令

```math
       N=BF'-F,\qquad g=F/B,\qquad
       N=WJ,\qquad B^2-F^2=RJ^2 .                                   \tag{6}
```

$`N`$ 非零，满足消零引理的增长条件，且每个开尾部接触都是它的零点。因此除有限例外，全部接触都带正权，都是 $`N`$ 的单零，此外 $`N`$ 的复零点只有有限多重。于是远端 $`g`$ 严格交替触及 $`\pm1`$，在相邻接触间严格单调。

这里可以直接使用[第七辑 §4–5](../../07/kappa/README.md)从消零到有理相位的证明，须注意其中最后的型辨认。具体地，$`N`$ 的零点除有限多重外全在正射线，典范积在左半平面沿径向增长，故 $`(B^2-F^2)/N^2`$ 在左半平面无穷处至多为二次增长；右半平面清有限极点后由阶 $`1/2`$ 的增长界及半平面最大模原理也为多项式增长。故

```math
 A=\frac{g'^2}{1-g^2}
```

有理。无界交替和零点数 $`O(\sqrt{|u|})`$ 排除 $`A`$ 远端次数 $`\le-3`$ 或 $`\ge0`$；次数 $`-2`$ 会使负轴远端 $`A>0`$，但 $`N`$ 在那里恒号且比任何幂长得快，积分 $`g'=N/B^2`$ 得 $`|g|\to\infty`$，矛盾。故 $`A\sim a_*^2/u`$，$`a_*>0`$。在复无穷附近有

```math
       g(z^2)=\omega\cos\Psi(z),\qquad
       \Psi(z)=2a_*z+c_1/z+c_3/z^3+\cdots .
```

该奇 Laurent 展开收敛，沿虚轴即知精确型为 $`2a_*\le2a`$。**这里不能用原问题的最小型来令 $`a_*=a`$。** 若 $`a_*<a`$，任取 $`0<\delta<2(a-a_*)`$，则
$`D=N\operatorname{sinc}(\delta\sqrt u)`$ 仍满足本篇消零引理的增长条件，却增加了无穷多重零点，矛盾。故 $`a_*=a`$。

### 3.1 所需输入和检验

由[第七辑偏移附录 §1](../../07/kappa/Offset.md)，完整开尾部接触列具有整数偏移 $`c`$，$`J`$ 是其典范积的常数倍，$`W,R`$ 为实多项式，次数为 $`c+2,2c+3`$，可归一使首项系数为 $`a,1`$。此处不再有 $`u=3`$ 被迫接触，但 $`\deg R\ge0`$ 仍给 $`c\ge-1`$。由

```math
 J(z^2)=-\omega z^{-2c-1}\sin(2az)
        +O(|z|^{-2c-2}e^{2a|\operatorname{Im}z|})                      \tag{7}
```

可把 $`Ju^j,\ 0\le j\le c+1`$ 和接触基函数 $`J(u)/[(u-\xi_i)J'(\xi_i)]`$ 代入 (5)，包括 $`c=-1`$。得到

```math
 \begin{aligned}
   \alpha&=\Lambda(J)/J(4),\qquad
     \Lambda^\circ(Ju^j)=0\quad(0\le j\le c+1),\\
   \mathcal B(v)&=\Lambda^\circ_u\!\left(\frac{J(u)}{u-v}\right),
       \qquad \nu_i=\epsilon_i\mathcal B(\xi_i)/J'(\xi_i)\ge0 .
 \end{aligned}                                                       \tag{8}
```

与 [Terminal §3](Terminal.md) 同理，$`\mathcal B`$ 的分母次数是 $`r_{\Lambda^\circ}`$，分子次数至多 $`r_{\Lambda^\circ}-c-3`$。它不恒零，故

```math
        c+3\le r_{\Lambda^\circ}\le r_\Lambda+1 .
```

这就证明 (2)。若仍计同侧对数 $`s`$，左边还可加 $`s`$。(8) 也说明最优表示测度唯一，并非只知道某个测度存在。

给定 $`\Lambda,a`$，内层证书只需 $`W,R,\omega`$，以 (2) 预控次数。具体检验为：

* 用 [Terminal §6.1](Terminal.md) 的零常数相位及有限单值性条件，取 $`A=W^2/(B^2R),\ F=\omega B\cos\phi`$。只验尾带，即约分后的 $`A`$ 在 $`(4,\infty)`$ 无极点且非负。**不验七数据或局部行。**
* 按 [Terminal §6.3](Terminal.md) 验 $`J=N/W`$ 整，全部复零点恰为不同的开尾接触，各一重。$`c=-1`$ 时作一处调整：在半格方形边界比较整函数 $`J(z^2)`$ 和 $`-\omega z\sin(2az)`$；后者在内部有 $`2(n+1)`$ 重零，仍与相位计数一致。
* 由 (8) 算出 $`\alpha,\Lambda^\circ`$，验 $`\alpha F(4)=|\alpha|/2`$、全部消矩及尾权符号。尾权沿有限个单调相位区间按 [Terminal §6.4](Terminal.md) 作整倍数检验。

反向由 [Terminal §5](Terminal.md) 的留数公式恢复 (5) 第一行，证明对全部 $`H\in\mathcal K_a`$ 有 $`\Lambda(H)\le\Lambda(F)`$。留数估计对 $`c=-1`$ 不变：$`\mathcal B(v)=O(v^{-c-3})`$，半格方形边界上的被积函数仍为 $`O(|z|^{-2})`$。

### 3.2 唯一性和严格增加

若另一最大化者 $`G`$ 也取到同样的值，(5) 逐项取等，故 $`G-F`$ 在全部正权开尾点至少有二重零。由 §2 消零引理立刻得到 $`G=F`$。也可只用证书：$`\mathcal B`$ 有理且非零，故充分远的权都严格正；$`(G-F)(z^2)`$ 在充分远的 $`\pm\sqrt{\xi_i}`$ 上均有双零，按 [Terminal §5](Terminal.md) 的双零计数与 Jensen 公式矛盾。

若 $`0<a_1<a_2`$ 且两处 $`h_\Lambda`$ 相同，则 $`F_{a_1}`$ 也是后一问题的最大化者，与精确型矛盾。因此严格增加。又 $`F_a`$ 确定全部开尾接触，故其典范积仅差常数；首项归一和无穷端符号随即唯一固定 $`J,W,R,\omega`$。这就是内层的唯一性，不是只把一个多解的有限系统交回去。

## 4. 固定紧集上的一个标量判据

现在接回 $`\kappa`$。写

```math
 q(u)=7u-u^2,\qquad
 \mathcal DH=(H(0),H(1),H(2),H(3),H'(1),H'(2),H'(3)).
```

记 $`\Pi H`$ 为与 $`H`$ 有相同七数据、次数至多 6 的 Hermite 插值多项式。原问题的势 $`p=m+F`$ 须满足 $`\mathcal DF=\mathcal D(q-m)=:d`$。

### 4.1 先处理靠近被迫行时的退化

局部参数空间 $`X`$ 是 [Terminal §2](Terminal.md) 的两个图闭包之不交并。即在 $`0\le y\le x\le4`$ 上取

```math
 \begin{aligned}
 S_\pm(p;x,y)&=x+y+1\pm[p(x)-p(y)-8\min(x-y,1)],\\
 M_+&=|x-y-1|+y(y-1)^2(y-2)^2,\quad M_-=y+(x-3)^2,
 \end{aligned}
```

分别在 $`M_\pm>0`$ 时附加坐标 $`(x-y-1)/M_+`$ 或 $`y/M_-`$，再取闭包。对七数据为 $`\mathcal Dq`$ 的势，以 $`T_X(p)`$ 表示某个图上点的 $`S_\pm/M_\pm`$ 含连续极限；下文具体点记为 $`X_j`$。这些极限只涉及一、二阶导数。

内层的 $`F`$ 并不必有指定数据，不能直接将 $`m+F`$ 除进这个归一余量。改用

```math
        T_{X_j}(q+F-\Pi F)=b_j+L_j(F),\qquad b_j=T_{X_j}(q).           \tag{9}
```

左边的势自动有正确数据，$`L_j`$ 为线性泛函；当 $`\mathcal DF=d`$ 时，左边就是真实余量 $`T_{X_j}(m+F)`$。由图闭包的 Taylor 公式，(9) 对点和 $`F\in C^2[0,4]`$ 联合连续。这个投影既保留被迫点的方向信息，也避免权向被迫行聚集时产生一个恒等于零的伪障碍。

### 4.2 任何一组局部参数都给独立下界检验

令 $`\theta`$ 由 **47 个任意图上点**、对应的 $`w_j\ge0`$ 及 $`\lambda\in\mathbb R^7`$ 组成，允许零权和重合点。规定

```math
 \sum_j w_j+\|\lambda\|_1=1,\qquad
 \Lambda_\theta=\sum_j w_j L_j+\lambda\cdot\mathcal D,\qquad
 C_\theta=\lambda\cdot d-\sum_j w_j b_j .                             \tag{10}
```

这些参数与 $`a`$ 无关。若原问题在型 $`2a`$ 可行，则 $`F=p-m\in\mathcal K_a`$，且

```math
 h_{\Lambda_\theta}(a)\ge \Lambda_\theta(F)
      =C_\theta+\sum_j w_j T_{X_j}(p)\ge C_\theta.                    \tag{11}
```

所以**任一**参数只要 $`h_{\Lambda_\theta}(a)<C_\theta`$，就能独立证明 $`a<\kappa`$。若为非端点例外，方程 $`h_{\Lambda_\theta}(a)=C_\theta`$ 至多有一个正解；有解则是 $`\kappa`$ 的下界。

令 $`\Theta`$ 为 (10) 的全部参数，定义

```math
       \boxed{\displaystyle
       \Delta(a)=\max_{\theta\in\Theta}
                    [C_\theta-h_{\Lambda_\theta}(a)] .}               \tag{12}
```

**外层定理。** $`\Delta`$ 连续，且

```math
  \Delta(a)>0\quad(0<a<\kappa),\qquad
  \Delta(\kappa)=0,\qquad
  \Delta(a)<0\quad(a>\kappa).                                        \tag{13}
```

也就是说，$`\kappa`$ 是上述全部正交点中的**最大值**，不只是上确界。零点处的任意最大化者都给出同一个 $`F_\kappa=p_\kappa-m`$，且它的每一项正权局部余量都为零。

**证明。** 原始 $`\Theta`$ 紧。由 (3) 的正规族界、§1 的压缩逼近及 (9) 的联合连续性，$`h_{\Lambda_\theta}(a)`$ 对 $`(a,\theta)`$ 联合连续，也包括端点例外；故最大值达到且 $`\Delta`$ 连续。

端点例外绝不会给交点。若 $`\Lambda_\theta=\beta\delta_4`$，取 [Terminal §2](Terminal.md) 局部严格、在 4 处亦严格位于带内的多项式 $`q_0`$。此处只把它代入有限点评价恒等式，不要求它属于 $`\mathcal K_a`$。若存在正权，

```math
    C_\theta<\Lambda_\theta(q_0-m)=\beta(q_0(4)-m)
                             \le|\beta|/2=h_{\Lambda_\theta}(a).
```

若所有权为零，则七个数据泛函的非零组合不可能是 $`\delta_4`$ 的倍数。故 (11) 和内层严格增加已证明 $`\Delta(\kappa)\le0`$ 及 $`a>\kappa`$ 时 $`\Delta(a)<0`$，后者用到紧集上最大值达到。

反过来，取 [Terminal §3–5](Terminal.md) 的真解证书，按其稀疏化只留至多 47 个非负乘子。普通取等行由 $`S_\pm`$ 改为 $`S_\pm/M_\pm`$，将分母吸入乘子；被迫点的取等导数按图闭包的纯方向取。再投影为 (9)，线性部分只改变了七个数据的组合，调整七个自由乘子即可保持原 $`\Lambda`$。最后按 (10) 整体正比例归一。此 $`\theta`$ 的正权项全取等，而且由原证书的留数恒等式

```math
 \Lambda_\theta(H)=\sum_i \epsilon_i\nu_i H(\xi_i)\qquad(H\in\mathcal H_\kappa)
```

可知 $`F=p_\kappa-m`$ 已经在**仅限制尾带**的 $`\mathcal K_\kappa`$ 上最大化该泛函。因此 $`h_{\Lambda_\theta}(\kappa)=C_\theta`$，并由内层严格增加得到左侧严格正。最后在 $`\kappa`$ 对任意最大化者使用 (11)，两处不等号都须取等，由内层唯一性和局部非负性即得所述恢复结论。∎

### 4.3 外层还可作与型无关的秩压缩

可以在 (12) 的参数中预先附加 $`r_{\Lambda_\theta}\le54`$，不改变 (13) 和恢复结论。理由是上面由真解产生的同一个见证已经满足此界，足以覆盖整个左半段以及零点。要注意缩小参数集后**不声称各处的 $`\Delta`$ 数值不变**。

这确是闭条件，而且不用先认出哪些支撑坐标会重合。原始参数中，普通行每项最多引入两个额外坐标；被迫点和投影在 $`0,1,2,3`$ 最多用 $`2+3+3+3`$ 维。因此 $`r_{\Lambda_\theta}\le 2\cdot47+11=105`$。矩阵

```math
       \left(\Lambda_\theta(u^{i+j})\right)_{0\le i,j<105}
```

的秩恰为 $`r_{\Lambda_\theta}`$。事实上多项式在全部所需导数上的取值映射满射；其上的配对 $`(P,Q)\mapsto\Lambda_\theta(PQ)`$ 非退化，因为若 $`P`$ 在一点首个非零阶为 $`j\le k_v`$，就可选 $`Q`$ 只在该点 $`k_v-j`$ 阶有非零数据。最高阶乘子非零，配对也非零。于是秩界为连续矩阵的闭条件，缩小后的参数空间仍紧。由 (2)，在这个空间做任何非例外内层检验都有 $`c\le52`$，并非只有命中真解才有统一次数界。

## 5. 不跟踪接触节点也能求导

固定非例外 $`\Lambda`$。以下 $`F_a,\alpha,\Lambda^\circ,J,c,\nu_i`$ 都取型 $`2a`$ 的内层最优解。对每个 $`a>0`$，有

```math
 \boxed{\displaystyle
 h_\Lambda'(a)=\frac{2}{a}\Lambda^\circ(BF_a'-F_a)
       =2\Lambda^\circ(Ju^{c+2})
       =2a\lim_{i\to\infty}\xi_i^2\nu_i .}                           \tag{14}
```

导数连续。这里没有假设 $`c`$ 局部不变，也没有假设端点 4 附近不会出现或消失接触。

### 5.1 最优测度的连续性

由正规族和唯一性，$`F_a`$ 随 $`a`$ 局部一致连续，连同任意固定阶局部导数。设

```math
     \eta_a=|\alpha|\delta_4+\sum_i\nu_i\delta_{\xi_i},\qquad
     M(a)=\int d\eta_a .
```

这是正测度，满足 $`\int B\,d\eta_a=h_\Lambda(a)`$，且

```math
          \Lambda(H)=\int H\frac{F_a}{B}\,d\eta_a
                           \qquad(H\in\mathcal H_a).
```

若 $`a_n\to a>0`$，则 $`\eta_{a_n}([R,\infty))\le h_\Lambda(a_n)/B(R)`$。总质量有界且一致紧，任一弱极限 $`\eta`$ 满足 $`\int B\,d\eta\le h_\Lambda(a)`$，由 $`F_{a_n}`$ 的局部收敛只支撑在 $`F_a`$ 的接触处。对型严格小于 $`2a`$ 且 $`H=o(u)`$ 的势可直接取极限：紧集上连续收敛，远处由 $`\sup_{u\ge R}|H(u)/B(u)|`$ 控制。再用 §2 的 sinc 压缩（型取严格小于 $`2a`$）推广到所有 $`\mathcal H_a`$，得到同一表示式。故 $`\eta`$ 由 (8) 唯一确定为 $`\eta_a`$，于是 $`M`$ 连续。此论证不需要对逐个编号的权取极限。

### 5.2 双向变型比较

写 $`h=h_\Lambda`$。令 $`a'\to a,\ t=(a'/a)^2`$，作变换

```math
     \mathcal T_t H(u)=tH(4+(u-4)/t).
```

则 $`\mathcal T_t F_{a'}\in\mathcal H_a`$，其尾带上界为 $`B(u)+(t-1)/2`$。通过 (5) 得

```math
 \Lambda(\mathcal T_t F_{a'})\le h(a)+(t-1)M(a)/2.
```

在有限局部导数上，$`\mathcal T_t H=H+(t-1)[H-(u-4)H']+O((t-1)^2)`$，由 (3) 对所需的 $`H=F_{a'}`$ 一致。因此

```math
 h(a')-h(a)\le(t-1)\left[\tfrac12 M(a)-h(a')
                     +\Lambda((u-4)F_{a'}')\right]+O((t-1)^2).
```

交换 $`a,a'`$，把 $`t`$ 换为 $`1/t`$ 得反向估计；由上节连续性，两侧的一阶系数相同，故

```math
 h'(a)=\frac2a\big[\tfrac12M(a)-h(a)+\Lambda((u-4)F_a')\big].         \tag{15}
```

右边连续。此处 $`\Lambda`$ 是有限点评价，最后一项不要求 $`(u-4)F_a'\in\mathcal H_a`$。

注意 $`F_a'\in\mathcal H_a`$（单位圆 Cauchy 估计即可），各开尾接触的导数为 $`\epsilon_i`$，故 $`\Lambda^\circ(F_a')=\sum_i\nu_i`$。又 $`B=(u-4)+1/2`$、$`\alpha F_a(4)=|\alpha|/2`$，所以 (15) 的中括号恰等于 $`\Lambda^\circ(BF_a'-F_a)`$，端点项完全配平。由 $`N=WJ`$、$`W`$ 首项系数 $`a`$ 和 (8) 消矩，得 (14) 的前两个等号。

最后，$`\mathcal B(v)=-\Lambda^\circ(Ju^{c+2})v^{-c-3}+O(v^{-c-4})`$，而充分远的普通节点上 $`\nu_i=-R(\xi_i)\mathcal B(\xi_i)/W(\xi_i)`$，$`R(v)/W(v)\sim v^{c+1}/a`$。于是得到最后一个等号。特别地，平切等价于多消掉一阶矩，也等价于 $`\nu_i=O(\xi_i^{-3})`$。

### 5.3 严格增并不推出正导数

任取 $`a_0>0`$，令

```math
 \begin{aligned}
 F_0(u)&=B(u)\cos(2a_0\sqrt{u-4}),\\
 J_0(u)&=-\sin(2a_0\sqrt{u-4})/\sqrt{u-4},\\
 \Lambda(H)&=[0,1,2,3]\,(H/J_0).
 \end{aligned}
```

方括号是三阶差商，只用 $`0,1,2,3`$ 四个值；它在 (10) 中可由 $`w=0`$ 及七个自由乘子给出，按需整体正比例归一。这里 $`W=a_0B^2,\ R=(u-4)B^2,\ c=0`$，$`J_0`$ 在端点 4 按可去值，全部单零正是 $`\xi_i=4+(i\pi/(2a_0))^2,\ i\ge1`$。$`\alpha=0`$，且

```math
 \Lambda(J_0 u^j)=0\quad(0\le j\le2),\qquad
 \mathcal B(v)=-\frac1{v(v-1)(v-2)(v-3)},\qquad
 \nu_i=\frac{\xi_i-4}{a_0\,\xi_i(\xi_i-1)(\xi_i-2)(\xi_i-3)}>0 .
```

由 §3 的反向证书，$`F_0`$ 就是这个固定泛函在 $`a_0`$ 的唯一内层最优势。由 (14)，$`h_\Lambda'(a_0)=0`$，但该函数在整个正半轴严格增加。这个例子否定的是对所有局部泛函统一假设正导数；**并不声称** $`\kappa`$ 处的真正外层最大化者也会平切。

甚至能让平切恰好落在 (11) 的真实交点上。将例中 $`a_0`$ 改记为可变的 $`s>0`$，相应记作 $`F_s,J_s,\Lambda_s`$，取 $`w=0`$，暂不归一。四个节点上在 $`s\downarrow0`$ 时一致有

```math
    1/J_s=-1/(2s)+s(4-u)/3+O(s^3),\qquad
    F_s/J_s=-B(u)\,[1/(2s)+2s(4-u)/3+O(s^3)].
```

取三阶差商得 $`C_s=\Lambda_s(q-m)=s/3+O(s^3)`$，而 $`h_{\Lambda_s}(s)=O(s^3)`$。故 $`C_s-h_{\Lambda_s}(s)`$ 在小正 $`s`$ 时为正，在 $`s=\kappa`$ 时严格负：否则由 §4.2 这个内层最优势必须有 $`F_s(3)=-1/2`$，但实际为 $`-\cosh(2s)/2`$。由连续性，有 $`0<s_0<\kappa`$ 使两者相等。此后**固定** $`\Lambda_{s_0}`$ 并正比例归一，它的真实交点 $`a=s_0`$ 就满足 $`h'_{\Lambda_{s_0}}(s_0)=0`$。

---

## 6. 即使平切，也有统一的幂次分离

取 §4.3 缩小后的参数集，记所给最大值为 $`\Delta_{54}`$。有常数 $`c_0,C_0>0`$，在 $`\kappa`$ 的某个邻域内

```math
    c_0|a-\kappa|^{108}\le |\Delta_{54}(a)|\le C_0|a-\kappa|.          \tag{16}
```

特别地，不能因为缺少横穿保证就出现任意阶的平坦性。这个指数仅为一致上限，绝非锐性断言；常数也没有在此数值化。

**统一增益引理。** 取 §4 中一个紧参数子集，所有 $`\Lambda=\Lambda_\theta`$ 都不是端点例外，且 $`r_\Lambda\le R`$，其中 $`R`$ 为正整数。型参数 $`a,a+\delta`$ 限在同一个正的紧区间内。则对充分小的 $`\delta>0`$，一致有

```math
          c_1\delta^{2R}\le h_\Lambda(a+\delta)-h_\Lambda(a)
                          \le C_1\delta .                             \tag{17}
```

上界甚至对所有原始参数成立：将 $`F_{a+\delta}`$ 的自变量压成 $`4+(a/(a+\delta))^2(u-4)`$，得到 $`\mathcal K_a`$ 中的势。由 (3) 及 Cauchy 估计，局部 $`C^2`$ 改变量一致为 $`O(\delta)`$，(9) 的局部作用范数一致有界。

下界关键是**不因局部支撑互相靠近而损失常数**。记

```math
 l_j=\Lambda((u-4)u^j),\quad 0\le j<R,\qquad
 Q(u)=M(u-4)\sum_{j=0}^{R-1}l_j u^j.
```

$`l_j`$ 不全为零，否则在有限支撑的导数数据空间上，$`\Lambda`$ 消掉 $`(u-4)`$ 乘任意多项式：先用次数 $`<R`$ 的 Hermite 插值保留后一个多项式的所需数据即可。这只可能是端点评价。由紧性和连续性，$`\sum l_j^2`$ 一致正，故取固定 $`M>0`$ 即使 $`\Lambda(Q)\ge h_\Lambda(a)+1`$。同时 $`Q(4)=0`$ 且系数一致有界。

将 $`\Lambda`$ 的非零支撑按所需阶数计重，定义

```math
 P_\Lambda(u)=(u-4)^{R-r_\Lambda}\prod_v(u-v)^{k_v+1},\qquad
 w(u)=1+K P_\Lambda(u).
```

于是 $`\Lambda(wH)=\Lambda(H)`$，且 $`P_\Lambda(u)\ge(u-4)^R`$ 于尾带。$`Q`$ 在 4 附近一致小，此后 $`|Q(u)|/B(u)`$ 至多按 $`u^{R-1}`$ 增长。故取固定充分大的 $`K>0`$ 即有 $`|Q|\le Bw`$ 在整条尾带成立。这里不要求 $`P_\Lambda`$ 连续依赖支撑，只需它的系数一致有界。

令 $`F=F_a`$，取

```math
 s(u)=\operatorname{sinc}^{2R}(\delta\sqrt{u-4}/R),\qquad
 G=F+\varepsilon\delta^{2R}s\,(Q-wF).
```

因 $`s`$ 的指数型为 $`2\delta`$，且其衰减可抵消次数 $`R`$ 的多项式，$`G\in\mathcal H_{a+\delta}`$。实尾部 $`0\le\delta^{2R}sw\le C`$ 一致成立：用 $`s\le\min(1,(R/(\delta\sqrt{u-4}))^{2R})`$ 即得。因此固定小 $`\varepsilon>0`$ 时，$`G`$ 在尾部是 $`F`$ 与 $`Q/w`$ 的逐点凸组合，仍可行。局部 $`s\to1`$ 于 $`C^2`$，$`Q-wF`$ 的 $`C^2`$ 范数一致有界，故

```math
     \Lambda\big(s(Q-wF)\big)=\Lambda(Q)-\Lambda(F)+o(1)\ge1/2
```

一致成立。将 $`G`$ 代入 (1) 即得 (17)。

**转回外层。** 在 $`\kappa`$ 处，所有最大化者都不是端点例外。端点例外构成闭集（也可用上述 $`l_j`$ 全零表征），故由紧性，存在某个避开它们的紧子集，包含 $`\kappa`$ 附近全部最大化者。对 $`a<\kappa`$ 固定使用 $`\kappa`$ 的一个最大化者，对 $`a>\kappa`$ 使用 $`a`$ 的一个最大化者，分别与另一端比较 (17)，取 $`R=54`$ 得 (16) 左侧。右侧由统一 Lipschitz 上界及取最大得到。

---

原双证书适合同时给出候选势和局部权后认定全局最优。本篇给出另一种入口：先选完全合法但未必活跃的局部行，单独检验其内层值就有方向明确的下界；真实终点是这些局部下界的最大值。未知接触条件从输入变成最优时的结论。尚未消去的工作是求解唯一内层相位系统和固定紧集上的最大化，而不是辨认此前经历过多少段分支。
