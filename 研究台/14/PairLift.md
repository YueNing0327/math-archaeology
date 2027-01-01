# 两轴一起看也不多知道：五轴起允许禁格的完整判据

[单轴后验与结构零格](../13/Faces.md) · [全正格上的单轴判据](../13/Marginals.md)

把一张随机表细分成确定表，却不许任意两份资料合起来多透露信息。对至少五条独立轴，答案分成两层：

* **每格每个答案都可能时**，只要逐一固定一条粗轴的一个值，对余下的表检查上一辑的单轴微分条件。不必另外比较不同固定方式给出的细分。
* **某些答案被禁止时**，先检验一阶支撑条件，再检验两个只用一阶微分之积的线性条件。三项各自都不能省。文末给出三类例子：每个单轴切片都能分别实现，另两项也全过，却恰在被省掉的那一项上失败。

这里是给定任意有限粗表的充要条件，没有给细分数设上限。证明的关键在于：怎样使许多对轴各自指定的形式质量来自**同一份**联合质量。

## 1. 定理与可直接检验的形式

设 $`r\ge5`$。粗轴 $`C_1,\ldots,C_r`$ 相互独立，概率向量 $`a_i`$ 都只列正质量类型。记粗格为 $`c=(c_1,\ldots,c_r)`$，有限答案集中的标号为 $`x`$，原格律为 $`W_c`$。写

```math
 A_c=\prod_i a_i(c_i),\qquad A_{-S,c}=\prod_{i\notin S}a_i(c_i),\qquad
 Y_{ij}(b,d,x)=\sum_{c_i=b,\,c_j=d} A_{-\{i,j\},c} W_c(x).
```

要求有相互独立的有限细轴 $`\widetilde C_i`$，各自映到具有给定概率的 $`C_i`$，及各细轴的确定函数 $`X`$，使

```math
 \Pr(X=x\mid C=c)=W_c(x),\qquad
 \Pr(X=x\mid\widetilde C_i,\widetilde C_j)=Y_{ij}(C_i,C_j,x)
 \quad(i\ne j).
```

第二式不要求给定其余粗轴后仍成立。

**支撑空间。** 在 $`E=\{(c,x):W_c(x)>0\}`$ 上放坐标，外面补零。记

```math
 \begin{aligned}
 K_{ij}&=\{v\in\mathbb R^E:\ \sum_x v_{cx}=0\ \text{对每个 }c,\quad
             \sum_{c_i=b,\,c_j=d}v_{cx}=0\ \text{对每个 }b,d,x\},\\
 H_i&=\bigcap_{j\ne i}K_{ij},\qquad H=\sum_i H_i .
 \end{aligned}
```

$`K_{ij}=K_{ji}`$。以 $`\iota_i v`$ 表示把一个数组放在第 $`i`$ 个位置，其余 $`r-1`$ 个位置放零。在 $`(\mathbb R^E)^r`$ 中定义

```math
 \begin{aligned}
 S_+ &=\sum_{i<j}(\iota_i+\iota_j)K_{ij}+\sum_i\iota_i H_i,\\
 S_- &=\sum_{i<j}(\iota_i-\iota_j)K_{ij}.
 \end{aligned}
```

这些空间都是由支撑决定的有理子空间在实数上的延伸。

**检验。** 在输入数据生成的实数子域 $`\mathbb Q(a_i(b),W_c(x))`$ 上取任意两个有理导子 $`\partial,\partial'`$，允许相同，取实数值。导子是满足加法、乘积法则且在有理数上为零的映射。定义

```math
 \begin{aligned}
 g(\partial)_{cx}&=A_c\,\partial W_c(x),\\
 R_i(\partial,\partial')_{cx}
     &=\frac{\partial a_i(c_i)}{a_i(c_i)}\,g(\partial')_{cx},\\
 R_i^\pm&=\tfrac12\big(R_i(\partial,\partial')\pm R_i(\partial',\partial)\big).
 \end{aligned}
```

**定理。** 所求细分存在，当且仅当对所有这些导子都有

```math
 \boxed{\begin{aligned}
  &g(\partial)\in H,\\
  &(R_i^+)_i\in S_+,\\
  &(R_i^-)_i-\iota_r\!\left(\sum_i R_i^-\right)\in S_- .
 \end{aligned}}                                                     \tag{1}
```

在第一行成立时，末行的第 $`r`$ 个位置可以换成任意固定位置。只须在输入数据的有限维导子取值空间中取一组基，第一行逐基向量、后两行逐对基向量检验。这里说的是精确代数关系给定时的有限线性检验，不是假定能据近似小数识别超越性。若各轴概率均为代数数，后两行自动成立；若所有格律均为代数数，三行都自动成立。

**全正格推论。** 若 $`E`$ 没有缺项，(1) 恰好简化成

```math
               \sum_{c_i=b} A_c\,\partial W_c(x)=0
               \quad\text{对每个 }i,b,x,\partial .                \tag{2}
```

除以 $`a_i(b)`$ 即为固定第 $`i`$ 轴某个值后，在其余各轴上用[单轴判据](../13/Marginals.md)。一般支撑下第一行也推出每一份切片可单独实现，但它们未必同时可实现。证明见 §§5–7。

## 2. 用有理张量记下联合质量

令 $`T_s=\mathbb R^{\otimes_{\mathbb Q}s}`$。都是代数张量积，元素是有限和。$`\mu`$ 表示把因子全部相乘；$`\pi_i:T_r\to T_2`$ 留出第 $`i`$ 个因子、其余乘到末位；$`\pi_{ij}:T_r\to T_3`$ 按 $`i,j`$ 的顺序留出两个因子、其余乘到末位。设 $`\widehat A_c=\bigotimes_i a_i(c_i)`$。

所求细分等价于在 $`E`$ 上存在 $`M_{cx}\in T_r`$，满足

```math
 \begin{aligned}
 \mu M_{cx}&=A_c W_c(x),\\
 \sum_x M_{cx}&=\widehat A_c,\\
 \sum_{c_i=b,\,c_j=d}\pi_{ij}M_{cx}
     &=a_i(b)\otimes a_j(d)\otimes Y_{ij}(b,d,x).
 \end{aligned}                                                      \tag{3}
```

必要性：对给定粗格和答案，按细格把各轴概率的纯张量求和。最后一行来自固定一对细类型时的后验。

充分性沿用[支撑篇 §2](../13/Faces.md)，这里把同时条件写全。每轴取一个有限维有理向量空间，包含 1、该轴概率及 $`M`$ 表达式中该轴的全部因子，取以 1 开头的基。在每轴独立抽有理线性映射 $`\ell_i`$ 到有理数，固定 1，在其余基元素上用两端极近的有理数作凸组合，使均值是原值。各空间的张量积嵌入 $`T_r`$，所以各式可以按所用的因子空间代入。给定读数后，各轴独立按 $`\ell_i(a_i(b))`$ 取粗类型。令

```math
 m_{cx}=(\ell_1\otimes\cdots\otimes\ell_r)M_{cx},\qquad
 q_{cx}=\frac{m_{cx}}{\prod_i\ell_i(a_i(c_i))}.
```

读数支撑有限且可任意靠近原值。因 $`E`$ 上的原质量都严格正，可使所有轴概率、分母及允许项均为正。禁项恒零，(3) 第二行使 $`q`$ 成为有理格律。

取各个 $`q`$ 的公共分母 $`D_0`$。每轴另抽一个独立均匀的模 $`D_0`$ 读数 $`U_i`$，用总和模 $`D_0`$ 按 $`q`$ 的份数确定答案。细轴就是 $`(\ell_i,C_i,U_i)`$，联合律为各轴质量 $`\Pr(\ell_i)\ell_i(a_i(C_i))/D_0`$ 的乘积。给定全部 $`\ell,C`$ 及任意两枚 $`U`$，总和仍均匀。于是完全平均 $`m_{cx}`$ 得到 $`\mu M_{cx}`$；只固定两轴读数时，

```math
 \begin{aligned}
 &\Pr(X=x,C_i=b,C_j=d\mid \ell_i,\ell_j,U_i,U_j)\\
 &=\mathbb E_{\ell_{-\{i,j\}}}\sum_{c_i=b,\,c_j=d}m_{cx}
   =\ell_i(a_i(b))\ell_j(a_j(d))Y_{ij}(b,d,x).
 \end{aligned}
```

最后一步只在 (3) 末行的前两位施加 $`\ell_i,\ell_j`$，末位取原值。除以两轴类型的质量即得所需后验。

## 3. 同时提升引理：两轴目标怎样共用一个原像

沿用[支撑篇 §3](../13/Faces.md) 的记号

```math
 I=\ker(\mu:T_2\to\mathbb R),\quad \delta x=x\otimes1-1\otimes x,\quad
 \Omega=I/I^2,\quad dx=[\delta x],\quad
 Du=[u-1\otimes\mu u].
```

$`T_2,I,\Omega`$ 以末位作实数数乘，$`D(x\otimes z)=z\,dx`$。$`\Omega`$ 的实线性泛函作用于 $`dx`$ 恰给出实值有理导子；输入域的导子可先添超越基再沿特征零代数扩张延到实数。因此下文写 $`\Omega`$ 值或 $`\Omega\otimes_{\mathbb R}\Omega`$ 值数组属于某个有理子空间，指在微分张成空间的每个基坐标上都属于它，等价于施加任一导子或一对导子后都属于它。其余系数空间也用相同约定。

给定每对轴的目标 $`t_{ij}\in T_3`$，换序时前两位互换。定义

```math
 \gamma_i(x\otimes y\otimes z)=x\otimes yz,\qquad
 D_j(x\otimes y\otimes z)=x\otimes z\,dy,\qquad
 d_*(x\otimes z)=x\otimes dz
```

（前两个式子按 $`i,j`$ 顺序）。后两式取值于 $`\mathbb R\otimes_{\mathbb Q}\Omega`$。

**引理。** $`r\ge5`$ 时，存在同一 $`M\in T_r`$ 满足 $`\pi_{ij}M=t_{ij}`$，当且仅当

```math
 \begin{aligned}
 &\gamma_i t_{ij}=t_i\text{ 不依赖于 }j,\qquad \mu t_i=p\text{ 不依赖于 }i,\\
 &\sum_i Dt_i=dp,\qquad
   \sum_{j\ne i} D_j t_{ij}=d_*t_i\quad\text{对每个 }i .
 \end{aligned}                                                       \tag{4}
```

它不涉及格表、概率或非负性。末式把第 $`i`$ 位留在原处，只在其他位用乘积法则。

**证明。** 必要性在纯张量上直接成立。反过来，先用[支撑篇同时提升引理](../13/Faces.md)处理 $`t_i`$：第二行第一式与共同总值恰给出一个 $`M^0`$ 使 $`\pi_iM^0=t_i`$。从各目标扣掉它的像，接下来 $`t_i=0`$。

用末位作为公共实数系数，有自然同构

```math
 T_3\simeq T_2\otimes_{\mathbb R}T_2,\qquad
 (x\otimes z)\otimes_{\mathbb R}(y\otimes w)\longmapsto x\otimes y\otimes zw .
```

因 $`T_2=(1\otimes\mathbb R)\oplus I`$，两项收缩均为零的目标恰在 $`I\otimes_{\mathbb R}I`$。此时 $`D_j`$ 就是把第二份 $`I`$ 降到 $`\Omega`$，值在
$`I\otimes_{\mathbb R}\Omega\subset T_2\otimes_{\mathbb R}\Omega\simeq\mathbb R\otimes_{\mathbb Q}\Omega`$
中。记 $`e_i(x)`$ 为只在第 $`i`$ 位放 $`x`$、其余为 1 的 $`T_r`$ 元素，写 $`\Delta_{ik}(x)=e_i(x)-e_k(x)`$。

**第一步：两份同时降到一阶。** 所得 $`B_{ij}\in\Omega\otimes_{\mathbb R}\Omega`$ 满足 $`B_{ji}=B_{ij}^{\rm op}`$，其中 $`\rm op`$ 互换两因子。由 (4) 它们的行和为零，故列和也为零。这样的数组全由四个互异指标的带符号矩形及其转置翻转生成。

事实上，不要求翻转对称时，去对角线的行列和零数组由矩形
$`[ij]-[il]-[kj]+[kl]`$ 生成。若标量数组 $`\lambda`$ 消掉全部这种矩形，则 $`\lambda_{ij}-\lambda_{kj}`$ 不依赖于 $`j\notin\{i,k\}`$。对任意三行可共同选到一列在三行指标外，故这些差满足可加性，$`\lambda_{ij}=s_i+t_j`$。这正是行列和约束的行空间，证明生成性。逐系数使用，再按转置翻转平均即可。

矩形系数 $`dx\otimes_{\mathbb R}dy`$ 连同转置翻转由

```math
                    \Delta_{ik}(x)\Delta_{jl}(y)
```

实现。需要实数系数时乘以第五个位置上的 $`e_m(a)`$；所有非零像中它都在末位。扣掉这些提升后，所有 $`B_{ij}`$ 为零，(4) 仍成立。

**第二步：只降一份。** 对固定 $`i`$，剩余的 $`D_jt_{ij}`$ 属于 $`I^2\otimes_{\mathbb R}\Omega`$，和为零。可用在两条边 $`ij,ik`$ 上放相反值来配平。取五个不同的 $`i,j,k,l,m`$，使用

```math
                \Delta_{il}(x)\Delta_{im}(y)\Delta_{jk}(z).
```

仅 $`ij,ik`$ 上有非零的可能，分别给出 $`\delta x\,\delta y\otimes_{\mathbb R}\delta z`$ 及其相反数（均把 $`i`$ 放在前面）。因为不含 $`i`$ 的二元组必须含 $`l,m`$ 才能保留前两因子，此时末因子已消失。两条边逆向的一阶读数均为零。乘 $`e_l(a)`$ 可带任意末位系数；$`\delta x`$ 张成 $`I`$，这些转移正好够用。依次处理各 $`i`$ 不互相破坏。

**第三步：隔离单边。** 现在每条边都在 $`I^2\otimes_{\mathbb R} I^2`$，这是两种单边降阶的公共核。仍取五个互异指标，

```math
           \Delta_{il}(x)\Delta_{im}(y)\Delta_{jl}(z)\Delta_{jk}(w)
```

只在 $`ij`$ 给出 $`\delta x\,\delta y\otimes_{\mathbb R}\delta z\,\delta w`$。若只含 $`i,j`$ 之一，还须另含两个指标；若两者都不含，则须含 $`l,m,k`$ 三个指标。均不可能。再乘 $`e_l(a)`$ 即可逐边补齐。所有构造均为有限和，证明完毕。

## 4. 消掉格内未知张量，得到 (1)

### 4.1 哪些量可以自由选

以下对每个允许位置同时写式子，暂记 $`a_i=a_i(c_i),\,A=A_c,\,W=W_c(x)`$。取基准

```math
 b_i=a_i\otimes(A_{-\{i\},c}W),\qquad
 b_{ij}=a_i\otimes a_j\otimes(A_{-\{i,j\},c}W).
```

它们收缩相容，且 $`b_{ij}`$ 在格总和、两轴分层总和上恰好给出 (3) 的对应投影。写

```math
 t_i=b_i+L_i,\qquad
 t_{ij}=b_{ij}+\jmath_i L_i+\jmath_j L_j+V_{ij},                     \tag{5}
```

其中 $`\jmath_i(x\otimes z)=x\otimes1\otimes z`$，$`\jmath_j(x\otimes z)=1\otimes x\otimes z`$。

对真实解 $`t_{ij}=\pi_{ij} M`$，差 $`t_{ij}-b_{ij}`$ 满足 $`K_{ij}`$ 的全部零和式。收缩到 $`i`$ 或 $`j`$ 后同样满足。于是 $`L_i`$ 取值于 $`I`$ 且满足 $`H_i`$ 的零和式。扣掉两个插入项，$`V_{ij}`$ 的两种收缩均为零，故取值于 $`I\otimes_{\mathbb R}I`$，且仍满足 $`K_{ij}`$ 的零和式；换序时翻转张量。

反过来，这些要求已保证各层总和、各格总和的所有两轴投影和共同实质量均正确。若再有 (4) 的两个微分式，逐格逐标号同时提升后，$`\widehat A_c-\sum_x M_{cx}`$ 可能仍不为零，但在所有 $`\pi_{ij}`$ 下为零。将它补给该格任意一个允许标号，不破坏实质量和两轴投影，便得到完整的 (3)。

### 4.2 两个微分方程

对 $`L\in I`$ 写 $`\bar L=[L]\in\Omega`$。把 (5) 代入 (4) 的第一个微分式，用乘积法则消去格权的微分，得到

```math
                    \sum_i\bar L_i=g,\qquad g=A\,dW .              \tag{6}
```

这恰好要求 (1) 第一行。反向可先在有限多个微分基坐标上作 $`H=\sum_i H_i`$ 分解，再给每个基元素选一份在 $`I`$ 内的代表，按末位实数数乘，因而零和式在 $`I`$ 内精确成立。

对 $`L\in I`$ 定义

```math
 \nabla L=d_*L+1\otimes\bar L\ \in I\otimes_{\mathbb R}\Omega,\qquad
 \mathcal B L=(\mathrm{bar}\otimes_{\mathbb R}1)\nabla L .
```

这里 $`1\otimes\bar L`$ 在 $`\mathbb R\otimes_{\mathbb Q}\Omega`$ 中理解。直接算得

```math
 \nabla\big(\delta x\,(1\otimes z)\big)=\delta x\otimes_{\mathbb R} dz,\qquad
 \mathcal B\big(\delta x\,(1\otimes z)\big)=dx\otimes_{\mathbb R} dz. \tag{7}
```

这也说明 $`\nabla L`$ 的取值空间正确。它们是有理线性的，不假设实线性；所有支撑空间都由有理线性等式规定，故这些算子保留其零和式。

代入 (4) 末式，$`\jmath_i L_i`$ 的 $`D_j`$ 为零，$`\jmath_j L_j`$ 的 $`D_j`$ 是 $`1\otimes\bar L_j`$。基准项之差是
$`d_* b_i-\sum_{j\ne i}D_j b_{ij}=a_i\otimes A_{-\{i\},c}dW`$。
用 (6) 整理，即

```math
 \sum_{j\ne i}(\mathrm{id}\otimes_{\mathbb R}\mathrm{bar})V_{ij}
        =B_i,\qquad
 B_i=\frac{\delta a_i}{a_i}\otimes_{\mathbb R}g+\nabla L_i .        \tag{8}
```

分母按末位实数数乘理解。

### 4.3 为什么 (8) 只需检验双一阶

记 $`F_i=\sum_{j\ne i}K_{ij}`$。总有 $`H\subseteq F_i`$：当 $`j\ne i`$ 时 $`H_j\subseteq K_{ij}`$，而 $`H_i`$ 包含在每个与 $`i`$ 相接的 $`K_{ij}`$ 中。并且 $`F_i`$ 可以按 $`c_i`$ 分块，因为每个求和项 $`K_{ij}`$ 都可以。于是 (6) 成立后，(8) 的 $`B_i`$ 自动满足 $`F_i`$ 的零和式：第一项只对每个 $`c_i`$ 块使用同一个线性映射，第二项甚至属于 $`H_i`$。

将 $`B_i`$ 的第一因子降到 $`\Omega`$，得到

```math
 \overline B_i=R_i+\mathcal B L_i,\qquad
 R_i=\frac{da_i}{a_i}\otimes_{\mathbb R}g .
```

(8) 可解当且仅当存在满足 $`K_{ij}`$ 零和式的 $`\Omega\otimes_{\mathbb R}\Omega`$ 值数组 $`Z_{ij}`$，使

```math
              Z_{ji}=Z_{ij}^{\rm op},\qquad
              \sum_{j\ne i}Z_{ij}=\overline B_i.                   \tag{9}
```

必要性直接降阶。为证充分性，取实线性截面 $`\sigma:\Omega\to I`$（只需用到有限个基方向）。先用 $`(\sigma\otimes_{\mathbb R}\sigma)Z_{ij}`$。剩余的 (8) 右端在 $`I^2\otimes_{\mathbb R}\Omega`$ 中，且仍属于 $`F_i`$。逐系数分解到 $`K_{ij}`$ 之和，在每项的第二因子用 $`\sigma`$ 提回，即得 $`I^2\otimes_{\mathbb R}I`$ 中的修正；反向读数为零。这样逐位置调整即可。

### 4.4 对称与反对称恰好分开

写 $`U^\pm=(U\pm U^{\rm op})/2`$。由 (9)，一条边的对称部分在两个端点贡献同一个值，反对称部分贡献相反值。故分别只需判定 $`(\overline B_i^+)_i`$ 属于 $`\sum_{i<j}(\iota_i+\iota_j)K_{ij}`$，以及 $`(\overline B_i^-)_i`$ 属于 $`S_-`$。

由 (7) 及 $`\delta(xy)=\delta x\,\delta y+\delta x(1\otimes y)+\delta y(1\otimes x)`$，

```math
 \mathcal B\big(\delta x\,\delta y\,(1\otimes z)\big)
    =-z\big(dx\otimes_{\mathbb R}dy+dy\otimes_{\mathbb R}dx\big).     \tag{10}
```

故 $`\mathcal B(I^2)`$ 恰为全部对称张量。保留 (6) 不变时，只要在 $`L_i`$ 上加满足 $`H_i`$ 零和式的 $`I^2`$ 值数组，就能把其对称贡献在 $`H_i`$ 内任调。具体地，在 $`H_i`$ 中取一组坐标都是**有理数**的基来分解目标数组，每个基向量的对称张量系数用 (10) 提升；这不需要 $`\mathcal B`$ 实线性。反过来 $`\mathcal B L_i`$ 本就在 $`H_i`$ 内。由此得到且只得到 (1) 第二行。

最后，(6) 说明 $`\sum_i L_i-\delta W\,(1\otimes A)`$ 逐项在 $`I^2`$ 中。用 (7)、(10) 得

```math
 \sum_i(\mathcal B L_i)^-
   =\big(dW\otimes_{\mathbb R} dA\big)^-
   =-\sum_i R_i^- .
```

又因 $`H_i\subseteq K_{ir}`$（$`i\ne r`$），模 $`S_-`$ 可以把每个 $`(\mathcal B L_i)^-`$ 从位置 $`i`$ 移到位置 $`r`$。这正是 (1) 末行，并且与选择哪个位置无关。对称调整不动反对称项，故两个条件可同时实现。按 (9)、(8)、(5)、(4) 回去就得到 (3)，定理得证。

## 5. 为什么没有禁格时只剩切片条件

先看任意支撑。固定 $`c_i=b`$ 这一层后，在其他轴中要求逐一保住单轴后验，[上一辑的支撑判据](../13/Faces.md)要求的正是 $`g`$ 的该层属于 $`F_i`$ 的相应块（相差公共因子 $`a_i(b)`$）。因此 (1) 第一行已保证每层都能单独实现。若一层的数据生成域更小，可将其导子延拓到全表。

当每格全正，逐格和为零的空间是粗格数组空间乘以标号和零空间。将每个粗轴的数组空间分成常量方向与和零子空间，作张量直和展开，以 $`J`$ 标记取和零子空间的那些轴。固定 $`i,j`$ 求层总和时，只有 $`J\subseteq\{i,j\}`$ 的分量留下，不同留下的分量仍直和。所以 $`K_{ij}`$ 包含且只包含 $`J\not\subseteq\{i,j\}`$ 的直和项。

于是 $`H`$ 恰由 $`|J|\ge2`$ 的项组成：$`|J|=2`$ 时可取 $`i\notin J`$ 使该项在 $`H_i`$ 内，更大时每个 $`H_i`$ 都含它。故 (1) 第一行就是 (2)。

下面只需说明另两行自动成立。对每个 $`J`$ 画图，保留恰好含有该分量的边 $`K_{ij}`$。边的同号端点向量在连通且含三角形的分量上张成全部顶点空间：三角形内两边相加再减第三边即可孤立一点，再沿边传递。边的异号端点向量在连通分量上张成和零空间。

* $`|J|\ge2`$ 时，图是完全图或只少一条边，已足够；(1) 末行的总和按定义为零。
* $`J=\{k\}`$ 时，图是去掉孤点 $`k`$ 后的完全图。$`R_k`$ 在此分量为零，因为它是 $`g`$ 逐 $`c_k`$ 层乘上一个固定微分，层总和为零。修正项 $`\sum_i R_i^-`$ 在此分量也为零：由 §4.4 它属于 $`H`$。因此孤点及其余部分都满足要求。
* $`J=\varnothing`$ 时，所有 $`R_i`$ 的这一分量都为零，同样是因为逐 $`c_i`$ 层总和为零。

这就证明了全正格的简化。

### 5.1 只有第一行失败：切片的实现彼此不相容

把轴分成两组，每组至少两条，各轴独立取公平位。只在每组内部各自同值的四个角上允许两个标号，用 $`a,b`$ 表示两组各自的粗值。其余格固定报第二标号。取超越数 $`0<t<1/2`$，令四角的第一标号概率为 $`1/2+(-1)^{a+b}t`$。

只看第一标号的改变量，第二标号取相反数。$`g`$ 是非零棋盘格，按每一行、每一列求和都是零。故对每个 $`i`$，在同组取另一个 $`j`$ 就有 $`g\in K_{ij}\subseteq F_i`$，所有切片均能单做。但任一跨组的两条轴都已识别四个可变格，故跨组 $`K_{ij}=0`$，每个 $`H_i=0`$。第一行失败。轴概率是有理数，另两行自然成立。

## 6. 只有对称检验失败：每个单轴切片仍能单做

对每个 $`r\ge5`$ 都有这样的例子。把轴改编号为 $`0,1,\ldots,r-1`$，标号只有两个。取素数 $`p>r`$，轴 0 为公平位，其余轴的类型为模 $`p`$ 的剩余类。只有如下粗格允许两个标号：

```math
 c_0=0,\qquad c_1=A,\quad c_2=B,\quad
 c_j=A+(j-2)B\quad (3\le j\le r-1).
```

这里 $`A,B`$ 在模 $`p`$ 下自由变化。其他格固定报第二标号。任意两个正编号轴的粗类型已经唯一确定允许变化的格（若有），所以 $`K_{ij}=0`$ 对 $`i,j>0`$ 成立。在逐格和为零的数组中只需看第一标号；$`K_{0j}`$ 要求按 $`c_j`$ 的和为零，$`H=H_0`$ 就是同时满足所有这些和为零。

取额外方向 $`L=A+(r-2)B`$，置 $`h(A,B)={\bf1}_{L=0}-{\bf1}_{L=1}`$。因 $`L`$ 与任一正编号轴的线性式都独立，按任一该轴分层时这两项恰好抵消，故 $`h\in H_0`$。

除轴 1 外各轴均匀。取超越实数 $`0<t<1/p`$，轴 1 的概率为

```math
 a_1(0;t)=1/p+t,\qquad a_1(1;t)=1/p-t,\qquad
 a_1(d;t)=1/p\quad(d\ne0,1).
```

在允许变化的格上设

```math
 W_c(1)=\frac12+h(A,B)
       \int_0^t \prod_{d\ne A} a_1(d;s)\,ds .
```

积分只是有理系数多项式的原函数，绝对值不超过 $`t`$，故格律严格在两端之间。乘上格权后，

```math
 g_{c,1}=\frac{1}{2p^{r-2}}\left(\prod_d a_1(d;t)\right)h(A,B)\,dt.
```

公共因子与格无关。因此 (1) 第一行成立，所有切片可以单做。数据域就是 $`\mathbb Q(t)`$，反对称条件也自动成立。

但 $`S_+`$ 只能由从 0 出发的边和位置 0 的 $`H_0`$ 项生成。于是任何 $`v\in S_+`$ 都必须满足

```math
                       v_0-\sum_{j>0}v_j\in H_0 .
```

取两次同一导子 $`\partial t=1`$，只有 $`R_1^+`$ 可能非零。按 $`c_2=B=0`$ 求和，去掉严格正的公共因子后得到

```math
                    \frac1{1/p+t}+\frac1{1/p-t}>0 .
```

故 $`R_1^+\notin H_0`$，(1) 第二行失败。这里额外障碍来自不同切片必须共享细轴概率，并非某一份切片自己做不到。

## 7. 对称检验全过，反对称检验仍可失败

上一例只用一个导子方向。这次要使两个方向的先后次序成为真正的障碍。仍先只写第一标号的改变量，第二标号取相反数。

### 7.1 把两种路径放在一个八边形上

取五条轴 $`A,A',B,C,C'`$，它们独立。$`A,A',B`$ 的类型是模 4 的下标；在定向八边形上按下列顺序排顶点：

```math
             A_a\longrightarrow B_a\longrightarrow A_{a+1}
              \qquad(a\bmod 4).
```

$`C,C'`$ 各有八种类型，即每个 $`a`$ 对应的两条路径：

```math
 \begin{aligned}
 P_a &: B_{a-1}\longrightarrow A_a\longrightarrow B_a,\\
 Q_a &: A_a\longrightarrow B_a\longrightarrow A_{a+1}
                  \longrightarrow B_{a+1}\longrightarrow A_{a+2}.
 \end{aligned}
```

只在满足下列要求的格子允许两个答案：

* $`A=A'`$ 且 $`C=C'`$；
* $`A,B`$ 类型指定的两个顶点构成路径 $`C`$ 上的一条边。

其他格固定报第二标号。这里的相等只限定**哪些格子可以报第一标号**，不限定轴的取样。

写 $`\epsilon_a=(-1)^a`$。对路径 $`P_a,Q_a`$，在首边放 $`-\epsilon_a`$，末边放 $`+\epsilon_a`$，其余边放 0，得到允许位置上的数组 $`h`$。断言

```math
                              h\in H_A+H_B .                       \tag{11}
```

在每条路径的每个内部顶点，作一笔入边 $`-\epsilon_a`$、出边 $`+\epsilon_a`$ 的转移。沿路径相加就是 $`h`$。把在 $`A`$ 类内部顶点做的转移合在一起：每笔都保持固定 $`A,C`$（也即 $`A,C'`$）及固定 $`A,A'`$ 的和。固定 $`A,B`$ 时也不变，因为在 $`A_a`$ 作为内部顶点的恰为 $`P_a,Q_{a-1}`$，两笔方向相同而系数相反。因此这一组属于 $`H_A`$。在 $`B_a`$ 作为内部顶点的恰为 $`Q_a,Q_{a-1}`$，同理给出 $`H_B`$，证明 (11)。

### 7.2 前两行为什么成立

取代数独立的 $`0<t<1,\ 0<u<1/2`$。两条 $`A`$ 类轴各自取概率 $`(1+\epsilon_a t)/4`$，$`B`$ 均匀，两条 $`C`$ 类轴各自给 $`P_a,Q_a`$ 概率 $`(1-\epsilon_a t)/8`$。在允许变化的格上令 $`W_c(1)=1/2+u h_c`$。每条路径首尾边的 $`A`$ 下标与路径下标同奇偶，故在 $`h\ne0`$ 处有同一个格权

```math
                m=\frac{(1-t^2)^2}{4^3\,8^2}.
```

于是 $`g=m h\,du`$，由 (11) 通过第一行。

两条 $`A`$ 类轴上的 $`R_i`$ 相同，并且属于 $`K_{AA'}`$：固定 $`A=A'`$ 后，$`h`$ 的和为零，而乘上的 $`da_A/a_A`$ 只依赖这一层。两条 $`C`$ 类轴也相同且属于 $`K_{CC'}`$，因为每条路径首尾抵消。$`B`$ 轴读数为零。只需 $`AA'`$ 和 $`CC'`$ 两条同号边就给出了全部对称读数，第二行成立。

### 7.3 一个只测旋向的线性泛函

在每条路径上给顶点从 0 开始依次编号。对每个允许变化的格，取其所选边的 $`A`$ 端编号作 $`\lambda_A=\lambda_{A'}`$，$`B`$ 端编号作 $`\lambda_B`$，并设 $`\lambda_C=\lambda_{C'}=0`$。这些系数只作用于第一标号。它们定义的泛函

```math
                       v\longmapsto\sum_i\langle\lambda_i,v_i\rangle
```

消掉 $`S_-`$。因为 $`\lambda_A-\lambda_B`$ 只是该边在八边形上的方向符号，只看 $`A,B`$ 即知；一个顶点和路径也唯一确定其编号，故任意 $`\lambda_i-\lambda_j`$ 都只看相应的两个粗类型。

在 (1) 末行将校正项放在 $`C'`$ 上，它对这个泛函没有贡献。取 $`\partial=\partial_t,\partial'=\partial_u`$，只有两条 $`A`$ 类轴可能给出非零配对。每条贡献有反对称化的因子 $`1/2`$，合起来正好抵消这项系数。短路径两端边的 $`A`$ 顶点相同，贡献为零；长路径上两个 $`A`$ 端的编号分别为 0 和 4，其下标同奇偶。故泛函读数为

```math
                 4m\sum_{a\bmod 4}\frac{\epsilon_a^2}{1+\epsilon_a t}>0.
```

第三行失败。任意更多轴时，可加若干独立均匀的 $`B`$ 类轴，要求它们只在允许变化的格上与 $`B`$ 相同，取相同的 $`\lambda_B`$。上述转移在新分层上仍配平，公共格权只多乘固定正数。故这个反对称障碍在所有 $`r\ge5`$ 上都真实存在。
