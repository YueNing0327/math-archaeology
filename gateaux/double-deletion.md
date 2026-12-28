# 双删精确式：每个可达面只配一个角

[单删固定质量公式](overlap-and-wings.md) · [可达面和遮挡](tangent.md) · [九点压七点的两组捷径与实例](orthogonal_obstruction.md)

先看四个方向，要分成每组最多两个，故每组至少缺两个位置。设 $`e_i`$ 是 $`\mathbb R^4`$ 的标准基，

```math
 u_1=e_1,\quad u_2=e_2-4e_1,\quad u_3=e_3,\quad u_4=e_4,
 \qquad p=(8,1,1,1).
```

合成向量是 $`(4,1,1,1)`$。把第一个位置的 8 份按 $`16/3,4/3,4/3`$ 分给其余三个位置，各组成一对。三组分别是 $`4e_1/3+e_j`$，总长度正好 5。在这个问题里有个奇怪现象：如果暂时忽略质量的正负，可以在缺第 1 项的面上找到违反支撑不等式的组合；但**要走到那儿，第 2 项会先变成负数**。因此不能把所有删一面一律当成同一种面。

本篇给任意 $`n`$ 个线性无关实 Hilbert 向量、任意固定严格正质量的双删公式。外层最多 $`n-1`$ 个角，内层对固定法向集合只需枚举有限个线性系统。对加托九点，外层最多八个角；若只有两个面可达，只需两个角。公式是精确归约，不声称外层是凸优化或只需试几个角。

## 1　先固定一套单位法向

写 $`Uz=\sum_i z_i u_i`$，$`n\ge3`$，$`p>0`$，$`y=Up`$，$`B=\|y\|`$，不要求质量和为 1。把 $`p`$ 分成若干非负向量之和，每份支撑至多 $`n-2`$，各份像的模之和的最低值记为 $`C`$。只在 $`u_i`$ 张成的实空间内工作。

选有限个单位向量 $`N=\{\nu_a\}`$。要求：

- $`\gamma_a=\langle\nu_a,y\rangle>0`$；
- 每一对不同下标 $`i,j`$ 都有某个 $`\nu_a`$ 满足 $`\langle\nu_a,u_k\rangle\le0`$ 对所有 $`k\notin\{i,j\}`$ 成立，称该法向覆盖这对删点。

令

```math
 M_{ab}=1-\langle \nu_a,\nu_b\rangle,\qquad
 D(N)=\max_{w\ge0,\ \gamma^\top w=1}w^\top M w.
```

覆盖性排除所有法向相同，否则因每个位置都可不被删，唯一的向量与所有 $`u_i`$ 内积都非正，与 $`\gamma_a>0`$ 矛盾。所以紧集上的最大值为正。

**固定法向引理。** 在所有满足

```math
 \|c\|\ge1,\qquad
 \langle c,\nu_a\rangle\ge t=\sqrt{\|c\|^2-1}\quad(\text{所有 }a)
 \tag{1}
```

的 $`c`$ 中，$`\langle c,y\rangle`$ 的最大值是

```math
 A(N)=\sqrt{B^2+1/D(N)}\le C.\tag{2}
```

确实，每个合法小组 $`z`$ 有一个覆盖法向 $`\nu_a`$ 给出 $`\langle\nu_a,Uz\rangle\le0`$，故

```math
 \langle c,Uz\rangle\le\langle c-t\nu_a,Uz\rangle\le\|Uz\|
```

因为 $`\|c-t\nu_a\|\le1`$。求和即有上界 $`C`$。

取 $`D=D(N)`$ 的最大化者 $`w`$，令 $`L=\sum_a w_a,\ h=\sum_a w_a\nu_a`$。则 $`D=L^2-\|h\|^2`$，$`\langle h,y\rangle=1`$。沿可行方向 $`e_a/\gamma_a-w`$ 求单侧导数，得

```math
 L-\langle h,\nu_a\rangle=(Mw)_a\le D\gamma_a .
```

记 $`A=\sqrt{B^2+1/D}`$，取 $`c=(y+h/D)/A`$，可得 $`\|c\|^2=1+L^2/(D^2A^2)`$，且 $`\langle c,\nu_a\rangle\ge L/(DA)`$，恰好满足 (1) 并取到 $`\langle c,y\rangle=A`$。反过来任取 (1) 的 $`c`$，有 $`\langle c,h/L\rangle\ge t`$，故以 $`R=I-hh^*/L^2\succ0`$ 有 $`\langle c,Rc\rangle\le1`$。由 $`R^{-1}=I+hh^*/D`$ 和 Cauchy–Schwarz，$`\langle c,y\rangle\le\sqrt{\langle y,R^{-1}y\rangle}=A`$。

**固定法向只需有限线性计算。** 枚举非空支撑 $`S`$，求

```math
 M_{SS}w_S=D\gamma_S,\quad \gamma_S^\top w_S=1,\quad
 M_{S^cS}w_S\le D\gamma_{S^c},\qquad w_S\ge0,\quad D>0 .
```

至少有一次可行，因为最大化者满足这些条件。反过来任一次可行都有 $`w^\top M w=D`$，且上面的上下两界对这套 $`w,D`$ 原样成立，故已是全局最大值。遇到奇异矩阵可直接保留线性等式和不等式作可行性检验。单删时只取对偶基归一后的 $`n`$ 个法向，变换权重立即回到[单删固定质量公式](overlap-and-wings.md)。

## 2　每个中心只配一个角

记 $`b_i`$ 为对偶基，即 $`\langle b_i,u_j\rangle=\delta_{ij}`$。令 $`v_i=b_i/\|b_i\|`$，$`\rho_{ij}=\langle v_i,v_j\rangle=\cos\phi_{ij}`$，$`0<\phi_{ij}<\pi`$。

按下列规则选法向。将下标划成 $`R,E,H`$ 三类（可以有空类），对每个 $`i\in R`$ 选 $`\theta_i\in(0,\pi)`$。记

```math
 n_{ij}(\theta_i)=\cos\theta_i\,v_i+
   \sin\theta_i\frac{v_j-\rho_{ij}v_i}{\sin\phi_{ij}}
 =\frac{\sin(\phi_{ij}-\theta_i)v_i+\sin\theta_i\,v_j}{\sin\phi_{ij}}.
 \tag{3}
```

这是从 $`v_i`$ 朝 $`v_j`$ 走过角度 $`\theta_i`$ 的单位向量。

1. $`E`$ 中每项 $`j`$ 取 $`v_j`$，覆盖所有缺 $`j`$ 的组。
2. $`R`$ 内每对 $`i<j`$ 取 $`n_{ij}(\theta_i)`$，覆盖同时缺 $`i,j`$ 的组。
3. $`H`$ 内每项 $`j`$ 指定一个 $`i\in R`$，要求 $`\theta_i\ge\phi_{ij}`$，取 $`n_{ij}(\theta_i)`$。此时 $`v_i`$ 的系数非正，故**所有缺 $`j`$ 的组**均被覆盖。
4. 只保留 $`\gamma_a>0`$ 全部成立的选法。

这已覆盖所有双删面。$`R`$ 若有 $`n`$ 项，则最大下标的角没有用到；否则本来就至多 $`n-1`$ 个角。计算上可直接用满足 $`x_i^2+y_i^2=1,\ y_i>0`$ 的坐标替换角的余弦和正弦，不需要反三角函数。

**固定质量双删公式。** 上述法向集合中有一个使 $`A(N)=C`$，因此

```math
 \boxed{ C^2=B^2+\frac1{\min_N D(N)}. }\tag{4}
```

可取到的结论来自下面的覆盖构造，不要求参数域闭。

## 3　为什么不会漏掉真正的最优支撑

费用在正质量锥内凸、正齐次，故由[分组对偶](worst-gap.md)在 $`p`$ 处有 $`c`$ 使

```math
 \langle c,y\rangle=C,\qquad
 \langle c,Uz\rangle\le\|Uz\|\quad(z\ge0,\ |\mathrm{supp}z|\le n-2).
```

且 $`C>B`$：同支撑的组可以合并，故最小费用在有限维紧集达到；若等于 $`B`$，三角不等式取等迫使每个非零小组的像都与 $`y`$ 正同向，单射性与 $`p`$ 全正排除了这点。因此 $`t=\sqrt{\|c\|^2-1}>0`$。再注意

```math
 \langle c,\nu\rangle\ge t,\ \|\nu\|=1
 \ \Longrightarrow\ \langle\nu,y\rangle>0,
```

否则用 $`\|c-t\nu\|\le1`$ 得 $`C\le B`$。

看开凸锥 $`V=\{x:\langle c,x\rangle>\|x\|\}`$，它含 $`y`$。第 $`i`$ 面为 $`V_i=V\cap v_i^\perp`$。写 $`a_i=\langle c,v_i\rangle/t`$，$`c_i=c-ta_i v_i`$，则 $`\|c_i\|^2=1+t^2(1-a_i^2)`$。

**空面 $`E`$。** $`V_i`$ 空当且仅当 $`|a_i|\ge1`$。其中 $`a_i\le-1`$ 不可能，因为 $`-v_i`$ 与 $`y`$ 内积负。故对 $`E`$ 所取的 $`v_i`$ 有 $`\langle c,v_i\rangle\ge t`$。

**可达面 $`R`$。** 若 $`V_i`$ 非空且含某个 $`Uz`$，$`z\ge0`$，则整面上第 $`i`$ 项外的所有系数都严格正。否则从这个非负点走到某个破坏正性的点，第一处新零分量就同时给出非负双删组合，矛盾。
因非空面上 $`c_i\in V_i`$，将 $`c_i`$ 在 $`v_i^\perp`$ 内再投到 $`v_j^\perp`$ 时，投影模必须至多为 1，且 $`\langle c_i,v_j\rangle>0`$。于是

```math
 a_j-\rho_{ij}a_i\ge\sin\phi_{ij}\sqrt{1-a_i^2}\qquad(j\ne i).\tag{5}
```

令 $`\cos\theta_i=a_i`$，则

```math
 \frac{\langle c,n_{ij}(\theta_i)\rangle}{t}
 =a_i^2+\sin\theta_i\,\frac{a_j-\rho_{ij}a_i}{\sin\phi_{ij}}\ge1.
```

所以该角对所有 $`j\ne i`$ 同时有效。

**被挡住的面 $`H`$。** 其余每个 $`j`$ 有 $`c_j\in V_j`$，但它不对应非负系数。从 $`y`$ 走向 $`c_j`$，首次有系数变零时尚未到终点；该项 $`i`$ 的面可达，且终点第 $`i`$ 项严格负，即

```math
 i\in R,\qquad a_i<\rho_{ij} a_j .
```

这迫使 $`\theta_i>\phi_{ij}`$。若 $`\rho_{ij}\ge0`$，由 $`a_j<1`$ 得 $`a_i<\rho_{ij}`$。若 $`\rho_{ij}<0`$，把 (5) 乘以负的 $`\rho_{ij}`$，合并上式并化简，得 $`a_i\sin\phi_{ij}<\rho_{ij}\sqrt{1-a_i^2}`$，即 $`\sin(\phi_{ij}-\theta_i)<0`$。两种情形都可对这个 $`j`$ 使用第 3 条规则。

于是最优 $`c`$ 确实满足所构造法向集合的 (1)。由 (2)，$`C=\langle c,y\rangle\le A(N)\le C`$，证毕。

## 4　回到四个方向，手算一遍

开头的例子中，$`b_1=e_1+4e_2`$，其余 $`b_j=e_j`$。取 $`R=\{2,3,4\},H=\{1\}`$，角均为 $`\pi/4`$。三个内部法向是 $`(e_i+e_j)/\sqrt2`$，$`2\le i<j\le4`$；另由中心 2 给出

```math
 n_{21}=(e_2+e_1)/\sqrt2=(b_1-3b_2)/\sqrt2 .
```

后者与 $`u_2`$ 内积为负，直接覆盖所有不取第 1 项的组。给三个内部法向各权 $`1/(3\sqrt2)`$，另一个权取 0。于是

```math
 L=1/\sqrt2,\qquad h=(0,1,1,1)/3,\qquad D=1/6 .
```

在三个内部法向上 $`L-\langle h,\nu_a\rangle=D\gamma_a`$，另一项左侧为 $`2/(3\sqrt2)`$，右侧为 $`5/(6\sqrt2)`$。故 (2) 给 $`C\ge\sqrt{19+6}=5`$，开头的三组恰好取到。这个算例不需要浮点数。

所构造的最优 $`c=(4,3,3,3)/5`$ 在第 1 面上的投影为

```math
 c_1=(-13/85)u_2+(3/5)u_3+(3/5)u_4 .
```

平方模为 $`169/425+18/25>1`$，故 $`c_1\in V_1`$；第 2 项为负。而 $`c`$ 在第 2 面的投影是 $`(4,0,3,3)/5`$，在该面其余三项全正且模大于 1。这就是可达面挡住另一面的具体例子。

以上为本线推演。对任意九点，(4) 并没有消去位置或质量；对若干指定配置，[共享五点的两组捷径](orthogonal_obstruction.md)能直接配出相等的上下证书，因而不用外层角搜索。
