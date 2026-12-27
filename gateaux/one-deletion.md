# 只少测一个位置：把最坏漏差化为有限组至多三次方程

[加托研究入口](README.md) · [数学考古首页](../README.md) · [第八轮结论](seven-signs.md)

[上一轮最坏漏差](worst-gap.md) · [有理复算](verify_deletion.py) · [证书输出](verify_deletion.txt)

固定 $`n=m+1`$ 个相互不同的位置，假定其 Gram 矩阵严格正定。比较“全部位置一起检验”与“至多 $`m`$ 个位置一起检验”：不再限制目标值必须来自某个预设向量的换位，也不预定最优证据的系数。下文给出该**固定配置**上最坏漏差的精确公式和有限枚举法。借连续帽子延拓，它也能给出整段问题的下界；有限配置的上界则不能反过来套给整段。

## 1　结果

记 $`v_i`$ 为位置响应，$`G_{ij}=\langle v_i,v_j\rangle`$。设范数预算为 1（预算 $`R`$ 时将漏差乘 $`R`$）。对数据 $`h\in\mathbb R^n`$，设

```math
D_J(h)=\min_{\|f\|\le1}\max_{i\in J}|h_i-\langle f,v_i\rangle|,
\qquad
B(G)=\sup_h\left(D_{\{1,\ldots,n\}}(h)-\max_{1\le i\le n}D_{\{1,\ldots,n\}\setminus\{i\}}(h)\right).
```

取任意符号 $`s_i=\pm1`$，设

```math
H=\operatorname{diag}(s)G\operatorname{diag}(s),\quad
Q=H^{-1},\quad d_i=\sqrt{Q_{ii}},\quad C=\mathbf1^\top Q\mathbf1 .
```

当向量 $`\lambda`$ 满足各分量 $`\lambda_i\ge d_i`$ 时，置

```math
L=\mathbf1^\top\lambda,\qquad b=\lambda^\top H\lambda-1.
```

**单删公式。**

```math
\boxed{\displaystyle
B(G)=\max_s\max_{\lambda_i\ge d_i}
 \frac1{\sqrt b\,\big(L+\sqrt{L^2-C}\big)}.}
\tag{1}
```

这里 $`d_i`$ 不随符号改变；$`n\ge2`$ 时恒有 $`b>0,\ L^2>C`$。最大值可以取得。第 3 节说明：符号与紧约束下标固定后，最多只需解一条三次方程，不必遍历整个正交象限。

**数值结果。** 取加托固定 Hilbert 模型 $`I=[1,2]`$、$`d=R=1`$，响应 Gram 为

```math
G_{ij}=\sum_{a,b\ge1}\frac{4}{[4+(ax_i-bx_j)^2]a!b!}.
```

为了避免带宽和对角元下标混淆，下文 $`d_i`$ 始终指 $`\sqrt{Q_{ii}}`$。对下列有理节点，证书给出：

| 可测点数 $`m`$ | 中心位置（下列整数除以 $`10^6`$） | 固定配置 $`B(G)`$ 所在区间 |
|---:|---|---|
| 7 | 1000000, 1091000, 1255134, 1408469, 1573821, 1746967, 1913422, 2000000 | $`[0.000794618110,\ 0.000829770556]`$ |
| 8 | 1000000, 1083252, 1216981, 1351035, 1492459, 1638382, 1789147, 1930231, 2000000 | $`[0.000339180397,\ 0.000349944221]`$ |

控制整段任取位置后的结论是 $`\Delta_7\ge0.000794618110`$、$`\Delta_8\ge0.000339180397`$。它们都比[初次选点的下界](verify_sample_count.txt)大；均未达到 $`0.001`$。表中两个上界针对该组位置所有符号与所有数据，不表示其余配置也有同样上界。

## 2　证明单删公式

令 $`u_i=s_i v_i`$、$`Uq=\sum_i q_i u_i`$。考虑实向量 $`\beta`$ 满足

```math
\beta^\top z\le\sqrt{z^\top H z}=\|Uz\|
\quad\text{对每个 }z\ge0\text{ 且至少有一个分量为零}.
\tag{2}
```

记概率单纯形为 $`\mathcal P`$。先证

```math
B(G)=\sup_{s,\beta\ \text{满足 (2)},\,p\in\mathcal P}
  [\beta^\top p-\|Up\|].
\tag{3}
```

若某组数据有严格正的漏差，令 $`\tau`$ 是其最难删点问题的最佳误差。取全点问题的最优带符号见证 $`s_i p_i`$，$`p\in\mathcal P`$，这是[有限距离对偶](nine-radius.md)给出的。对任一删点的非负组合，取其拟合向量并应用柯西–施瓦茨不等式，得到 $`\beta_i=s_i h_i-\tau`$ 满足 (2)。则满点漏差正是 (3) 中该项。

反过来，由 (2)，任删一个位置后有某个 $`\|f\|\le1`$，使剩余各点均满足 $`\langle f,u_i\rangle\ge\beta_i`$；否则将剩余位置的紧凸取值像与 $`\beta_J+\mathbb R_+^J`$ 分离，即得违反 (2) 的非负方向。给定 $`\beta`$ 后取 $`\tau`$ 足够大，令 $`h_i=s_i(\tau+\beta_i)`$。这些拟合向量给删点误差不超过 $`\tau`$，而 $`sp`$ 给出满点误差下界 $`\tau+\beta^\top p-\|Up\|`$。这说明 (3)。若要延拓到连续区间，令 $`M=\sup_x\|v_x\|`$，取 $`\tau>M+\max_i|\beta_i|`$；按[最坏漏差第 2 节](worst-gap.md)的互不相交帽子，把各 $`h_i`$ 从中心向 0 衰减。任意选 $`m`$ 个新位置最多碰到 $`m`$ 顶帽子，故同一组中心拟合仍然有效。这一步使 (3) 的每个下界适用于整段。

### 2.1　为何可以去掉边界检验中的非负限制

只考虑 (3) 中值严格为正的情形。开凸锥

```math
\mathcal V=\{z:\beta^\top z>\sqrt{z^\top H z}\}
```

包含一个全正点 $`p`$，因为边界已经由 (2) 排除。它必完全落在全正象限内：若有另一点不全正，连接到 $`p`$ 的线段上便出现仍在 $`\mathcal V`$ 中的非负边界点。于是 **只要一个坐标为零**，不论其余坐标的符号如何，均有 $`\beta^\top z\le\|Uz\|`$。

令 $`c=Q\beta`$，$`E=\beta^\top Q\beta`$。由正漏差必有 $`E>1`$，且 $`c\in\mathcal V`$，故 $`c_i>0`$。用 $`H`$ 作内积得 $`\beta^\top z=\langle c,z\rangle_H`$。将 $`c`$ 正交投影到 $`z_i=0`$ 的超平面，其平方范数为 $`E-c_i^2/Q_{ii}`$（法向量为 $`Qe_i`$）。所以

```math
E-c_i^2/Q_{ii}\le1,\qquad
\lambda=c/\sqrt{E-1},\qquad
\lambda_i\ge d_i .
```

此时 $`b=1/(E-1)`$，$`\beta=H\lambda/\sqrt b`$。

反向给任意 $`\lambda_i\ge d_i`$。柯西–施瓦茨给 $`\lambda^\top H\lambda\ge\lambda_i^2/Q_{ii}\ge1`$；等号要求 $`\lambda`$ 同时平行于所有 $`Qe_i`$，因 $`Q`$ 可逆且 $`n\ge2`$ 而不可能。故 $`b>0`$。相同的投影公式给出 $`\beta=H\lambda/\sqrt b`$ 满足 (2)，且 $`c=Q\beta`$ 自身给出严格为正的漏差方向。

### 2.2　最大化 $`p`$

$`Q`$ 正定，故 $`\sqrt C=\|\sum_i e_i\|_Q<\sum_i\|e_i\|_Q=\sum_i d_i\le L`$。设

```math
t=\frac1{L+\sqrt{L^2-C}},\qquad \delta=t/\sqrt b .
```

由 $`Ct^2-2Lt+1=0`$ 得

```math
(\beta-\delta\mathbf1)^\top Q(\beta-\delta\mathbf1)=1 .
```

因此对所有概率向量 $`p`$，有 $`\beta^\top p-\|Up\|\le\delta`$。此界取到：因为 $`t\sqrt C<1`$ 且 $`|(Q\mathbf1)_i|\le d_i\sqrt C`$，向量

```math
p=\frac{\lambda-tQ\mathbf1}{L-tC}
```

各分量均正，和为 1，而且正比于 $`Q(\beta-\delta\mathbf1)`$。代回即为等号。最后，$`\|\lambda\|\to\infty`$ 时 (1) 的目标趋于零，故能取到最大值。这就证明了 (1)。

## 3　有限枚举：每个面至多一条三次式

固定 $`s`$，等价于最小化

```math
\sqrt b\,(L+\sqrt{L^2-C}).
```

若所有分量都严格大于下限，等比缩小 $`\lambda`$ 直到碰到边界，可使 $`b`$ 和 $`L`$ 都下降，故最优点至少有一个坐标取下限。枚举非空紧约束集 $`I`$，余下自由坐标记为 $`F`$。当 $`F`$ 为空，直接代入。否则设

```math
\lambda^0_I=d_I,\qquad
\lambda^0_F=-H_{FF}^{-1}H_{FI}d_I,\qquad
w_I=0,\quad w_F=H_{FF}^{-1}\mathbf1_F.
```

定义 $`b_0=(\lambda^0)^\top H\lambda^0-1`$，$`L_0=\mathbf1^\top\lambda^0`$，$`Y=\mathbf1^\top w>0`$。目标取对数，对自由坐标求导为零：

```math
\frac{(H\lambda)_F}{b}+\frac{\mathbf1_F}{\sqrt{L^2-C}}=0 .
```

故 $`\lambda=\lambda^0-\theta w`$，$`\theta=b/\sqrt{L^2-C}>0`$。由 $`(H\lambda^0)_F=0`$，有 $`b=b_0+Y\theta^2`$、$`L=L_0-Y\theta`$。将正的 $`\theta`$ 关系式平方，四次项消去，得到

```math
\boxed{2YL_0\theta^3+(2Y b_0+C-L_0^2)\theta^2+b_0^2=0.}
\tag{4}
```

若 $`L_0\le0`$，无可行正根；否则首项系数严格为正。只保留正根、自由坐标满足下限、原未平方关系成立的候选。各候选全是可行点，全部面与符号（可固定第一个符号为正）取最大便给出 (1) 的值。方程的系数可依赖真实 Gram 元素，称“有限”指精确实数模型中的公式，不是对任意不可计算实数的判定算法。

## 4　一个不必枚举符号的上界

令 $`Q_0=G^{-1}`$。设

```math
\rho=\min_{i\ne j}\frac{|(Q_0)_{ij}|}{d_i d_j},\quad
L_*=\sum_i d_i,\qquad C_*=\sum_{i,j}|(Q_0)_{ij}|.
```

由于正定性，$`0\le\rho<1`$，$`C_*<L_*^2`$。对任何符号，取达到 $`\rho`$ 的一对 $`i,j`$，则 $`Q_{ij}\le\rho d_i d_j`$。由

```math
2\le\lambda_i/d_i+\lambda_j/d_j
\le\sqrt{\lambda^\top H\lambda}\,
 \sqrt{(e_i/d_i+e_j/d_j)^\top Q(e_i/d_i+e_j/d_j)}
\le\sqrt{(1+b)(2+2\rho)}
```

得 $`b\ge(1-\rho)/(1+\rho)`$。又 $`L\ge L_*`$、$`C\le C_*`$，代入 (1) 有

```math
\boxed{B(G)\le
\frac{\sqrt{(1+\rho)/(1-\rho)}}
 {L_*+\sqrt{L_*^2-C_*}}.}\tag{5}
```

这是对**该组固定节点**所有数据和所有符号的上界。要控制整段，不仅要控制节点任意移动时的 (5)，还要控制超过 $`m+1`$ 个中心的配置。

## 5　有理证书如何复算

[程序](verify_deletion.py)不依赖找到候选时的浮点运算，不需要求出 (4) 的全部根。用 $`a,b\le40`$、逐项向下取整至 $`10^{-52}`$ 的整数倍，求 Gram 的有理逐项下界 $`L_g`$，逐项误差至多

```math
\eta=40^2\,10^{-52}+4\frac{42}{41\cdot41!}.
```

因 $`\|x\|_1^2\le n\|x\|_2^2`$，有

```math
Q_-=(L_g+n\eta I_n)^{-1}\preceq Q_0\preceq
Q_+=(L_g-n\eta I_n)^{-1}.
```

相应有理矩阵的正定性由正主元消元核对。

1. **下界。** 取交替正负符号与[输出](verify_deletion.txt)给出的有理 $`\lambda`$（分母 $`10^8`$）。逐一确认 $`\lambda_i^2\ge(Q_+)_{ii}`$。以 $`s^\top Q_-s`$ 代替 $`C`$，以 $`(s\odot\lambda)^\top L_g(s\odot\lambda)+\eta L^2-1`$ 代替 $`b`$，(1) 的分母只会增大。平方根也向上取整。
2. **上界。** 因 $`Q_0-Q_-\succeq0`$，其每个元素模不超过其最大对角元，进而不超过 $`Q_+-Q_-`$ 的最大对角元。这样得到 $`|(Q_0)_{ij}|`$ 的逐项上界。用 $`\sqrt{(Q_-)_{ii}}`$ 向下取整给出 $`d_i`$ 下界，再按 (5) 的单调性取上界。
3. **连续延拓。** 可以取 $`\tau`$ 依第 2 节选择，以 $`\min(\text{最小点距}/3,1/1024)`$ 为三角帽半径，并增大 $`\tau`$ 使 $`\mathrm{Lip}(v)b_{\rm hat}\le\tau-M`$。本模型 $`\mathrm{Lip}(v)\le e/\sqrt2<2`$。因此不局限于从表中删掉一个位置，整段上任意选 $`m`$ 个点都过不了该漏差下界。

在本目录下运行（Python 3.10 或更新版本的标准库，保留 [verify_correlation.py](verify_correlation.py)）：

~~~sh
python -I -B verify_deletion.py
~~~

**与整段上界的关系。** 单删下界本身没有推过 $`0.001`$。式 (1) 至 (5) 的适用条件是固定的 $`m+1`$ 个中心，不能未经论证把所有更大总体缩减为少一个点的情况。同轮的[另一份证明](eight-bound.md)已用分组与联合逼近证明八点足够；七点仍未决。
