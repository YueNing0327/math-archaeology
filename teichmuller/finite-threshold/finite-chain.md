# 固定长度的单环：任何形状都不会比矩形台阶更早失效

**结论。** 在下面这个费用模板中，固定维数、固定幂指数、固定系数后，单位盒对所有有限周长集最优，当且仅当指定顶面上的矩形台阶不能严格省钱。这里的必要充分条件是一个单变量不等式。特别地，四维的单环已经没有靠别的面或复杂切集提前失败的可能。

这比[任意切集的顶面检验](../high-limit/arbitrary-chain.md)多控制了**固定长度时的其他面**。第 6–11 节再放开单环限制，证明每一条边都能用二元幂根，允许连续非线性边和多个环。仍然没有把这个模板的结论扩大到任意矩阵；在一般矩阵中，多项坐标可能同时进入同一个幂根。

## 1. 模型和定理

取 $`n=m+1,\ m\ge2`$。在正象限的坐标写成 $`z,x_1,\ldots,x_m`$，其余象限分别取绝对值。各方向费用为

```math
v_z(z,x_1)=(z^p+\lambda x_1^p)^{1/p},\qquad
v_j=2e x_{j+1}\ (1\le j<m),\qquad v_m=2e z ,
```

其中 $`1\lt p\lt\infty,\ \lambda\gt0`$。记

```math
f(u)=\int_0^1 v_z(1,ut)\,dt,\qquad M=f(1),\quad e=f'(1)>0,\quad C=M+me .
```

这里 $`e`$ 是边际流量。$`C`$ 为单位盒的单位体积费用，也是所有盒的最低单位费用，见[长环构造第 1 节](../norm-frontier/long-cycle.md)。定义

```math
D(x)=\partial_z v_z(1,x),\qquad
\phi(x)=\frac{M-e-D(x)}{e},\qquad
A(y)=-\int_0^y\phi(x)\,dx.
```

$`\phi`$ 单调递增，$`\int_0^1D=M-e`$，故 $`A`$ 凹且两端为零。由[单条切片引理](../norm-frontier/power-range.md)，$`0\le A(y)\le y`$。置

```math
B_m(\alpha)=
\begin{cases}
m(4/\alpha)^{1/m}-(m+1),&\alpha\le2^{2-m},\\
(m-1)\big[(2/\alpha)^{1/(m-1)}-1\big],&\alpha\ge2^{2-m}.
\end{cases}
```

**有限链定理。** 对全部正有限体积、有限周长集 $`E`$，

```math
\sum_i\int v_i\,d|D_i\mathbf1_E|\ge C|E|
\quad\Longleftrightarrow\quad
A(1-\alpha)\le\alpha B_m(\alpha)\quad(0<\alpha\le1).
\qquad (1)
```

左侧的量词是对全部 $`E`$ 同时成立。给定 $`m`$，再让 $`\lambda`$ 任取正数，模板的共同门槛恰为 [矩形临界指数 $`R_{m+1}`$](../high-limit/rect-limit.md)。这是因为 $`A(1-\alpha)/\alpha\le h_p(\alpha)`$，且当 $`\lambda\downarrow0`$ 时对每个固定 $`\alpha`$ 趋于 $`h_p(\alpha)`$。

**证明安排。** 在 $`z=1`$ 面，任意网格并切集的检验等价于 (1) 的右侧，且一旦失效就有矩形条带反例；详见[顶面证明 §§1–4](../high-limit/arbitrary-chain.md)。因此这里只需在 (1) 的右侧成立时，验证全部 $`x_h=1`$ 面的任意网格并。然后由网格超水平集积分、正象限分部积分、按最大坐标分锥与 BV 卷积逼近，得到全空间结论；这几步的维数无关版本见[面片判据](../high-limit/cut-prices.md)。下文不使用“三维面上矩形自动控制任意网格并”这样的低维特例。

## 2. 记住尾链还剩几步

从 $`0\lt l\le1`$ 出发，经过 $`d-1`$ 个不超过 1 的正中间长度到 2，所有相邻长度比之和的最小值为

```math
g_d(l)=
\begin{cases}
d(2/l)^{1/d},&l\le 2^{1-d},\\
2+(d-1)l^{-1/(d-1)},&l\ge 2^{1-d},\ d>1 .
\end{cases}
```

等比插值可行时直接用算术几何平均，否则固定最后一个中间长度再优化，它取 1。特别地 $`g_1(l)=2/l`$。由公式，$`-l g_d'(l)\ge1`$，故 $`g_d(lq)\ge g_d(l)-\log q`$（$`0\lt q\le1`$）。函数 $`q\mapsto q[k+1-g_{k-1}(lq)]`$ 在 $`(0,1]`$ 凸：在每一段它是线性项减正系数乘以幂次介于 0 和 1 的函数，接缝处一阶导数匹配。把它在 0 处置为 0 仍凸，$`k=2`$ 时允许端点向上跳。

对整数 $`k\ge2`$ 和任意 $`v\gt0`$ 定义

```math
\mathscr D_k(v)=\inf_{0<L,R\le1}
\left\{\frac{L}{Rv}+g_{k-1}(L)+\log R-(k+1)\right\}.
\qquad (2)
```

这个定义允许用不同长度 $`R`$ 归一底行。它有三个重要性质：

1. 对任意 $`\sigma\gt0`$，$`x\mapsto x\mathscr D_k(x/\sigma)`$ 在 $`x\gt0`$ 上凹，因为它是仿射函数的下确界。
2. $`\mathscr D_k(v)\ge-\log v`$。这是用 $`g_{k-1}(L)\ge k-\log L`$ 和 $`u-1\ge\log u`$，取 $`u=L/(Rv)`$。当 $`v\ge1`$ 时取 $`L=1,R=1/v`$ 即得等号。
3. 若 $`v\le1`$，(2) 取 $`R=1`$ 即可：当 $`l=L/R\le1`$ 时 $`g_{k-1}(L)+\log R\ge g_{k-1}(l)`$；当 $`l\gt1`$ 时，$`l/v-\log l`$ 在该段不减，故不优于 $`L=R=1`$。因而 $`\mathscr D_k(v)=g_k(v)-(k+1)`$。特别地，$`\mathscr D_m(t/2)=B_m(t)`$。

**两步余量。** 若 $`0\lt t\le1`$、$`1\le\sigma\le2`$、$`m\ge k+2`$，则

```math
\mathscr D_m(t/2)-\mathscr D_k(t/\sigma)
\le 2\left(\sqrt{2/\sigma}-1\right).
\qquad (3)
```

为看出这两个缺失的步骤如何支付差价，令 $`\psi(q)=1-q+q\log q`$，$`\rho(q)=0`$（$`q\le2`$）或 $`2\psi(q/2)`$（$`q\gt2`$）。对 $`v\le1`$ 有

```math
\mathscr D_k(v)=\sup_{q\ge1}
\{q\log(1/v)-(k-1)\psi(q)-\rho(q)\}.
```

对前 $`k-1`$ 个比值的对数 $`s`$ 用 $`\exp s\ge1+qs-\psi(q)`$。最后一项写成 $`2\exp s`$，这里 $`s\ge0`$，所以 $`2\exp s\ge2+qs-\rho(q)`$。所有这些 $`s`$ 之和为 $`\log(1/v)`$。取 $`q^{k-1}\max(1,q/2)=1/v`$，前面各比为 $`q`$，末步为 $`2\max(1,q/2)`$，可行且同时取等。两式相减至多是相同 $`q`$ 下差值的上确界，故至多

```math
\sup_{q\ge1}\{q\log(2/\sigma)-2\psi(q)\}
=2(\sqrt{2/\sigma}-1).
```

## 3. 其余面上的归约，及四维为何特别简单

固定 $`x_h=1`$，令 $`S`$ 为这个面上的任意网格并，$`\ell_i`$ 为各自由坐标方向的截长。$`T_z`$ 是 $`z`$ 方向全部正端点的实际费用，$`P_j`$ 是 $`x_j`$ 方向正端点费用除以 $`e`$。端点计数从零开始时零点不收，其余每个分量的两个正端点都收。因为 $`\partial_{x_h}v_h=0`$，所需的面不等式是

```math
T_z+e\sum_{j\ne h}P_j\ge(M+me)|S|.
\qquad (4)
```

若一条线性边 $`x_j\to x_{j+1}`$ 的终点自由，则 $`P_j\ge\int_S\ell_{j+1}/\ell_j`$。固定其他坐标，投影到终点轴的长度为 $`L`$，端点至少支付该投影上 $`2x_{j+1}`$ 的积分，即至少 $`L^2`$；又 $`\ell_{j+1}\le L`$，而 $`1/\ell_j`$ 在这个平面截片上的积分为 $`L`$。终点固定为 1 时则有 $`P_j\ge\int_S 2/\ell_j`$。以下约定 $`x_{m+1}=z`$。用比值下界和 $`u\ge1+\log u`$ 得

```math
\sum_{j=h+1}^m P_j\ge (m-h)|S|+\int_S\log\ell_z .
\qquad (5)
```

当尾段为空时，右侧非正，仍成立。

**$`h=1`$。** $`v_z(1,1)=M+e`$，$`D(1)\le M-e`$。对 $`l=\ell_z\le1`$ 在 1 处取凸切线得
$`v_z(l,1)\ge(M+e)l+2e(1-l)\ge(M+e)l-el\log l`$。每条非空线的最远端点足付此价，结合 (5) 即得 (4)。

**$`h=m`$。** 直接用 $`v_z(l,x_1)\ge l v_z(1,x_1)`$，再将 $`x_1`$ 截线压到底部估计该项，得到
```math
T_z\ge\int_S v_z(1,x_1)\ge\int_S f(\ell_1)
\ge M|S|+e\int_S\log\ell_1.
```
最后一步用 $`f`$ 在 1 的凸切线。另一方面，所有线性边的费用和至少 $`\int_S g_{m-1}(\ell_1)\ge\int_S(m-\log\ell_1)`$。两者相加即得。

**$`h\ge2`$ 的切线。** 固定除 $`z,x=x_1`$ 以外的全部坐标，$`z`$ 截长为 $`l(x)`$，正截长底集为 $`T`$，$`R=|T|`$。在非空截片取 $`u=|T\cap[0,x]|/R`$。于是 $`x\ge Ru`$，而 $`u`$ 在 $`T`$ 上均匀。将 $`v_z(l,Ru)-Ml+el\log l`$ 在 $`l=R`$ 处取凸切线，
```math
v_z(l,Ru)-Ml+el\log l
\ge R[v_z(1,u)-D(u)-e]+el[\log R-\phi(u)] .
```
第一项在 $`T`$ 上积分为零，故
```math
T_z-M|S|+e\int_S\log\ell_z
\ge e\int_S[\log R-\phi(u)].
\qquad (6)
```

**$`h=2`$。** 由 (5)、(6)，只需 $`P_1\ge\int_S[2+\phi(u)-\log R]`$。每根非空 $`x_1`$ 截线的长度写为 $`\alpha R`$。其在压缩坐标 $`u`$ 中占长度 $`\alpha`$，是因为该行包含在 $`T`$ 内。用 $`\phi`$ 递增、$`A(1-\alpha)\le1-\alpha`$，该线需付至多
```math
\alpha R(2-\log R)+R(1-\alpha)=R+\alpha R(1-\log R)\le2.
```
而该线有一个正端点已足付 2。至此，若 $`m=3`$（四维），其他面已全部证明，甚至没有用 (1) 的右侧。

## 4. 中间面：只需比较一对截线

现在 $`3\le h\le m-1`$，记 $`k=h-1`$，于是 $`2\le k\le m-2`$。保留从 $`x_2`$ 到 $`x_h`$ 的全部 $`k-1`$ 个比，而不将它们粗化成对数：
```math
\sum_{j=2}^{h-1}P_j\ge\int_S g_{k-1}(\ell_2).
```
由 (5)、(6)，只需
```math
P_1\ge \int_S[k+1-g_{k-1}(\ell_2)+\phi(u)-\log R].
\qquad (7)
```

固定其余变量，看 $`(x=x_1,y'=x_2)`$ 截片，$`y'`$ 方向的正行投影长记为 $`L`$。底起单区间行占 $`a=1-b`$，其他非空行占 $`b`$。由投影及后者的首个额外正端点，首边至少支付 $`L^2+(bL)^2`$。$`q(x)=\ell_2(x)/L`$ 是各行指示函数的平均。对第 2 节的凸函数 $`q[k+1-g_{k-1}(Lq)]`$ 用 Jensen：从两类中各按条件均匀概率选一行，对按 $`a,b`$ 加权的这一对作估计即可，(7) 中其余线性项照常平均。每根行有自己的 $`R`$。

底行 $`[0,r_0]`$ 上 $`\phi(u)-\log R`$ 的积分不超过 $`-r_0\log r_0`$，因为 $`u=x/R`$ 且 $`A\ge0`$。另一行用其对应的 $`R`$，按 $`u`$ 压缩；将两行长度均除以该 $`R`$，得到 $`[0,r]`$ 和 $`D_0\subset[0,1]`$。这种左移只增加交叠，故由凸性只增大 Jensen 的右侧。记
```math
t=|D_0|,\quad o=|[0,r]\cap D_0|,\quad
y=r-o,\quad \delta=t-o,\quad s=ar+bt,\quad \sigma=1+b^2.
```

用 $`g_{k-1}(Lq)\ge g_{k-1}(L)-\log q`$。把 (7) 右减左除以 $`LR`$，这对行相应的上界为
```math
s[k+1-g_{k-1}(L)-\log R]-(L/R)\sigma
-ar\log r+b\int_{D_0}\phi+y a\log a+\delta b\log b.
```
按 (2) 及 $`s\mathscr D_k(s/\sigma)`$ 的凹性，上式不超过
```math
-a r\mathscr D_k(r/\sigma)-bt\mathscr D_k(t/\sigma)
-ar\log r+b\int_{D_0}\phi+y a\log a+\delta b\log b .
```
令 $`L_0=\log\sigma,\ A_0=-\log a,\ B_0=-\log b`$。故只需证明
```math
-a r L_0-a y A_0-b\delta B_0
+b\left[\int_{D_0}\phi-t\mathscr D_k(t/\sigma)\right]\le0.
\qquad (8)
```

若只有底行，$`a=1,b=0`$，由 $`\mathscr D_k(r)\ge-\log r`$ 直接得证；若只有另一类行，$`b=1`$，由 $`\int_{D_0}\phi\le A(1-t)\le t\mathscr D_m(t/2)`$ 及 (3) 的 $`\sigma=2`$ 即得。以下假定 $`0\lt b\lt1`$。若 $`r\gt1`$，$`o=t`$，把 $`r`$ 减到 1 不改变方括号，只会增加 (8) 的左端。

## 5. 同时插值角度损失与有限链费用

现在 $`0\lt r\le1`$。把 $`D_0`$ 在 $`[0,r]`$、$`[r,1]`$ 各自推到最右端，由递增性
```math
\int_{D_0}\phi\le A(y)-A(r)+A(1-\delta).
```
由于 $`y\le r\le 1-\delta`$，可写
```math
r=(1-\theta)y+\theta(1-\delta),\quad
t=(1-\theta)\delta+\theta(1-y),\quad o=\theta(1-y-\delta)
```
其中 $`0\le\theta\le1`$。退化时 $`1-y-\delta=0`$ 可取 $`\theta=0`$。对 $`A(r)`$ 与 $`t\mathscr D_k(t/\sigma)`$ **用同一组比例作凹插值**，得到
```math
\int_{D_0}\phi-t\mathscr D_k(t/\sigma)
\le(1-\theta)V(\delta)+\theta V(1-y),\qquad
V(x)=A(1-x)-x\mathscr D_k(x/\sigma).
```
端点 $`V(0)=0`$ 按连续延拓理解，因 $`k\ge2`$。写
```math
J=2(\sqrt{2/\sigma}-1),\qquad
K=\min\left(J,\frac{y}{1-y}+\log\frac{1-y}{\sigma}\right).
```
由 (1)、(3)，$`V(x)\le J x`$。另由 $`A(y)\le y`$ 与 $`\mathscr D_k(v)\ge-\log v`$，有 $`V(1-y)\le(1-y)K`$。因 $`K\le J`$，方括号的上界遂为
```math
(1-\theta)\delta J+\theta(1-y)K\le \delta J+oK.
```

剩余只需两个初等比较：
```math
J\le -\log b,\qquad bJ\le -a\log a .
\qquad (9)
```
第一个由 $`-\log b-J`$ 在 $`(0,1)`$ 上递减且在 1 为零得到。导数符号等价于 $`(1+b^2)^3\ge8b^4`$，因 $`(1+q)^3-8q^2=(1-q)(1+4q-q^2)`$。第二个由 $`J\le a(1+b/2)`$ 和 $`-\log a\ge b+b^2/2`$。前一不等式平方整理成
```math
(1+b^2)(6-b-b^2)^2-32
=(1-b)(4-8b+17b^2+7b^3-3b^4-b^5)\ge0 ,
```
括号不低于 $`4(1-b)^2+13b^2`$。

利用 (9)，式 (8) 的左端至多为
```math
-a(y+o)L_0-ay A_0+boK .
```
这是 $`o\in[0,1-y]`$ 的仿射函数，只需查两端。零端显然；另一端需要
```math
b(1-y)K\le aL_0+ay A_0.
```
若 $`y\ge1/2`$，用 $`(1-y)bJ\le a y A_0`$。若 $`y\le1/2`$，则
$`(1-y)K\le y+(1-y)\log((1-y)/\sigma)\le y^2-(1-y)L_0`$。而
```math
b y^2\le [a+b(1-y)]L_0+a y A_0
```
由 $`L_0\ge b^2\log2,\ A_0\ge b,\ a+b(1-y)\ge y,\ b\log2+a\ge1/2`$ 得到。故 (8) 成立，完成证明。

**适用边界。** 这一步使用 $`m-k\ge2`$，来自保留了一条非线性边、至少一条进入它的线性边，以及通向固定坐标的剩余尾链。它并不把两条连续非线性边当成同样的线性比值。对有限 $`\lambda`$ 的本定理无需取极限，也未将半范数模板的正面最优性自动传给任意正系数微扰。

## 6. 加强：把连续的二元非线性边也接起来

**二元行定理。** 在固定维数 $`n\ge3`$，每行可为下列几项的有限非负和。系数已按一个驻定的正边长盒归一化成单位盒：

| 第 $`i`$ 行的项，$`j\ne i`$ | 单位盒价 | 记在 $`i\to j`$ 上的流量 |
|---|---:|---:|
| $`c(x_i^p+\lambda x_j^p)^{1/p}`$，$`p\gt1,\lambda\gt0`$ | $`cM`$ | $`ce`$ |
| $`2d x_j`$ | $`d`$ | $`d`$ |
| $`a x_i`$ | $`a`$ | 无 |

$`M,e,\phi,A`$ 都用第 1 节的公式，各取所属边的参数。若所有指数均不超过 $`R_n`$，则单位盒在全部有限体积、有限周长集上最优。超过 $`R_n`$ 时，长环反例已属此类，因而这是该类的精确普遍门槛。这里不主张每个超临界单独系数表都失效。

具体说，若原盒的半边长为 $`s_i\gt0`$，先将第 $`i`$ 行改写成 $`w_i(s_1x_1,\ldots,s_nx_n)/s_i`$，再读出表中的参数。按对数半边求导，驻定等价于各点总流入等于总流出。任何有限非负平衡流都可拆成简单有向环：沿正流走到重复顶点，抽走环上的最小流量，至少消去一条边，再继续。各项的实际费用与基准费用都可按流量拆分。自身项由一维截线最远端点支付，不必加入环。对一个不遍及所有坐标的环，只需在其坐标空间中证明不等式，再对其余坐标积分；可用紧支光滑非负函数的分部积分版本，再由 BV 卷积逼近。故以下只须考虑每条边流量为 1 的一个简单环，令其长度为 $`m+1\le n`$。当 $`m\ge2`$，门槛递减给出 $`p\le R_n\le R_{m+1}`$。二点环也在下文的末步检验中覆盖，不需定义 $`R_2`$。

当 $`m\ge2`$ 时，指数条件意味着每条非线性边满足
```math
A(1-t)\le t\mathscr D_m(t/2),\qquad
A(y)\le\gamma y,\quad \gamma=1-1/p.
\qquad (10)
```
这是由第 1 节的切片引理及矩形门槛定义得到；二点环只需要第二式。线性边取 $`\phi=A=\gamma=0`$。现任选一个坐标为法向，在该面上按出边顺序写成
```math
0\longrightarrow 1\longrightarrow\cdots\longrightarrow m\longrightarrow 0,
\qquad x_0=1 .
```
法向边向第一个切向坐标要求的费用是每单位面积 $`1+\phi_0(x_1)`$，即法向的单位盒价减法向导数。需由其余各行在本面支付的**端点费减去各自单位盒价乘面积**来覆盖。

## 7. 每根截线传递什么价格？

若从当前坐标到固定端还有 $`k`$ 步，正长度截线 $`I\subset[0,1]`$ 长 $`l`$，使用以下两类价格：

```math
\mathcal P_k(I)=l\mathscr D_k(l),\qquad
\mathcal P_k^\phi(I;T)=l\mathscr D_k(R)+\int_I\phi(|T\cap[0,x]|/R)\,dx .
\qquad (11)
```

$`T`$ 包含 $`I`$，$`R=|T|`$。后一种价格在第一步用 $`T=[0,1]`$ 与法向的 $`\phi_0`$，以后按下文选择投影，均以零截线取零。记 $`\mathscr D_1(v)=2/v-2\ (0\lt v\le1)`$。普通价格也可用 $`T=I,\phi=0`$ 来表示。第 $`i`$ 个切向坐标的**入价**是把传入的 (11) 沿该方向的底集积分。第一步的入价恰为 $`\int_S\phi_0`$。每步将证明

```math
\text{本行端点费}-\text{本行单位盒价}\cdot|S|
+\text{出价}\ \ge\ \text{入价}.
\qquad (12)
```

末步无出价，且另外多付 $`|S|`$。首尾相接，正好覆盖法向要求。

**空档足以覆盖的部分。** 对 $`k\ge2`$ 有
```math
\mathcal P_k^\phi(I;T)-\mathcal P_k(I)
\le \tfrac12(\mathrm{ess\,sup}I-l).
\qquad (13)
```

先把 $`T`$ 截到 $`I`$ 的最远端为止，这使 $`R`$ 不增、压缩后的参数不减，只会抬高入价。置 $`v=l/R`$，用 $`\phi`$ 递增及第 2 节对偶式（$`\mathscr D_k(e^{-s})`$ 在 $`s\ge0`$ 凸、原点取零，故超可加）得
```math
\mathcal P_k^\phi-\mathcal P_k
\le R\,[A(1-v)-v\mathscr D_k(v)].
```
只须证方括号至多 $`(1-v)/2`$。若 $`2v\mathscr D_k(v)\ge1-v`$，用 $`A(1-v)\le1-v`$ 即可。否则令 $`q\ge1`$ 满足 $`q^{k-1}\max(1,q/2)=1/v`$。因 $`m\ge k`$，(10) 给出 $`A(1-v)\le v\mathscr D_k(v/2)`$。由 $`v\mathscr D_k(v)`$ 的凹性及 $`-v\mathscr D_k'(v)=q`$，
```math
\mathscr D_k(v/2)-\mathscr D_k(v)\le q .
```
在当前情形必有 $`q\le\mathscr D_k(v)`$，于是第二种估计也够用。为核对最后这个断言，假设反之 $`q\gt\mathscr D_k(v)`$：

- 若 $`q\ge2`$，因 $`\mathscr D_k(v)=k(q-1)-1`$，只能是 $`k=2,\ 2\le q\lt3`$。此时 $`1/v-1=q^2/2-1\le4q-6=2\mathscr D_k(v)`$，矛盾。
- 若 $`q\le2`$，记 $`d=k-1`$，有 $`d(q-1)=\mathscr D_k(v)\lt q`$。须核对 $`q^d-1\le2d(q-1)`$。$`d=1,2`$ 直接，$`d=3`$ 由 $`q\le3/2`$ 即得；$`d\ge4`$ 时 $`(q^d-1)/(d(q-1))`$ 在 $`1\le q\le d/(d-1)`$ 递增，其最大值不超过 $`\exp(1)-(d-1)/d\lt2`$。这仍与当前情形矛盾。

**末步 $`k=1`$。** 此时 $`\mathscr D_1(l)-\mathscr D_1(R)=2(1/l-1/R)`$，完全覆盖 $`(R-l)/l`$ 的可能增价，故入价不超过 $`2(1-l)`$。非线性边用第 3 节的 $`v_z(l,1)\ge(M+e)l+2e(1-l)`$ 并除以流量 $`e`$，线性边用 $`2-l=l+2(1-l)`$，都额外付得起 $`l`$。

## 8. 当前边的两种支付法

以下 $`k\ge2`$。固定其余坐标，沿当前 $`x`$ 与后继 $`y'`$ 平面记行长 $`l(y')`$、非空行投影长 $`L`$。把 $`y'`$ 按原次序压到底，$`u=|{\rm 投影}\cap[0,y']|/L`$。这个压缩只用来估计实际费用，并保留下一步的原截线。所有正行最远端点至少付 $`v_z(l,Lu)`$。由 $`v_z`$ 在 $`l=L`$ 的凸切线，积分后得到
```math
\frac{\int v_z(l,Lu)\,dy'-M|S|}{e}
\ge L^2-|S|-\int_S\phi_{\mathrm{cur}}(u).
\qquad (14)
```
这里 $`S`$ 及其面积暂指该二维截片。线性边同样成立，左边改为本行最远端点的总价减去面积，右边的 $`\phi_{\mathrm{cur}}`$ 为零。

**小流量：非线性边 $`e\le2`$。** 出价用 $`\mathcal P_{k-1}^{\phi_{\mathrm{cur}}}`$，取 $`T`$ 为非空行的 $`y'`$ 投影。其角度项与 (14) 抵消。又式 (2) 在 $`R=1`$ 处取试值 $`L`$ 给出
```math
L+l[\mathscr D_{k-1}(L)-1]\ge l\mathscr D_k(l).
```
沿所有行积分，已足付普通入价。其余正左端点的坐标之和不小于 $`\mathrm{ess\,sup} I-l`$，且各端点费用不低于自身坐标。除以 $`e`$ 后正好可用 (13) 覆盖额外入价。

**大流量：非线性边 $`e\gt2`$，或线性边。** 出价用普通 $`\mathcal P_{k-1}`$。每条不是底起单区间的行都有一个额外正左端点，支付至少 $`\lambda^{1/p}y'/e\ge2y'`$；线性边同样。若这些行在全部非空行中占比 $`b`$，则额外端点费至少 $`L^2b^2`$。写 $`a=1-b`$，$`q(x)`$ 为列长除以 $`L`$。当前 $`\phi_{\mathrm{cur}}`$ 的振幅小于等于 $`1/2`$，均值零，因此每列上的积分最多是 $`L q(1-q)/2`$（将集合与补集作差求二重积分）。(12) 遂只需
```math
\frac{\text{入价}}L+
\int q(x)\left[1-\mathscr D_{k-1}(Lq(x))+\frac{1-q(x)}2\right]dx
\le L(1+b^2).
\qquad (15)
```
在 $`q=0`$ 处整项按零计。接下来两节分别处理非首步和首步。

## 9. 大流量的非首步：$`2\le k\lt m`$

由 $`-\ell\mathscr D_{k-1}'(\ell)\ge1`$，(15) 被积式不超过
```math
q[1-\mathscr D_{k-1}(L)]+\tfrac12 q\log q .
```
这是凸函数。像第 4 节一样独立抽两行，底行用普通入价上界 $`r_0\mathscr D_k(r_0)`$，另一行的投影长为 $`R`$，压缩到底后以 $`R`$ 为单位。保留 $`r,t,o,y,\delta,s`$ 等记号。将 (15) 的左减右除以 $`R`$，需控制
```math
\begin{aligned}
&ar\mathscr D_k(rR)+bt\mathscr D_k(R)+b\int_{D_0}\phi\\
&\quad+s[1-\mathscr D_{k-1}(L)]-(L/R)(1+b^2)
+\tfrac12[ya\log a+\delta b\log b].
\end{aligned}
```
与第 4 节不同，这次把 $`1+b^2`$ 分成 $`a\cdot1+b(1+b)`$。对 $`v=rR`$ 和 $`v=tR/(1+b)`$ 分别在 (2) 中取同一试值 $`(L,1)`$，再乘以 $`ar`$ 和 $`bt`$，
```math
s[1-\mathscr D_{k-1}(L)]-(L/R)(1+b^2)
\le -ar\mathscr D_k(rR)-bt\mathscr D_k(tR/(1+b)).
```
用对数尺度上的超可加性，$`\mathscr D_k(tR/(1+b))-\mathscr D_k(R)\ge\mathscr D_k(t/(1+b))`$。故只需
```math
-\tfrac12[ya A_0+\delta b B_0]+
b\left[\int_{D_0}\phi-t\mathscr D_k(t/(1+b))\right]\le0.
\qquad (16)
```
无底行时，$`b=1`$，直接用 (10)；无另一行时，$`b=0`$，直接用 (2) 即可。下设 $`0\lt b\lt1`$。如 $`r\gt1`$ 可先降至 1。

复用第 5 节的凹插值，只把 $`\sigma`$ 改成 $`1+b`$。此处只缺一步，即 $`m-k\ge1`$，所以 (3) 的对偶论证给
```math
\mathscr D_m(t/2)-\mathscr D_k(t/(1+b))\le
\sup_{q\ge1}\{q\log(2/(1+b))-\psi(q)\}
=\frac{1-b}{1+b}=:J .
```
于是 (16) 的方括号至多为 $`\delta J+oK`$，其中 $`K=\min(J,y/(1-y)+\log((1-y)/(1+b)))`$。因为 $`J\le B_0/2`$，只须证
```math
b(1-y)K\le a y A_0/2
```
（若 $`K\le0`$ 无需证明）。令 $`t_0=1-y`$。若 $`t_0\le(1+b)/(3+b)`$，则 $`t_0 J\le a y/2`$，用 $`A_0\ge b`$。否则，用 $`\log t_0\le -2(1-t_0)/(1+t_0)`$，得到
```math
t_0 K\le\frac{y^2}{1+t_0}-t_0\log(1+b)\le a y/2.
```
最后一步因 $`y/(1+t_0)\le1/(2+b)`$，$`t_0\ge y(1+b)/2`$，$`\log(1+b)\ge b/(1+b)`$。同一对数不等式在 $`t_0=b`$ 也给出了 $`J\le B_0/2`$。这就证完了 (16)。

## 10. 大流量首步：$`k=m`$

首步的入价来自真正的法向，$`T=[0,1]`$、$`R=1`$，不能无条件假定少了一步。为此保留比上一节更强的估计。因为
```math
\mathscr D_{m-1}(Lq)-\mathscr D_{m-1}\left(\frac{2Lq}{1+q}\right)
\ge\log\frac2{1+q}\ge\frac{1-q}2,
```
式 (15) 的被积式至多为
```math
\Phi(q)=q\left[1-\mathscr D_{m-1}\left(\frac{2Lq}{1+q}\right)\right],
\qquad \Phi(0)=0.
```
由第 2 节公式，$`\Phi`$ 凸，且 $`\Phi''`$ 在每个光滑段上非增、换段时只向下跳。具体地，每段负的非线性部分是 $`-D( B/(2L))^{1/D} q^{1-1/D}(1+q)^{1/D}`$，其中 $`D=m-1`$ 或 $`m-2`$。二阶导数为
```math
(1-1/D)\left(\frac B{2L}\right)^{1/D}
q^{-1-1/D}(1+q)^{1/D-2}.
```
换段时两侧的 $`(B(1+q)/(2Lq))^{1/D}`$ 相同，故系数下降；一阶导数匹配。$`m=2`$ 时，零点可向上跳。

按 Jensen 抽两行，底行长度 $`r`$，另一行分别向 $`[0,r]`$、$`[r,1]`$ 末端移动，得到 $`D_0=[y,r]\cup[1-\delta,1]`$。式 (15) 左侧至多
```math
y\Phi(a)+(r-y)\Phi(1)+\delta\Phi(b)-A(r)+bA(y)+bA(1-\delta).
```
固定 $`y,\delta`$ 对 $`r`$ 凸，取端点 $`r=y`$ 或 $`r=1-\delta`$；后者再对 $`\delta`$ 凸，故只剩不重叠与底行全满两种情况。

**不重叠。** 底行费 $`y\Phi(a)-aA(y)\le2La^2/(1+a)`$，因为 $`1-\mathscr D_{m-1}(u)\le u`$。另一行费 $`\delta\Phi(b)+bA(1-\delta)\le4Lb^2/(1+b)`$，由 (10) 及 (2) 中取试值 $`u=2Lb/(1+b)`$。两者合计不高于 $`L(1+b^2)`$：相较于 $`L(a^2+2b^2)`$，多出的系数为 $`ab[a/(1+a)+2b/(1+b)]\le2ab`$。

**底行全满。** 目标变成
```math
\mathcal F(b)=(1-y)\Phi(1)+y\Phi(1-b)+bA(y)-L(1+b^2)\le0.
```
两个端点成立，来自整条底行和单条离底行。若 $`\Phi(1)\le0`$，则 $`\Phi(1-b)\le0`$，直接用 $`b[(1-y)\Phi(1)+A(y)]\le2bL`$。否则，$`\mathcal F''(b)=y\Phi''(1-b)-2L`$ 非减，$`\mathcal F'`$ 在 $`[0,1)`$ 凸。故除端点外，最大值至多是 $`\mathcal F(0)+\max(0,\mathcal F'(0))`$：若内部是极大点，则其左边的导数至多为两个端点导数的最大值。$`b=1`$ 处即使有跳跃也只向上。

令 $`\chi=-L\mathscr D_{m-1}'(L)\ge1`$。有
```math
\mathcal F(0)=\Phi(1)-L\le0,\qquad
\mathcal F'(0)=A(y)-y(\Phi(1)+\chi/2)
\le y[\gamma-\Phi(1)-\chi/2].
```
只需在 $`0\lt\Phi(1)\lt1/2`$ 时核对 $`\gamma\le L+\chi/2`$。若 $`m=2`$，$`\chi=2/L`$ 直接成立。若 $`m\ge3`$，由 $`\mathscr D_{m-1}(L)\lt1`$ 可知处于 $`\chi\le2`$ 的分段，$`\mathscr D_{m-1}(L)=(m-2)(\chi-1)`$。故
```math
L\ge\left(\frac{m-2}{m-1}\right)^{m-2},\qquad
\chi\ge1+\frac1{2(m-2)}.
```
对 $`m=3,4,5`$，两下界组合至少为 $`27/64+7/12\gt1`$。对 $`m\ge6`$，由 $`h_{15/2}(1/8)\gt15/4\gt B_6(1/8)`$ 得 $`p\lt15/2`$；这两个严格比较分别用 $`(7/8)^{15/2}\le(7/8)^7(15/16)`$ 及 $`16^{1/5}\lt7/4`$ 即可。遂有 $`\gamma\lt13/15\lt1/2+\exp(-1)\lt L+\chi/2`$。若法向是线性边则 $`\gamma=0`$。这完成首步估计。

## 11. 结论的边界

由 (12) 逐步相加，所有中间价格消去，末步的额外面积和第一步的角度项正好覆盖法向的全部需求。故第 6 节的二元行定理成立。推导没有要求每条边都采用同一种传递方式，也没有把某一条实际的多变量幂根直接当成二元正和。对矩阵的完整分类，仍需另外控制那类不能如此分解的行。
