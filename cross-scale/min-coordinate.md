# 三角环的跨尺度证明：每个点只按最小坐标分一次

**目标。** 在正象限任取有界三维网格并 $`S`$，三个坐标按 $`x\to y\to z\to x`$ 排列，$`V=|S|`$。取 $`1\lt p\le P=131/10`$。证明[位置报价](../binary-transfer/rank-chain.md)式 (10) 中内部三角环的无系数形式
```math
\boxed{\qquad \sum_{\mathrm{cyc}}
 [\,\mathcal B_y(D_x)+\mathcal B_y(E_x)-\mathcal T_{xy}\,]\ \ge\ 3V .\qquad}
\qquad (1)
```
这里使用的是原核 $`K`$ 而非折扣核 $`K_*`$。三条边在同一坐标系下联合比较，不假设任何投影有初始前缀。这正是[此前三角环证明](../binary-transfer/triangle.md)中没有由逐层论证完成的部分。

## 1. 定义和记账规则

$`D_x`$ 是非空 $`x`$ 线的底集，$`E_x`$ 是其中不为从零开始单段的底集。这样的线简称坏线，其余非空线简称好线；一切忽略零测差异。写
```math
B(J)=\int_J u\,du+|J|^2/2,\quad
\omega_p(v)=(1-1/p)[1-(1-v)^p],\qquad \gamma=121/131 .
```
$`\mathcal B_y(D_x)`$ 在 $`D_x`$ 中沿 $`y`$ 线取 $`B`$，对 $`z`$ 积分。固定 $`x,z`$，令 $`I`$ 为相应的 $`y`$ 线。则
```math
K^x(I)=\int_{(0,x)\setminus I}\omega_p(|I\cap(u,x)|/x)\,du,\qquad
\mathcal T_{xy}=\int K^x(I)\,dx\,dz .
```
核只读 $`I`$ 在 $`(0,x)`$ 中的部分。好线及空线的角度费为零；任意线都有
```math
K^x(I)\le x \max_{0\le v\le1}(1-v)\omega_P(v)<0.71 x.
\qquad (2)
```
这是将同长部分移到最右端，再用最大值 $`(P-1)(P+1)^{-1-1/P}`$。最后的严格比较可同取 $`131`$ 次幂。

这里有两笔不同的收入。

**主投影。** 对任意有界线集 $`J`$，
```math
B(J)=\int_J [u+|J\cap(u,\infty)|]\,du .
```
因为第二项数的是有序点对的一半。在 $`S`$ 中每个点，把 $`D_x`$ 中对应的 $`y`$ 线记作 $`J`$，令 $`R_y=y+|J\cap(y,\infty)|`$，另两轴循环定义。$`J`$ 包含经过当前点的实际 $`y`$ 线 $`I`$。用 $`l,s,r`$ 分别表示实际 $`x,y,z`$ 线的长度，则
```math
\sum_{\mathrm{cyc}}\mathcal B_y(D_x)=
\int_S \left(\frac{R_y}{l}+\frac{R_z}{s}+\frac{R_x}{r}\right).
```
因 $`R_y\ge s,\ R_z\ge r,\ R_x\ge l`$，括号内逐点至少为 3。先扣掉 3，只分配余量。**将 $`z\lt\min(x,y)`$ 的点交给以 $`x`$ 为尺度、以 $`y`$ 为角度线的计算**，另两方向循环。三块互斥；这里用最小坐标，而不是把同一最大坐标层的三张面强行算平。

**第二堵墙。** 在 $`\mathcal B_z(E_y)`$ 中固定 $`x`$，有一阶矩 $`\int_{E_y(x)} z\,dz`$ 和半平方 $`|E_y(x)|^2/2`$。若 $`z\ge x`$，先用 $`z`$ 支付该行的 $`K^x`$，由 (2) 还留 $`z-0.71x`$。这份剩余用在另一方向的缺口上。若 $`z\lt x`$，$`z`$ 全留给本行。半平方从未在这一步使用。

## 2. 归一化的一张切片

固定 $`x\gt0`$，将全部长度除以 $`x`$，以下写 $`x=1`$。固定 $`x`$ 的收入与角度费均按 $`x^2`$ 缩放后对原 $`x`$ 积分；从别的墙接收的余款也是对两个底坐标作同一换元。定义
```math
D=\{z:I_z\ne\varnothing\},\quad E=\{z:I_z\text{ 是坏线}\},\quad L=|D|,\quad b=|E| .
```
这里 $`I_z=\{y:(1,y,z)\in S\}`$，$`L,b`$ 取**全部**正半轴，不在 1 截断。若 $`b=0`$ 无事可做。若 $`b\ge0.71`$，也不需要主投影的余量：记 $`b_0=|E\cap(0,1)|`$，则
```math
\int_{E\cap(0,1)}z\,dz+b^2/2\ge(b_0^2+b^2)/2\ge0.71 b_0,
```
已由 (2) 足付所有 $`z\lt1`$ 的坏线。余下取 $`0\lt b\le0.71`$。

对 $`z\lt\min(1,y)`$ 的点，令 $`d_I(y)=|(0,y)\setminus I_z|`$。有
```math
R_y\ge s+d_I(y),\qquad R_z\ge L,\qquad R_x\ge\max(1,l).
```
第一式因为 $`y+|I_z\cap(y,\infty)|=s+d_I(y)`$。定义
```math
F_B(q)=\min_{l>0}\left[\frac ql+\frac{\max(1,l)}B\right]
=\begin{cases}q+1/B,&Bq\le1,\\2\sqrt{q/B},&Bq\ge1.\end{cases}
```
主投影余量在该点不低于
```math
(s+d_I(y))/l + L/s + \max(1,l)/r-3 .
\qquad (3)
```
以下对这个式子用两种不同的下界，按 $`y`$ 的范围分开，决不叠用。

### 2.1 好线够得着的部分

令 $`c_0`$ 为所有好 $`y`$ 线长度的本质上确界，无好线取零。对 $`0\lt y\lt\min(c_0,1)`$，对应 $`z`$ 线必非空。先从 (3) 留出 $`1/r-1/L\ge0`$，仍有
```math
L/s+F_L(s)-3\ge Q(s),\qquad
Q(s)=\begin{cases}s+2/\sqrt{s}-3,&0<s\le1,\\0,&s\ge1.\end{cases}
\qquad (4)
```
对 $`s\le1`$，先对 $`L`$ 取下确界再对 $`l`$ 取，即最小化 $`s/l+2\sqrt{\max(1,l)/s}-3`$，最优为 $`l=1`$。$`s\ge1`$ 用算术几何平均即可。

现在考虑这个 $`y`$ 上，哪些 $`z\in E`$ 满足 $`z\lt y`$ 且 $`y\notin I_z`$。若一个也没有，略过。若 $`z`$ 线是好线 $`(0,r)`$，则 $`r\le y`$，其所有占据点都属于 $`z`$ 最小的区域。故留出的总量是 $`1-r/L`$。当 $`L\le1`$ 时它至少为 $`L-r`$（空点均在 $`D`$ 中），当 $`L\ge1`$ 时至少为 $`1-r`$（空点均在 $`(0,1)`$ 中）；两者在各自情形中都足以给每个上述空点按单位长度支付 1。

若 $`z`$ 线是坏线，则在 $`\mathcal B_x(E_z)`$ 中有 $`x=1`$ 这一份。它已先支付 $`K^y`$，但 $`y\lt1`$，所以按第 1 节仍留 $`1-0.71y`$，可分给这些空点，总长度至多 $`b`$。因此无论哪种情形，扣完补助后，每个这样的空点剩余角度费至多
```math
f_b(y)=\left[\gamma-\frac{1-0.71y}{b}\right]_+ .
\qquad (5)
```
好 $`z`$ 线的情形只需付清角度费而不要求真给超过 1 的补助。该函数非减，且
```math
\int_0^1 f_b\le\frac{(\gamma b-0.29)_+^2}{1.42 b}
\le 0.19 b .
\qquad (6)
```
最后一步用 $`b\le0.71`$。此处用的是缺口处的 $`z`$ 线，不是用收费行自己假设的另一份投影。

### 2.2 超出所有好线的部分

在 $`y\gt c_0`$ 的占据点上，每根实际 $`z`$ 线完全落在 $`E`$ 中，因而 $`r\le b\le L`$。只要 $`z\lt\min(1,y)`$，将 (3) 整体放小为
```math
b/s+F_b(s+d_I(y))-3 .
\qquad (7)
```
这里**并未**先留出 $`1/r-1/L`$。这些点与 §2.1 的付款区域在 $`y`$ 上不交。

## 3. 逐根坏线的目标

对 $`z\in E\cap(0,1)`$ 令 $`I=I_z`$，$`s=|I|`$。从 $`K^1(I)`$ 中扣掉 $`z`$、§2.1 的空点补助以及 (4)、(7) 在本行相应占据点上的可用收入，记剩余为 $`R`$。允许负数，我们要证
```math
\boxed{\qquad R+0.70\min(z,b)\le0.85 b .\qquad}
\qquad (8)
```
这正是一个跨线转账而非逐行要求非正。事实上 $`0.85b-0.70\min(z,b)`$ 非负非增，故在长度不超过 $`b`$ 的任意底集上积分不超过
```math
\int_0^b(0.85b-0.70z)dz=b^2/2.
```
此项由第二堵墙尚未动用的半平方支付。

**若 $`c_0\ge1`$**，$`(z,1)`$ 内缺口全用 (5)。在 $`(0,z)`$ 内的角度费至多 $`\gamma z`$。故 (8) 的左边至多 $`0.19 b+(\gamma-0.30)b\lt0.85b`$。以下 $`c_0\lt1`$。

**若 $`s\ge1`$**，写 $`e=|I\cap(1,\infty)|,\ D_0=1-|I\cap(0,1)|`$，则 $`s=1+e-D_0,\ 0\le D_0\le e`$。角度费至多 $`D_0`$。若 $`e=0`$ 直接成立。所有 $`y\gt1`$ 的占据点都在 (7) 内，且 $`s+d_I(y)\ge1+e`$。仅这些点的收入加 $`b/2`$ 已足够，证明如下。令 $`\tau=D_0/e,\ v=e/(1+e)`$，由算术几何平均及 $`F_b(q)\ge2\sqrt{q/b}`$，
```math
\begin{aligned}
b/2+e[b/s+F_b(1+e)-3]
&\ge 3e\left[\left(\frac{1+e}{s}+\frac{1+e}{2e}\right)^{1/3}-1\right]\\
&\ge3e[(1+\sqrt{2\tau})^{1/3}-1]\ge D_0 .
\end{aligned}
```
第二行用 $`(1+e)/s\ge1+\tau v`$ 及 $`\tau v+1/(2v)\ge\sqrt{2\tau}`$；最后用 $`(1+\tau/3)^3-1\le37\tau/27\le\sqrt{2\tau}`$。因 $`-z+0.70\min(z,b)\le0`$，(8) 成立。

## 4. 短行：将位置化成一个凸区间的两端

余下 $`s\le1,\ c=\max(z,c_0)\lt1`$。令
```math
u=|I\cap(0,z)|,\quad m=|I\cap(0,c)|,\quad
v=|I\cap(c,1)|,\quad e=|I\cap(1,\infty)|,\quad
a=v+e,\quad n=m+v=s-e .
```
则 $`s=m+a,\ 0\le a\le s`$，$`d=z-u\ge0`$，且
```math
m+d\le c\le1-v .
```
在 $`(0,z)`$ 内，空点总价至多 $`d\omega_P(s)`$。在 $`(z,c)`$ 内有 $`m-u`$ 的占据点和 $`c-m-d`$ 的空点。扣除 §2.1 的补助和 (4) 后，这段的净索取至多为
```math
\int_{m+d}^{c} f_b(y)\,dy-(m-u)Q(s) .
```
这是把空点上界移到最右端，使用了 $`f_b`$ 非减。

对 $`y\gt c`$ 的占据点用 (7)。令
```math
\lambda=\begin{cases}1,&b\le1/2,\\83/100,&b>1/2,\end{cases}
\qquad G=b/s+1/b-3+s,\qquad
H(a)=\max_{0\le t\le a}[\omega_P(t)-\lambda t].
```
$`s\le1`$ 时 $`F_b(s)=s+1/b`$。在 $`[s,s+1-n]`$ 内，自变量不超过 $`1+e\le2`$，故 $`F_b`$ 的斜率至少为 $`\lambda`$。只把空隙数到 1 为止，(7) 因此至少给出
```math
G+\lambda |(0,\min(y,1))\setminus I| .
```
所有 $`a`$ 个单位的高占据点都经过了前面 $`c-m`$ 长度的空隙。对每个 $`w\in(c,1)\setminus I`$，若它右侧到 1 的占据长为 $`t`$，则它还给 $`t+e`$ 长的占据点各贡献 $`\lambda`$。所以其角度净索取至多 $`\omega_P(t)-\lambda(t+e)\le H(a)-\lambda e`$。由 Fubini 得
```math
\begin{aligned}
R\le {}&d\omega_P(s)-z+\int_{m+d}^c f_b(y)\,dy-(m-u)Q(s)\\
       &+(1-v-c)[H(a)-\lambda e]-a[G+\lambda(c-m)] .
\end{aligned}\qquad (9)
```

将其他参数固定，这个**上界**关于 $`c`$ 凸，只须看两端；不需要端点真的能同时实现为同一组几何数据。取 $`c=1-v`$ 时高缺口项为零，$`G\ge0`$，舍掉所有收入后再用 (6)，同 $`c_0\ge1`$ 的情形。取 $`c=m+d`$ 时低缺口项为零。用
```math
-z+0.70\min(z,b)\le-0.30u-d+0.70\min(d,b),\qquad
0.30u+(m-u)Q(s)\ge mU,
\quad U=\min(0.30,Q(s)).
```
于是 $`R+0.70\min(z,b)`$ 至多为
```math
(1-s+e-d)[H(a)-\lambda e]-aG-(s-a)U
-d[1-\omega_P(s)+\lambda a]+0.70\min(d,b).
\qquad (10)
```
在最大化掉 $`e`$ **之前**，(10) 关于 $`d`$ 是分段仿射的，$`d\gt b`$ 时斜率为 $`-[1-\omega_P(s)+H(a)+\lambda(a-e)]\lt0`$。故用 $`d=0,b`$ 两个值的较大者即足够，即使某一端在几何上不可达。最后对 $`e\ge0`$ 最大化二次式，得到只需证明
```math
\begin{aligned}
(1-s-d)H(a)&+\frac{\lambda}{4}
 \left[s+d+\frac{H(a)}{\lambda}-1\right]_+^2\\
&-aG-(s-a)U-d[0.30-\omega_P(s)+\lambda a]\le0.85 b ,
\quad d\in\{0,b\}.
\end{aligned}\qquad (11)
```
这正是[连续标量证书](high-scalar.md)的两个不等式。

## 5. 合计

(11) 代回得 (8)。固定 $`x`$，在全部 $`z\lt1`$ 的坏行上用半平方积分结算；$`z\ge1`$ 的坏行已由各自一阶矩结清。复原尺度，再对 $`x`$ 积分，对三个方向循环相加。主投影只在相应最小坐标扇区扣过一次，第二堵墙的一阶矩只在自行结算后向另一方向转出剩余。故三项角度费全部由主投影超过 $`3V`$ 的部分及第二堵墙覆盖，得到 (1)。
