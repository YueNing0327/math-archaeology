# 十维压底补偿：平移斜率，缩小退费误差

沿用[补偿压缩](compensated.md)与[冻结标签](shorter.md)的记号，但同时改两处：前缀内空隙单价取 $`d=.173`$，辅助函数的末端斜率不取零。下文小数均为有理数。令
```math
 c=\log2,\quad \bar c=.6932,\quad M=.431,\quad k=1.58,\quad
 \lambda=3.125,\quad Q(m)=(1-km)/\lambda,\quad K=Q(M)=.1020864 .
```
对长度为 $`l`$ 的非空纵线 $`I`$，取
```math
 \delta(I)=\min_{t\ge0}\{c|I\setminus(0,t)|+d|(0,t)\setminus I|\},
 \qquad L(I)=l e^{-\delta(I)/l},\qquad v=\delta(I)/(2c).
```
横线同价。设 $`\Psi(z)=1+z+A(z)-B(-z)`$，其中 $`A,B`$ 在负半轴为零，一阶连续、有限分段二次可微，$`A`$ 凸，$`0\le A',B'\le M`$，光滑段上 $`0\le B''\le Q(B')`$。

**结论。** 对平面图 $`H`$，把各纵线替换为长度相同的初始区间得到 $`H^\circ`$，纵向标签仍用原来的 $`\log L(I)`$。记 $`V_2=\int v`$；$`\mathcal H^*,\mathcal P,\mathcal P^\circ`$ 见 [lower-small.md §1](lower-small.md)。则
```math
 \boxed{\quad
 \mathcal H_H^*-\mathcal P(H)\ge
 \mathcal H_{H^\circ}^*-\mathcal P^\circ-1.355\,V_2 .
 \quad}\qquad (1)
```
在小相对价预算中允许放宽为 $`1.38\,V_2`$，对 $`J`$ 的附加项只需 $`1.38h`$：只有与第一层作差的 $`h`$ 份调用 (1)。该结论不单独证明法向、环或完整的两层预算。

## 1. 同一曲率，不同的一阶项

对横线的网格填充，记 $`\ell=\sum_j x_j`$、$`u=\delta/\ell\in[0,c]`$、$`R=\log\ell-u`$，$`d_j`$ 为任意冻结实标签。取
```math
 F=\sum_j x_j\Psi(R-d_j),\qquad G=\ell\phi(u),\qquad F(0)=G(0)=0 .
```
设 $`w=d+u`$，定义
```math
 P_*(u)=\max\left\{0,\frac{K(1+w)^2+(1+2w)M-1}{w^2}\right\}.
```
将 $`[0,\bar c]`$ 等分为 64 段，$`P`$ 在每段内取 $`P_*`$ 的右端值。令 $`\phi`$ 一阶连续，各段上
```math
 \phi''=P,\qquad \phi(\bar c)=0,\quad\phi'(\bar c)=.10 .
```
与曲率相同、末端斜率为零的旧构造相比，$`G`$ 多了 $`.10(\delta-\bar c\ell)`$，不影响前缀固定时的混合偏导，但会改变下文的边际范围。

**先核对前缀切换。** 在最右最优前缀的约定下，随另一格的填充量增加，$`\delta_a`$ 只可能从 $`c`$ 跳到 $`-d`$。这时 $`G_a`$ 本身不一定上跳，但 $`(F+G)_a`$ 的跳量为
```math
 (c+d)\left[\frac1\ell\sum_j x_j\Psi'(R-d_j)-\phi'(u)\right]\ge .90(c+d)>0 ,
```
因为 $`\Psi'\ge1`$、$`P\ge0`$ 且 $`\phi'\le.10`$。若前缀改变时 $`\delta_a`$ 不变，则无跳量。

## 2. 三种格子组合

在前缀固定时，记 $`x=1+u-\delta_a,\ y=1+u-\delta_b`$。由[补偿判据 (1)](compensated.md)，只须验证
```math
 (x+y-1)m+xyQ(m)\le1+P(u)(1-x)(1-y)
 \qquad(0\le m\le M).\qquad (2)
```
这里 $`m=\Psi'-1`$，正侧用 $`\Psi''\ge0`$，负侧用 $`\Psi''\ge-Q(m)`$。该判据的光滑段计算不要求 $`\phi'\le0`$。

若有一格在前缀内，令其对应 $`x=1+w`$。左侧关于 $`m`$ 的系数是
```math
 (x-1)+y(1-kx/\lambda)>0,
```
因为 $`y\gt0,\ k(1+d+\bar c)\lt\lambda`$。故最坏为 $`m=M`$。

* **两格在内。** $`x=y=1+w`$。此时只需 $`P\ge P_*`$。截零前的有理式对 $`w`$ 的导数为 $`2[1-(M+K)(1+w)]/w^3\gt0`$，所以分段取右端值足够。
* **一内一外。** 此时 $`y=1+u-c\le1`$。由 $`P\le P_*(\bar c)\lt.711`$ 和 $`(.711-K)(d+\bar c)\lt M+K`$，有 $`P(u)(x-1)\lt M+xK`$。因此 (2) 左侧减去 $`P(u)(1-x)(1-y)`$ 至多
  ```math
  x(M+K)+(1-y)[P(u)(x-1)-M-xK]\le (1+d+\bar c)(M+K)<.995 .
  ```
* **两格在外。** $`0\lt x,y\le1`$，左侧至多 $`m+Q(m)\le M+K\lt1`$，右侧至少为 1。

故 $`(F+G)_{ab}\ge0`$。结合前缀切换、一阶连续性和零总长处的连续延拓，按 [shorter.md §2](shorter.md) 的逐格积分与排序，$`F+G`$ 满足任意标签的并交不等式和压底比较。并不要求 $`F`$ 单独超模。

## 3. 平移后的边际区间

记
```math
 q=\int_0^{\bar c}P(u)\,du,\qquad r=q-.10=-\phi'(0),\qquad
 W_{\mathrm{out}}=\int_0^{\bar c}(\bar c-u)P(u)\,du,\quad
 W_{\mathrm{in}}=\int_0^{\bar c}(d+u)P(u)\,du .
```
直接对分段常数积分得
```math
 .24847464<q<.24847465,\qquad
 .04620423<W_{\mathrm{out}}<.04620424,\qquad
 .16902450<W_{\mathrm{in}}<.16902451 .
```
因 $`.6931\lt c\lt\bar c`$，有 $`r\gt0`$ 且
```math
 W_{\mathrm{out}}<(c+d)r<W_{\mathrm{in}}.\qquad (3)
```
固定 $`\delta_a`$ 时，$`G_a=\phi(u)+(\delta_a-u)\phi'(u)`$ 对 $`u`$ 的导数为 $`(\delta_a-u)P(u)`$。令 $`m_+=\phi(0)+dr`$。

* 前缀内 $`\delta_a=-d`$，边际从 $`m_+`$ 递减，减少量至多 $`W_{\mathrm{in}}`$。
* 前缀外 $`\delta_a=c`$，边际从 $`m_+-(c+d)r`$ 递增，增加量至多 $`\int_0^c(c-u)P(u)\,du\le W_{\mathrm{out}}`$。

由 (3)，两支均落在 $`[m_+-W_{\mathrm{in}},m_+]`$。这里只用两支各自的范围，不假定内侧边际总大于外侧边际。前缀切换不改变这一范围。于是从交集分别加格，对横线 $`S,S'`$ 有
```math
 G(S')-G(S)\le m_+|S'\setminus S|-(m_+-W_{\mathrm{in}})|S\setminus S'|.
```
两图等面积，而 $`d\lt c`$ 仍给出 $`|I\setminus(0,l)|\le\delta(I)/d`$。如[补偿压缩 §2](compensated.md)，逐横线积分得
```math
 \int [G((H^\circ)^x)-G(H^x)]\,dx
 \le W_{\mathrm{in}}|H\setminus H^\circ|
 \le \frac{2c}{d}W_{\mathrm{in}}V_2
 \le\frac{2\bar c}{d}W_{\mathrm{in}}V_2
 <1.355V_2\qquad(V_2>0).
```
若 $`V_2=0`$，两图模零相同。把 $`G`$ 从总价比较中移回，取 $`d_j=\log L(I)`$，两侧的冻结项相消，即得 (1)。对有界可测集，边际有界也给出 $`G`$ 对对称差的连续性，原文网格逼近仍适用。

## 4. 复核

[verify_ten_compression.py](verify_ten_compression.py) 只用 Python 标准库分数运算。用 $`2\mathrm{atanh}(1/3)`$ 的前五项和几何尾界夹住 $`\log2`$；每段按常曲率精确积分两个线性权重，并核对 (2) 的单调性条件、(3) 及 $`(2\bar c/d)W_{\mathrm{in}}\lt1.354541`$。64 段定义的是辅助函数本身，不是用网格点代替段内证明。

~~~sh
python -B verify_ten_compression.py
~~~
