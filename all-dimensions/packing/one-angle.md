# 四个自由方向：一笔完整角度费，再留两份对数

取正象限有界四维网格并 $`S`$，正向按 $`x\to y\to z\to w\to x`$。沿用[行递推 §§1、3](../../recursive-transfer/chain.md)的记号。$`l,s,r,h`$ 是过点的四根真实截长，$`R_y`$ 是 $`y`$ 加上非空 $`x`$ 行的投影在 $`y`$ 右侧的截长，其余轮换。主投影扣除基价的点收入为

```math
\mathcal P=R_y/l+R_z/s+R_w/r+R_x/h-4.
```

记 $`\delta_y=\log(R_y/s)`$，其余方向轮换。由 $`u-1\ge\log u`$，有 $`\mathcal P\ge\delta_x+\delta_y+\delta_z+\delta_w`$，且各 $`\delta`$ 非负。以下只花

```math
\mathcal P'=\mathcal P-\frac15(\delta_z+\delta_w).
```

固定 $`x\gt0,w\gt0`$，记 $`U=\{(y,z):(x,y,z,w)\in S\}`$，$`I_z=\{y:(y,z)\in U\}`$。非空行的 $`z`$ 底集为 $`D`$，其中不是单个从零起初始区间的坏行底集为 $`E`$，$`b=|E|`$。采用**原核**而非折扣核

```math
K^x_p(I)=\int_{(0,x)\setminus I}(1-1/p)
 \left[1-\left(1-|I\cap(t,x)|/x\right)^p\right]dt .
```

**定理。** 对 $`1\lt p\le19/2`$，几乎每个固定 $`x,w`$ 都有

```math
\boxed{\displaystyle
\int_U\mathcal P'\,dy\,dz+b^2\ \ge\ \frac{171}{170}\int_D K^x_p(I_z)\,dz .}
\qquad (1)
```

没有对下游截长、其他方向好坏或前缀作假设。$`b^2`$ 不超过 $`y`$ 方向第二墙 $`\mathcal B_z(E_y)`$ 在本平面的份额；该墙位移与其他三向第二墙都还在。以 $`\mathcal T_{xy}`$ 记 $`K^x_p(I_z)`$ 对 $`x,z,w`$ 的积分。按[缺口对数积分](../../recursive-transfer/discount.md)式 (1)，$`\int_S\delta_z\ge\mathcal T_{yz}/(p-1)`$，对 $`w`$ 同理。因此

```math
\boxed{\displaystyle
\int_S\mathcal P+\int b^2\,dx\,dw
\ \ge\
\frac{171}{170}\mathcal T_{xy}
+\frac{\mathcal T_{yz}+\mathcal T_{zw}}{5(p-1)}.}
\qquad (1a)
```

该结果也覆盖折扣核。$`p\le19/2`$ 时后两系数均至少 $`2/85`$。可轮换或取凸组合，但**不能把相交平面的主收入分别完整认领**。本定理不等于同时支付三笔完整角度费。

**同系数推论。** 在 $`x\to y,y\to z,z\to w`$ 三条连续边上，分别用该边作 (1a) 的主核，以
$`(\lambda_1,\lambda_2,\lambda_3)=(28573,28557,27889)/85019`$
作凸组合。记 $`C_y=\int b^2\,dx\,dw`$，$`C_z,C_w`$ 轮换。略去未列出的第四角度费，则
```math
\int_S\mathcal P+\lambda_1 C_y+\lambda_2 C_z+\lambda_3 C_w
\ \ge\ \frac{4997539}{14453230}
(\mathcal T_{xy}+\mathcal T_{yz}+\mathcal T_{zw}).
```
右边同系数来自 $`c\lambda_1+d\lambda_3=c\lambda_2+d\lambda_1=c\lambda_3+d(\lambda_1+\lambda_2)`$，其中 $`c=171/170,d=2/85`$。三种第二墙未用部分仍可另付。

## 1. 多保留一个截长差

把长度全除以 $`x`$，以下 $`x=1`$。两边按 $`x^2`$ 缩放。用

```math
\Omega(v)=\frac9{10}[1-(1-v)^{19/2}]
```

代替原核的被积函数，即已覆盖 $`171/170`$ 倍：$`(9/10)/(17/19)=171/170`$。置 $`L=|D|\gt0`$，$`I=I_z`$，$`d_I(y)=|(0,y)\setminus I|`$，$`q=s+d_I(y)`$。因 $`R_y\ge q, R_z\ge L,R_w\ge h,R_x\ge\max(1,l)`$，有

```math
\begin{aligned}
F_T(q)&=\inf_{l,h>0}\{q/l+h/T+\max(1,l)/h\}
=\begin{cases}q+2/\sqrt T,&Tq^2\le1,\\3(q/T)^{1/3},&Tq^2\ge1,\end{cases}\\
\mathcal P &\ge L/s+F_r(q)-4\\
&\ge L/s+F_L(q)-4+2(1/\sqrt r-1/\sqrt L).
\end{aligned}\qquad (2)
```

先对 $`h`$ 最小化，再对 $`l`$ 最小化得到首式。最后一步用 $`r\le L`$ 及 $`-\partial_T F_T(q)\ge T^{-3/2}`$。设

```math
Q_L(s)=L+s(F_L(s)-4)\ge L+3s^{4/3}L^{-1/3}-4s\ge0 .
```

### 1.1 留出对数

先设 $`L\le25`$。写 $`\eta=1/5,\ m=\max(1,l),\ t=\sqrt{R_w/h}\ge1`$，则

```math
R_w/r+R_x/h-\eta\delta_w
\ge 2\sqrt{m/r}\,t-2\eta\log t\ge2\sqrt{m/r},
```

因为 $`\sqrt{m/r}\ge1/5`$。这与未留出 $`\delta_w`$ 时对 $`h`$ 取下确界的结果一致。把 $`\delta_z`$ 拆成 $`\log(R_z/L)+\log(L/r)`$。第一项与 $`R_z/s`$ 合并，在 $`R_z\ge L`$ 上取最小；第二项用 $`\log(L/r)\le2(\sqrt{L/r}-1)`$。由此 (2) 加强为

```math
\begin{aligned}
\mathcal P'&\ge L/s+F_L(q)-4-\Delta
  +2(1-\eta\sqrt L)(1/\sqrt r-1/\sqrt L),\\
\Delta&=\begin{cases}0,&s\le5L,\\
 L/s-\eta+\eta\log(\eta s/L),&s>5L.
 \end{cases}
\end{aligned}\qquad (2a)
```

**$`s\gt5L`$ 时**，该行单用 $`Q_L(s)-s\Delta`$ 已能付清 $`\int_{(0,1)\setminus I}\Omega(v)\,dt`$，且若为好行至少留下 $`L`$。确实，置 $`t=s/L\gt5`$，
```math
[Q_L(s)-s\Delta]/s
=F_L(s)-4+\eta-\eta\log(t/5)
\ge 3t^{1/3}-4+\eta-\eta\log(t/5)>1 .
```
右侧自 5 起递增，故好行和 $`s\ge1`$ 均满足要求。$`s\le1`$ 时，$`F_L(s)=s+2\sqrt{t/s}`$，上式中间等式作为 $`t`$ 的函数也递增；故收入至少为 $`s^2+2\sqrt{5s}-(19/5)s`$。在 $`s\le1/10`$ 时它大于 $`(171/20)s`$；在 $`[1/10,1]`$ 时大于 $`9/10`$（分别在 $`[1/10,1/2]`$、$`[1/2,1]`$ 用 $`s^2\ge0`$、$`s^2\ge s-1/4`$，查凹函数的端点）。角度费不超过这两个上界的较小值。这类行仍然完整保留 (2a) 的最后一项，可给别的行转账。

### 1.2 将行的位移转给缺口

对每个 $`t\in(0,1)\setminus I`$，记

```math
e=|I\cap(1,\infty)|,\qquad v=|I\cap(t,1)|,\qquad a=v+e,\qquad
\chi_L(a)=\min\{a,(a^3/[L(1+a)^2])^{1/3}\}.
```

先处理 **$`L\ge25`$**，这时无需 (2a)。若 $`e\ge9`$，则只用 $`\mathcal P'\ge\delta_y`$。将 $`d_I(y)`$ 截为只数 1 以前的空长 $`d_0(y)`$，有 $`s+d_0(y)\le1+e`$，所以
```math
\delta_y\ge\log(1+d_0(y)/s)\ge d_0(y)/(1+e).
```
沿行积分，每个缺口可收 $`a/(1+e)\ge9/10`$。若 $`e\lt9`$ 则 $`s\le10`$，由 (2) 与 $`\mathcal P'\ge(4/5)\mathcal P`$，每行至少有 $`(4/5)Q_L(s)`$。上文给的 $`Q_L`$ 下界 $`L+3s^{4/3}L^{-1/3}-4s`$ 在此区域以 $`(L,s)=(25,10)`$ 最小，故足够支付 $`9/10`$。

**以下限 $`L\le25`$，且仅需支付 $`s\le5L`$ 的行。** 单位区间内缺口总长 $`d=1-s+e`$。在 $`q`$ 中把先前空长只计到 1，则 $`q\le1+e`$。在从 $`s`$ 到此截断值之间，$`F_L`$ 的斜率至少为 $`\min(1,[L(1+e)^2]^{-1/3})`$。缺口右边有 $`a`$ 长的占据点，故交换顺序后，仅用 (2a) 的前一部分就可收到

```math
Q_L(s)+\int_{(0,1)\setminus I}\chi_L(a)\,dt.
\qquad (3)
```

## 2. 短投影 $`L\le1/4`$

这里不花 (2a) 最后的截长差。如果 $`\Omega(v)\gt\chi_L(a)`$，则 $`a\lt1`$，因为 $`\chi_L`$ 递增且 $`\chi_L(1)=1`$。因而 $`\chi_L(a)=a`$，$`s\le 1+e\le2`$。这时 $`Q_L(s)=L+s^2+(2/\sqrt L-4)s`$ 非减，$`s\ge v`$，$`d\le1-v`$。于是证明

```math
d[\Omega(v)-\chi_L(a)]\le Q_L(s)+L
```

只需 $`(1-v)\Omega(v)\le2L+2v/\sqrt L-3v`$。右侧在任意 $`L\gt0`$ 上的下确界为 $`3(2v^2)^{1/3}-3v`$；[有理证书](verify_one_angle.py)的 `small_projection` 以 $`t=v^{1/3}`$ 验证。$`t\le1/4`$ 用 $`\Omega(v)\le171v/20`$，其他闭区间直接向外取界。

此逐缺口不等式沿空点平均，坏行在 (3) 之外至多再用 $`L`$；无缺口行无需补款。好行留下 $`Q_L(s)\ge L`$（超出二次支时仍然非减）。总余额至少是 $`b^2+(L-b)L-bL=(L-b)^2`$。

## 3. 长投影 $`L\ge1/4`$：按到达的好行数量分两段

取
```math
\tau=\begin{cases}
L/4,&1/4\le L\le1/2,\\
3/8,&1/2\le L\le9/10,\\
5/12,&9/10\le L\le25 .
\end{cases}
```
共用端点任选一侧。记 $`C=1-\sqrt L/5`$。令 $`g(y)`$ 为在 $`y`$ 仍有占据的好行总底长。$`g`$ 非增。按 $`g(y)\ge\tau L`$ 和 $`g(y)\lt\tau L`$ 划分早段和晚段。

* **早段。** 过 $`y`$ 的 $`z`$ 线长 $`r\ge\tau L`$。把 (2a) 最后一项沿该线积分得
  ```math
  2C\sqrt r(1-\sqrt{r/L})
  =\frac{2C\sqrt{r/L}}{(1+\sqrt{r/L})\sqrt L}\,(L-r).
  ```
  因此每个 $`D`$ 内空点可收 $`A=2C\sqrt\tau/[(1+\sqrt\tau)\sqrt L]`$。这里不必再要求这个空点处的 $`w`$ 线为坏线。
* **晚段。** $`r\le\min(L,b+\tau L)`$。给每个占据点收
  $`B=2C[(b+\tau L)^{-1/2}-L^{-1/2}]_+`$。任一晚段缺口右侧的 $`a`$ 长占据点仍全部落在晚段，所以该行的晚段点总收入至少 $`Ba`$。

对每根坏行另从 $`b^2`$ 取 $`b`$。定义

```math
M_L(a)=\inf_{0\le b\le L}(b+Ba)
=\min_{\tau\le\theta\le1}\{(\theta-\tau)L+2Ca(\theta^{-1/2}-1)/\sqrt L\}.
```

结合 (3)，以下两个标量不等式即足够。都仅需对 $`H\gt0`$ 检查：

```math
\begin{array}{lll}
\text{早段}&H=\Omega(v)-\chi_L(a)-A,& (1-s+e)H\le Q_L(s);\\
\text{晚段}&H=\Omega(v)-\chi_L(a),& (1-s+e)H\le Q_L(s)+M_L(a).
\end{array}
\qquad (4)
```

事实上，扣除 (3) 的缺口项与早段空点补贴后，每个缺口的单位净索取为对应的 $`H`$。两段均满足 $`dH\le Q_L(s)+b+B|I\cap\text{晚段}|`$，故对长 $`d`$ 的缺口集取平均即可。晚段收入并非每个缺口重复领取一次。好行未索取，且 $`Q_L(s)\ge0`$。

## 4. 连续标量证书

合法参数满足 $`0\le v\le1,\ e\ge0,\ a=v+e\le s`$。只需估计 $`(1+e)H-Q_L(s)-sH`$。两个常用下界是：

1. 对任意 $`L\gt0,\ 0\lt H\le9/10`$，
   ```math
   Q_L(s)+sH\ \ge\ L[1-(1-H/4)^4]\ \ge\ LH(1-3H/8).
   \qquad (5)
   ```
   第一式对 $`L+3s^{4/3}L^{-1/3}-(4-H)s`$ 取极小。因而净额至多 $`H[1+e-L(1-3H/8)]`$。
2. 若 $`1/4\le L\le1`$，令 $`m=2-1/\sqrt L-H/2,\ t=\max(\min(a,1),m)`$，则
   ```math
   Q_L(s)+sH\ \ge\ L+t^2-2mt .
   \qquad (6)
   ```
   这是把 $`s`$ 的下限放低至 $`\min(a,1)`$ 后取极小。目标关于 $`s`$ 凸，最小点在 $`t\le1`$，仍在二次支。由此所得的净额上界在 $`H`$ 上非减，因为取极小的 $`t\le1\le1+e`$。

**无穷段。** $`H\gt0`$ 强迫 $`a\le L(9/10-H)^3+2`$：若 $`\chi_L(a)=a`$ 直接成立，否则用 $`a^3/(1+a)^2\ge a-2`$。在 $`0\le H\le9/10`$ 上，
```math
1-3H/8-(9/10-H)^3\ \ge\ 1/4
```
由凹性查两端即可。故 $`L\ge12`$ 时 $`1+e\le3+L(9/10-H)^3\le L(1-3H/8)`$，(5) 足够。$`L\le12`$ 时 $`e\le a\le 12(9/10)^3+2\lt11`$。

**有限盒。** 在 $`L\in[L_0,L_1],v\in[v_0,v_1],e\in[e_0,e_1]`$ 上记 $`a_j=v_j+e_j`$。$`\chi_L(a)`$ 随 $`a`$ 增、随 $`L`$ 减，$`A`$ 随 $`L`$ 减，因此 $`H`$ 用 $`\Omega(v_1)-\chi_{L_1}(a_0)`$ 或再减 $`A(L_1)`$ 取上界。(5) 中的方括号用 $`L_0,e_1,H`$ 上界；为正时乘 $`H`$ 上界。早段必须方括号非正或 $`H`$ 非正。晚段若用 (6)，再把 $`L`$ 在常数项换为 $`L_0`$、在 $`m`$ 中换为 $`L_1`$，把下限换为 $`\min(a_0,1)`$，均向有利于索取方的方向取界。

对 $`M_L(a)`$，先把 $`\tau`$ 在单支内增至 $`\tau_1=\tau(L_1)`$ 不会增大最小值：原最小点若在 $`\tau_1`$ 左侧，直接试 $`\theta=\tau_1`$。以 $`L_0`$ 代替第一项中的 $`L`$，以 $`x`$ 为 $`a(1/\sqrt{L_1}-1/5)`$ 的下界，得到下界

```math
\min_{\tau_1\le\theta\le1}
\{L_0(\theta-\tau_1)+2x(\theta^{-1/2}-1)\}
=\begin{cases}
2x(\tau_1^{-1/2}-1),&x\le L_0\tau_1^{3/2},\\
3(L_0x^2)^{1/3}-L_0\tau_1-2x,& L_0\tau_1^{3/2}<x<L_0,\\
L_0(1-\tau_1),&x\ge L_0 .
\end{cases}
```

通常取 $`a=a_0`$。接近零点时还可用 $`H/a\le171/20`$，且 $`M_L(a)/a`$ 非增（定义中各仿射函数的截距非负），故改用 $`M_L(a_1)/a_1`$ 的下界。$`a=0`$ 不会出现 $`H\gt0`$。

[标准库核验脚本](verify_one_angle.py)用有理数和分母 $`2^{32}`$ 的整数平方、立方根向外取界。未通过则沿最长边二分，检查的是完整闭盒，不是采样。运行 `python -B verify_one_angle.py`，每行后两数为通过盒数和最大深度：

~~~text
small L (156, 11)
1/4 to 1/2 (337, 22)
1/2 to 9/10 (1623, 26)
9/10 to 1 (983, 26)
1 to 12 (2702, 38)
~~~

这完成 (4) 和 (1) 的计算机辅助证明。没有使用 $`S`$ 的凸性、截线连通性或有限次网格搜索推断任意几何形状。
