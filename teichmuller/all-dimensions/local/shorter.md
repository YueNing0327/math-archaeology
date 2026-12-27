# 小相对价的两层预算：先冻结分母，再压底

**结论。** 对 $`m=n-1\ge303,\ 5.074\le p\le5.1,\ 0\lt z\le27/10`$，[长环法向价](actual.md)与[新第二层核](paths.md)满足下文的平面不等式 (1)。这只是两层转移的小 $`z`$ 部分；它不假定整个指数段都有法向估计。

难处是正向价格在零点右边等于指数。对略短于单位长的贴底行，正补差可以恰好用完原来的全部长度余量。这里先证明一个压缩引理：**把原来每行的修正长度当成固定标签**，连同补差计算横向总价，压到底时总价不会减少。这样只需估计压底后删去第二层的损失，而不用按原图与压底图的对称差付费。

## 1. 归一化和目标

取 $`c=\log2,\ d=1/6,\ A_0=2c/d,\ \alpha=7/20`$。令
```math
\delta(I)=\min_{t\ge0}\{c|I\setminus(0,t)|+d|(0,t)\setminus I|\},
\qquad L(I)=|I|\exp[-\delta(I)/|I|].
```
空线取 $`L=0`$。用 [actual.md §1](actual.md) 的 $`A,B`$，不再对正补差封顶：
```math
P(u)=A(u)-B(-u),\qquad \Psi(u)=1+u+P(u).
```
因此 $`P`$ 非减且为 $`6/m`$-Lipschitz，$`0\le A'\le5/m`$，在光滑段 $`\Psi''\ge-4/m`$，$`\Psi'`$ 的跃变只能向上。最后一点因为 $`B'`$ 只能向下跳，代入 $`-u`$ 后方向反过来。

令 $`H`$ 为有界可测平面集，纵线 $`I_y=\{x:(x,y)\in H\}`$，横线 $`H^x=\{y:(x,y)\in H\}`$。把两轴按非空纵线底长同倍归一，使 $`D=\{y:l(y)=|I_y|\gt0\}`$ 的长度为 1。记
```math
v(y)=\delta(I_y)/(2c),\qquad E=\{v>0\},\quad b=|E|,\quad V_2=\int_Ev.
```
有 $`0\le v\le l/2`$。纵向贴底且高度分别为 $`l,l-v,v`$ 的三张图记作 $`H^\circ,H_1,H_2`$。对任意图或原集 $`S`$ 置
```math
\mathcal C(S)=\int_S\Psi(\log(L_j/L_i)),\qquad
\mathcal P(S)=\int_S P(\log(L_j/L_i)),\qquad
\mathcal H_S^*=-\int_S\log L_j ,
```
其中 $`L_i,L_j`$ 分别为过当前点的纵、横修正长度。简记 $`\mathcal H^*=\mathcal H_H^*`$。$`T_2`$ 用 [paths.md 式 (8)](paths.md) 的第二层核，特别地 $`0\le T_2\le4.1V_2`$，**没有**常数项。

沿用[两层转移式 (2)](../../limit-closure/alternate.md)的标量：
```math
\begin{gathered}
\gamma=1-1/p,\quad Z=z^p,\quad r_B=(1+Z/B^p)^{-\gamma},\quad q=Zr_1,\\
h=\frac{1-r_1}{\gamma q},\quad h_2=\frac{\alpha A_0(1-r_{A_0})}{\gamma q},\quad
s=\frac{\alpha A_0r_{A_0}-r_1}{q},\\
D_0=1-k=\frac{(1-\alpha)z+\alpha A_0(Z/A_0^p)r_{A_0}}q .
\end{gathered}
```
有 $`0\lt h\lt1,\ D_0\gt0`$。将两份压底估计 [paths.md 式 (5)、(9)](paths.md) 代入原拆线式后，本片所需的正是
```math
\boxed{\quad
\mathcal X=1+b^2-\mathcal C(H)-h[1-\mathcal C(H_1)]-h_2T_2-kb^2+sV_2\ \ge0 .
\quad}\qquad (1)
```
注意 $`H_2`$ 的核发生了改变，不能把 (1) 理解成旧封顶核也享有相同预算。

## 2. 横向超模性

先取有限网格。对每个活跃的横向单元 $`j`$ 固定一个实数标签 $`d_j`$。对这些单元的任意并 $`S`$ 考察
```math
F(S)=\int_S\Psi(\log L(S)-d_j)\,dy,\qquad F(\varnothing)=0.
```
这里 $`j`$ 只在本节作单元编号。我们证明
```math
F(S\cup T)+F(S\cap T)\ge F(S)+F(T).\qquad (2)
```

**连续填充。** 每个单元用 $`x_j`$ 表示其中的占据长度，介于零与该单元全长之间。在原网格的所有前缀端点 $`t`$（包括 0）上取
```math
\ell=\sum_j x_j,\qquad
\delta=\min_t\left\{dt+c\ell-(c+d)\sum_{j\text{ 在前缀 }t\text{ 中}}x_j\right\},
\qquad R=\log\ell-\delta/\ell .
```
非活跃间隙照常计入 $`t`$，不引入相应变量。取 $`F(x)=\sum_j x_j\Psi(R-d_j)`$；在零、全占据的各个顶点，它就是原来的 $`F`$，因为目标在每格内对前缀端点为仿射。又 $`0\le\delta\le c\ell`$，所以 $`F`$ 在 $`\ell\downarrow0`$ 时连续延拓为零。

固定两个不同单元 $`a,b`$，下标表示偏导。最优前缀有多个时选最右者，它给出 $`\delta`$ 关于每个 $`x_a`$ 的右导数，因为斜率在 $`a`$ 进入前缀时从 $`c`$ 降到 $`-d`$。随着 $`x_b`$ 增加，最右最优前缀只能右移：更长前缀与更短前缀之间的费用差不增。因此 $`\delta_a`$ 只能下跳。在光滑段
```math
0<\frac{1-c}{\ell}\le R_a=\frac{1+\delta/\ell-\delta_a}{\ell}
\le\frac{1+c+d}{\ell}<\frac2\ell,\qquad
R_{ab}=\frac{1-\ell R_a-\ell R_b}{\ell^2}.
```
记 $`\Psi_j=\Psi(R-d_j)`$，撇号表示对自变量求导。两次求导得
```math
F_{ab}=\Psi'_a R_b+\Psi'_b R_a
       +\sum_j x_j\left(\Psi''_jR_aR_b+\Psi'_jR_{ab}\right)
\ \ge\ \frac{1-34/m}{\ell}>0 .\qquad (3)
```
确切地说，先把所有 $`\Psi'`$ 换成 1，线性部分恰为 $`1/\ell`$。前两项的附加部分非负，和式用 $`R_{ab}\ge-3/\ell^2`$ 和 $`\Psi'-1\le6/m`$，至多损失 $`18/(m\ell)`$；二阶项至多损失 $`16/(m\ell)`$。

对固定在单元全长与零之间的 $`x_a`$，把 $`F_a`$ 理解为右偏导（端点用积分极限）：
```math
F_a=\Psi_a+R_a\sum_jx_j\Psi'_{j,+}.
```
随着 $`x_b`$ 增加，$`R`$ 连续且严格增加。前缀切换只会使 $`R_a`$ 上跳，价格折点只会使右斜率上跳。两类分段都有限；即使几个前缀在整段打平，取最右者仍给出同一右偏导。故结合 (3)，$`F_a`$ 对 $`x_b`$ 非减，在切换处也成立。沿 $`x_a`$ 积分（先离开零点再取极限），得到增加单元 $`a`$ 的收益不因先加入 $`b`$ 而变小。逐个加入单元即得 (2)。

**压底。** 现在取 $`d_j=\log L(I_y)`$，在纵向压缩过程中保持不变。按 $`l_j`$ 非增排列各单元的编号，不改变单元在横轴上的实际位置。记 $`S_j`$ 为排序后前 $`j`$ 个单元的并。由 (2)，按此顺序把 $`S`$ 中的单元加入空集，有
```math
F(S)\le\sum_{j\text{ 属于 }S}[F(S_j)-F(S_{j-1})].
```
对 $`S=H^x`$ 沿 $`x`$ 积分，右边每一项的乘数为 $`l_j`$，正好等于对 $`H^\circ`$ 各横线积分，因为其横线都是上述前缀。这证明
```math
\mathcal C(H)\le\int_{H^\circ}
\Psi\big(\log L_j^{H^\circ}-\log L(I_y)\big).\qquad (4)
```
式 (4) 右边仍是原纵线的标签，**不是** $`\mathcal C(H^\circ)`$。这个证明无需纵向网格等分。

对有界可测集，在同一有界方框内用网格并按对称差逼近即可。压底不增加对称差；对两根非空线 $`I,J`$，有
```math
\min(|I|,|J|)\,|\log L(I)-\log L(J)|
\le (1+2c)|I\triangle J|.
```
这是因为 $`|\delta(I)-\delta(J)|\le c|I\triangle J|`$ 且 $`\delta(I)\le c|I|`$。因此公共部分上的两类对数差积分都趋零，包括 (4) 中冻结的分母，因为压底不改变纵线长度。对称差部分用 Cauchy–Schwarz：方框固定时每种对数的平方积分一致有界，这是由 $`L(I)\in[|I|/2,|I|]`$ 和有界区间上 $`\ell(1+|\log\ell|^2)`$ 有界逐线得到的。$`\Psi`$ 全局 Lipschitz，故 (4) 通过极限。

## 3. 删去第二层的代价

记 $`\mathcal P^\circ`$ 为 (4) 右边将 $`\Psi`$ 换成 $`P`$ 的值，$`\mathcal H^\circ=\mathcal H_{H^\circ}^*`$，$`\mathcal H_1^*=\mathcal H_{H_1}^*`$。消去两图相同的体积和冻结分母项，(4) 化为
```math
\mathcal P(H)-\mathcal H^*\le\mathcal P^\circ-\mathcal H^\circ.\qquad (5)
```
从 $`H^\circ`$ 删到 $`H_1`$，每条横线 $`S`$ 缩成 $`S'\subset S`$。写 $`\ell=|S|,\ell'=|S'|`$，则
```math
\delta(S')-\delta(S)\le d(\ell-\ell'),\qquad
\mathcal H_1^*-\mathcal H^\circ\le(1+d)V_2.
```
第一式试用原前缀，第二式还用 $`(t\log t)'\le1`$ 对 $`t\le1`$ 成立。下面分别控制补差：

* 横向分子在保留点上的变化：若 $`\ell'\gt0`$，有
  $`\ell'\log[L(S)/L(S')]\le(1+c+d)(\ell-\ell')`$，由 $`\ell'\log(\ell/\ell')\le\ell-\ell'`$、前缀比较及 $`\delta(S)\le c\ell`$ 相加。这只需单侧界，因为 $`P`$ 非减。
* 保留点上的纵向分母：$`\log[(l-v)/L(I_y)]=\log(1-v/l)+2cv/l\le(2c-1)v/l`$。
* 被删点原来的补差至多为 $`(5/m)[c+(-\log l)_+]`$，因为横向修正长度不超过 1，且 $`P\le A`$。

前两项乘 $`6/m`$。由 $`6(1+c+d+2c-1)+5c=23c+1\lt18`$，得到
```math
\mathcal P^\circ-\mathcal P(H_1)\le
\frac{18}{m}V_2+\frac5m\int_E v(-\log l)_+.\qquad (6)
```
另有一个不比较两图的界，用 $`L_j\le1`$ 和 $`A'\le5/m`$ 即得
```math
\mathcal P(H)\le\int_D l A(-\log l)+\frac{10c}m V_2 .\qquad (7)
```

## 4. 只需检验两个端点

设 $`\psi(l)=1-l+l\log l`$，$`a=1-h`$。当 $`b\gt0`$ 时，[原图交叠界 (5)](../../limit-closure/alternate.md) 给出
```math
\mathcal H^*\ge C_b V_2,\qquad C_b=\min\{A_0(1-b),-2\log b\}.
```
这里将原式第一支用 $`-\log(1-b)\ge b`$ 放小，$`C_1=0`$。展开 (1) 中的两个差：
```math
\begin{aligned}
1-\mathcal C(H)&=\int_D\psi(l)-2cV_2+\mathcal H^*-\mathcal P(H),\\
1-\mathcal C(H_1)&=\int_D\psi(l-v)+\mathcal H_1^*-\mathcal P(H_1).
\end{aligned}
```
第一行中 $`a`$ 份用 (7) 和交叠界，剩下 $`h`$ 份与第二行合用 (5)、(6)。设
```math
J=\frac76h+4.1h_2+0.06 .
```
由于 $`(10ca+18h)/m\le18/303\lt0.06`$，得
```math
\begin{aligned}
\mathcal X\ge{}&
\int_D[\psi(l)-a\,lA(-\log l)-h\psi(l-v)]+D_0 b^2\\
&+(s-2c-J+a C_b)V_2
-\frac{5h}m\int_E v(-\log l)_+ .\qquad (8)
\end{aligned}
```
$`b=0`$ 时只需第一行的积分；它为 $`a\int_D[\psi(l)-lA(-\log l)]\ge0`$，因为 $`A(u)\le e^u-1-u`$。这也处理了任意 $`b`$ 下的好线。

把 $`D_0 b^2`$ 按每条坏线分配 $`D_0 b`$。固定 $`l`$，(8) 中的逐线下界对 $`v\in[0,l/2]`$ 为凹函数。端点 $`v=0`$ 已由好线估计覆盖。另一端 $`v=t=l/2`$，用 $`\psi(2t)=1+2t(\log t-1)+2ct`$ 消去 $`2ct`$。两个残余补差合计至多
```math
2atA(-\log(2t))+\frac{5h}m t(-\log(2t))_+
\le\frac{10a+5h}{m}\,t(-\log t)_+
\le0.034\,t(-\log t)_+ .
```
令 $`u=2-h,\ U=u+0.034,\ X_b=a+D_0 b`$。只需
```math
X_b+ut(\log t-1)+(s-J+aC_b)t-0.034\,t(-\log t)_+\ \ge0.
```
对 $`t\le1`$，可用 $`U t(\log t-1)`$ 从下方代替含 $`u`$ 的项与最后的扣款之和；对 $`t\ge1`$ 仍用 $`u`$。任意 $`w\gt0`$ 下，$`X_b+wt(\log t-1)+Rt`$ 的最小值为 $`X_b-w e^{-R/w}`$。当 $`u\ge X_b`$ 时 $`w\log(w/X_b)`$ 在 $`[u,U]`$ 上递增，否则 $`u\log(u/X_b)\lt0`$。故充分条件是
```math
\boxed{\quad s-J\ge\max\{0,\ U\log(U/X_b)-a C_b\}\quad(0<b\le1). \quad}\qquad (9)
```

## 5. 连续区间证书

**$`0\lt z\le1/2`$。** 此时 $`Z\le1/32`$，$`0.8\lt\gamma\lt0.81`$，$`8\lt A_0\lt9`$。由 $`h=\int_0^1(1+tZ)^{\gamma-1}dt`$ 得
```math
a\ge\frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}>Z/12.
```
又 $`r_{A_0}\gt0.999`$，$`1-r_{A_0}\le\gamma Z/A_0^p`$，所以
$`h_2\le\alpha A_0^{1-p}(1+Z)^\gamma\lt0.001`$，$`s\gt1.7/Z`$，$`J\lt1.24`$。因 $`U\lt2.04`$，(9) 右边至多 $`2.04\log(25/Z)`$。函数 $`Z[1.24+2.04\log(25/Z)]`$ 在此段递增，右端用 $`\log800\lt7`$ 即小于 $`1.7`$。

**$`1/2\le z\le27/10`$。** [verify_shorter.py](verify_shorter.py) 只复用 [ramp_constants.py](../../finite-threshold/ramp_constants.py) 的向外舍入区间算术；这里重新计算全部参数，每个 $`z`$ 小区间都覆盖整个 $`p\in[5.074,5.1]`$。用
```math
M=(1+1/Z)^\gamma,\qquad q=z/M,\qquad D_0\ge(1-\alpha)M .
```
$`h`$ 以 $`\big((1+Z)^\gamma-1\big)/(\gamma Z)`$ 在 $`Z,\gamma`$ 的相反端点处包围：由积分式，它对 $`Z`$ 递减、对 $`\gamma`$ 递增。

令 $`\bar U`$ 为 $`U`$ 的上界，$`\underline a,\underline D`$ 为 $`a,(1-\alpha)M`$ 的正下界。对 (9) 中正的对数项，只须用
```math
L(b)=\bar U\log\frac{\bar U}{\underline a+\underline D b}.
```
若原对数项非正，直接用 (9) 中的零支即可。第一支 $`L(b)-\underline a A_0(1-b)`$ 凸，只验 $`0,1`$。第二支 $`L(b)+2\underline a\log b`$ 的导数符号取决于
$`2\underline a^2-(\bar U-2\underline a)\underline D b`$，故只验
```math
b_*=\min\left(1,\frac{2\underline a^2}{(\bar U-2\underline a)\underline D}\right).
```
脚本对每片要求各分母及 $`s-J`$ 减两支上界与零的最大值都严格为正。默认 31 个闭区间，最小余量 $`\gt0.0090208`$；加密一次为 62 个，最小余量 $`\gt0.0179604`$。这和小尾部共同证明 (1)。

在本目录运行：

~~~sh
python -B verify_shorter.py
python -B verify_shorter.py --refine 1
~~~

**另外的有限复核。** 脚本还在 $`m=303`$ 时按前缀定义直接重算 $`F`$，选 8 个不等长单元和 3 组标签，逐一核查 5,376 个基本格方的超模差。全部严格为正，区间下界 $`\gt0.0041493`$。这项检查不使用 (3)。

最后用浮点直接计算 (1)，不调用 (8)、(9) 或其他预算下界。对 $`4\times3`$ 的全部 4,095 个非空网格并，分别取 5 个格长比、3 个指数和 7 个相对价，共 429,975 例。最小值为 0；限制 $`b\gt0`$ 后样本最小值约为 $`0.1020`$。这些是有限交叉检查，不代替上面的连续证明。
