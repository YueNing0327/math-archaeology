# 从四维往上推：四环上两笔相对角度可同时全付

**研究手稿，含连续区间证书，不是形式化证明。** 对[五维归约](../independent/homogeneous.md)留下的内部四环，过去[单角度证明](one-angle.md)可任取一笔全付。本篇同时支付相对两笔，不限制形状。相邻两笔或三笔同时全付不由此推出，尚不能据此断言 $`p_5=R_5`$。

## 1. 结论与五维应用

取四轴 $`x\to y\to z\to w\to x`$、正象限内任意有界有限轴平行网格并 $`S`$，$`V=|S|`$，$`1\lt p\le9.411`$，覆盖 $`R_5`$。记 $`D_i`$ 为非空 $`i`$ 线的底集，$`E_i`$ 为坏 $`i`$ 线的底集；坏线即非空但不为从零起的单段，忽略零测差异。记
```math
 B(J)=\int_J t\,dt+|J|^2/2,\qquad
 M_{ij}=\mathcal B_j(D_i),\qquad C_i=\mathcal B_j(E_i)\quad(i\to j),
```
其中 $`\mathcal B_j`$ 是沿 $`j`$ 逐线取 $`B`$ 再积其余变量。对真实 $`j`$ 线 $`I_j`$，$`T_{ij}`$ 为下式在全部底点的积分：
```math
 K^x_p(I)=\int_{(0,x)\setminus I}\omega_p\bigl(|I\cap(t,x)|/x\bigr)\,dt,\qquad
 \omega_p(v)=(1-1/p)[1-(1-v)^p].
```
这里用**原核**，所以[折扣核](../../binary-transfer/rank-chain.md)也可用。令 $`P_0=\sum_{\mathrm{cyc}}M_{ij}-4V`$。新结论为
```math
 \boxed{P_0+C_y+C_w\ \ge\ 1.001(T_{xy}+T_{zw}).}\qquad (1)
```
剩余两份第二墙 $`C_x,C_z`$ 均未花。旋转一次、取凸组合，得到
```math
 P_0+C_y+C_w+C_x+C_z
 \ \ge\ 1.001\max\{T_{xy}+T_{zw},\,T_{yz}+T_{wx}\}
 \ \ge\ .5005\sum_{\mathrm{cyc}}T_{ij}.
```
若直接将 (1) 和旋转版各取一半，甚至只须
```math
P_0+\tfrac12(C_x+C_y+C_z+C_w)\ge .5005\sum_{\mathrm{cyc}} T_{ij}.
```
所以达到这个统一系数时，每份第二墙还剩一半。同样可用于只收三笔的版本，先前的同时系数约为 $`.34577`$。

**形状判据。** 对[一条纯投影边的问题](README.md)，取纯边为 $`w\to x`$。以下任一条即可：
```math
 \begin{aligned}
 T_{yz}&\le C_z+C_x+.001(T_{xy}+T_{zw}),\\
 T_{xy}+T_{zw}&\le C_y+C_w+.001 T_{yz}.
 \end{aligned}
```
原核或只在收款项中用折扣核均可。特别地，若每根坏 $`z`$ 线的 $`w`$ 坐标加上右侧坏线长度至少为 $`.64y`$，第一条成立；因为 $`K^y_p\le .64y`$，见[逐行递推 §1](../../recursive-transfer/chain.md)。更简单的条件是 $`S`$ 上 $`w\ge.64y`$；此时不限制 $`x,z`$ 的相对大小。

**权表判据。** 沿用[五维实价应用 §§2–3](one-free-row.md)的归一化、必需环流量 $`U_k`$ 及有效角度比例 $`\eta'_{ij}`$。采用原图时，未决的每个 $`U_k\gt0`$ 对应四环若满足
```math
 \boxed{\max(\eta'_{xy},\eta'_{zw})+\max(\eta'_{yz},\eta'_{wx})\le1.001,}\qquad (2)
```
就对所有形状通过，其他环照旧。因为可给 (1) 和旋转版各取一种统一的非负份额，份额和为 1，足以逐项盖住所需系数。特别地，允许两条相对边完全不受限，另两条均至多 $`.001`$。直接由该文的 $`\eta_{ij}\le a_{ii}^{1/p}/[(1-1/p)q_{ij}]`$，后两行满足 $`a_{ii}^{1/p}\le .001(1-1/p)q_{ij}`$ 就够。注意是**相对**两条；并非把单角度定理重新分配两次。

## 2. 按两根坐标的大小决定谁收、谁捐

在 $`S`$ 内一占据点，实际 $`x,y,z,w`$ 线长依次记作 $`l,s,r,h`$。对任意 $`i\to j`$，记 $`R_j`$ 为 $`x_j`$ 加上底集 $`D_i`$ 中同一根 $`j`$ 线在该点右侧的长度，$`\delta_j=\log(R_j/\ell_j)`$，$`\ell_j`$ 是实际 $`j`$ 线长。则 $`R_j\ge\max(x_j,\ell_j)`$，且
```math
 P_0=\int_S\mathcal P,\qquad
 \mathcal P=R_y/l+R_z/s+R_w/r+R_x/h-4\ge\sum_j\delta_j\ge0.
```
前式是 $`B(J)=\int_J(t+|J\cap(t,\infty)|)\,dt`$ 沿被投影的线均摊；后式用 $`a-1\ge\log a`$ 并消去循环项。

给 $`y`$ 行使用的点价定义为
```math
 Y=\begin{cases}\mathcal P-\delta_x,&z\le x,\\ \delta_z,&z>x.\end{cases}
```
给 $`w`$ 行的点价按 $`x,z`$ 互换、$`y,w`$ 互换定义。两者非负，几乎处处**恰好合计为 $`\mathcal P`$**。下证
```math
 \int_S Y + C_y\ge1.001T_{xy}.\qquad (3)
```
对另一组套同一证明即得 (1)。

固定 $`x,w`$，把所有长度同除以 $`x`$，故以下写 $`x=1`$；恢复后平片两边同乘 $`x^2`$。记真实 $`y`$ 行为 $`I_z`$，非空、坏行的 $`z`$ 集分别为 $`D,E`$，$`L=|D|\gt0,\ b=|E|`$。有 $`r\le L,\ R_z\ge L`$，$`R_y\ge q:=s+|(0,y)\setminus I_z|`$。令
```math
 \chi(r)=\inf_{m\ge1}\bigl(2\sqrt{m/r}-\log m\bigr)=
 \begin{cases}2/\sqrt r,&r\le1,\\2-\log r,&r\ge1.\end{cases}
```
极小点 $`m=\max(1,r)`$。在 $`z\le1`$ 的占据点，
```math
 Y\ge L/s+\log q-3+\chi(L)+[\chi(r)-\chi(L)].\qquad (4)
```
理由是 $`q/l+\log(l/R_x)\ge1+\log(q/R_x)`$，$`R_w/r+R_x/h\ge2\sqrt{R_x/r}`$。方括号前的部分逐点非负：$`\chi(L)\ge2-\log L,\ q\ge s`$。在 $`z\gt1`$ 的点，则
```math
 Y=\delta_z\ge\log(\max(1,L)/r).
```
将 $`B(E)`$ 分给每根坏行的金额为 $`z+|E\cap(z,\infty)|\ge b`$。对 $`z\gt1`$ 的坏行只用自身这笔就够，因为 $`1.001\omega_p(v)\le.895\lt1`$。这些行仍可捐出 $`Y`$，但不再动用其第二墙。

## 3. 早列给空点，晚列给占据点

设 $`0\lt\tau\le.38`$，按 §5 取值。令 $`g(y)`$ 为在 $`y`$ 处仍有占据的**好**行的 $`z`$ 总长。因为好行都是初始段，$`g`$ 非增。称 $`g(y)\ge\tau L`$ 的列为早列，其余为晚列。

* 早列上 $`r\ge\tau L`$。每个占据点至少能从 (4) 的方括号或高 $`z`$ 的捐款拿出 $`\min\{\chi(r)-\chi(L),\log(\max(1,L)/r)\}`$。乘 $`r`$ 均摊到 $`D`$ 内缺席的 $`L-r`$ 长度上，每个空点都得到至少
  ```math
  A=\begin{cases}
  \min\left\{\dfrac{2\sqrt\tau}{(1+\sqrt\tau)\sqrt L},
           \dfrac{\tau\log(1/(\tau L))}{1-\tau}\right\},&L\le1,\\
  \dfrac{\tau\log(1/\tau)}{1-\tau},&L\ge1 .
  \end{cases}\qquad (5)
  ```
  确实，$`L\le1`$ 时第一项来自 $`r(\chi(r)-\chi(L))/(L-r)`$，随 $`r`$ 递增；$`r\log(1/r)/(L-r)`$ 导数符号为 $`-\log r-1+r/L\ge0`$。$`L\ge1`$ 时用 $`\chi(r)-\chi(L)\ge\log(L/r)`$ 后同理。满列无须分配。
* 晚列上 $`r\le u=\min(L,b+\tau L)`$。故低 $`z`$ 坏行每个晚段占据点可从 (4) 方括号拿 $`\chi(u)-\chi(L)`$。好行的晚段余量不用。

现在固定 $`z\le1`$ 的坏行 $`I=I_z`$。记 $`t=|I\cap(0,1)|,\ d=1-t,\ e=|I\cap(1,\infty)|,\ s=t+e`$。若 $`d=0`$ 或 $`t=0`$ 无须角度。把 $`(0,1)\setminus I`$ 的空点按从左到右的累计空长编号 $`a\in(0,d)`$；相应空点右侧至 1 的占据长记为 $`v(a)`$，它非增。沿整行积分 (4) 方括号前的部分，至少得到
```math
 Q_L(s)+\int_0^d\frac{v(a)+e}{s+a}\,da,\qquad
 Q_L(s)=L+s(\log s-3+\chi(L))\ge0.
```
因为把 $`\log(q/s)`$ 展成对前方空长的积分，交换积分次序后每个空点见到的右侧全长正是 $`v(a)+e`$；1 以后的空点只增加收入。

把两个非增函数 $`v(a)+e,1/(s+a)`$ 的乘积平均用各自平均的积下界。此步是对**全部**空长做一次，再分别对早、晚空段用凹性上界角度平均。记 $`P=9.411`$，
```math
 \Omega(v)=.895[1-(1-v)^P]\ge1.001\omega_p(v).
```
设一段的 $`v(a)`$ 均值为 $`v`$，定义
```math
 \begin{aligned}
 R_L(t,v,e)
 &= d\Omega(v)-Q_L(s)-(v+e)\log((1+e)/s)\\
 &=d\Omega(v)-L-(t-v)\log(t+e)-(v+e)\log(1+e)
            +(3-\chi(L))(t+e),\\
 M_L(a)&=\min_{\tau L\le u\le L}
      \{u-\tau L+a[\chi(u)-\chi(L)]\}.
 \end{aligned}\qquad (6)
```
于是足证，对 $`0\le v\le t\le1,\ e\ge0,\ t+e\gt0`$，
```math
 \boxed{\text{早：}\ R_L(t,v,e)\le d A,\qquad
        \text{晚：}\ R_L(t,v,e)\le M_L(v+e).}\qquad (7)
```
确切地说，总需求扣 (4) 的基准后至多是两个 $`R_L`$ 以各段空长占 $`d`$ 的比例做的加权平均。早段获得的是早空长乘 $`A`$。若有晚空段，则晚空点右侧的全部占据都在晚列，$`v+e`$ 不超过本行晚列占据总长。晚段右侧将实际 $`u=\min(L,b+\tau L)`$ 代入，至多是第二墙 $`b`$ 加实际晚列收入。乘上晚空长比例不会超支。空段为空时略去该项。故 (7) 蕴涵 (3)。

## 4. 消去超出单位段的长度

下文用到 $`\Omega(v)\le9v`$ 以及 $`\Omega(v)-v\lt.59`$。后者的最大点在 $`1-v=(.895P)^{-1/(P-1)}\lt.777`$，最大值至多 $`-.105+(1-1/P)\cdot.777`$。

**早段。** 始终有 $`\log((1+e)/s)\ge d/(1+e)`$，所以 $`R_L\le d(\Omega(v)-v)`$。只要 $`A\ge.59`$ 即可；其他分段均有 $`L\le4/9`$，此时 $`\chi(L)\ge3`$，(6) 的第二行随 $`e`$ 非增，故只验 $`e=0`$。

**晚段，$`L\le1`$。** 令 $`a=v+e`$，$`u`$ 为把 $`a^{2/3}`$ 截在 $`[\tau L,L]`$ 中的值，即 (6) 中最小值的取点。则
```math
 \partial_e(R_L-M_L)=3-\chi(u)-\frac{t-v}{s}
                          -\frac a{1+e}-\log(1+e).\qquad (8)
```
分段端点用连续性。最后两项合计至多 $`-\min(a,1)`$，因为 $`\log(1+e)\ge e/(1+e)`$。

* $`u\le4/9`$ 或 $`a\ge1`$ 时，(8) 非正。若 $`u\gt4/9`$ 且 $`a\le1/2`$，由 $`\tau L\le.38`$ 得 $`u\le a^{2/3}`$，故 $`3-\chi(u)\le3-2a^{-1/3}\le a`$；最后一步用 $`a(3-a)^3\le(1/2)(5/2)^3\lt8`$。若 $`a\ge1/2,\ L\le.64`$，则 $`3-\chi(u)\le1/2`$。这些情况下只需比较 $`e=0`$，或用下一项的直接估计。
* 若 $`a\ge1/2,\ .64\le L\le1`$，则 $`a/(1+e)\ge1/3`$，故
  ```math
   R_L\le(1-v)(\Omega(v)-1/3)_+
    \le\max_{0\le z\le1}(17z/30-.9z^{11})
    =\tfrac{17}{33}(17/297)^{1/10}<.39 .
  ```
  另一侧
  $`M_L(a)\ge M_L(1/2)=3\cdot2^{-2/3}-\tau L-1/\sqrt L\gt.396`$，
  因 $`2^{-2/3}\in[\tau L,L]`$，对 $`L`$ 递增，取 $`L=.64,\ \tau=.38`$ 即可。

**晚段，$`L\ge1`$。** 此时 $`\tau=.38`$。由 $`\chi(u)-\chi(L)\ge\log(L/u)`$，把 $`u/L`$ 写成 $`j`$，有
```math
 M_L(a)\ge m(a)=\min_{\tau\le j\le1}\{j-\tau-a\log j\},
 \quad j_*=\min(1,\max(\tau,a)).
```
若 $`s\le1`$，$`Q_L(s)=L-s+s\log(s/L)`$ 在 $`L=1`$ 最小。若 $`s\ge1`$，先用 $`Q_L(s)\ge0`$，再把 $`e`$ 降到 $`1-t`$：$`m(v+e)`$ 非减，且 $`(v+e)\log(1+d/s)`$ 也非减（导数至少 $`d/(s+d)-(v+e)d/[s(s+d)]\ge0`$）。此时 $`Q_1(1)=0`$。故只须检查 $`R_1\le m(a)`$，$`s\le1`$。

$`s\lt.05`$ 时 $`Q_1(s)\gt.95-.05\cdot3\gt9s`$，直接成立。$`s\ge.05`$ 时
```math
 \partial_e(R_1-m)\le 1-a-(t-v)/s+\log j_* .
```
若 $`a\ge\tau`$，用 $`\log a\le a-1`$ 即可。若 $`.04\le a\le\tau`$，用 $`\log\tau\lt-.96`$；若 $`a\lt.04`$，则 $`(t-v)/s=1-a/s\ge.2`$。因此导数非正，只须验 $`e=0`$，或回到已证的 $`s=.05`$。

## 5. 剩下一个二维连续证书

现在 $`e=0`$。取下表的 $`\tau`$，共用端点可任选相应的一档。$`L\ge1`$ 使用上节最后一段，按 $`L=1`$ 和 $`m(v)`$ 检验。

| $`L`$ | $`\tau`$ | $`L`$ | $`\tau`$ |
|---|---:|---|---:|
| $`(0,.165]`$ | .038 | $`[.63,.75]`$ | .27 |
| $`[.165,.188]`$ | .055 | $`[.75,.85]`$ | .31 |
| $`[.188,.245]`$ | .068 | $`[.85,.92]`$ | .35 |
| $`[.245,.40]`$ | .13 | $`[.92,1]`$ | .38 |
| $`[.40,.63]`$ | .25 | $`[1,\infty)`$ | .38 |

**两段尾界。** 若 $`L\le.01`$，用 $`\Omega(v)\le9t`$ 可得
```math
 R_L(t,v,0)\le-L+(12-2/\sqrt L)t-t\log t
 \le-L+\exp(11-2/\sqrt L)<0.
```
最后比较 $`11-2/\sqrt L-\log L`$ 的单调性和 $`.01`$ 处的值。

若 $`.7\le L\le1`$ 且 $`v\le.001`$，晚段有 $`M_L(v)\ge .9v`$，因为取点为 $`\tau L`$ 且 $`-\log\tau\gt.96`$；对于 $`m(v)`$ 也成立。此时 $`Q_L(t)\ge .03(1-t)^2`$：当 $`t\le1/2`$，$`Q_L(t)\ge Q_{.7}(.5)\gt.03`$，由分别对 $`L,t`$ 求导得出；当 $`t\ge1/2`$，
```math
 Q_L(t)\ge 3t^{2/3}-3t+t\log t\ge t(\log t)^2/6
```
用 $`e^{-\log t/3}`$ 的二次展开。故 $`R_L(t,v,0)\le9vd-.03d^2\le675v^2\lt.9v`$（$`v=0`$ 时非严格）。

**其余闭盒。** 对 $`L\in[l,h],\,v\in[a,b]`$，用
```math
 \Omega(v)\le W(b)=.895\left[1-\frac{(1-b)^{10}}{1-.589b}\right],
```
由 $`(1-b)^{.589}\le1-.589b`$ 得出。置 $`D\le2/\sqrt h`$ 为有理下界。只须在 $`a\le t\le1`$ 比较下表给出的
```math
 f(t)=(1-t)w+(3-D)t-(t-a)\log t\ \le\ c_0 .
```

| 分支 | $`w`$ | $`c_0`$ |
|---|---|---|
| 早 | $`W(b)-A(h)`$ | $`l`$ |
| 晚 | $`W(b)`$ | $`(1-\tau)l+\min_{\tau l\le u\le h}(u+2a/\sqrt u)-aD`$ |
| $`L\ge1`$ 的晚段 | $`W(b)`$ | $`1+m(a)`$，此时 $`D=2`$ |

早段用 $`A`$ 随 $`L`$ 非增及它的有理下界；若 $`w\le a`$ 直接用 $`R_L\le d(\Omega(v)-v)`$。晚段先取 $`M_L(v)\ge M_L(a)`$，再将剩余项中的 $`-(t-a)\chi(L)`$ 用 $`-(t-a)D`$ 放大，故表中减去 $`aD`$ 方向正确。最小值的取点为将 $`a^{2/3}`$ 截入所列区间。

$`f`$ 凹。任选有理切点 $`t_0\gt0`$，用
```math
 f(t)\le (1-t)w+(3-D)t-(t-a)\log t_0+(t_0-t)(1-a/t_0)
```
只查该仿射式在 $`a,1`$ 的值。切点可用浮点提议，不用它作认证；实际比较均为有理数，$`-\log t_0`$ 取上界。未过则二分，连同两段尾界覆盖全部参数。这证明了 (7)、(3)、(1)。

[复算脚本](verify_rise.py) 仅用 Python 标准库，复用 [one-angle](verify_one_angle.py) 的整数根界和[定向对数运算](../../finite-threshold/ramp_constants.py)。默认覆盖 10,531 个闭盒，加密两次后 42,124 个。连续标量证书和解析几何推导合用；不是靠有限形状搜索证明全称命题。

~~~sh
python -B verify_rise.py
python -B verify_rise.py --refine 2
~~~

## 6. 还剩下哪些钱可给第三个方向

(4) 的点估计并未花光全部 $`Y`$。可以把余额也显式留给中间角度。以下各个量**用原始尺度**。写 $`\xi(a)=a-1-\log a`$，$`L`$ 是固定 $`x,w`$ 后的非空 $`y`$ 行投影在 $`z`$ 上的长度，$`q=s+|(0,y)\setminus I_z|`$。当 $`z\le x`$，定义
```math
 Z_y=\xi(L/s)+\log(q/s)+\log(L/r)+G(x/r),\quad
 G(t)=\begin{cases}2(\sqrt t-1)-\log t,&t\ge1,\\0,&t<1.\end{cases}
```
它就是 (4) 右侧恢复尺度，且逐项非负。$`z\gt x`$ 时取 $`Z_y=\log(\max(x,L)/r)`$，仍是所需的全部捐款。$`Z_w`$ 用同一轮换定义。因 §§2–5 只用了这些下界，故 (3) 中可用 $`Z_y`$ 代替 $`Y`$，另一方向也一样。

设 $`\mathcal R=\mathcal P-Z_y-Z_w`$。在 $`z\lt x`$ 区域，令 $`L'`$ 为固定 $`z,y`$ 后的非空 $`w`$ 行投影在 $`x`$ 上的长度。直接展开得
```math
\begin{aligned}
 \mathcal R={}&\xi(R_y/l)+\log(R_y/q)+(R_z-L)/s\\
 &+\delta_w+\log\!\frac{R_x}{\max(z,L')}\\
 &+\xi(R_w/r)+\xi(R_x/h)-G(x/r).
\end{aligned}
```
前两行各项非负。末行也非负：若 $`x/r\ge1`$，因 $`(R_w/r)(R_x/h)\ge x/r`$，对两数用算术几何平均，再用 $`2(\sqrt t-1)-\log t`$ 在 $`t\ge1`$ 非减；否则只须 $`\xi\ge0`$。$`x\lt z`$ 区域轮换，等号集为零测集。因此 (1) 右侧还可加上 $`\int_S\mathcal R`$。第一条形状判据可放宽至
```math
 T_{yz}\ \le\ C_z+C_x+\int_S\mathcal R+.001(T_{xy}+T_{zw}).
```
这个判据没有再向同一张低维平片收一次全部主投影。尚未证明所有形状都满足它；它也只是一条充分条件。

**按实际需要再减。** 在每个固定 $`x,w`$ 的平面中，先按 §2 归一到 $`x=1`$。把 $`1.001K_p^1(I_z)`$ 严格超过本行第二墙点价的坏行称为申请行，它一定在 $`z\lt1`$。定义 $`J=\chi(r)-\chi(L)`$，$`F=L/s+\log q-3+\chi(L)`$。只需以下点费：
```math
 \widehat Z_y
 =\mathbf1_{\rm 申请行}F
 +\mathbf1_{\rm 晚列且申请行} J
 +\mathbf1_{\rm 早列} A(L-r)/r.
```
第一项以外，申请行仍取本行第二墙；非申请行单用自身第二墙即可。最后一项无论 $`z`$ 多大都只定量支付早列缺席点，满列收零。§3 的转账证明给出 $`0\le\widehat Z_y\le Z_y`$ 以及 $`\int_S\widehat Z_y+C_y\ge1.001T_{xy}`$。采用同一轮换得到 $`\widehat Z_w`$。于是上面的 $`\mathcal R`$ 还可增至 $`\mathcal P-\widehat Z_y-\widehat Z_w`$。这是更细的可检查条件，尤其不必让从未申请的晚列格子预先支出全部估价。
