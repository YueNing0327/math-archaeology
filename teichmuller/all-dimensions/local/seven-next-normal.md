# 七维的拼接负价：把前缀空隙单价降到 .1591

**局部结论。** 对 $`n=7,\ 1\lt p\le R_7`$，取
```math
 c=\log2,\qquad .1591\le d\le1/6,\qquad
 .7748\le M\le1,\qquad F=1+M .
```
下面的同一份价格满足法向条件 (N)（含任意合并行）、环引理、第一层压底图的切向导数界、负价指数预算，以及[跨层配对](nine-marginal.md)所需的边际落差界 $`\mu=.48`$。这些条件不单独给出一般形状的七维门槛，[分离估计的障碍](seven-barrier.md)仍然适用。原来的 $`d=1/6,\ F=1.776`$ 也在此范围，但负价函数已经改变。

## 1. 先加速，再沿直线接到环的上界

写
```math
 C_r(a)=r[(1+a)\log(1+a)-a],\qquad
 A_m(u)=\max_{0\le a\le m}\{au-C_1(a)\},\qquad A=A_M .
```
设
```math
 Q=.7748,\quad j=.398,\quad K=.355,\quad
 t_1=5\log(1+j),\quad t_2=5\log(1+Q),\quad
 t_0=C_5(j)/j-j/(2K),\quad t_a=t_0+j/K .
```
取
```math
 B(t)=
 \begin{cases}
  \displaystyle\max_{0\le a\le j}\{a(t-t_0)-a^2/(2K)\},&t\le t_1,\\
  5 A_Q(t/5),&t\ge t_1 ,
 \end{cases}
 \qquad
 H(t)=t+B(t),\quad
 \Psi(u)=1+u+A(u)-B(-u).
 \qquad (1)
```
这里 $`.323\lt t_0\lt.324`$ 且 $`1\lt t_a\lt t_1\lt t_2`$。负侧附加斜率依次为
```math
 B'(t)=
 \begin{cases}
 K(t-t_0)_+,& t\le t_a,\\
 j,&t_a\le t\le t_1,\\
 e^{t/5}-1,&t_1\le t\le t_2,\\
 Q,&t\ge t_2.
 \end{cases}
```
在 $`[t_a,t_1]`$ 上 $`B(t)=jt-C_5(j)`$，正是右支在 $`t_1`$ 的切线。因此 $`B`$ 凸且一阶连续，光滑段内 $`0\le B''\le K`$，用到 $`(1+Q)/5\lt K`$。

对 $`0\lt a\le j`$，$`T(a)=C_5(a)/a-a/(2K)`$ 的导数
```math
 T'(a)=\int_0^1 s\left(\frac5{1+as}-\frac1K\right)ds
```
递减，且 $`jT'(j)=t_1-t_a\gt0`$。故 $`T(a)\le t_0`$。在 (1) 中逐条比较仿射函数可得
```math
 \boxed{B(t)\le 5 A_Q(t/5)\le5A(t/5)\quad(t\in\mathbb R).}\qquad (2)
```
由 $`A`$ 凸、$`A(0)=0,\ A'\le1`$，故[原环引理](actual.md) §4 适用，回到固定面的步仍保留 $`2/L_i`$ 的实际报价。

## 2. 法向

沿用[七维矩形定位](seven-normal.md) §§3–4 的独立结论：
$`7.140\lt R_7\lt7.141`$，矩形公切线的附加斜率 $`q_*`$ 满足 $`.7744\lt q_*\lt Q`$，且 $`f_{R_7}(u)=h_{R_7}(2e^{-u})`$ 在 $`u\ge\log10`$ 上凹。其中
```math
 h_p(v)=(1-1/p)(1-v)[1-(1-v)^p]/v,\qquad
 t(v)=-\log v+\min\{c,d(1-v)/v\}.
```
矩形阈值及其公切线与此处选取的辅助价格无关。对 $`v\le\theta=d/(c+d)\lt.2`$，有 $`t=\log(2/v)\gt\log10\gt t_1`$。因此
```math
 h_p(v)\le f_{R_7}(t)\le (1+q_*)t-C_5(q_*)\le H(t) .
```

在 $`v\ge\theta`$ 上只需验 $`P=7.141,\ d_0=.1591`$，把 $`t`$ 换成 $`t_*=-\log v+d_0(1-v)/v`$ 只降低右边。$`v\ge.6`$ 时用 $`-v\log v/(1-v)\gt3/4`$（$`v=1`$ 取极限）、$`\gamma_P=1-1/P\lt3/4+d_0`$。其余只须在稍大的 $`[.18,.6]`$ 证明
```math
 g(v)=vH(t_*)-\gamma_P(1-v)[1-(1-v)^P]\ge0 .
```
在各光滑段，
```math
 g''(v)=\frac{B''(t_*)(1+d_0/v)^2-1-B'(t_*)}{v}
         +(P^2-1)(1-v)^{P-1}
 \le (4K-1)/.18+(P^2-1)\cdot.82^6<18 .
```
故 $`g-9v^2`$ 凹。逐片取两端 $`g`$ 的较小值再减 $`18(\Delta v)^2/8`$，[有理证书](verify_seven_next_normal.py)在 31 个闭区间上得到全段 $`g\gt5\cdot10^{-6}`$。

对不规则线沿用 [seven-normal.md §5](seven-normal.md) 的两端弦，仿射错位费写作 $`a_0x+b_0`$，则 $`b_0\le d,\ b_0/x\le c+d`$。设 $`\xi=-\log x+a_0+b_0/x\ge-\log x`$。当 $`\xi\le1`$，有 $`K(1+b_0/x)^2\le K(1+3d)^2\lt1`$；当 $`\xi\ge1`$，有
```math
 K(1+b_0/x)^2<K\cdot1.86^2<1+K(1-.324)\le1+B'(\xi).
```
故 $`[xH(\xi)]''=[B''(\xi)(1+b_0/x)^2-1-B'(\xi)]/x\lt0`$。一阶导连续，弦有效，代入 [actual.md 式 (5)](actual.md) 即得 (N)。合并行仍用同一 $`d,M,B`$。

## 3. 切向与负价预算

由式 (2) 有 $`B(t)\le e^t-1-t`$ 对 $`t\ge0`$ 成立。故可用[新线退费](seven-rebate.md)式 (1)。令
```math
 \xi_0=\min\{c,(1-\beta)/(6\beta)\},\quad
 T=-\log\beta+\xi_0,\qquad m=B'(T).
```
因为 $`(1+\xi)B'(-\log\beta+\xi)+B'(-\log\beta+\xi)^2/2-B(-\log\beta+\xi)`$ 随 $`\xi`$ 非减，所有 $`d\le1/6`$ 只须在 $`\xi_0`$ 比较。$`\beta\le.1`$ 直接用旧界 $`\beta-1-\log\beta\ge\log10-.9\gt(1+c)Q`$；$`\beta\ge.8`$ 时 $`T\lt t_0`$。在 $`[.1,.8]`$ 的 243 个闭片上有
```math
 \beta-1-\log\beta+B(T)-(1+\xi_0)m-m^2/2>.001 .
```
验证时前两项合成的 $`\beta-1-\log\beta`$ 和 $`B(T)`$ 取右端下界，扣款取左端上界。由此 [paths.md §2](paths.md) 的切向贡献仍至多 2，配合 (N) 即得该文式 (5)。

又 $`B'(t)\le\min\{Q,K(t-t_0)_+\}`$，且 $`t_0+Q/(2K)\gt1`$。按 [lower.md 式 (2)](lower.md) 的导数比较，
```math
 B(t)\le Q(t-1+e^{-t})\le M(t-1+e^{-t})\qquad(t\ge0) .
```

## 4. 边际上界：保留负价末段的准确斜率

沿 [nine-marginal.md §1](nine-marginal.md)，对嵌套填充 $`X\subseteq Y`$ 比较填入同一格的边际。置
```math
 z=\log(\ell_Y/\ell_X),\quad r=e^{-z},\quad U=1.86,\qquad
 V=1+(U-1)r,\qquad T=z+U-V.
```
此处 $`T`$ 是标签自变量增加量的上界。因为 $`1+c+d\lt U`$，原推导中的 $`J=(U-1)(1-r)`$、$`U-J=V`$ 仍适用。具体说，线性部分至多 $`-z`$；若一旧格的附加斜率为 $`m=\Psi'-1`$，而新斜率至少为 $`h\in[0,m]`$，则平均前该格的附加差额至多 $`Um-rVh`$。这是用 $`x_Y\ge x_X-J`$ 和 $`m-rh\ge0`$，不要求两份最优前缀相同。

若旧自变量非负，斜率只会增加，取 $`h=m`$，得上界 $`U-z-rV`$。若旧自变量负，$`0\le m\le Q`$。由 $`B''\le K`$ 可取 $`h=(m-KT)_+`$，于是差额（含 $`-z`$）至多
```math
 D_m(z)=Um-z-rV(m-KT)_+ .
```
它随 $`m`$ 非减。下列几点的数值界均为有理区间证明：

* $`U-z-rV`$ 在 $`.65`$ 处的切线斜率为负、截距小于 $`.47`$。
* $`D_Q`$ 在 $`.25,.7`$ 处均小于 $`.478`$，斜率分别为正、负，故这两点以外皆可用此界。
* $`m\le j`$ 时，$`D_j`$ 在 $`.27`$ 处小于 $`.48`$ 且斜率为正；$`z\ge.27`$ 时直接用 $`Uj-z\lt.48`$。

上述切线都是上界。事实上 $`T'=V,\ T''=1-V\le0`$，故 $`(m-KT)_+`$ 为非负非增凸函数；$`rV`$ 亦然，两者的积凸。

只剩 $`.25\le z\le.7,\ m\gt j`$。旧负价的自变量至少为 $`5\log(1+m)`$，新斜率至少为
```math
 h=B'\big(5\log(1+m)-T\big).
```
若新自变量已进入正价，右侧为零，比较仍成立。此处 $`h`$ 关于 $`m`$ 的 Lipschitz 常数至多 $`5K/(1+j)`$；由 $`e^{-.25}5K\lt1+j`$，$`Um-rVh`$ 随 $`m`$ 非减。取 $`m=Q`$，因 $`t_2-T(.7)\gt t_1`$，得到更紧的上界
```math
 D(z)=UQ-z-rV\left[(1+Q)e^{-T/5}-1\right].
```
方括号在本段非负、非增、凸，故 $`D`$ 凹。在 $`.5185`$ 处取切线，其在本段的两个端点均小于 $`.479363`$。验证导数用的是：若 $`D=Um-z-rVh(T)`$，则 $`D'=-1+r(2V-1)h(T)-rV^2 h'(T)`$。

综上，每个嵌套背景的边际落差至多 $`.48`$ 倍新格宽度。按 [nine-marginal.md §3](nine-marginal.md) 在同一纵线上配对，**只扣一次**。对 $`l=|I_y|,\ v=\delta(I_y)/(2c),\ A_0=2c/d`$ 即得
```math
 \boxed{\quad \mathcal H_H^*-\mathcal P(H)
 \ge\mathcal H_{H^\circ}^*-\mathcal P^\circ
       -.48\int\min\{l,A_0v\}\,dy .\quad}
```
这里 $`\mathcal P^\circ`$ 使用原纵线的冻结标签。

## 5. 复算

[verify_seven_next_normal.py](verify_seven_next_normal.py) 仅复用整数区间运算。旧矩形接触的定位见 [verify_seven_normal.py](verify_seven_normal.py)。加密两次后，长线与退费分别用 124、972 个闭区间，连续余量下界分别为 $`6.594492\cdot10^{-6}`$、$`.001433652108`$。边际的三处外段和一处内段由上切线控制，不靠有限采样。

~~~sh
python -B verify_seven_normal.py
python -B verify_seven_next_normal.py
python -B verify_seven_next_normal.py --refine 2
~~~
