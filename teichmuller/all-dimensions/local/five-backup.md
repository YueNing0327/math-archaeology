# 五维下界：在八次幂处仍保证全形状盒最优

**研究手稿，含有理区间证书，未经过同行评审或形式化验证。** 对[原问题](README.md)的全部严格正系数表，本文给出
```math
 \boxed{\quad 8\le p_5\le R_5,\qquad
 9.410891279546<R_5<9.410891279548 .\quad}
```
上界及数字包围沿用[矩形台阶](../../high-limit/rect-limit.md)与[矩形程序](../../high-limit/rect_limit.py)。正向只验证给定指数 $`p=8`$，再用[指数单调性](../../high-limit/threshold.md)，不声称 $`p_5=R_5`$。结合[六维结果](six-next.md)，固定 $`p=8`$ 时，直到五维每张表都有最优盒，六维开始存在严格正反例。

主要改动是把六维的负向报价向上抬一点，但要同时保留两条继承条件。第一条是**每处的附加斜率不小于旧版**；这样非负参数几何核反而可以继续使用旧证书。第二条是高斜率处的下降速度不能太快；这让旧格斜率包络也能沿用。五维的环比六维短一条，因而有空间做这次改价。

## 1. 抬高一条斜率曲线

取 $`p=8,\ \gamma=7/8,\ n=5,\ r=n-2=3`$，用
```math
 c=\log 2,\qquad d=.157,\quad A_0=2c/d,\quad
 M=1.0472,\quad F=1+M,\quad Q=1.04715 .
```
前缀错位费 $`\delta`$、修正长度 $`L`$ 和几何高度 $`v=\delta/(2c)`$ 均按[六维](six-next.md)，$`A_M`$ 仍为指数补差在 $`\log F`$ 处的切线延续（负侧取零）。改用
```math
 \begin{gathered}
 \Psi(w)=1+w+A_M(w)-B(-w),\quad B(t)=\int_0^t m(x)\,dx,\quad H(t)=t+B(t),\\
 a=.37,\qquad b=.22/3,\quad K=.52,\quad k=.38,\quad s=.05,\\
 m_1=a-b,\qquad j=m_1+K/2,\qquad T=(j+s)/k,\qquad T_2=(Q+s)/k,\\
 m(t)=\begin{cases}
 0 & t\le0,\\
 at^2-bt^3 & 0\le t\le1,\\
 m_1+K(t-1)&1\le t\le1.5,\\
 j &1.5\le t\le T,\\
 kt-s&T\le t\le T_2,\\
 Q &t\ge T_2 .
 \end{cases}
 \end{gathered}\qquad (1)
```
本页 $`T_2`$ 仅指最后的接点。所有小数都是精确有理数。这里 $`m`$ 连续非减，$`0\le m\le Q\lt M`$，光滑段 $`0\le m'\le K`$，且 $`t\gt1.5`$ 时 $`m'\le k`$。因 $`Q/(2K)\gt1`$，用[六维法向稿式 (3)](six-normal.md)同一比较有
```math
 0\le B(t)\le\int_0^t\min(Q,Kx)\,dx\le M(t-1+e^{-t})\qquad(t\ge0).
```

## 2. 五维的环和法向

**环。** 沿用[六维精确返回边](six-normal.md) §1，令 $`C(x)=(1+x)\log(1+x)-x`$，$`J(y)=2(e^y-1)-y`$，$`C_{\mathrm{ret}}(x)=\sup_{y\ge0}(xy-J(y))`$，取
```math
 \mathcal B_3(t)=\max_{0\le x\le Q}\{xt-3C(x)-C_{\mathrm{ret}}(x)\}.
```
直接求导，$`\mathcal B_3'`$ 为以下两段再受 $`Q`$ 截断：
```math
 e^{t/3}-1\quad(0\le t\le3c),\qquad
 e^{(t+c)/4}-1\quad(t\ge3c).
```
有 $`m\le\mathcal B_3'`$：

* 第一段中，$`t\le1`$ 时 $`m/t\le m_1\lt1/3`$（零点取极限）。$`1\le t\le1.5`$ 时 $`t/3+t^2/18-m(t)`$ 递减且右端仍正。$`1.5\le t\le3c`$ 时 $`m(t)\le\max(j,kt-s)`$，两者都不超过 $`t/3+t^2/18`$。
* 对 $`t\ge3c`$，有 $`kt-s\le1+(t-3c)/2\le e^{(t+c)/4}-1`$；再用 $`m\le Q`$。

积分得 $`B\le\mathcal B_3`$。普通正步之和记为 $`X`$，返回固定面步长为 $`y`$（内部环取零），负步为 $`-t_i`$。简单环上普通正步至多 3 条。由 $`B`$ 凸非减且 $`B(0)=0`$，及对偶上界与补零 Jensen，
```math
 \sum_i B(t_i)\le B(X+y)\le\mathcal B_3(X+y)
 \le 3 A_M(X/3)+J(y)\le\sum_{\rm 普通正步} A_M(u)+J(y).
```
故环上结算成立。并有 $`B(t)\le 3A_M(t/3)\le e^t-1-t`$。

**法向末端线。** 本段的 $`v`$ 指末端线宽，$`0\lt v\le1`$。目标为
```math
 h(v)=\gamma(1-v)[1-(1-v)^8]/v\le H(t),\qquad
 t=-\log v+\min(c,d(1-v)/v).\qquad (2)
```
令 $`\theta=d/(c+d)\in(.18,.2)`$。当 $`v\ge.6`$，用 $`-v\log v/(1-v)\ge-.6\log(.6)/.4\gt.75`$ 和 $`\gamma\lt.75+d`$ 即得（在 1 取极限）。在 $`\theta\le v\le.6`$ 用 $`d`$ 分支，延伸到稍大的 $`[.18,.6]`$。令 $`g(v)=v[H(t)-h(v)]`$。它一阶连续，光滑段有
```math
 g''(v)=\frac{B''(t)(1+d/v)^2-1-B'(t)}v+63(1-v)^7
 \le(4K-1)/.18+63\cdot.82^7<26 .
```
[定向证书](verify_five_backup.py)用各闭区间两端的较小值减 $`26(\Delta v)^2/8`$，20 个区间所得余量均 $`\gt.0005`$，因为 $`g(v)-13v^2`$ 凹。

对 $`v\le\theta`$ 写 $`u=t=\log(2/v)\gt\log10`$，令 $`f(u)=h(2e^{-u})`$。[七维短段](seven-normal.md) §3 的二等分梯形比较在本档仍给出凹性：只须验
$`(5/4)^7+2(9/8)^7\lt3+4\cdot8/5`$。取 $`u_c=\log(2/.1075)`$。直接比较 $`f(u_c),f'(u_c)`$ 以及对数的定向界，得到
```math
 u_c<3,\quad 1+Q-.003<f'(u_c)<1+Q,\qquad
 (1+Q)u_c-f(u_c)-[QT_2-B(T_2)]-.003\cdot.7>.026.
```
故用 $`f`$ 的上切线，斜率换成 $`1+Q`$ 时至多损失 $`.003\cdot.7`$，得
```math
 f(u)<(1+Q)u-[QT_2-B(T_2)]-.026\le H(u)-.026.
```
最后一步是 $`B`$ 的末段支撑线。这就证明了 (2)。

**不规则线。** 用 [actual.md §3](actual.md) 的仿射前缀弦 $`a_0 x+b_0`$，写 $`\xi=-\log x+a_0+b_0/x`$，$`z=b_0/x`$。和[六维弦估计](six-normal.md) §4 一样，$`ze^z\le d e^{\xi+d}`$，$`z\le c+d`$。当 $`\xi\le1`$ 有 $`z\lt.38`$；当 $`\xi\le1.5`$ 有 $`z\lt.53`$。因此：
```math
 B''(\xi)(1+z)^2\le
 \begin{cases}
 K(1+.38)^2<1,&0\le\xi\le1,\\
 K(1+.53)^2<1+m_1,&1\le\xi\le1.5,\\
 k(1.851)^2<1+j,&\xi\ge1.5 .
 \end{cases}
```
在光滑段均小于 $`1+B'(\xi)`$，故 $`xH(\xi)`$ 凹。与 (2) 及 [actual.md 式 (5)](actual.md) 合用，得实际行和所有合并行的法向条件 (N)。

## 3. 第一层切向

采用[六维旧格与新线退费](six-normal.md) §5：它只用 $`B`$ 凸非减、一阶连续、$`B(t)\le e^t-1-t`$，以及该节末尾的单变量比较。于是对旧线占比 $`\beta`$，令
```math
 \xi=\min(c,d(1-\beta)/\beta),\qquad T_\beta=-\log\beta+\xi,\qquad m_\beta=m(T_\beta).
```
当 $`.05\le\beta\le.998`$，检验
```math
 (1+\xi)m_\beta+\tfrac12(m_\beta-\beta)_+^2
 \le\beta-1-\log\beta+B(T_\beta).\qquad (3)
```
两边均随 $`\beta`$ 非增，逐片取左式左端、右式右端即可。默认 2,169 个闭区间，右减左余量均 $`\gt5\cdot10^{-9}`$。
$`\beta\le.05`$ 时不用退费，因 $`(1+c)Q\lt\log20-.95`$。当 $`\beta\ge.998`$，置 $`x=1-\beta`$，用
$`T_\beta\le(1+d)x/(1-x)`$、$`m_\beta\le aT_\beta^2\lt\beta`$ 和
```math
 \left(1+\frac{.002d}{.998}\right)a\left(\frac{1+d}{.998}\right)^2<\frac12
```
即得 $`(1+\xi)m_\beta\le x^2/2\le\beta-1-\log\beta`$。故第一层的切向面导数至多为 2，合用 (N) 得到 [paths.md 式 (5)](paths.md)。

## 4. 小段为什么不需重制几何表

将[六维法向](six-normal.md)的拼接负价另记 $`B_6`$。本档有
```math
 m(t)\ge B_6'(t),\qquad
 m(t)-m(t-\Delta)\le.067+.38\Delta
 \quad\text{当 }m(t)>j,\ \Delta\ge0.\qquad (4)
```
第一式按段证明：

* $`t\le1`$ 直接比较两个三次式。其后至 $`1.5`$，本档起始斜率 $`m_1\gt.29`$，增长率 $`.52`$ 大于原来的 $`K_1`$，旧坡先进入平台，故不等式保持。
* $`t\ge1.5`$，本档的 $`j\gt.535`$，$`T`$ 先于旧价离开平台的时间 $`4\log(1.535)`$。旧价的两段指数斜率均不超过 $`kt-s`$：逐段作凸函数与直线之差，只需检验 $`4\log(1.535),4c,5\log(1+Q)-c`$。其后均在帽 $`Q`$。

第二式令 $`L(t)=m(t)-kt`$。在 $`[0,1]`$ 它凸，取 $`.63`$ 处切线可知 $`L\gt-.116`$；其后至 $`1.5`$ 递增，再降到 $`-s`$。在 $`[T,T_2]`$ 上恒为 $`-s`$，再往右递减。若 $`m(t)\gt j`$，必有 $`t\gt T`$。此时若 $`t-\Delta\le T_2`$，则 $`L(t)-L(t-\Delta)\lt.116-s\lt.067`$；否则差非正，即得 (4)。另有 $`(M-j)/1.851\gt.52-.38`$，所以低斜率部分也符合[旧格包络](six-small-slope.md)的条件。按[小段说明](five-backup-small.md)，第一式让负标签几何上界只降不升，第二式保留正标签所需的同一退费。

## 5. 两层合计、回到实际端点

非初始线令 $`v=\delta/(2c)`$、$`l`$ 为原长。采用
```math
 \alpha=.65,\qquad A=11.68,\qquad
 w(l-v,y)+\alpha w(Av,y)+(1-\alpha)w(0,y).
```
[物理端点](ten.md)允许的份额至少为 $`[(A_0+2)^8+A_0^8-1]/A^8\gt.65301244`$，故此支付成立。按[逐片换尺度](seven-next-scale.md)在同一被积量内取分界，沿用[六维大段式 (1)](six-large.md)，其中高度核指数及系数均换成本档：

* [小相对价](five-backup-small.md)取无穷分界，覆盖 $`0\lt z\le2.78`$。默认 23 个闭片，按 $`hv`$ 归一的余量大于 $`.02068`$。
* [大相对价](five-backup-large.md)使用更新后的[高度核双熵表](five-backup-large-height.md)，覆盖 $`z\ge2.78`$。默认 2,124 盒，余量至少 $`2.50584\cdot10^{-7}`$，另有解析尾界。

由此平片比较对所有正相对价均成立。令 $`z\to\infty`$ 得单独投影上界，恢复归一化尺度、乘回权重并取期望得到真实行预算，详见[六维合并段](six-next.md)末节。再依[固定面合并及拆环](README.md) §§2.2–2.3，用本文的法向与五维环比较，得面片判据要求的不等式。故对全部严格正系数表，$`p=8`$ 时存在一个全局最优轴平行盒。

[复算入口](verify_five_backup.py)默认检查本页局部报价，带参数则同时检查旧几何表、五维两段及新高度核系数。

~~~sh
python -B verify_five_backup.py --all
python -B verify_five_backup.py --all --refine 2
~~~

大段中的浮点数仅用于提议参数；通过条件均为有理数或定向整数区间比较。几何归约及对偶论证不由程序代证。
