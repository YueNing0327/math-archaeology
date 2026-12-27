# 七维的全形状门槛：保留好行独占的宽度

**研究手稿，含有理区间证书，未经过同行评审或形式化验证。** 对[原问题](README.md)的全部严格正系数表，结合[八维以上](eight.md)，得到
```math
 \boxed{\qquad p_n=R_n\quad(n\ge7),\qquad
 \min(R_7,R_n)\le p_n\le R_n\quad(n\ge3).\qquad}
```
具体地，$`7.140519780255\lt p_7=R_7\lt7.140519780257`$。数字包围引自[矩形证书](../../high-limit/rect_limit.py)，不是在数值近似的指数代替真实端点验证下界。固定 $`p=7.14`$，七维仍有普遍盒保证，八维已有严格正反例。本文不决定五、六维的精确值。

[先前的七维障碍](seven-barrier.md)仍成立。那里即使略去第二层的全部高度损失，也要求在坏行比例 $`b`$ 处通过一条只含 $`-2\log b`$ 的标量判据。这里改动的是**保留了哪一部分熵**：坏行错位严重时，好行中不和它相交的那段宽度可能有额外贡献。另在[盒核积分](seven-next-scale.md)内部切换高度积分的分界，不改物理端点的分配。

## 1. 一套物理价格、多个积分分界

取 $`n=7,\ p=R_7`$。下文高度预算覆盖 $`7.140\le p\le7.141`$；法向条件只用于真实端点。用
```math
 c=\log2,\quad d=1/6,\quad A_0=12c,\quad \rho=1/A_0,\quad
 M=.776,\quad F=1+M,\quad \alpha=.70,\quad A=11.14 .
```
$`A`$ 在本文只表示第二层的物理支付倍数；正向价格补差另写 $`A_M`$。小数均为有理数。

* [七维法向和环](seven-normal.md)给出 $`7.140\lt R_7\lt7.141`$，并构造一阶连续的 $`A_M,B`$。$`A_M`$ 在正侧取指数补差至 $`\log F`$ 后沿切线延伸，$`B`$ 取该文的**原二次对偶价**，参数 $`\lambda=3.32`$，斜率帽及起点由矩形接触精确确定。本证明不使用[另一组拼接负价](seven-next-normal.md)。
* [新线退费](seven-rebate.md)以同一 $`B`$ 验证了[第一层投影](paths.md)式 (5)；同时 $`B(t)\le M(t-1+e^{-t})`$，可用[大高度第一层上界](lower.md) §3。
* 固定一根非初始纵线 $`I`$，写 $`l=|I|,\ v=\delta(I)/(2c),\ f=l-v`$，$`\delta`$ 为原来的前缀错位费。最远端之前的空隙总长至少 $`A_0v`$。由[端点加强式](ten.md)末段，
  ```math
    [(A_0+2)^p+A_0^p-1]/A^p>.702527>\alpha .
  ```
  故同一批端点能共同支付 $`w(f)+\alpha w(Av)+(1-\alpha)w(0)`$；初始线只付 $`w(f)`$。这个比例、倍数及原图价格对所有平片和方向固定。
* 在每个平片将两轴同倍缩放，使非空纵线的底长为 1。记坏行底集为 $`\{v\gt0\}`$、长度为 $`b`$，好行为其余非空行。记 $`V_2=\int v`$，$`T_2`$ 为 [paths.md 式 (8)](paths.md) 按原高 $`v`$ 计算的损失。原集和第一层图记为 $`H,H_1`$，$`\mathcal C`$ 见 [lower-small.md](lower-small.md) §1。由[逐片换尺度](seven-next-scale.md)式 (3)，只须对每个相对价 $`z\gt0`$ 和每张平片，找到 $`\eta\in(0,\infty]`$ 使
  ```math
    \boxed{1-\mathcal C(H)-h[1-\mathcal C(H_1)]+D b^2-h_2 T_2+s V_2\ge0.}\qquad (1)
  ```
  $`h,h_2,D,s`$ 取该文的公式。$`\eta`$ 是**固定被积量的下界参数**，不是在已经取过期望的几条行不等式中择优。特别地 $`\eta=\infty`$ 只用第二层加价部分的自身坐标下界。
* $`0\lt z\le2.65`$ 由[原图直接和删层图配对](seven-next-small.md)验证 (1)。以下只处理 $`z\ge2.65`$。空第二层 $`b=0`$ 时 $`H=H_1`$，由第一层非负投影差及 $`0\lt h\lt1`$ 即得 (1)。

## 2. 好行独占部分的熵

用 $`\mathcal H=\int-\beta\log\beta`$ 表示原图横向截长熵，$`\beta`$ 为横线长，$`\mathcal H^*=-\int_H\log L_j\ge\mathcal H`$ 为修正熵。由[换尺度 §4](seven-next-scale.md)，固定 $`C=.90`$，在只取坏行并按 $`dy/b`$ 归一时仍有
```math
 T_2/b\le C\int H_0(u)\,dx,\qquad H_0(u)=-u\log u ,
```
其中 $`u`$ 是一列在坏行中的占比。下文用 $`g`$ 表示该列在好行中的占比，故 $`\beta=(1-b)g+bu`$。若 $`b=1`$，取 $`g=0`$。

大高度系数记为
```math
 a=1-Fh,\quad U=1+a,\quad L_* =1-\tfrac98 Fh .
```
取 $`0\lt L\le L_*`$ 和 $`0\lt N\le L-Ch_2`$；可先舍去 $`(L_*-L)\mathcal H^*`$。对 $`0\lt b\le1`$，置
```math
 P=\min\{L(1-b),N\},\qquad J=\min\{-2L\log b,P/\rho\}.
```
逐列有
```math
 L H_0(\beta)\ge b\big[(1-g)u\,J/2+g(1-u)P+Ch_2 H_0(u)\big].\qquad (2)
```
事实上只需验 $`g=0,1`$。前者由 $`H_0(bu)=uH_0(b)+bH_0(u)`$ 得到。后者用 [eight.md §1](eight.md) 的 $`G(x)=H_0(x)/(1-x)`$，连续延拓 $`G(1)=1`$；其级数给
```math
 G(1-b+bu)\ge1-b+bG(u)\ge P/L+(1-P/L)G(u).
```
乘回 $`Lb(1-u)`$ 即得，因 $`L-P\ge Ch_2`$。该式把好行独占和坏行独占的系数分开了。

当 $`b\lt1`$，独立按条件均匀抽取好行 $`(0,y)`$ 和坏行 $`I`$，分别写
```math
 R=|I\setminus(0,y)|,\qquad S=|(0,y)\setminus I|.
```
试用好行前缀给出 $`v\le R/2+\rho S`$；又 $`R-S=l-y`$，所以
```math
 S\ge\frac{y-(l-2v)}{1+2\rho}.
```
对任何 $`0\le E_0\le(P-\rho J)/(1+2\rho)`$，因 $`S\ge0`$，
```math
 JR/2+PS\ge Jv+(P-\rho J)S
 \ge Jv+E_0[y-(l-2v)] .
```
将 (2) 积分，坏行内的最后一项支付 $`h_2T_2`$。用 $`\int_{\mathrm{good}},\int_{\mathrm{bad}}`$ 表示未作条件归一的积分，得到
```math
 \boxed{\quad L_*\mathcal H^*-h_2T_2\ge
 JV_2+\frac{bE_0}{1-b}\int_{\mathrm{good}}y
 - E_0\int_{\mathrm{bad}}(l-2v).\quad}\qquad (3)
```
当 $`b=1`$ 取 $`P=J=E_0=0`$，中间一项取零即可。原来的熵界相当于取 $`E_0=0`$。额外一项不是处处为正；它的代价必须在坏行的另一个端点核销。

## 3. 把好、坏行一起极小化

设 $`a,D,s\gt0`$，并已选好 $`L,N`$。记 $`\psi(y)=1-y+y\log y`$，
$`\widetilde\psi(y)=\psi(y)-yA_M(-\log y)`$。它在 $`y\lt1/F`$ 为 $`\psi(Fy)`$，在 $`[1/F,1]`$ 为零，之后为 $`\psi(y)`$。由 [budget.md §3](budget.md) 的大高度展开，(1) 左侧至少为
```math
 Db^2+L_*\mathcal H^*-h_2T_2+
 \int\big[\psi(l)-lA_M(2cv/l-\log l)-Fh\,\widetilde\psi(l-v)+(s-2c)v\big].
```
这里用了 $`1-\mathcal C(H_1)\le F(\int\widetilde\psi(l-v)+\mathcal H_1^*)`$，以及 $`\mathcal H_1^*\le9\mathcal H^*/8`$，未把 $`F`$ 或 $`9/8`$ 换成更有利的值。

代入 (3)，取 $`E_0=e(1-b)`$，$`0\le e\le Fa`$。每根好行贡献至少为
```math
 \min_{y>0}\{a\widetilde\psi(y)+be y\}
 =a[1-\exp(-be/(Fa))].
```
将其总贡献均摊给坏行，逐根至少得到 $`(1-b)g_0`$，其中
```math
 g_0=\frac eF\left(1-\frac{e}{2Fa}\right).
```
这用 $`1-e^{-x}\ge x-x^2/2`$ 和 $`b\le1`$；$`b=1`$ 时没有好行，返还量为零。

加上每根坏行分到的 $`Db`$，余下要求
```math
 Db+(1-b)g_0+\psi(l)-lA_M(2cv/l-\log l)
 -Fh\widetilde\psi(l-v)+(s-2c+J)v-E_0(l-2v)\ge0 .
```
因 $`A_M,\widetilde\psi`$ 均凸，固定 $`l`$ 时左侧关于 $`v\in[0,l/2]`$ 凹，故只验两端。

* $`v=0`$：$`a\widetilde\psi(l)-E_0l`$ 在 $`l\ge1`$ 处取得全局最小值 $`a(1-e^{E_0/a})`$，因此只须 $`E_0\le a\log(1+Db/a)`$。此处甚至未用好行返还。
* $`v=l/2=t`$：$`-E_0(l-2v)`$ **恰好为零**。目标为
  ```math
   a+Db+(1-b)g_0+U[\widetilde\psi(t)-1]+(s+J)t\ge0.
  ```
  因 $`s+J\gt0`$，在 $`t\le1/F`$ 求出极小值，等价于
  ```math
   s\ge FU\log\frac U{a+Db+(1-b)g_0}-J .\qquad (4)
  ```

这正是和[分离判据](seven-barrier.md)不同的地方：在删半的一端仍能利用好行的宽度，而不是仅靠组间熵的 $`-2\log b`$ 项。

### 3.1 一个闭区间的核验方法

固定 $`b\in[l_0,r_0]\subset[0,1]`$，$`b=0`$ 只用作极限。以下 $`a,D`$ 可换成正下界，$`U=1+a`$ 同换：固定 $`q_0\ge0`$ 时，$`(1+a)\log[(1+a)/(a+q_0)]`$ 对 $`a`$ 的导数为 $`\log Y+1-Y\le0`$，$`Y=(1+a)/(a+q_0)`$。$`a\log(1+x/a)`$ 和 $`g_0`$ 对 $`a`$ 都非减。

**不开额外项。** 先取 $`e=g_0=0`$。由于 $`J=\min\{-2L\log b,A_0 L(1-b),A_0N\}`$，(4) 的仿射罚项分支是凸函数，只验两端；常数罚项分支只验 $`l_0`$；对数分支按下文求峰值。

**开额外项。** 若 $`l_0\gt0`$，取
```math
 0<e\le\min\left\{
 \frac{\min(L,N/(1-l_0))+2\rho L\log(l_0)/(1-l_0)}{1+2\rho},
 Fa,\ \frac{a\log(1+D l_0/a)}{1-l_0}\right\}.\qquad (5)
```
第一项使用 $`(-\log b)/(1-b)`$ 非增，保证 $`J=-2L\log b`$ 和 $`(1+2\rho)e(1-b)\le P-\rho J`$；最后一项处理 $`v=0`$。在 $`b=1`$ 的端点取连续极限。若 (5) 右侧不正就不使用这一步。注意 $`L`$ 是在 (2) 前选好的**同一个下界**，而 $`N`$ 是换成这个 $`L`$ 之后得到的下界。

两种情况下的对数分支都是
```math
  FU\log\frac{U}{a+g_0+(D-g_0)b}+2L\log b .
```
导数符号由 $`2L(a+g_0)-(FU-2L)(D-g_0)b`$ 决定。$`FU\gt2L`$ 时，若 $`D\le g_0`$，取右端点；否则求直线的零点并截到当前区间。脚本还允许将 $`g_0`$ 向下舍入。

## 4. 连续证书与尾部

[verify_seven_next.py](verify_seven_next.py) 只用标准库和原有的[定向整数区间算术](../../finite-threshold/ramp_constants.py)。它先验物理端点比例及熵倍率，再按以下两段分别验证。

**$`2.65\le z\le20`$。** 按端点
```math
 0,\ .30,\ .50,\ .60,\ .70,\ .75,\ .80,\ .85,\ .875,\ .90,\ .925,\ .95,\ .975,\ 1
```
分成 13 个闭区间，分别二分 $`z`$。每盒覆盖全部 $`p`$。对每盒试取脚本中列出的有理尺度（代码 0 表示 $`\infty`$），一个尺度通过 §3.1 的整段比较即可。不是取若干形状或指数试算。有限尺度用
```math
 x=(\eta A/z)^p,\quad \tau=z^{-p},\quad X=(1+\tau)^\gamma,\quad
 Y=X/(1+x)^\gamma,\quad \gamma=1-1/p .
```
计算 $`s=\alpha xY/\eta-\tau`$ 下界时，用 $`x/(1+x)^\gamma`$ 对 $`x`$ 递增。计算 $`N`$ 时先把 $`L_*`$ 换成下界 $`L`$ 再减 $`Ch_2`$ 上界。默认 1,106 盒，其中 984 盒用了好行额外项；$`s`$ 减 (4) 右边与 0 的较大者，最小认证下界 $`\ge5.013605\cdot10^{-6}`$。加密两次为 4,424 盒，下界 $`\ge2.487035\cdot10^{-6}`$。子盒可改选通过检验的尺度、也可关掉额外项，下界不必随加密递增。

**$`z\ge20`$。** 固定 $`\eta=.55`$，所以 $`6\lt\eta A\lt6.2`$，有
```math
 0<x<.001,\quad \tau<10^{-6},\quad .85<\gamma<.86,\quad
 1\le X<1.001,\quad .998<Y\le1,\quad .998<D<1.001 .
```
由 $`h\le X/(\gamma z)`$、$`h_2\le\alpha A X/(\gamma z)`$，有
$`a\gt.89,\ L_* \gt.88`$。先取 $`L=.88`$，此时 $`L-Ch_2\ge .88-.90\alpha A\cdot1.001/(.85\cdot20)\gt.4667`$，故可取 $`N=.46`$。以下对数均以自然底计。

* $`0\lt b\le1/2`$：令 $`e=0`$。有 $`FU\log(U/a)\lt8N`$，故常数项及仿射项的左端均结清；仿射项在右端用 $`FU\log[U/(a+D/2)]\lt4L`$。对数支由 $`2L(a+D/2)\gt FUD/2`$ 知递增，而在 $`1/2`$ 处 $`FU\log[U/(a+D/2)]\lt2L\log2`$，也已结清。
* $`1/2\le b\le1`$：按 (5) 取 $`e=.18`$；因 $`\min(L,2N)-4\rho\log2\gt(1+2\rho)e`$，$`a\log(1+D/(2a))\gt e/2`$，故可用，且 $`g_0\gt.095`$。由 $`2L(a+D)\gt FU(D-.095)`$，对数支递增，最坏只在 $`b=1`$。

最后令 $`k=1-D`$，须证 $`s\ge FU\log[U/(U-k)]`$。有
```math
 s>.999\alpha xY/\eta,\qquad
 k=\alpha Y[(1+x)^\gamma-1]-(X-1)\le\alpha\gamma xY .
```
首式由 $`\tau=x/(\eta A)^p`$ 即得。若 $`k\le0`$ 显然；否则 $`k/U\lt.01`$，用 $`-\log(1-y)\le y/(1-y)`$ 和 $`F\eta\gamma\lt.999\cdot.99`$ 即得。以上数值界均由同一脚本检查。

## 5. 恢复原问题

这就验证了 (1) 的全部高度和全部平片。依[逐片换尺度 §3](seven-next-scale.md)，单独投影上界可由 $`z\to\infty`$ 得到，且无论各片用何尺度，积分恢复的都是同一条真实行的预算。按[固定面合并、平衡流拆环及面片判据](README.md) §§2.2–2.3，返回固定面保留 $`2/L_i`$ 的原价，得到 $`p=R_7`$ 的全形状保证。反向用[矩形台阶](../../high-limit/rect-limit.md)，其余指数及较低维下界用[单调性](../../high-limit/threshold.md)。

复算本页及直接依赖的标量检查：

~~~sh
python -B verify_seven_normal.py --refine 2
python -B verify_seven_rebate.py
python -B verify_lower_second.py
python -B verify_seven_next_small.py --refine 2
python -B verify_seven_next.py --refine 2
~~~

程序只核查连续比较中的数值不等式，不单独验证几何归约、逐层积分或费率构造。
