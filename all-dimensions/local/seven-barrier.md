# 七维：分开估计第一层和原图会丢掉多少？

**这是现有充分条件的反例，不是原问题的反例。** [八维证明](eight.md)给出了 $`6.70\le p_7\le R_7`$。要沿用同一方法逼近 $`R_7`$，不能只继续调第二层的比例和计量尺度。这里固定同一组标量 $`z=10,\ b=4/5`$ 给出一个障碍。即使给第二层任意多套辅助行、把第一层熵损失系数从 $`9/8`$ 优惠到 $`1`$、并且完全略去第二层高度损失，下面这组比较也不相容。

## 1. 被排除的条件

取 $`7.14\le p\le7.141`$，该区间包含[矩形证书](../../high-limit/rect_limit.py)的 $`R_7\in(7.140519780255,7.140519780257)`$。取 $`c=\log2`$，允许 $`d\gt0`$ 任意，$`A_0=2c/d`$。只假定如下三项：

1. 法向末端线与环仍用
   ```math
   h_p(v)\le H(-\log v+\min\{c,d(1-v)/v\}),\qquad
   H(t)\le t+5A(t/5),
   ```
   其中 $`A`$ 是正侧补差，$`A(0)=0,\ 0\le A'\le F-1`$，且 $`A(w)\le e^w-1-w`$ 对 $`w\ge0`$。如前，$`F`$ 是使用的斜率上界加一。
2. 第一层仍保留高 $`l-v`$ 的完整行。额外端点提供若干组增量 $`\alpha_i[w(P_i v)-w(0)]`$，其中 $`\alpha_i\ge0,\ \sum_i\alpha_i\le1,\ P_i\gt0`$；另保留一份 $`w(0)`$。各项允许独立选择辅助行尺度 $`\Lambda_i\gt0`$ 和高度 $`P_i v/\Lambda_i`$。这是[十维端点计价](ten.md)及[换尺度](fifteen.md)的任意有限混合，要求同一组支付参数对所有物理端点、其余坐标单价统一有效。
3. 仍要通过 [eight.md 式 (4)](eight.md) 的大高度对数支。允许把它放宽到
   ```math
   a=1-Fh>0,\qquad
   s\ge F(1+a)\log\frac{1+a}{a+bD}+2a\log b .\qquad (1)
   ```
   这里 $`D=D_0`$，$`h,s`$ 定义见下节。原式保留的系数 $`L\le a`$ 且 $`C_b\le-2\log b`$，所以原对数支成立必有 (1)。

## 2. 从端点上界消去任意混合

先取末端线宽 $`v=.282`$。若 $`d\le.159`$，则
```math
 h_p(v)-5\left(\exp\{[-\log v+.159(1-v)/v]/5\}-1\right)>.000216,
```
不可能。再取 $`v=.1136,\ u=\log(2/v)`$。若 $`F\le F_*=1.76`$，因 $`u/5\gt\log F_*`$，在 $`\log F_*`$ 处用指数上界，之后用斜率 $`F_*-1`$，得
```math
 H(u)\le F_*u-5(F_*\log F_*-F_*+1)<h_p(v)-.000082 .
```
此处 $`d\gt.159`$ 保证末端参数是 $`u`$。两项都用 $`p=7.14`$ 算下界。因此必须 $`d\gt.159,\ F\gt F_*`$。

现在 $`v`$ 改指几何拆线高度 $`\delta/(2c)`$。取一根线 $`(A_0,A_0+2)`$，两种极端前缀打平，恰有 $`v=1,\ l=2`$，第一层高 1。取 $`w(x)=(x^p+Y)^{1/p}`$，令 $`Y\to\infty`$。将增量除以 $`w(1)-w(0)`$，极限为 $`x^p`$。所以任何统一有效的支付方案必有
```math
 \sum_i\alpha_iP_i^p\le(A_0+2)^p+A_0^p-1\le K^p,\qquad
 K^p=(A_*+2)^p+A_*^p-1,\quad A_*=2c/.159 .\qquad (2)
```
这是由物理端点推出的必要条件，并未假定各个辅助行的价格都能单独取满。

## 3. 一个标量就能给出不可支付的缺口

令
```math
 \gamma=1-1/p,\quad \tau=z^{-p},\quad X=(1+\tau)^\gamma,\quad
 h=(X/z-\tau)/\gamma,\quad
 x_i=(\Lambda_i/z)^p,\quad v_i=\frac{x_i}{1+x_i},\quad
 V=\sum_i\alpha_i v_i.
```
将 [fifteen.md 式 (3)](fifteen.md) 逐项相加，对未用的权重仅计纯投影，得到
```math
 \begin{aligned}
 D&=X\left(1-\sum_i\alpha_i[1-(1-v_i)^\gamma]\right)\le X(1-\gamma V),\\
 s+\tau&=\frac{X}{z}\sum_i\alpha_i P_i v_i^\gamma
 \le \frac{XK}{z} V^\gamma=:C V^\gamma .
 \end{aligned}
```
第一行用凹性，第二行用 (2) 和 Hölder。$`D\gt0`$ 且 $`bD\le bX\lt1`$。记
```math
 a_*=1-F_*h,\quad U=1+a_*,\quad
 G=F_*U\log\frac{U}{a_*+bX}+2a_*\log b,\qquad
 B=\frac{F_*UbX}{a_*+bX}.
```
因对数为正，且 $`(1+a)\log[(1+a)/(a+bD)]`$ 随 $`a`$ 非增，用 $`F_*,a_*`$ 代替 $`F,a`$ 只会减小 (1) 的右侧。再放大 $`D`$ 至 $`X(1-\gamma V)`$，用 $`V=0`$ 处的对数切线下界，得到
```math
 G+B\gamma V\le s\le C V^\gamma .
```
但在全部 $`V\ge0`$ 上，
```math
 \max(C V^\gamma-B\gamma V)=\frac Cp\left(\frac CB\right)^{p-1}<G-.001459 .
```
最后一步由[定向区间证书](verify_seven_barrier.py)一次覆盖整个指数区间。三项假设不可能同时成立。

**界限所在。** 这里没有构造真实面片使盒子输，更不否定 $`p_7=R_7`$。要越过 (1)，可以尝试把原图与第一层的损失放在同一列估计，或者在对面上参数取期望之后再结算，而不是要求每个 $`z,b`$ 独立付清。
