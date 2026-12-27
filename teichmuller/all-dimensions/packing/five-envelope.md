# 两个自由输入与自身项：同时限制边际和角度

这是[五维证明](five.md)的单行积分部分。取 $`9.410\le p\le9.411`$、$`\gamma=1-1/p`$，故 $`.873\lt\gamma\lt.894`$。在**固定法向之前**计算边际，所有非自身坐标独立均匀于 $`(0,1)`$。

## 1. 单位和三个实际量

将本行价格除以顺向输入的单价 $`T\gt0`$，令 $`h\gt0`$ 为自身单价除以 $`T`$，$`w\gt0`$ 为跳步单价除以 $`T`$。取顺向、跳步的随机坐标 $`x,y`$，记 $`S=x^p+(wy)^p+C`$。$`C\ge0`$ 是其余输入的幂和，不依赖 $`x,y`$。本页 $`q`$ 是顺向边际除以 $`T`$，$`j`$ 是跳步边际除以 $`wT`$。由[行边际定义](../../binary-transfer/rank-chain.md)及[角度积分](../../wall-prices/normal-price.md)，
```math
 q=\mathbb E\frac{x^p}{(h^p+S)^\gamma},\quad
 wj=\mathbb E\frac{(wy)^p}{(h^p+S)^\gamma},\quad
 \frac{\widehat q_{\mathrm{forward}}}{T}
 =\frac h\gamma\,\mathbb E\left\{\frac{x^p}{S}
    \left[1-\left(1+\frac S{h^p}\right)^{-\gamma}\right]\right\}.
```
令 $`Q(h,w)`$ 表示 $`C=0`$ 时的 $`q`$，$`P(h,w)`$ 是 $`C=0`$ 时最后一式的期望因子（不含 $`h/\gamma`$）。如果 $`0\le u\le\widehat q_{\mathrm{forward}}/(Tq)\le1`$，则
```math
 q\le Q(h,w),\qquad j\le Q(h/w,1/w),\qquad
 u q\le (h/\gamma)P(h,w).\qquad (1)
```
第二式需交换 $`x,y`$ 并换单位。第一、三项均可去掉 $`C`$，因为 $`[1-(1+t)^{-\gamma}]/t`$ 递减。$`Q,P`$ 分别对两个参数非增；$`P`$ 对 $`h`$ 的单调性直接看方括号。**使用单调性的是原积分，不要求下面的多项式界单调。**

另一个必要限制是
```math
 u\ge .79\quad\Longrightarrow\quad h>.53 .\qquad (2)
```

## 2. 常数与一维边际

记 $`f(t)=(1+t^p)^{-\gamma}`$，$`e(t)=1/(1+t^p)`$。下列常数由 §6 的定向积分核实：
```math
 \begin{aligned}
 1.041<D=\int_0^\infty f(t)\,dt<1.061,\qquad&
 1.018<E=\int_0^\infty e(t)\,dt<1.028,\\
 \int_0^{100/53} f(t)\,dt>1.03,\qquad&
 \int_0^{20/13}t(1+1.10t^p)^{-\gamma}\,dt>.53 .
 \end{aligned}\qquad (3)
```
没有跳步时的顺向边际 $`A(s)=Q(s,0)=\int_0^1 x f(s/x)\,dx`$ 满足
```math
 \tfrac12-\tfrac D2 s^2\le A(s)
 \le \tfrac12-\tfrac D2s^2+\frac{\gamma}{p-2}s^p .\qquad (4)
```
事实上
```math
 \tfrac12-A(s)=s^2\int_0^{1/s} t[1-f(1/t)]\,dt .
```
将积分延长至无穷，分部积分后提出 $`t`$ 的幂并将积分变量改记为 $`v`$，得到
$`\frac{\gamma p}2\int_0^\infty v^p(1+v^p)^{-1-\gamma}dv=D/2`$，末步对 $`v f(v)`$ 求导积分。所有无穷端边界项由 $`p\gt2`$ 消失。多出的尾部按 $`1-f(1/t)\le\gamma t^{-p}`$ 估计即得 (4)。

**证明 (2)。** 比值不能由 (1) 的两个上界直接相除。固定除 $`x`$ 以外的输入，置 $`z=x^p/h^p`$，其余项除以 $`h^p`$ 之和为 $`a\ge0`$。条件角度边际除以条件顺向边际等于
```math
 \frac{\int_0^1 x^p(1+z+a)^{-\gamma}\,r(z+a)\,dx}
 {\int_0^1 x^p(1+z+a)^{-\gamma}\,dx},\qquad
 r(t)=\frac{(1+t)^\gamma-1}{\gamma t}.
```
由凹性 $`r`$ 递减，先换成 $`r(z)`$。权重相对 $`a=0`$ 的倍数 $`[(1+z)/(1+z+a)]^\gamma`$ 随 $`x`$ 非减，因而加权平均不超过 $`a=0`$ 时的值（反向单调的两函数协方差非正）。对每个条件输入均如此，再合计分子分母。若 $`h\le.53`$，由 (3)–(4)，
```math
 u\le\frac{h[1-\int_0^1 f(x/h)\,dx]}{\gamma A(h)}
 \le\frac{h(1-1.03h)}{.873(.5-.531h^2)}<.79 .
```
最后的二次差在 $`[0,.53]`$ 递减，右端仍为正。这一论证允许未计的反向及法向输入任意大。

## 3. $`Q`$ 的上界

置 $`t=\min(1,h)`$，$`m=\min(t,w)`$。定义
```math
 C_0(w)=
 \begin{cases}
 .5-(1.041/6)w^2+.0171w^7,&0\le w\le1,\\
 1.061/(3w)-.009/w^9,&w>1 .
 \end{cases}
```
证书使用
```math
 Q(h,w)\le\min\left\{
 .5-.52t^2+.152t^7,\quad
 C_0(w)-(.342-.152m^5)m^3/w\right\}.\qquad (5)
```
$`w=0`$ 时只用第一支。第一支直接用 $`A(t)`$ 和 (4)。为证第二支，先看 $`Q(0,w)=\int_0^1 A(wy)\,dy`$。$`w\le1`$ 时把 (4) 积分即得 $`C_0`$。$`w\gt1`$ 时改写成
```math
 \frac1w\int_0^1 x^2\int_0^{w/x} f(v)\,dv\,dx .
```
把内积分扩到无穷后须减掉尾部。对 $`v\ge1`$ 用
$`f(v)\ge v^{1-p}(1-\gamma v^{-p})`$，两重积分后要扣的数至少为
```math
 w^{1-p}\left[\frac1{(p-2)(p+1)}-
 \frac{\gamma}{(2p-2)(2p+1)}\right]\ge .009 w^{-9}.
```

再放回 $`h`$。对 $`wy\le m`$，按 $`(h^p+(wy)^p)^{1/p}\ge m`$，对应的 $`A(wy)`$ 至少能降到 $`A(m)`$。由 (4) 两侧，
```math
 \frac1w\int_0^m[A(v)-A(m)]\,dv
 \ \ge\ \frac{m^3}w[.52-.531/3-.152m^5]
 \ \ge\ \frac{m^3}w[.342-.152m^5].
```
其余地方也只降不升，得 (5)。

## 4. $`P`$ 的上界

令 $`m=\min(h,.65,.65w)`$，定义
```math
 P_0(w)=
 \begin{cases}
 1-.509w+.0163w^7,&0\le w\le1,\\
 .514/w,&w>1 .
 \end{cases}
```
所用上界为
```math
 P(h,w)\le\min\{1-.98\min(h,.5),\quad P_0(w)-.53m^2/w\}.\qquad (6)
```
第一支由 $`P(h,w)\le P(\min(h,.5),0)`$ 及 (3)，$`w=0`$ 时只用它。

第二支先给 $`h\downarrow0`$ 时的份额 $`\mathbb E[x^p/(x^p+(wy)^p)]`$ 定价。若 $`w\gt1`$，先对 $`y`$ 积分，换元 $`v=wy/x`$ 后把内积分扩至无穷，得 $`E/(2w)`$。若 $`w\le1`$，改看互补份额，先对 $`x`$ 积分，得到
```math
 w\int_0^1 y\int_0^{1/(wy)} e(v)\,dv\,dy
 \ge w E/2-w^p/(p^2-1).
```
尾部只用 $`e(v)\le v^{-p}`$。两种情形都给 $`P_0`$。

现在从中扣除自身项造成的损失。在 $`x,z=wy`$ 平面的正方形 $`[0,20m/13]^2`$ 上，由对称性，$`x^p/(x^p+z^p)`$ 乘对称函数的积分正是该函数积分的一半。正方形在实际矩形内，密度为 $`1/w`$。用 $`h\ge m`$ 再在正方形内按较大的坐标 $`mt`$ 分两半，所扣至少为
```math
 \frac{m^2}w\int_0^{20/13}t\int_0^1
   [1+t^p(1+r^p)]^{-\gamma}\,dr\,dt
 \ \ge\ \frac{.53m^2}w .
```
最后对 $`r^p`$ 用凸性和 $`\int_0^1 r^p dr=1/(p+1)\lt.10`$，再用 (3)。这一步与 (5) 同时成立，不是在几个输入上各自拆分费用。

## 5. 交给支付证明的参数

对任意闭盒 $`h\in[l,H], w\in[a,b]`$，$`l\gt0,\ b\gt0`$，以下数据即可输入[支付证书](five-credit.md)：
```math
 q\le\overline Q(l,a),\qquad
 j\le\overline Q(l/b,1/b),\qquad
 uq\le H\overline P(l,a)/.873,\qquad h/\gamma\ge l/.894 .
```
上划线表示 (5)–(6) 右端。$`H=\infty`$ 时第三项只用 $`uq\le q`$。前两项对真实积分使用 (1) 后再取上界，特别是 $`j`$ 的两个自变量都应取下界。

## 6. 定向积分证书

[标准库脚本](verify_five_envelope.py)复用[定向整数运算](../../finite-threshold/ramp_constants.py)。在 1 处分割再反演尾部：
```math
 D=\int_0^1(1+t^{p-3})f(t)\,dt,\qquad
 E=\int_0^1(1+t^{p-2})e(t)\,dt.
```
对等长闭片，分别包住两个因子后乘片长。靠零处 $`t\le1/512`$ 用 $`0\le t^p\le t^9`$，左端不超过 $`1/512`$ 的片直接用右端六次、七次幂包住两项，不在零点作除法。(3) 其余两项用递减因子在右端的下界，权 $`1,t`$ 精确积分。每片都覆盖整个指数小区间，不作浮点插值。脚本还核实[四点证明](five.md)及[支付证明](five-credit.md)中的常数。

~~~sh
python -B verify_five_envelope.py
python -B verify_five_envelope.py --refine 2
~~~

默认前两个积分各 4,096 片，后两个各 512 片；加密两次分别为 16,384、2,048 片。后者得 $`1.0414504\le D\le1.0416074`$、$`1.0187531\le E\le1.0188852`$，后两项的下界分别为 $`1.0398402`$ 和 $`.5454215`$。
