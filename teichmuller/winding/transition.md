# 双洞只换挡一次：从几乎接触到贴近外壁

沿用[双洞问题](README.md)的全部约定和式 (1)–(6)。下证 $`0\lt\varepsilon\le10^{-6}`$ 时，$`F=2A_--(1+W)A_+`$ 在 $`(\varepsilon,1-\varepsilon)`$ 内只有一个零点，且给出临界半间距的展开。令 $`t=\varepsilon^{1/3}\le.01`$，$`L=\log(1/\varepsilon)\ge\log 10^6`$。本页不假定 $`F`$ 在整个区间都单调。

## 1. 两侧的符号

**几乎接触到 $`d=t/4`$。** 取 $`f=z-d`$，属于异号支。由两点距离之比，$`E_A\le\frac12\log((2d+\varepsilon)/\varepsilon)`$。而主稿式 (5) 给
```math
 E_S\ge\frac14\log\frac{1-d^2(d+\varepsilon)^2}{\varepsilon(2d+\varepsilon)}.
```
因 $`(2d+\varepsilon)^3/\varepsilon\le(.5+t^2)^3\lt.13`$，分子 $`1-d^2(d+\varepsilon)^2\gt.99`$，故 $`F\lt0`$。

**从 $`d=t`$ 到 $`.8`$。** 主稿式 (6) 给 $`\Delta\lt.001`$，例如前两项合计小于 $`6\varepsilon`$、第三项至多 $`t^2/(2-t^2)`$。因此
```math
 F\ge(1-W)X-(3+W)Y-.004.
```

* $`t\le d\le.2`$：有 $`W\le1.31d,\ X\ge L-2d^2,\ Y\le-\log(2d)+d^2\le L/3`$。故
  ```math
  F\ge L+3\log(2d)-5d^2-1.75Ld-.004 .
  ```
  右端对 $`d`$ 凹，只查端点。$`d=t`$ 时用 $`tL=-3t\log t\lt.14`$；$`d=.2`$ 时用 $`L\gt13`$，两端均大于 1。
* $`.2\le d\le.8`$：由反正切导数，
  $`1-W\ge (2/\pi)(1-d-\varepsilon)\ge.63(1-d)`$。又 $`X\ge L+\log(.36)\gt12`$，$`Y(d)`$ 在 $`[.2,1]`$ 凸且 $`Y(.2)=\log(2.6)\lt1,\ Y(1)=0`$，所以 $`Y\le1.25(1-d)`$。代回仍严格为正。

## 2. 贴近外壁不能只用中心展开

按 $`1/(2\pi)`$ 归一化，令 $`a,b,c`$ 分别为 $`-\partial_n H_R`$ 在外圆右半弧、外圆左半弧和左洞上的积分。均为正，右洞正通量为 $`a+b+c`$。镜像对称与奇解在右半域为正给出
```math
 D_+=4(a+b),\qquad D_-=4(a+c).
```
例如异号支右洞通量 $`a+b+2c`$，右外弧负通量的绝对值 $`a-b`$，左边照镜像相加。因此 $`F\gt0`$ 等价于 $`b\gt c`$：**从右洞出发，送到左半外圆的通量比送到左洞的多。**

设 $`d\ge .8`$。在右半平面坐标 $`\zeta=(1+z)/(1-z)`$ 中，左半外圆对应虚轴区间 $`[-i,i]`$。令 $`P_s`$ 为该半平面中虚轴区间 $`[-is,is]`$ 的调和测度，视作 $`z`$ 的函数。置
```math
 s=\frac{1-d+\varepsilon}{1+d-\varepsilon}<.12.
```
左洞在 $`|\zeta|\le s`$ 内，右洞在 $`|\zeta|\ge1/s`$ 内。左洞上 $`P_s\ge1/2`$，因为以虚轴区间为直径的半圆是等值线 $`1/2`$。右洞上，由半平面泊松核 $`\Re\zeta/(\pi|\zeta-iy|^2)`$ 的分母上下界，
```math
 P_s/P_1\le s\left(\frac{|\zeta|+1}{|\zeta|-s}\right)^2
\le s/(1-s)^2<1/4.
```
将右洞上的正通量测度记作 $`\nu=\partial_n H_R\,ds/(2\pi)`$。对整个圆盘内调和的 $`P_s,P_1`$ 作格林互易，得
```math
 c/2\le\int P_s\,d\nu\le\frac{s}{(1-s)^2}\int P_1\,d\nu
 \le\frac{s}{(1-s)^2}(b+c).
```
这说明 $`c\lt b`$。即使外圆与小洞的距离任意小，也没有漏掉新的零点。

## 3. 在过渡窗口控制法向权重的导数

现在只需 $`t/4\le d\le t`$，记 $`r=\varepsilon/d\le .0004`$。用 $`\zeta=d+\varepsilon\eta`$ 把右洞搬到固定单位圆，仍称其上的概率测度为 $`\mu_\sigma`$，均匀概率为 $`m`$。**不能把一个一致的小误差直接求导**，所以先推导这个测度的方程。

在主稿 (4) 中取 $`z=d+\varepsilon u,\ |u|=1`$。将右侧拆成主稿 (5) 的中心值、$`-\log|u-\eta|`$ 和三项
```math
 \sum_{j=1}^3 c_j\log|1-\lambda_j u|,\qquad
 (c_1,c_2,c_3)=(1,\sigma,-\sigma),\qquad
 \lambda_1=\frac{\varepsilon\bar\zeta}{1-d\bar\zeta},\quad
 \lambda_2=-\frac{\varepsilon\bar\zeta}{1+d\bar\zeta},\quad
 \lambda_3=-\frac{\varepsilon}{d+\zeta}.
```
左侧为常数。比较 $`u`$ 的非零傅里叶系数，任意 $`n\ge1`$ 有
```math
 \int\bar\eta^n\,d\mu_\sigma=\sum_j c_j\int \lambda_j^n\,d\mu_\sigma .
```
对数奇项的系数可由半径从内趋于 1 得到（圆周上的对数奇性可积）。令 $`\mathcal P_a`$ 为单位盘在 $`a`$ 的泊松概率测度，定义线性算子
```math
 K_\sigma\nu=\int\sum_j c_j(\mathcal P_{\bar\lambda_j(\eta)}-m)\,d\nu(\eta).
```
因 $`\int\bar u^n\,d\mathcal P_a(u)=\bar a^n`$，以上系数连同总质量给出精确方程
```math
 \mu_\sigma=m+K_\sigma\mu_\sigma .\qquad (1)
```

**收缩与导数。** 在有限有符号测度的全变差范数中，泊松密度减 1 的绝对值至多 $`2|\lambda|/(1-|\lambda|)`$，其 $`d`$ 导数至多 $`2|\lambda'|/(1-|\lambda|)^2`$（对几何级数逐项求导）。固定 $`\varepsilon,\eta`$，由 $`d\le.01`$、$`r\le.0004`$，
```math
 \begin{array}{ll}
 |\lambda_1|,|\lambda_2|\le2\varepsilon d,\qquad&
 |\lambda'_1|,|\lambda'_2|\le2\varepsilon,\\
 |\lambda_3|\le .51r,\qquad&
 |\lambda'_3|\le\varepsilon/d^2 .
 \end{array}
```
例如 $`|\lambda_3'|\le2\varepsilon/(2d-\varepsilon)^2`$。相加可得
```math
 \|K_\sigma\|\le2r,\qquad
 \|K_\sigma'\|\le3\varepsilon/d^2,\qquad
 \|\mu_\sigma-m\|\le2r,\qquad
 \|\mu_\sigma'\|\le4\varepsilon/d^2 .\qquad (2)
```
最后两式用 $`\|\mu_\sigma\|=1`$、(1) 及 $`(I-K_\sigma)^{-1}`$ 的收敛级数。核及导数在固定圆周上一致连续，故 (1) 确实给出范数可微性。

**代回中心值。** 主稿 (5) 被积函数减去 $`X+\sigma Y`$ 恰为
```math
 B_\sigma(\eta)=\log|1-\tfrac{d\varepsilon\eta}{1-d^2}|
 +\sigma\log|1+\tfrac{d\varepsilon\eta}{1+d^2}|
 -\sigma\log|1+\tfrac{\varepsilon\eta}{2d}|.
```
在窗口内 $`\|B_\sigma\|_\infty\le r,\ \|\partial_d B_\sigma\|_\infty\le 2\varepsilon/d^2`$，逐项用 $`|\log|1+v||\le |v|/(1-|v|)`$ 和导数界 $`|v'|/(1-|v|)`$ 即可。它对均匀测度均值为零。由 (2)，
```math
 |A_\sigma-X-\sigma Y|\le2r^2,\qquad
 |A_\sigma'-X'-\sigma Y'|\le3\varepsilon/d^2.
```
同理，$`V`$ 在右洞闭盘上梯度不超过 2，故 $`|W-V(d)|\le4\varepsilon r,\ |W'|\le2+8r^2\lt3`$。这里求导的测度项可减去常量 $`V(d)`$，因为 $`\mu'_-`$ 总质量为零。

## 4. 唯一性

由 $`X'=-2d/(1-d^2)`$、$`Y'=2d/(1+d^2)-1/d`$ 及上面的界，
```math
 A_-'\ge.99/d,\qquad A_+'\le-.99/d,\qquad 0<A_+\le2L .
```
最后一式用 $`d\ge t/4`$，故 $`Y\le L/3+\log2+d^2`$。于是
```math
 F'=2A_-'- (1+W)A_+'-W'A_+\ge2.97/d-6L>2/d ,
```
其中 $`dL\lt.14`$。结合 §§1–2 的严格符号以及窗口内的连续性，得到唯一的 $`d_c\in(t/4,t)`$。这也排除了仅靠极限图像无法排除的多次切换。

## 5. 次项来自哪里？

设 $`x=2d/t\in[1/2,2]`$。在窗口内
```math
 \begin{aligned}
 2(X-Y)-(X+Y)&=3\log x+\log(1-d^2)-3\log(1+d^2),\\
 X+Y&=4L/3-\log x+\log(1-d^4).
 \end{aligned}
```
**不用大 O 的夹逼。** 对每个 $`0\lt\varepsilon\le10^{-6}`$，记 $`u=tL\lt.14`$，则
```math
 \boxed{1+\frac{u}{4}<\frac{2d_c}{t}<1+\frac{u}{3}.}
```
事实上，在 $`1\le x\le1+u/3`$ 内，$`x\lt1.047`$，$`t/2\le d\lt.524t`$。由 §3 的中心值误差，
```math
 F=3\log x+\log(1-d^2)-3\log(1+d^2)-W(X+Y)+R,\qquad
 |R|\le8r^2\le32t^4<.001u .
```
对数修正 $`\log(1-d^2)-3\log(1+d^2)`$ 在 $`[-5d^2,0]`$ 中，且 $`5d^2\lt.002u`$。上式中的 $`X+Y`$ 在 $`[1.32L,4L/3]`$ 中（$`\log x\lt.047`$，$`|\log(1-d^4)|\lt.001`$）。由主稿 (6) 和 $`y-y^3/3\le\arctan y\le y`$（$`y\ge0`$），有 $`.63t\lt W\lt.67t`$。于是：

* 在 $`x=1+u/4`$，由 $`\log x\le x-1`$，$`F/u\le.75-.63\cdot1.32+.001\lt0`$。
* 在 $`x=1+u/3`$，由 $`\log x\ge(x-1)/x`$，$`F/u\ge1/1.047-.002-.67\cdot4/3-.001\gt0`$。

结合唯一性即得。这还说明，即便使用真实的圆心间距 $`2d`$，直接取 $`2d=t`$ 也总是偏小：此时胜方仍是异号。

**渐近系数。** $`(2)`$ 使得 $`A_\sigma`$ 的余项为 $`O(t^4)`$。置 $`\lambda=2/\pi`$，由 $`W=\lambda tx+O(t^3)`$，
```math
 F=3\log x-t^2x^2-\lambda tx(4L/3-\log x)+O(t^3L).
```
解到二阶，得到
```math
 \boxed{\displaystyle
 d_c=\frac t2\left[
 1+\frac{8}{9\pi}t L+
 t^2\left(\frac{32L^2}{27\pi^2}-\frac{16L}{27\pi^2}+\frac13\right)
 +O(t^3 L^3)\right].}\qquad (3)
```
具体地，代 $`x=1+a tL+t^2(bL^2+cL+e)`$，依次消去四项得
$`a=4\lambda/9,\ b=3a^2/2,\ c=-\lambda a/3,\ e=1/3`$。余项为 $`O(t^3L^3)`$，而 §4 给 $`\partial_x F\gt2/x`$，所以这也是 $`x`$ 的误差阶。

写成指数就是
```math
 \tau_c=\frac{\log(1/d_c)}{L}=
 \frac13+\frac{\log2}{L}-\frac{8}{9\pi}t+O(t^2L).
```
主偏差是坐标距离中那个因子 2；再下面的一项来自异号最优解在外圆上选择左右两种边值。直接把两个试探函数的主项相交看不到这两个效应。

## 6. 如何不用边界离散算出临界点

若 $`b(\eta)`$ 在单位盘内调和且连续到边界，令
```math
 \mathcal T_\sigma b(\eta)=\sum_j c_j[b(\bar\lambda_j(\eta))-b(0)] .
```
它是 (1) 中 $`K_\sigma`$ 的对偶，且仍调和：三个自变量是把 $`\zeta=d+\varepsilon\eta`$ 代入后的全纯或反全纯变换，整个闭盘都在定义域内。用泊松平均和 (1) 迭代，
```math
 \left|\int b\,d\mu_\sigma-\sum_{j=0}^{N}(\mathcal T_\sigma^j b)(0)\right|
 \le (2r)^{N+1}\sup_{|\eta|\le1}|b(\eta)-b(0)| .\qquad (4)
```
余项对应 $`K_\sigma^{N+1}\mu_\sigma`$，质量为零。取主稿 (5) 被积函数时最后的上确界至多 $`r`$，取 $`V(d+\varepsilon\eta)`$ 时至多 $`2\varepsilon`$。从 0 起迭代只会遇到实点，$`\varepsilon,d`$ 为有理数时所有代入点都是有理数。

[复核程序](verify_winding.py)用 (4) 及有理区间的对数、反正切计算两个分支和 $`F`$，用 §4 的严格单调性认证根区间。[主稿中的数值表](README.md)只验证指定参数；对整个连续区间的唯一性来自 §§1–4。

在本目录使用 Python 3.11 或以上版本，无需外部包：

~~~text
python verify_winding.py
python verify_winding.py --refine 1
~~~

* 默认从 $`N=2`$ 开始，加密时从 $`N=3`$ 开始。二分时只在 $`F`$ 的包围区间严格排除零后取符号，否则尝试再加至多两阶，仍不能判断就报错。对 $`\tau_c`$ 取对数时反转 $`d_c`$ 的上下端点。
* 有理运算用分数。对数先写为 $`n\log2+2\mathrm{arctanh}((y-1)/(y+1))`$，其中 $`1\le y\lt2`$。用 $`\pi=16\arctan(1/5)-4\arctan(1/239)`$。两类奇次幂级数的自变量 $`0\le q\le1/3`$，取 48 项，乘除向外舍入到 $`10^{-36}`$ 的倍数，尾项绝对值均不超过 $`2q^{97}`$。
* 例如加密运行在 $`\varepsilon=10^{-6}`$ 给出 $`0.005207478724235\lt d_c\lt0.005207478724236`$。两个端点的 $`F`$ 依次严格为负、正。这与交互页用浮点数画线是两套计算。
