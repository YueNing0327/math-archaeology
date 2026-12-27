# 高位标量估计：两端点与二维有理证书

设 $`0\lt b\le71/100`$，$`0\lt s\le1`$，$`0\le a\le s`$。记
```math
P=\frac{131}{10},\quad \gamma=\frac{121}{131},\quad
c=\frac3{10},\quad \beta=\frac{17}{20},\qquad
\lambda=\begin{cases}1,&b\le1/2,\\83/100,&b>1/2.\end{cases}
```
置
```math
\begin{aligned}
G&=b/s+1/b-3+s,& U&=\min(c,2/\sqrt{s}+s-3),\\
\omega(v)&=\gamma[1-(1-v)^P],&
H(a)&=\max_{0\le v\le a}\{\omega(v)-\lambda v\}.
\end{aligned}
```
写 $`H=H(a)`$，$`x_+=\max(0,x)`$。则对 **全部 $`0\le d\le b`$**，
```math
\boxed{\begin{aligned}
 &(1-s-d)H+\frac{\lambda}{4}(s+d+H/\lambda-1)_+^2\\
 &\qquad -aG-(s-a)U-d(c-\omega(s)+\lambda a)\le\beta b .
\end{aligned}}
\qquad (1)
```
证明先去掉两个靠近零的区间，再对 $`d`$ 取端点，对 $`b`$ 精确求极值。
计算机只需把 $`(s,a)`$ 平面分成闭矩形；[验证脚本](verify_high.py)
只用 Python 标准库的整数和分数。这里直接验证 (1)，不需要将 $`d=b`$ 的前两项换成别的上界。

## 1. 对三个非有理函数作单向估计

**$`\omega`$ 的上下界。** 设 $`u=1-v`$。由加权调和平均、几何平均、算术平均的比较，
```math
 \frac{10u}{1+9u}\le u^{1/10}\le1-v/10 .
```
因此在 $`0\le v\le1`$ 上，
```math
 \omega_-(v)=\gamma[1-u^{13}(1-v/10)]\le\omega(v)\le
 \gamma\left[1-\frac{10u^{14}}{1+9u}\right]=\omega_+(v).
\qquad (2)
```

**$`H`$ 的上下界。** 在 $`0\le v\le1/6`$ 上，
$`\omega'(v)=(P-1)(1-v)^{P-1}\ge(P-1)(5/6)^{13}\gt1`$，
故这段 $`H(v)=\omega(v)-\lambda v`$。
在全区间上，$`\omega(v)-\lambda v`$ 的极大点为 $`v=1-z`$，
其中 $`z^{121/10}=\lambda/(P-1)`$，极大值为
$`\gamma-\lambda+\gamma\lambda z`$。取
```math
 h_{\mathrm{cap}}=\begin{cases}
 17/25,&\lambda=1,\\
 71/100,&\lambda=83/100 .
 \end{cases}
```
令 $`Z=(h_{\mathrm{cap}}-\gamma+\lambda)/(\gamma\lambda)`$；
脚本核对 $`Z\gt0`$ 及 $`Z^{121}\ge(\lambda/(P-1))^{10}`$，所以
$`0\le H\le h_{\mathrm{cap}}\lt\lambda`$。下文用
```math
\begin{aligned}
H_-(a)&=\omega_-(v)-\lambda v,\qquad v=\min(a,1/6),\\
H_+(a)&=\begin{cases}
\min(h_{\mathrm{cap}},\omega_+(a)-\lambda a),&a\le1/6,\\
h_{\mathrm{cap}},&a>1/6 .
\end{cases}
\end{aligned}
\qquad (3)
```
在区间 $`[a_0,a_1]`$ 上，$`H_-(a_0)\le H(a)\le H_+(a_1)`$，
因为真实的 $`H`$ 依定义非减。

**$`U`$ 的下界。** 对 $`(1-t)^{-1/2}`$ 在零点展开到二阶，
$`t=1-s\in[0,1)`$ 时余项非负。于是
```math
 U\ge U_-(s):=\min(c,3(1-s)^2/4)\ge0.
\qquad (4)
```

## 2. 小参数区间不需要细分

令 $`x=1-s-d\in[-b,1]`$，则 (1) 的前两项合为
```math
 T=xH+\frac{\lambda}{4}(H/\lambda-x)_+^2 .
```
在 $`x\ge0`$ 时它随 $`x`$ 非减，故至多是 $`x=1`$ 时的 $`H`$。
在 $`x\lt0`$ 时它等于 $`(H+\lambda x)^2/(4\lambda)`$，
不超过 $`\max(H^2/(4\lambda),\lambda b^2/4)`$。
因此总有 $`T\le H+b^2/4`$。

若 $`b\le1/16`$，则 $`G\ge1/b-3\ge P-1`$；
若 $`s\le1/64`$，则由 $`b/s+1/b\ge2/\sqrt s`$ 也有 $`G\ge P-1`$。
两种情况下利用 $`H\le\omega(a)\le(P-1)a`$、$`U\ge0`$ 和
$`0\le d\le b`$，(1) 的左边至多
```math
 b^2/4+b(\gamma-c)\le b(71/400+\gamma-c)<\beta b .
```

## 3. 在每个矩形中消去 $`d`$ 和 $`b`$

固定 $`s,a,b`$ 时，(1) 的左边对 $`d`$ 凸：非线性项只是仿射函数的正部平方。
故只须取 $`d=jb`$，$`j=0,1`$。剩余的 $`b`$ 分为两段：
```math
 (\lambda,[b_0,b_1])=(1,[1/16,1/2]),\
 (83/100,[1/2,71/100]).
```
两段都检查 $`1/2`$，比题设稍强。

取任一待检矩形
$`[s_0,s_1]\times[a_0,a_1]`$，只考虑其中满足 $`a\le s`$ 的点。
记 $`h_0=H_-(a_0)`$，$`h_1=H_+(a_1)`$。设
```math
 w=s+jb+H/\lambda-1,\qquad
 q=\tfrac14(s_1+jb_1+h_1/\lambda-1)_+ .
```
由 $`w_+\le4q`$，
```math
 \frac{\lambda}{4}w_+^2
 \le \max_{e\in\{0,q\}} e\,[\lambda(s+jb-1)+H] .
\qquad (5)
```
**不直接把 $`b`$ 换成 $`b_1`$**：只在求弦斜率 $`q`$ 时使用右端点，
这样弦本身仍是 $`b`$ 的仿射函数。

分别对 $`e=0,q`$ 定义
```math
\begin{aligned}
 C_e&=(1-s_0)h_1+(3-s_0)a_1
 -(s_0-a_1)_+ U_-(s_1)+e[\lambda(s_1-1)+h_1],\\
 r_e&=\beta+a_0/s_1+
 j[h_0+c-\omega_+(s_1)+\lambda a_0-e\lambda].
\end{aligned}
```
将 (5) 代入，(1) 的左边减去 $`\beta b`$ 不超过
```math
 \max_{e\in\{0,q\}}\{C_e-a_0/b-r_e b\}.
\qquad (6)
```
这里将 $`(1-s-jb)H`$ 拆为 $`(1-s)H-jbH`$，分别使用 $`h_1,h_0`$；
没有假定 $`1-s-jb`$ 的符号。又 $`s-a\ge(s_0-a_1)_+`$，
$`U_-`$ 非增，$`\omega`$ 非减，故每次替换均向上估计差额。

检查 $`C_e\le a_0/b+r_e b`$ 无需开方。若 $`r_e b_0^2\ge a_0`$，
右边的最小值在 $`b_0`$；若 $`r_e b_1^2\le a_0`$，在 $`b_1`$。
这也处理了 $`r_e\le0`$ 的情况。其余情形 $`a_0,r_e\gt0`$，
最小值为 $`2\sqrt{a_0r_e}`$，故 $`C_e\le0`$ 或 $`C_e^2\le4a_0r_e`$ 即可。

## 4. 连续覆盖与复核

在本目录执行：

~~~text
python -B verify_high.py
~~~

从 $`[0,1]^2`$ 出发，略过 $`s_1\le1/64`$ 的已证区域和 $`a_0\gt s_1`$ 的空域。
将剩余格的 $`s_0`$ 提到 $`\max(s_0,a_0,1/64)`$，把 $`a_1`$ 降至
$`\min(a_1,s_1)`$，都不损失待检点。两项 (6) 均通过便收下本格，
否则把原格两边都对半分成四个闭格。深度到 24 仍未解决会报错，绝不按采样点判定。

| $`d`$ | $`\lambda`$ | 通过的格数 | 略过的格数 | 最深层数 |
|---|---:|---:|---:|---:|
| $`0`$ | $`1`$ | 9797 | 2 | 11 |
| $`0`$ | $`83/100`$ | 295 | 0 | 6 |
| $`b`$ | $`1`$ | 3317 | 2 | 10 |
| $`b`$ | $`83/100`$ | 823 | 0 | 8 |

四棵树共通过 14,232 个闭格。程序同时核对四叉树的结点计数；
每个叶格都由解析区间、空域或完整有理比较处理，因而覆盖连续参数域。
