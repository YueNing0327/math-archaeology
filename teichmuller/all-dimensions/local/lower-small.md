# 小相对价：把纵向补差保留到两个端点

**结论。** 取
```math
c=\log2,\quad d=1/6,\quad A_0=2c/d,\quad
\alpha=0.42,\quad M=0.213,\quad \kappa=0.115.
```
对 $`5.0749\le p\le5.63,\ 0\lt z\le12/5`$，下面的价格类满足[两层预算](shorter.md)式 (1)。不限制维数；在具体维数使用它，仍须另证法向、投影、环及大 $`z`$ 部分。

令 $`\Psi(u)=1+u+P(u)`$。假定 $`P(0)=0`$，$`P`$ 连续、分段二次可微（有限分段），光滑段上
```math
0\le P'\le M,\qquad P''\ge-\kappa ,
```
折点处的斜率只能向上跳，且 $`P(u)\le e^u-1-u`$ 对 $`u\ge0`$ 成立。例如 $`P(u)=A(u)-B(-u)`$，两支只在各自的正半轴收费，$`A`$ 凸且不超过指数补差，$`B''\le\kappa`$ 且 $`B'`$ 只能下跳，两支从零起、斜率都在 $`[0,M]`$，$`B`$ 在 $`[0,0.45]`$ 为零，就满足这些要求。

改进在纵向。保留点上的分母变化在删量达到一半时**恰好消失**；被删点和原图的正补差在同一端点合并成一个带系数的函数。若过早用全局斜率乘以对数差，这两项的消去就会丢失。

## 1. 记号与压底

沿用 [shorter.md §1](shorter.md) 的平面归一化、修正长度 $`L`$ 和积分记号，只将 $`\alpha,P,p`$ 换为本页参数。具体地，纵线 $`I_y`$ 长 $`l`$，$`v=\delta(I_y)/(2c)\le l/2`$，非空纵线底集 $`D`$ 长 1，坏线底集 $`E=\{v\gt0\}`$ 长 $`b`$，$`V_2=\int_E v`$。$`H^\circ,H_1`$ 分别把纵线换成从零起、长 $`l,l-v`$ 的区间。令
```math
\mathcal C(S)=\int_S\Psi(\log(L_j/L_i)),\quad
\mathcal P(S)=\int_S P(\log(L_j/L_i)),\quad
\mathcal H_S^*=-\int_S\log L_j ,
```
其中 $`i,j`$ 分别指纵、横。设
```math
\begin{gathered}
\gamma=1-1/p,\quad Z=z^p,\quad r_B=(1+Z/B^p)^{-\gamma},\quad q=Zr_1,\\
h=\frac{1-r_1}{\gamma q},\qquad h_2=\frac{\alpha A_0(1-r_{A_0})}{\gamma q},\qquad
s=\frac{\alpha A_0r_{A_0}-r_1}q,\\
D_0=\frac{(1-\alpha)z+\alpha A_0(Z/A_0^p)r_{A_0}}q,\qquad a=1-h .
\end{gathered}
```
有 $`h=((1+Z)^\gamma-1)/(\gamma Z)=\int_0^1(1+tZ)^{\gamma-1}dt\in(0,1)`$，故 $`a\gt0`$。
目标为
```math
\boxed{\mathcal X=1-\mathcal C(H)-h[1-\mathcal C(H_1)]
       +D_0 b^2-h_2 T_2+sV_2\ \ge0.}\qquad (1)
```
第二层用 [paths.md 式 (8)](paths.md) 的纯高度核。这里只用 $`0\le T_2\le(p-1)V_2\le4.63V_2`$，由 $`1-(1-r)^p\le pr`$ 在该式逐点得到；不沿用旧的指数上限或熵常数。

压底时仍将原来的 $`\log L(I_y)`$ 冻结作标签。核对 [shorter.md §2](shorter.md) 的超模条件：记 $`K=1+c+d\lt1.86`$，横向单元填充的对数长度为 $`R`$、总长为 $`\ell`$。对不同单元 $`i_1,i_2`$，有 $`0\lt\ell R_{i_k}\le K`$ 和 $`\ell^2 R_{i_1i_2}\ge1-2K`$。该文式 (3) 的线性部分恰为 $`1/\ell`$，附加一阶项中只有乘 $`R_{i_1i_2}`$ 的项可能为负，故
```math
F_{i_1i_2}\ge\frac{1-M(2K-1)-\kappa K^2}{\ell}>\frac{0.022786}{\ell}.
```
前缀切换、价格折点、排序积分及可测逼近同该节；需要的正斜率、仅向上跳和全局 Lipschitz 性在此均满足。于是该文式 (5) 仍给出
```math
\mathcal H_H^*-\mathcal P(H)\ge \mathcal H_{H^\circ}^*-\mathcal P^\circ,\qquad
\mathcal P^\circ=\int_{H^\circ}P(\log L_j^{H^\circ}-\log L(I_y)).
\qquad (2)
```

## 2. 删层时不拆开纵向对数

置 $`\sigma=\log(1+M)`$，定义凸、非减的上界
```math
A_M(x)=
\begin{cases}
0,&x\le0,\\
e^x-1-x,&0\le x\le\sigma,\\
M-\sigma+M(x-\sigma),&x\ge\sigma .
\end{cases}
```
由单调性、指数上界及斜率上界，$`P\le A_M`$。令
```math
\lambda=v/l,\qquad \xi=-\log l+2c\lambda,\qquad
f(\lambda)=\log(1-\lambda)+2c\lambda .
```
$`f`$ 凹且在 $`0,1/2`$ 为零，故中间非负。因 $`L_j\le1`$，原图有 $`\mathcal P(H)\le\int_D l A_M(\xi)`$。

从 $`H^\circ`$ 删到 $`H_1`$，每条横线 $`S`$ 缩为 $`S'\subset S`$，记长度为 $`\ell,\ell'`$。试用原最优前缀得到 $`\delta(S')-\delta(S)\le d(\ell-\ell')`$。故
```math
\mathcal H_{H_1}^*-\mathcal H_{H^\circ}^*\le(1+d)V_2,\qquad
\ell'\log[L(S)/L(S')]\le K(\ell-\ell')\quad(\ell'>0).
```
第一式用 $`(t\log t)'\le1`$ 于 $`0\lt t\le1`$；第二式再用 $`\ell'\log(\ell/\ell')\le\ell-\ell'`$ 与 $`\delta(S)\le c\ell`$。保留点上的横向分子变化因此至多收费 $`MK V_2`$，纵向分母的对数变化则为 $`\log[(l-v)/L(I_y)]=f(\lambda)`$。被删点上的原补差至多 $`A_M(\xi)`$。合计
```math
\mathcal P^\circ-\mathcal P(H_1)
\le MK V_2+\int_D [M(l-v) f(\lambda)+v A_M(\xi)] .
\qquad (3)
```

记 $`\psi(l)=1-l+l\log l`$。由[原图交叠界 (5)](../../limit-closure/alternate.md) 有
```math
\mathcal H_H^*\ge C_b V_2,\qquad C_b=\min\{A_0(1-b),-2\log b\}
\quad(0<b\le1),
```
其中把第一支用 $`-\log(1-b)\ge b`$ 放小。若 $`b=0`$ 取 $`C_b=0`$。展开
```math
\begin{aligned}
1-\mathcal C(H)&=\int_D\psi(l)-2cV_2+\mathcal H_H^*-\mathcal P(H),\\
1-\mathcal C(H_1)&=\int_D\psi(l-v)+\mathcal H_{H_1}^*-\mathcal P(H_1).
\end{aligned}
```
对 $`\mathcal H_H^*-\mathcal P(H)`$，$`a`$ 份用原图两界，余下 $`h`$ 份用 (2)、(3) 与第一层相减。置
```math
J=h(1+d+MK)+4.63h_2 .
```
则 (1) 左边至少为
```math
\begin{aligned}
D_0 b^2+\int_D\big[&\psi(l)-h\psi(l-v)
 -(a l+h v)A_M(\xi)-Mh(l-v) f(\lambda)\\
 &+(s-2c-J+a C_b)v\big]\,dy .
\end{aligned}\qquad (4)
```

## 3. 两个端点与切线续延

固定 $`l`$，(4) 的被积项对 $`\lambda\in[0,1/2]`$ 凹。事实上 $`(a l+h v)A_M(\xi)`$ 是两个非负、非减凸函数的积，故凸；而 $`-h\psi(l-v)-Mh(l-v) f(\lambda)`$ 的二阶导数为
```math
-hl\left[\frac{1+M}{1-\lambda}-4cM\right]<0 .
```
在 $`\lambda=0`$ 被积项为 $`a[\psi(l)-l A_M(-\log l)]\ge0`$，因为 $`A_M(x)\le e^x-1-x`$。这也处理了所有好线及 $`b=0`$。

对坏线均分常数项，每线得 $`D_0 b`$。在另一端 $`\lambda=1/2`$，写 $`t=v=l/2`$，则 $`f=0,\ \xi=-\log t`$；$`\psi(2t)`$ 中的 $`2ct`$ 与 (4) 中的 $`-2cv`$ 抵消。令
```math
u=1+a=2-h,\quad w=(1+M)u,\quad X_b=a+D_0b,\quad R_b=s-J+aC_b .
```
待验式恰为
```math
X_b+R_b t-u\,t[1-\log t+A_M(-\log t)]\ge0 .
```
方括号乘 $`t`$ 后不超过 1，且在 $`t_0=1/(1+M)`$ 取 1。故若 $`R_b\ge0`$，只须验 $`0\lt t\le t_0`$。这时方括号乘 $`t`$ 后恰为 $`(1+M)t[1-\log((1+M)t)]`$。代入 $`x=(1+M)t`$，将 $`x`$ 放宽到全正半轴，左边最小值为 $`X_b-u\exp(-R_b/w)`$。所以充分条件是
```math
\boxed{\quad s-J\ge\max\left\{0,\ w\log\frac{u}{a+D_0b}-a C_b\right\}
\quad(0<b\le1).\quad}\qquad (5)
```
这里对数内的分子是 $`u`$ 而不是 $`w`$。

## 4. 连续证书

**$`0\lt z\le1/2`$。** 有 $`Z\le1/32`$，$`0.8\lt\gamma\lt0.83`$，$`8\lt A_0\lt9`$。由 $`h`$ 的积分式得
```math
a\ge\frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}>Z/13.
```
又 $`r_{A_0}\gt0.999`$，$`1-r_{A_0}\le\gamma Z/A_0^p`$，所以 $`s\gt2/Z`$，$`h_2\le\alpha A_0^{1-p}(1+Z)^\gamma\lt0.001`$，$`J\lt1.57`$。因 $`u\lt2,w\lt2.426`$，(5) 右边至多 $`2.426\log(26/Z)`$。$`Z[1.57+2.426\log(26/Z)]`$ 递增，右端用 $`\log832\lt7`$ 即小于 2。

**$`1/2\le z\le12/5`$。** 令 $`W=(1+1/Z)^\gamma`$，有
```math
q=z/W,\quad D_0\ge(1-\alpha)W,\quad
h_2\le\alpha W(z/A_0)^{p-1}.
```
由上面的积分式，$`h`$ 对 $`Z`$ 递减、对 $`\gamma`$ 递增。每个区间只须取 $`h`$ 的上界，从而得到 $`a`$ 的正下界。理由是固定 $`D_0,b`$ 时，令 $`Y=(1+a)/(a+D_0 b)`$，则
```math
\partial_a[(1+a)\log Y]=\log Y+1-Y\le0 .
```
故把 (5) 右侧的 $`a,D_0`$ 同时换成各自下界仍给出上界，且 $`u,w`$ 随 $`a`$ 一起换。

记换后 $`L(b)=w\log(u/(a+D_0 b))`$。第一支 $`L(b)-a A_0(1-b)`$ 凸，只验 $`0,1`$。第二支 $`L(b)+2a\log b`$ 的导数符号为 $`2a^2-(w-2a)D_0 b`$ 的符号，故只验
```math
b_*=\min\left\{1,\frac{2a^2}{(w-2a)D_0}\right\},\qquad w-2a>0.
```

[verify_lower_small.py](verify_lower_small.py) 只调用 [ramp_constants.py](../../finite-threshold/ramp_constants.py) 的向外舍入区间运算。每个 $`z`$ 片分别搭配两个闭区间 $`p\in[5.0749,5.35],[5.35,5.63]`$，不按指数采样。默认 58 片、116 个闭盒，(5) 左减右的最小认证下界 $`\gt0.0110898`$；加密一次为 232 盒、$`\gt0.0169579`$，两次为 464 盒、$`\gt0.0198288`$。与零端的解析比较合用即证 (1)。

~~~sh
python -B verify_lower_small.py
python -B verify_lower_small.py --refine 1
python -B verify_lower_small.py --refine 2
~~~
