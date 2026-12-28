# 观测窗口会漂移：从平方根以内到四分之三次方以内

[十六列的自由性](ring-edge-mixed.md) · [五种计数、系数比较引理](ring-edge-series.md) · [原来的窗口](ring-edge-window.md) · [有限整数复核](verify_ring_edge_drift.py)

**后续。** [中心首项法](ring-edge-center.md)把维数等价推进到 $`j=o(d^{6/7})`$；本页的正态观测窗口仍按 $`j=o(d^{3/4})`$ 使用。

仍取深度 $`d`$、实际偏移 $`j=(W-3d)/2\ge0`$。$`G`$ 是[指定首项](ring-edge-series.md)生成的子代数，权 18 取指定提升；$`M`$ 是整个动机分次。$`R_V(r)`$ 是 $`V`$ 在所有至多 $`r`$ 个非零位置上的求值合起来的秩，非整数预算向下取整。只数能辨认的独立方向，不抽样元素。

**结论。** 令 $`d\to\infty,\ j=o(d^{3/4})`$。写 $`\rho+\rho^4=1,\ 0\lt\rho\lt1`$，置
```math
 h=1+4\rho^3,\quad p=\frac{\rho^3}{h},\quad
 \sigma^2=\frac{\rho(1-\rho)}{(4-3\rho)^3},\quad
 \beta=\rho-4p+12p^2.
```

1. $`\dim G_{d,j}\sim B_{d,j}`$，其中 $`B`$ 是 Broadhurst–Kreimer 形式计数。没有用该猜想。
2. 对任意固定实数 $`s`$，有
```math
 \boxed{\displaystyle
 \frac{R_{G_{d,j}}(p d+\beta j+s\sigma\sqrt d)}{\dim G_{d,j}}\ \longrightarrow\ \Phi(s).} \qquad (1)
```
$`\Phi`$ 为标准正态分布函数。中心是 $`0.15083734046\ldots\,d+0.39416543648\ldots\,j`$，宽度为 $`0.18098634337\ldots\sqrt d`$。读回任意固定比例 $`0\lt\alpha\lt1`$ 所需最少位置数为 $`pd+\beta j+\sigma\sqrt d\,\Phi^{-1}(\alpha)+o(\sqrt d)`$。

例如 $`j/\sqrt d\to1`$ 时，沿用原中心 $`pd`$ 只能读回 $`\Phi(-\beta/\sigma)=1.47077\ldots\%`$，改用新中心才趋于一半。若 $`j/\sqrt d\to\infty`$ 仍在上述范围内，原中心的比例趋零（先用任意固定负 $`s`$ 控制，再令 $`s\to-\infty`$）。**主比例没变，差别发生在窗口内部。**

这些不是全空间的比例结论，也不是读全的代价。另见[全空间的界](ring-edge-full-window.md)与[最后一个方向](ring-edge-last.md)。

## 1. 新下界恰好补过三次

令 $`x,y`$ 分别记深度、偏移。写
```math
 \begin{aligned}
 A&=1-x-x^4,\qquad L_0=x^4,\qquad L_1=x^2+x^5,\\
 L_2&=x^2+x^3+x^4+x^5+x^6,\\
 L_3&=x^2+x^3+2x^4+2x^5+x^6+x^7 .
 \end{aligned}
```
[十六列](ring-edge-mixed.md)的字母级数是 $`\sum_{i=0}^3 L_i y^i/(1-x)`$。令 $`T`$ 计它们的自由李代数再加深度一的 $`X`$。由于每列含全部 $`\delta`$ 后裔，这次连加上 $`X`$ 后也对括号封闭。按[Witt 反演](ring-edge-series.md)记
```math
 P_T=1-x-\sum_{i=0}^3 L_i y^i,\qquad T=\mathcal W(P_T).
```
包络级数分子 $`1-x`$ 的缺省恰对应加回 $`X`$。旧自由族 $`S`$ 的字母都在新子代数中，故逐格
```math
                    S\le T\le\dim G\le U,\qquad \dim G\le\dim M ,
```
$`U`$ 是只施加前 26 带真实二次关系的上界。

令 $`H`$ 为 $`\prod_{a\ge1}(1-xy^a)^{-1}`$ 截到 $`y^4`$（包括常数项）。这是为了剔除只在深度一出现的差别。由
```math
 P_B=1-\frac{x}{1-y}-\frac{x^4-x^2y^3}{(1-y^2)(1-y^3)}
```
直接相乘得
```math
 \begin{aligned}
 P_T-H P_B&=D(x)y^4+O(y^5),\\
 D(x)&=2x^2+2x^3+2x^4+4x^5+3x^6+x^7+x^8 .
 \end{aligned} \qquad (2)
```
取对数反演，$`d\ge2`$ 时 $`j=0,1,2,3`$ 有 $`T=B`$，而
```math
                   B_{d,4}-T_{d,4}=[x^d]\frac{D(x)}{A(x)} . \qquad (3)
```
确实 $`-\log H`$ 反演至偏移 4 只扣掉深度一，四次首差没有重复项。式 (3) 是**上下界之间的距离**，不表示真的有那么多独立方向尚未生成。 [第四格的十五个起点](ring-edge-four.md)解释了分子每一项从哪里来，并用两张网格补齐到深度 15。

| $`d`$ | $`j`$ | 旧下界 $`S`$ | 新下界 $`T`$ | 上界 $`U=B`$ | 剩余差 |
|---:|---:|---:|---:|---:|---:|
| 15 | 4 | 1279 | 2103 | 2363 | 260 |
| 25 | 4 | 116969 | 162124 | 168646 | 6522 |
| 50 | 4 | 2192014998 | 2602596546 | 2623180508 | 20583962 |
| 100 | 4 | 140008367302551342 | 152637800983618051 | 152842846599270571 | 205045615652520 |

## 2. 上下界在何处开始分开？

$`H`$ 在 $`(\rho,0)`$ 处等于 1，乘上它不改局部根。并且 $`\log H`$ 中 $`x`$ 的次数不超过 $`y`$ 的次数，故 $`j\lt d`$ 时反演没有影响。将 (2) 代入[系数比较引理 §4](ring-edge-series.md)：
```math
 \log(T_{d,j}/B_{d,j})
 =-\kappa\frac{(j)_4}{d^3}+O(j^5/d^4+e^{-\eta d}),
 \qquad \kappa=\frac{D(\rho)h^3}{\rho}=83.47853642\ldots . \qquad (4)
```
这里 $`(j)_4=j(j-1)(j-2)(j-3)`$。两式在 $`y=0`$ 时都是 $`A`$，对数根的一次系数都是 $`1/h`$。另一方面 $`U/B\to1`$ 在 $`j=o(d^{26/27})`$ 已证。夹逼得到开头的维数等价，且：

* 若 $`j/\sqrt d\to c\ge0`$，则对只用 $`X,Y,E`$ 的自由计数 $`L`$，由 $`B/L`$ 的二次比较，
```math
                 \dim G_{d,j}/L_{d,j}\to \exp(hc^2/\rho).
```
原来的上下两个指数常数合成一个。
* 若 $`j/d^{3/4}\to c\gt0`$，则 $`\dim G/B`$ 的下极限至少 $`e^{-\kappa c^4}`$、上极限至多 1。这里只知道新自由族相对 $`B`$ 发生偏离，**不能**称 $`3/4`$ 是真实空间的临界指数。

## 3. 不需要猜哪些字母一定花第二槽

按原齐次字母取自由李代数的 Lyndon 基。给每个偏移 0 或 1 的字母记 1，偏移 2 或 3 的记 $`b`$；$`b=1,2`$ 各计一次。只看 $`d\ge2`$。令 $`C_b(z)`$ 为这个格中按总花费标记的基数多项式，则
```math
 \begin{aligned}
 P_b(x,y,z)&=1-x-z(L_0+L_1 y)-z^b(L_2 y^2+L_3 y^3),\\
 C_b(z)&=\sum_{m\mid\gcd(d,j)}\frac{\mu(m)}m
 [x^{d/m}y^{j/m}](-\log P_b(x,y,z^m)),\qquad C_b(1)=T_{d,j}.
 \end{aligned}
```
记 $`N_b(r)=\sum_{t\lt r}[z^t]C_b(z)`$，下式取整数预算 $`r`$：
```math
                 N_2(r)\ \le\ R_G(r)\ \le\ N_1(r)+\dim G-T . \qquad (5)
```
左边：花费按 2 计仍够用的全部基向量，其线性组合在此预算下能由[十六列定理](ring-edge-mixed.md)读出。右边：按 1 计仍超预算的所有基向量都在核中。两个论断都只要求不等式，不要求换基保持权重或槽数。也可直接得到有限比例界
```math
            \frac{N_2(r)}{U}\ \le\ \frac{R_G(r)}{\dim G}\
               \le\ 1-\frac{T-N_1(r)}{U}\qquad(\dim G>0).
```

## 4. 大误差本身不小，但取比值时消掉

记 $`r(z)+z r(z)^4=1`$，$`r(1)=\rho`$；令 $`R_b(y,z)`$ 为 $`P_b`$ 从这里延出的解析根。写
```math
 f_b(y,z)=\log\frac{r(z)}{R_b(y,z)}
 =a(z)y+\sum_{k\ge2} f_{b,k}(z)y^k,\qquad
 a(z)=\frac{z(r(z)+r(z)^4)}{1+4z r(z)^3}.
```
两种花费的根在零次、一次都相同。对有界实数 $`v`$、$`w=v/\sqrt d`$、$`z=e^w`$，有
```math
 C_b(z)=\frac{r(z)^{-d}}{d}\left([y^j]\exp(df_b(y,z))+O(e^{-\eta d})\right).
```
与[原窗口 §3](ring-edge-window.md)一样，简单根以外的对数在固定较大的圆盘内解析，$`j=o(d)`$ 时柯西估计仍指数小。反演中的 $`z^m`$ 不必靠近 1，但 $`-\log P_b`$ 系数非负且标记次不超过深度，故重复项相对在 $`z=1`$ 的估计只多出 $`e^{O(\sqrt d)}`$。

关键是不能再把一次项以外的贡献直接扔掉。取固定的复邻域 $`|w|\lt\epsilon`$，记 $`c_n=[y^n]\exp(df_b(y,e^w))`$。令 $`t_n=nc_n/(da c_{n-1})`$，参数 $`e^w`$ 略去。由求导
```math
 t_n=1+\sum_{k=2}^n \frac{k f_{b,k}}{a^k}
 \frac{(n-1)_{k-1}}{d^{k-1}t_{n-1}\cdots t_{n-k+1}} .
```
缩小邻域后 $`a`$ 有正的模下界，$`|f_{b,k}/a^k|\le C^k`$。由 $`t_1=1`$ 开始归纳，若此前 $`|t_i|\ge1/2`$，则几何级数给出 $`|t_n-1|\le C' n/d\lt1/2`$，一致适用于 $`n\le j=o(d)`$。所以无零分母，且可用 1 附近的对数。于是
```math
 c_j=\frac{(da)^j}{j!}\exp E_b(w),\qquad
 E_b(w)=\sum_{n=1}^j\log t_n=O(j^2/d).
```
实参数下 $`c_j\ge(da/2)^j/j!\ge1`$，故前述指数误差也是相对误差。$`E_b`$ 在固定复邻域上解析有界于上述量级，在一半大小的圆盘内由柯西导数估计，
```math
 E_b(v/\sqrt d)-E_b(0)=O(j^2/d^{3/2})=o(1).
```
这一步使得 $`j`$ 即使超过 $`\sqrt d`$ 仍然可算。

最后令 $`g(w)=\log(\rho/r(e^w))`$，直接隐式微分得
```math
 g'(0)=p,\qquad g''(0)=\sigma^2,\qquad
 \left.\frac{d}{dw}\log a(e^w)\right|_{w=0}
     =1-p\rho h-4p(1-3p)=\beta.
```
展开 $`d g(w)+j\log(a(e^w)/a(1))`$，二次以上所舍项为 $`O(d|w|^3+j|w|^2)=o(1)`$。故两种花费都满足
```math
 e^{-v(pd+\beta j)/\sqrt d}
 \frac{C_b(e^{v/\sqrt d})}{C_b(1)}\ \longrightarrow\
             e^{\sigma^2v^2/2}.
```
由矩母函数收敛定理，两者中心化后除以 $`\sigma\sqrt d`$ 均收敛到标准正态。位置数比槽数多一，取整也无影响。再用 (5) 和 $`T/\dim G\to1`$，即得 (1)。

## 5. 核验

[脚本](verify_ring_edge_drift.py)由十六列实际深度构造分母，检查 (2)、(3)；在 $`1\le d\le100,0\le j\le29`$ 共 3000 格对两个预算逐格做带标记的 Witt 反演，核整数性、总数及界。对 $`2\le d\le100,0\le j\le3`$ 共 396 张已知精确位置表，逐个预算检查 (5)。实数常量只用于显示。有限复算不是正态极限的证明。

~~~text
python -B verify_ring_edge_drift.py
python -B -O verify_ring_edge_drift.py
~~~
