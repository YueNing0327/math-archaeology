# 定向补价：纯线性切向行能支付任意多段的法向损失

**已证范围。** 对 $`1\le p\le5`$，在[面片配价问题](../high-limit/cut-prices.md)中，可以给每个切向方向一个只看本方向截线的价格，使任意非线性法向行与**所有纯线性切向行**同时满足配价不等式。截线可以有任意多个间断。这里的纯线性是指每个切向单价是绝对坐标的非负线性组合；方向之间不必对称。

证明的关键是，悬空不能一概罚 $`\log 2`$。先按墙的位置计算需要弥补的部分，再证明它能由两类余量共同支付：额外的墙和相邻截线的不一致。本篇本身不证明所有方向都取非线性单价时的全局结论。

## 1. 统一的标价

对正半轴上的有界可测集 $`B`$ 记 $`\ell=|B|`$。$`\ell=0`$ 时下面的积分价格和补价都取零。否则 $`R=\mathrm{ess\,sup}B`$。定义

```math
K(x)=\frac45(x+x^2+x^3+x^4+x^5),\qquad k=K',\qquad
J(A)=\int_{0<x<z<1} k(x)\mathbf1_{x\notin A}\mathbf1_{z\in A}\,dx\,dz .
```

这是[定向损失定理](../high-limit/directed-loss.md)的 $`p=5`$ 核，已吸收因子 $`4/5`$。定义

```math
D(B)=\left[R J(B/R)+\ell\log(\ell/R)\right]_+,\qquad
\Lambda(B)=\ell\log\ell-D(B).
```

补价 $`D`$ 一次齐次，初始区间 $`B=(0,\ell)`$ 的补价为零。$`\Lambda`$ 在尺度变换下满足
$`\Lambda(cB)=c\Lambda(B)+c\ell\log c`$。

设 $`S`$ 为第 $`k_0`$ 张单位面上的非空网格并（此处用 $`k_0`$ 区别于核 $`k`$）。记 $`B_j`$ 为其平行第 $`j`$ 轴的截线，采用

```math
h_{k_0}=1,\qquad h_j=\frac1{|S|}\int\Lambda(B_j)\,dx_{\widehat{j,k_0}}\quad(j\ne k_0).
```

**法向可行。** 先看 $`p=5`$。在 $`t\ge R`$ 时
```math
tJ(B/t)=\frac1t\int_{0<x<z<R} k(x/t)\,\mathbf1_{x\notin B}\mathbf1_{z\in B}\,dx\,dz
```
不随 $`t`$ 增加而增大，因 $`k`$ 非负非减。取 $`t=1\ge R`$，得 $`-\Lambda(B)\ge J(B)`$。对 $`1\le p\le5`$，含因子的定向核不超过 $`k`$：去掉因子后，核为
```math
\frac{1-x^p[1+p(1-x)]}{(1-x)^2},
```
它对 $`p`$ 非减，因为 $`\log x\le x-1`$；因子 $`1-1/p`$ 也非减。于是[定向损失式 (1)](../high-limit/directed-loss.md)逐截线即给
$`T_{k_0}-F_{k_0}\ge\sum_j q_{k_0j}(h_j-h_{k_0})`$。

## 2. 两条一维上界

本节证明，不论有多少段，

```math
\boxed{\quad 0\le D(B)\le \min\left\{\ell\log2,\ \inf_{s\ge0}|B\triangle(0,s)|\right\}.\quad} \qquad (1)
```

下面把 $`R`$ 归一为 1。写 $`L=|B|\in(0,1]`$，$`m(x)=|B\cap(x,1)|`$。令 $`m_0(x)=\min(L,1-x)`$，对应最右端的等长区间。由 $`m'=-\mathbf1_B`$ 几乎处处，分部积分得

```math
J(B)=\int_0^1\left[k(x)m(x)-\tfrac12 k'(x)m(x)^2\right]dx-\tfrac12 k(0)L^2. \qquad (2)
```

用到三个一元多项式界，文末给出全整数复算：

```math
k'\le3k,\quad (1-x)k(x)\le8/5,\quad
(4/5-x)k(x)\le1\quad(0\le x\le1).
```

### 2.1 先证 $`D\le L\log2`$ 且 $`D\le1/4`$

若 $`L\le1/3`$，(2) 的被积函数在 $`[0,m_0]`$ 非减，故 $`J(B)\le L K(1-L)`$。由[长环一元界的有理证明](../norm-frontier/long-cycle.md)第 4 节，$`K(1-L)=h_5(L)\le\log(2/L)`$。两条结论均成立。

若 $`L\gt1/3`$，逐点将 (2) 的凹二次式与其在 $`m_0`$ 处的值比较，它至多增加
$`\frac12 k'(x)(m_0(x)-1/3)_+^2`$，因为抛物线顶点不少于 $`1/3`$。记其积分为 $`E(L)`$，则
```math
J(B)+L\log L\le \tfrac45(1-L)+L\log L+E(L).
```
直接积分得 $`E(1/2)=62771/1749600\lt0.036`$，$`E(1)=8272/54675\lt0.152`$，且 $`E`$ 非减。在 $`[1/3,1/2]`$ 和 $`[1/2,1]`$ 上分别代入该段右端的 $`E`$，前两项是凸函数，只查各自两端即可，两段上界均小于 $`0.22`$。这里 $`\log2\gt0.69,\ \log3\gt1.08`$ 已足够。因此 $`D\lt1/4`$ 且 $`D\le L\log2`$。

### 2.2 再证 $`D\le |B\triangle(0,s)|`$

可设 $`0\le s\le1`$。令 $`e=|(0,s)\setminus B|,\ u=|B\cap(s,1)|`$，则 $`s=L+e-u`$。若 $`e+u\ge1/4`$ 则已得证。以下假定 $`e+u\le1/4`$。

按左端 $`x`$ 是否小于 $`s`$ 分解 $`J`$。在前半段有 $`m(x)\le s-x+u=L+e-x`$，故前半段的贡献至多为
```math
e\cdot\sup_{0\le x\le s} k(x)(L+e-x).
```
在后半段，$`m(x)\le u\le1/4`$，将 (2) 的分部积分改在 $`[s,1]`$ 进行，左端边界值固定为 $`m(s)=u`$，所以后半段的积分被把这 $`u`$ 长度全部推到最右所支配，至多为 $`u[K(1-u)-K(s)]`$。

当 $`L\le11/20`$ 时，$`L+e\le4/5`$，故第一项至多为 $`e`$。又
```math
u[K(1-u)-1]\le u[\log(2/u)-1]\le -L\log L.
```
最后一步：$`L\le1/4`$ 用 $`u\le L`$ 和 $`-u\log u`$ 单调；否则左边的对数上界在 $`u\le1/4`$ 时不超过 $`(\log 8-1)/4\lt0.275`$，而 $`-L\log L`$ 在 $`[1/4,11/20]`$ 的端点都超过 $`0.275`$。$`u=0`$ 用连续延拓。于是 $`D\le e+u`$。

当 $`L\ge11/20`$ 时，第一项至多为 $`8e/5`$。写 $`b=1-L\in[0,9/20]`$，有 $`e\le\min(b,1/4-u)`$ 和 $`K(s)\ge K(1-b-u)`$。用 $`-L\log L\ge b(1-b)`$，只需

```math
b(1-b)-\tfrac35\min(b,1/4-u)+u
-u[K(1-u)-K(1-b-u)]\ge0. \qquad (3)
```

当 $`b\le1/12`$，方括号至多为 $`b k(1)=12b\le1`$。其余范围的有理网格证明见 §5，覆盖整个连续矩形而非只看节点。至此 (1) 得证。

## 3. 纯切向线性边：额外的墙与截线不一致共同支付

对两个不同切向坐标 $`x,y`$，固定其余坐标，考虑面片的二维截片 $`A`$。单价为 $`2y`$，收费方向为 $`x`$。记 $`B_y=\{x:(x,y)\in A\}`$，$`C_x=\{y:(x,y)\in A\}`$；$`n(y)`$ 为 $`B_y`$ 的正端点数（零不收费）。要证

```math
\boxed{\displaystyle
2\int y n(y)\,dy\ \ge\ |A|+\int\Lambda(C_x)\,dx-\int\Lambda(B_y)\,dy.} \qquad (4)
```

零面积截片忽略。把两个坐标同倍缩放，使 $`Y=\{y:|B_y|\gt0\}`$ 长度为 1。由 $`\Lambda`$ 的缩放关系，两项新增的对数抵消，故不失一般性。记 $`l(y)=|B_y|,\ \beta(x)=|C_x|\le1`$，并记 $`\varphi(l)=1-l+l\log l\ge0`$。

用 $`\Lambda(C_x)\le\beta\log\beta\le-\beta(1-\beta)`$，以及 $`2\int_Y y\,dy\ge1`$，所以只需证明

```math
\int_Y \left[D(B_y)-\varphi(l(y))\right]dy
\le 2\int_Y y(n(y)-1)\,dy +\int\beta(x)(1-\beta(x))\,dx . \qquad (5)
```

把 $`Y`$ 分成两组：净截线 $`N`$ 指只有一个正端点，即 $`B_y=(0,l(y))`$；其余为 $`M`$，令 $`a=|M|`$。净截线的左端贡献非正。对每条 $`y\in M`$ 有以下两种上界：

1. $`D(B_y)-\varphi(l)\le l\log2-\varphi(l)\le1`$，末式在 $`l=2`$ 取等。
2. 对每个 $`z\in N`$，有 $`D(B_y)-\varphi(l)\le |B_y\triangle B_z|`$，由 (1) 的第二条。

将第一个上界乘 $`a`$，第二个对 $`z\in N`$ 积分，两者权数合计为 1。再对 $`y\in M`$ 积分，左侧至多

```math
a^2+\int_M\int_N |B_y\triangle B_z|\,dz\,dy.
```

第一项由额外墙费支付：$`n\ge2`$ 在 $`M`$ 上，故 $`2\int_M y(n-1)\,dy\ge a^2`$。第二项由

```math
\frac12\int_Y\int_Y |B_y\triangle B_z|\,dz\,dy
=\int \beta(1-\beta)\,dx
```

支付。于是 (5) 和 (4) 成立。尤其，证明不需截线连续、单段、同宽或相互嵌套。

## 4. 其他线性项与适用范围

将 (4) 对剩余坐标积分并除以 $`|S|`$，就是纯切向边 $`i\to j`$ 对价格 $`h_j-h_i`$ 的支持，单位盒成本与边际流均为 1。

若边指向固定法向 $`k_0`$，单价 $`2x_{k_0}`$ 在单位面为 2。只需逐截线验证 $`2n\ge2l-\Lambda(B)`$。有 $`0\lt l\le1`$。净截线时 $`D=0`$，$`2l-l\log l\le2`$；其余用 $`D\le l\log2`$，右端至多 $`2+\log2\lt4`$。若单价为自身坐标 $`x_i`$，最远正端点不小于总截长，该项没有边际流。按非负系数加和即得所有线性切向行。

所以对指定一张面，当其法向单价是指数 $`1\le p\le5`$ 的对角加权幂范数或这些项的有限正和，而其他方向均为绝对坐标正线性组合时，归一化最佳盒的边际流守恒使所有价格项相消，该面没有严格获利的台阶。**本篇没有据此判定其他面或所有非线性切向行。**

## 5. 多项式界的整数核验

以下代码仅用 Python 标准库。在单元格上用单调方向取端点，故每一项给出整格下界。令 $`x\in[i/N,(i+1)/N]`$。脚本中 $`k(i)`$、$`k'(i)`$ 对应以 $`5N^4`$ 缩放后的核与导数，$`K(i)`$ 对应 $`5N^5`$ 缩放后的原函数。式 (3) 在小矩形 $`b\in[i/N,(i+1)/N],u\in[j/N,(j+1)/N]`$ 上，$`b(1-b)`$ 在左端最小，$`\min(b,1/4-u)`$ 用右端 $`b`$ 和左端 $`u`$ 作上界。方括号对 $`b`$ 非减、对 $`u`$ 非增，故也用右端 $`b`$ 和左端 $`u`$；括号外的负项乘子取右端 $`u`$。最后的整数式以 $`5N^6`$ 缩放。

~~~python
from fractions import Fraction as F

N = 500

def K(i):
    return 4*sum(i**r*N**(5-r) for r in range(1,6))

def k(i):
    return 4*sum(r*i**(r-1)*N**(5-r) for r in range(1,6))

def derivative(i):
    return 4*sum(r*(r-1)*i**(r-2)*N**(5-r) for r in range(2,6))

checks = [
    min(3*k(i)-derivative(i+1) for i in range(N)),
    8*N**5-max(k(i+1)*(N-i) for i in range(N)),
    5*N**5-max(k(i+1)*(4*N//5-i) for i in range(4*N//5)),
    min(5*i*(N-i)*N**4 - 3*min(i+1,N//4-j)*N**5
        + 5*j*N**5 - (j+1)*(K(N-j)-K(N-j-i-1))
        for i in range(N//12,9*N//20) for j in range(N//4)),
]
assert all(x>0 for x in checks)
print(checks)

def excess(t):
    # E(t) for t >= 1/3, split at x=1-t and x=2/3.
    u, l = F(2,3), 1-t
    return F(2,5)*sum(r*(r-1)*(
        (t-F(1,3))**2*l**(r-1)/(r-1)
        + u**2*(u**(r-1)-l**(r-1))/(r-1)
        - 2*u*(u**r-l**r)/r
        + (u**(r+1)-l**(r+1))/(r+1)) for r in range(2,6))

assert excess(F(1,2)) == F(62771,1749600)
assert excess(F(1)) == F(8272,54675)
~~~

四个整数下界依次为 $`748993975920`$、$`5218110469120`$、$`20817281800000`$、$`394458184151584`$。它们的量级因分母不同不可横向比较。本篇最后的 $`5`$ 来自选择统一多项式核，不是对最优临界指数的认定。
