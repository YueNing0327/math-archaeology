# 第二层损失与原图熵的最优常数

对 [paths.md §§4–5](paths.md) 的 $`T_2,\mathcal H`$，仍取 $`c=\log 2,\ d=1/6`$。令
```math
a=\tfrac12,\qquad \rho=\frac d{2c}=\frac1{12\log 2},\qquad
H(u)=-u\log u,\qquad m_p(u)=(1-1/p)(1-u)[1-(1-u)^p].
```
端点按连续性定义。对任何实数 $`P\ge5`$，同时适用于 $`1\lt p\le P`$ 的最小常数为
```math
\boxed{\quad
T_2\le C_H(P)\mathcal H,\qquad
C_H(P)=\max\left\{\rho(P-1),\;
\sup_{0<u<1}\frac{m_P(u)}{2H(u)}\right\}.
\quad}\qquad (1)
```
特别地 $`1\lt p\le5.63`$ 时可用 **$`C_H=0.736589796`$**，在 $`1\lt p\le6`$ 上统一用 $`0.78`$ 也足够。仍有 $`T_2\le(p-1)V_2`$。这里的最优性仅指这项独立的熵估计，不是整个两层转移的最优性。

| 指数上限 $`P`$ | $`C_H(P)`$ 的严格上界 | 指数上限 $`P`$ | $`C_H(P)`$ 的严格上界 |
|---:|---:|---:|---:|
| 5.075 | 0.677020163 | 5.5 | 0.722810837 |
| 5.1 | 0.679747466 | 5.6 | 0.733418899 |
| 5.2 | 0.690612852 | 5.63 | 0.736589796 |
| 5.3 | 0.701410172 | 6 | 0.775284724 |
| 5.4 | 0.712142023 | 7 | 0.876562380 |

每个上界减去 $`10^{-9}`$ 就是严格下界；[复核脚本](verify_lower_second.py) 包含共 26 组有理证书。新证明的关键是**两种差集使用同一对行**；若先对两个方向分别取最坏列，再相加，常数会偏大。

## 1. 按高度秩配对

记非空原行 $`I_y`$ 的底集为 $`D`$，已归一为 $`|D|=1`$。如 [paths.md §5](paths.md)，取
```math
v(y)=\delta(I_y)/(2c),\quad b=|\{v>0\}|,\quad
\ell(t)=|\{v>t\}|,\quad
S_x=\{y\in D:x\in I_y\},\quad \beta(x)=|S_x|,\quad
\mathcal H=\int H(\beta(x))\,dx.
```
$`b=0`$ 时显然。否则由 $`m_p(u)=u h_p(u)`$、$`m_p`$ 随 $`p`$ 非减及 $`m=m_P`$ 凹且 $`m(0)=0`$，
```math
T_2=\int_0^\infty b\,m_p(\ell(t)/b)\,dt
\le\int_0^\infty m(\ell(t))\,dt .\qquad (2)
```
又由 Bernoulli 不等式 $`m_p(u)\le(p-1)u(1-u)`$，故体积界不需 $`P`$。写
```math
\gamma=1-1/P,\qquad
w(r)=m'(r)=\gamma[(P+1)(1-r)^P-1],\qquad
M=\int_0^1w_+=\int_0^1w_-=\max m\le\gamma ,
```
其中 $`w_+=\max(w,0),\ w_-=\max(-w,0)`$。按 $`v`$ 递减给 $`D`$ 上各行赋秩 $`r(y)\in[0,1]`$，等高按 $`y`$ 递增打破平局。即
$`r(y)=|\{z:v(z)\gt v(y)\}|+|\{z\lt y:v(z)=v(y)\}|`$。
秩服从均匀分布：每个有正测度的等高集都按其累计长度填满相应的秩区间，其余高度由分布函数直接给出。故 $`\{v\gt t\}`$ 是秩长 $`\ell(t)`$ 的前缀，逐层积分得
```math
\int_0^\infty m(\ell(t))\,dt=\int_D w(r(y))v(y)\,dy
=\frac1M\int_{D^2} w_+(r(y))w_-(r(z))[v(y)-v(z)]\,dy\,dz .
```
在 $`\delta(I_y)`$ 中试用 $`I_z`$ 的最优前缀，有
```math
v(y)-v(z)\le a|I_y\setminus I_z|+\rho|I_z\setminus I_y|.
```
对同一列 $`S=S_x`$ 记
$`A=\int_S w_+(r(y))\,dy,\ B=\int_S w_-(r(y))\,dy`$。
代入上式并交换积分，得到
```math
T_2\le\int F(A,B)\,dx,\qquad
F(A,B)=aA(1-B/M)+\rho B(1-A/M).\qquad (3)
```
以下只需逐列证明 $`F(A,B)\le C_H(P)H(\beta)`$。

## 2. 三段列长

**短列 $`0\le\beta\le 1/(2P)`$。** 令 $`t=|S\cap\{w(r)\gt0\}|`$。当 $`0\le u\le 1/(2P)`$ 时，
```math
m'(u)\ge\gamma[(P+1)/2-1]\ge 2\gamma
```
用的是 $`(1-u)^P\ge1-Pu`$。由于 $`w_+`$ 递减且 $`w_-\le\gamma`$，有 $`A\le m(t)`$、$`B\le\gamma(\beta-t)`$。由 $`2a\gt\rho`$，
```math
F(A,B)\le a m(t)+\rho\gamma(\beta-t)\le a m(\beta).
```

**中间列 $`1/(2P)\le\beta\le4/5`$。** 令 $`\theta=\rho/(a+\rho)=1/(1+6\log2)`$。恒等式
```math
F(A,B)=a\theta M+\frac{a+\rho}{M}
(A-\theta M)((1-\theta)M-B)
```
给出三种可能：

* 后两个括号都非负时，增大 $`A`$、减小 $`B`$ 只会增大 $`F`$。把 $`S`$ 换成秩的前 $`\beta`$ 段同时实现这两步；此时 $`B=0`$ 或 $`A=M`$，故 $`F=a(A-B)=a m(\beta)`$。
* 后两个括号都非正时，改取秩的后 $`\beta`$ 段；此时 $`A=0`$ 或 $`B=M`$，故 $`F=\rho(B-A)=\rho m(1-\beta)`$。
* 其余情形 $`F\le a\theta M`$。

第三个界不超过第一个。事实上 $`m`$ 凹，只需检验区间两端：
```math
\frac{m(1/(2P))}{\gamma}\ge \tfrac9{10}(1-e^{-1/2})\ge \tfrac3{10},
\qquad
\frac{m(4/5)}{\gamma}\ge\tfrac15(1-5^{-5})>\theta,
```
而 $`M\le\gamma`$。第二个界至多 $`\rho(P-1)\beta(1-\beta)\le\rho(P-1)H(\beta)`$。

**长列 $`4/5\le\beta\le1`$。** 记 $`u=1-\beta,\ t=|S^c\cap\{w(r)\gt0\}|`$，补集相对 $`D`$。因 $`M-A\le m(t)\le(P-1)t(1-t)`$、$`M-B\le\gamma(u-t)`$，
```math
\frac{F(A,B)}{\rho(P-1)}
\le\frac{\rho(M-A)+a(M-B)}{\rho(P-1)}
\le t(1-t)+\frac{6\log 2}{P}(u-t).
```
由 $`\log2\lt7/10,\ P\ge5,\ u\le1/5`$，有 $`1-6\log2/P\ge4/25\ge4u/5`$。故末式至多
```math
u-t^2-\tfrac45u(u-t)
=u-\tfrac{16}{25}u^2-(t-\tfrac25u)^2
\le H(1-u),
```
其中最后一步用
$`H(1-u)=u-\sum_{j\ge2}u^j/[j(j-1)]\ge u-u^2/[2(1-u)]\ge u-5u^2/8`$。
三段合起来即为 (1) 的上界。

## 3. 两组移位区间给出下界

取 $`p=P,\ D=(0,1)`$，将 $`D`$ 分成长为 $`\beta,1-\beta`$ 的两组，组内行相同。两例都有 $`b=1`$ 且恰好一段单位长的列有熵 $`\mathcal H=H(\beta)`$。

1. 第一组用 $`(10,12)`$，第二组用 $`(10,11)`$。因 $`10d\gt2c`$，两组的最优前缀都是空前缀，$`v`$ 分别为 $`1,1/2`$。故 $`T_2=m_P(\beta)/2`$，实现了 (1) 的整个单变量比值。
2. 第一组用 $`(1,3)`$，第二组用 $`(2,3)`$。因 $`2d\lt c`$，两组都可取 $`(0,3)`$ 为最优前缀，$`v`$ 分别为 $`\rho,2\rho`$。故 $`T_2=\rho m_P(1-\beta)`$，与 $`\mathcal H`$ 的比值在 $`\beta\uparrow1`$ 时趋于 $`\rho(P-1)`$。

上述前缀只需比较空前缀和右端点，因为对单个区间，费用在左端点前递增、区间内递减、右端点后递增。这就证明了最优性。

## 4. 全区间有理证书

对表中给定的上界 $`C`$ 置 $`G(u)=C H(u)-m_P(u)/2`$。由于
```math
uG''(u)=\frac{(P-1)(P+1)}2\,u(1-u)^{P-1}-C,
```
右边严格先增后减。若见证点 $`0\lt l\lt r\lt1`$ 满足
```math
G''(l),G''(r)>0,\quad G'(l)<0<G'(r),\qquad
G(l)+(r-l)G'(l)>0,\qquad (4)
```
则 $`G`$ 在中间的凸区间内为正：$`[l,r]`$ 上用左切线，其余部分用导数符号。两侧凹区间由 $`G(0)=G(1)=0`$ 及弦线控制。比值 $`m_P/(2H)`$ 的两个端点极限分别为 $`0,\gamma/2`$，都小于 $`\rho(P-1)`$，因此当 $`C\gt\rho(P-1)`$ 时上确界也严格小于 $`C`$。这样验证的是整个 $`(0,1)`$，不是有限采样。

运行 **python -B verify_lower_second.py**。每组用脚本表内中心 $`u_0`$ 的左右 $`10^{-8}`$ 作为 $`l,r`$，以有理数验证 (4)，同时验证
```math
\rho(P-1)<C-10^{-9}<m_P(u_0)/(2H(u_0)).
```
分数次幂以清除根号后的整数比较包围；负对数先用倍增把自变量送入 $`[1/2,1]`$，再用 $`2\mathrm{atanh}`$ 正项级数及几何尾界。脚本未使用浮点数。证书与 (1) 只替换 [paths.md §5](paths.md) 的第二层估计；维数、法向和环条件仍须另验。
