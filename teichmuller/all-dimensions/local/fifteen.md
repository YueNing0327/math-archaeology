# 只改变第二层的计量尺度：从 17 维到 15 维

**研究手稿，未经过同行评审或形式化验证。** 沿用[主问题](README.md)的记号。与 [17 维档](lower.md) 合用，得到
```math
\boxed{p_n=R_n\quad(n\ge15),\qquad
\min(5.73,R_n)\le p_n\le R_n\quad(n\ge3).}
```
本页还给出[下一档](thirteen.md)复用的换尺度与连续证书。不改变原问题的权重，也不限制竞争集合。

## 1. 补上三组参数

对 $`n=15,16`$ 取 $`p=R_n`$，对 $`n=14`$ 取 $`p=5.73`$。由[接触切线法](fifteen-normal.md)，三者均落在 $`[5.67,5.73]`$。沿用该页的 $`A,B,\Psi`$，取
```math
 c=\log2,\quad d=1/6,\quad A_0=2c/d,\quad
 M=.249,\quad K=.093,\quad F=1+M,\quad
 \alpha=.43,\quad \eta=.92 .
```
$`A`$ 是正半轴上 $`e^u-1-u`$ 到 $`\log F`$ 后接切线的凸函数，负半轴为零。各档的 $`B`$ 均有
```math
 0\le B'(t)\le \min\{M,K(t-.12)_+\},\qquad B(t)\le rA(t/r),\qquad r=n-2.
```
法向 (N)、任意合并行的法向、环账和冻结分母压缩由同页证明。还需两项负侧估计。

* 对 [lower.md §2](lower.md) 式 (1) 取 $`\xi_0=\min(c,d(1-\beta)/\beta)`$、$`T=-\log\beta+\xi_0`$。当 $`\beta\ge.95`$ 时 $`T\le\log(20/19)+1/114\lt.12`$，当 $`\beta\le.1`$ 时 $`\beta-1-\log\beta\gt3c-1\gt(1+c)M`$。其余按闭片估计，右侧取右端、左侧取左端。故第一层的切向导数仍至多为 2，[paths.md 式 (5)](paths.md) 可用。
* 因 $`.12+M/(2K)\gt1`$，将斜率上界从零积分，用 [lower.md §3](lower.md) 同一凹性比较，得 $`B(t)\le M(t-1+e^{-t})`$ 对 $`t\ge0`$ 成立。这一步不要求实际帽等于 $`M`$。

## 2. 物理拆分不变，辅助图另选高度

按 [budget.md §1](budget.md) 记一根原线长 $`l`$，$`v=\delta/(2c)\le l/2`$，$`f=l-v`$。除最远端外的其他正端点仍支付
```math
\alpha w(A_0v,y)+(1-\alpha)w(0,y).
```
不把 $`f`$ 改为 $`l-v/\eta`$。仅在对第一项用 [paths.md 式 (9)](paths.md) 时取
```math
 \Lambda=\eta A_0,\qquad
 w_{\Lambda}(x,y)=w(\Lambda x,y),\qquad
 w_{\Lambda}(v/\eta,y)=w(A_0v,y).
```
辅助图的底集 $`E=\{v\gt0\}`$ 不变，体积变成 $`V_2/\eta`$，高度核变成 $`T_2/\eta`$：在该文式 (8) 里把层长 $`\ell(t)`$ 换成 $`\ell(\eta t)`$ 再换元即可。投影基准 $`M_j(E)`$ 则**不除**以 $`\eta`$。

对每个平片按原非空底长归一。用 $`b=|E|`$、$`Z=z^p`$、$`\gamma=1-1/p`$、$`r_j=(1+Z/j^p)^{-\gamma}`$、$`q=Zr_1`$（此 $`q`$ 不是法向的斜率帽）。由[单行恒等式](../../limit-closure/alternate.md) §1，代入后所需的平面不等式成为
```math
 1-\mathcal C(H)-h[1-\mathcal C(H_1)]+D b^2-h_2T_2+sV_2\ge0,\qquad (1)
```
```math
\begin{aligned}
 h&=(1-r_1)/(\gamma q),&
 h_2&=\alpha A_0(1-r_\Lambda)/(\gamma q),\\
 s&=(\alpha A_0r_\Lambda-r_1)/q,&
 D&=[(1-\alpha)z+\alpha\Lambda(Z/\Lambda^p)r_\Lambda]/q.
\end{aligned}
```
$`D`$ 在本页是系数 $`1-k`$，不是底集。$`H_1`$ 仍是高 $`f`$ 的贴底图，$`T_2,V_2`$ 仍按原 $`v`$ 定义。$`\alpha,\eta`$ 在整条行及所有 $`z`$ 上固定，未在期望内部重新选择投影下界。交叠和两层熵均用物理量，所以仍可取
```math
 C_b=\min\{A_0(1-b),-2\log b\},\qquad
 \mathcal H^*\ge C_bV_2,\quad
 \mathcal H_1^*\le(9/8)\mathcal H^*,\quad
 T_2\le\min\{(p-1)V_2,.78\mathcal H^*\},
```
见[原交叠与第一层](../../limit-closure/alternate.md)和[第二层配对](lower-second.md)。$`b=0`$ 不用交叠式。

## 3. 同一个端点检验

给定正数 $`a,D,N`$，记 $`u=1+a`$。两段都只需验证
```math
 s-J\ \ge\ \max\left\{0,Fu\log\frac{u}{a+Db}-N C_b\right\}
 \quad(0<b\le1).\qquad (2)
```

* $`0\lt z\le2.4`$：用 [lower-small.md §§1–3](lower-small.md) 的冻结分母和删层计算。式 (1) 中只替换系数，原、删后纵向长度在 $`v=l/2`$ 仍准确相等。取
  $`a=N=1-h,\ J=h[1+d+M(1+c+d)]+4.73h_2`$。
  该证的超模下界改成 $`.0009772/\ell`$；取端点所需的凹性由 $`1+M\gt4cM`$ 得到。
* $`z\ge2.4`$：用 [lower.md §3](lower.md) 与本页 §1 的负侧估计，取
  $`a=1-Fh,\ N=1-\tfrac98 Fh-.78h_2,\ J=0`$。
  确切地说，熵项至少为 $`N\mathcal H^*\ge N C_b V_2`$。于是 [budget.md 式 (6)](budget.md) 成立所需的充分条件正是 (2)。这一步只需 $`N\gt0`$，不要求 $`b=1`$ 最坏。

对固定 $`D,b`$，$`u\log(u/(a+Db))`$ 关于 $`a`$ 的导数为 $`\log Y+1-Y\le0`$，其中 $`Y=u/(a+Db)`$。故右侧可用 $`a,D,N`$ 下界，**$`u`$ 随 $`a`$ 一起变**。换后要验 $`0\lt b\le B_0`$ 时，仿射扣项对应的函数凸，只查 $`0,B_0`$；对数扣项对应的导数符号为 $`2Na-(Fu-2N)Db`$ 的符号，只查
```math
 b_*=\min\{B_0,2Na/[(Fu-2N)D]\}
```
（$`Fu\le2N`$ 时直接取 $`B_0`$）。本页 $`B_0=1`$；下一档也会用 $`B_0=1/2`$。

## 4. 两端解析证明，中间区间证书

**零端。** $`z\le1/2`$ 时 $`Z\le1/32`$，$`\gamma\lt.83`$。按 [lower-small.md §4](lower-small.md)，$`a\gt Z/13`$。由 $`\Lambda\gt7,\ r_\Lambda\gt.999`$，
```math
 s>2/Z,\qquad h_2\le (\alpha/\eta)\Lambda^{1-p}(1+Z)^\gamma<.001.
```
于是 $`J\lt1.64,\ Fu\lt2.498`$。将 (2) 乘以 $`Z`$，只须 $`Z[1.64+2.498\log(26/Z)]\lt2`$；左侧递增，右端用 $`\log832\lt7`$ 即得。

**中间。** 小段在 $`[.5,2.4]`$ 按 $`z`$ 分片。大段改用
```math
 x=(\Lambda/z)^p,\quad \tau=x/\Lambda^p=z^{-p},\quad
 X=(1+\tau)^\gamma,\quad Y=X/(1+x)^\gamma .
```
直接换元有
```math
\begin{aligned}
 h&=(X/z-\tau)/\gamma,\qquad
 h_2=\alpha A_0[1-(1+1/x)^{-\gamma}]X/(\gamma z),\\
 D&=(1-\alpha)X+\alpha Y,\qquad
 s=\alpha xY/\eta-\tau .
\end{aligned}\qquad (3)
```
$`7.5\lt\Lambda\lt7.73`$，所以 $`2.4\le z\le16`$ 时 $`1/128\lt x\lt2048`$。按 $`x`$ 分片，每片取 $`1/z`$ 的上界为 $`x^{1/p}/\Lambda`$ 的上端与 $`1/2.4`$ 之小者，只用于放大 $`h,h_2`$。

**无穷端。** $`z\ge16`$ 时 $`x\lt1/32,\ \tau\lt10^{-6},\ .82\lt\gamma\lt.826`$。故
```math
 1\le X<1.001,\quad .969<Y\le1,\quad .98<D<1.001,\quad
 h\le\frac{1.001}{.82\cdot16},\quad
 h_2\le\alpha A_0\frac{1.001}{.82\cdot16}.
```
从而 $`a\gt.90,\ N\gt.67`$。代入得 $`2N(a+D)\gt FuD`$，且 $`A_0 N\gt Fu\log(u/a)`$（用 $`\log t\le t-1`$）。故只剩 $`b=1`$。记 $`k=1-D`$，则
```math
 s=\frac{\alpha xY}{\eta}\left(1-\frac{\eta}{\alpha\Lambda^pY}\right)>.999\frac{\alpha xY}{\eta},
 \qquad k=\alpha Y[(1+x)^\gamma-1]-(X-1)\le\alpha\gamma xY .
```
若 $`k\le0`$ 自明；否则 $`k/u\lt.01`$，且 $`F\eta\gamma\lt.999\cdot.99`$，故
$`Fu\log(u/(u-k))\le Fk/(1-k/u)\lt s`$。这样比较不需要在两边趋零时保留固定的绝对余量。

## 5. 复核与合并

* [法向证书](verify_fifteen_normal.py) 另附于[接触切线法](fifteen-normal.md)。
* [小段证书](verify_fifteen_small.py) 默认 57 盒、(2) 余量 $`\gt.0103856`$；加密两次 228 盒、$`\gt.0282283`$。
* [导数及大段](verify_fifteen.py) 默认导数 12 片、大段 507 盒，大段余量 $`\ge1.42763\cdot10^{-7}`$；加密两次为 48 片、2028 盒，余量 $`\ge1.24510132\cdot10^{-4}`$。每盒都覆盖整个指数区间。程序只验证相应标量界，不是几何论证的形式化验证。

对固定平片令 $`z\to\infty`$，(1) 给出单独的投影界。连同 (N)、两层预算与环账，用 [README.md §§2.2–2.3](README.md) 的合并和面片判据，得到三档全形状下界。矩形反例给出 $`p_n\le R_n`$。结合 $`n\ge17`$ 的证明和[维数、指数单调性](../../high-limit/threshold.md)，即得页首两式。特别地 $`R_{14}\gt5.73\gt R_{15}`$，故 $`p=5.73`$ 的首次失效维数是 15。
