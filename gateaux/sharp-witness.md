# 少测一个点就看不出冲突：任意点数与一条固定曲线

[加托研究入口](README.md) · [数学考古首页](../README.md) · [第八轮结论](seven-signs.md)

[九点换位](nine.md)的九个位置不是特殊的上限。**预先给出任何整数 $`n\ge2`$、任何正的范数预算 $`R`$ 和任何非负容差 $`\tau`$，都能在一段固定的正区间上造一条光滑曲线，使任意 $`n-1`$ 个位置都通过，却有 $`n`$ 个位置一起失败。** 这里的“任意”覆盖整段，不只是从预备好的 $`n`$ 个位置里选。甚至能让失败的证据只需要算这 $`n`$ 个数的平均值。

另有更强的固定目标结果：不随测点数换曲线。可以让一条曲线在整段上的最佳一致误差恰为 $`\tau>0`$，而且**任意有限个点**的最佳误差都严格小于 $`\tau`$。有限检验漏掉多少，能给出匹配的指数尺度。下文均是本线推演；约束是固定 Hilbert 范数，不是原问题对所有核均不设上限的版本。

## 1. 模型与结论

固定 $`I=[l,r]`$，$`0<l<r`$，$`d>0`$，$`R>0`$。沿用[关联矩阵第 4 节](gram.md)的模型。在权为 $`p_d(t)=d e^{-2d|t|}`$ 的 $`L^2`$ 空间取子空间 $`f(-t)=\overline{f(t)}`$，以实内积视为 Hilbert 空间。写

```math
 v_x(t)=\sum_{k\ge1}\frac{e^{-ikxt}}{k!},\qquad
 (Af)(x)=\langle f,v_x\rangle,\qquad \|f\|\le R.
```

这就是先用 $`f`$ 生成 $`\varphi(z)=\int e^{itz} f(t)p_d(t)dt`$，再取伸缩和 $`(T\varphi)(x)=\sum_{k\ge1}\varphi(kx)/k!`$。**能量预算是 $`R^2`$**。记 $`M_k=\sum_{j\ge1}j^k/j!`$，于是 $`M_0=e-1`$。有

```math
 G_d(x,y)=\langle v_y,v_x\rangle
 =\sum_{k,j\ge1}\frac{4d^2}{[4d^2+(kx-jy)^2]\,k!j!},
 \quad \|v_x\|\le M_0,\qquad G_d(x,y)\ge g:=\frac{4d^2}{4d^2+(r-l)^2}>0.
```

下界只取 $`k=j=1`$。可逐阶对 $`v_x`$ 在 Hilbert 范数下求导，因为第 $`k`$ 阶导数模不超过 $`M_k |t|^k`$。

对实连续 $`h`$，定义

```math
D(h)=\inf_{\|f\|\le R}\|h-Af\|_{\infty,I},
\qquad
D_m(h)=\sup_{\substack{Y\subset I\\1\le |Y|\le m}}
\inf_{\|f\|\le R}\max_{x\in Y}|h(x)-Af(x)|.
```

这里的 $`D`$ 是距离，不是第三轮的导数增长率。置 $`\Omega(m)=\sqrt{m\log(e+m)}`$。

- **定理 A（任意点数）。** 对每个 $`m\ge1`$ 令 $`n=m+1`$，有光滑 $`h_n`$ 满足

```math
 D_m(h_n)\le\tau,\qquad D_n(h_n)\ge\tau+cR e^{-C\Omega(m)} .
```

常数 $`c,C>0`$ 只需依赖 $`I,d`$。在 $`\tau=0`$ 时，每组至多 $`m`$ 个样本都能精确匹配。
- **定理 B（同一条目标）。** 对任意 $`\tau>0`$，有一条固定光滑 $`h`$ 满足 $`D(h)=\tau`$，且对所有 $`m\ge1`$，

```math
 c_1e^{-C_1\Omega(m)}
 \le D(h)-D_m(h)\le C_2e^{-c_2\Omega(m)}.
```

正数常量可依赖 $`I,d,R,\tau`$。因此当容许漏差 $`\epsilon\downarrow0`$ 时，即使针对这一条曲线，想让 $`D_m`$ 离 $`D`$ 不超过 $`\epsilon`$，所需点数也是

```math
\Theta\!\left(\frac{\log^2(1/\epsilon)}{\log\log(1/\epsilon)}\right).
```

定理 B 不可能取 $`\tau=0`$，因为距离非负。此时若所有有限组都能精确匹配，弱紧性就给出同一个整段解。

## 2. 原理：一个秩缺口，禁止少数位置伪装整条平均

对有限实符号测度 $`\lambda`$，置 $`v_\lambda=\int v_x\,d\lambda(x)`$。取 $`L=\log(r/l)`$、$`\omega=2\pi/L`$。下面使用两种概率测度：

```math
 \mu^{(n)}=\frac1n\sum_{i=0}^{n-1}\delta_{l\exp(iL/n)},
 \qquad d\mu^{(\infty)}(x)=\frac{dx}{Lx}\quad(l\le x\le r).
```

第一式的 $`i`$ 是整数下标。以下虚数单位写作 $`\mathrm i`$。两者都有

```math
\left[\int e^{\mathrm i(j-k)\omega\log x}\,d\mu(x)\right]_{0\le j,k\le m}=I_n,\qquad n=m+1,
```

分别因为单位根求和及连续的 Fourier 正交性。

取 $`Y\subset I`$，$`|Y|\le m`$。任意支于 $`Y`$ 的实符号测度 $`\nu`$ 的相应矩阵是至多 $`m`$ 个秩一矩阵之和，不论系数正负，秩都小于 $`n`$。于是 $`\mu-\nu`$ 的矩阵至少有一个特征值为 1。因矩阵算子范数不超过 $`n`$ 倍最大元素模，必有

```math
 \max_{|j|\le m}\left|\int x^{\mathrm i j\omega}\,d(\mu-\nu)(x)\right|\ge \frac1n .
\tag{1}
```

要把 (1) 转为拟合代价，只需[第二轮《从存在到构造》第 5.1 节式 (5)](construction.md)：存在 $`A,C>0`$，对所有有限实符号测度

```math
\left|\int x^{\mathrm i t}\,d\lambda(x)\right|
\le C e^{A\sqrt{|t|\log(e+|t|)}}\|v_\lambda\|.
\tag{2}
```

这里明确两个换算。该文对偶范数正是 $`\|v_\lambda\|`$，原来用 $`d=2`$；把位置改成 $`2x/d`$ 即得一般的 $`d`$，因为 $`G_2(2x/d,2y/d)=G_d(x,y)`$，幂积分只多一个模为 1 的因子。该文先对有限点组合证明；连续测度情形按小分段将质量放到代表点，$`v_x`$ 在紧区间上范数连续，幂函数对每个固定 $`t`$ 也连续，故可逐个 $`t`$ 取极限。

令 $`V=v_\mu`$，$`B=\|V\|\in[\sqrt g,M_0]`$，$`P_Y`$ 是向 $`\operatorname{span}_{\mathbb R}\{v_x:x\in Y\}`$ 的正交投影。遍历 $`\nu`$ 即得共同的距离下界

```math
 \|V-P_Y V\|\ge b_m,\qquad
 b_m=\frac{\exp[-A\sqrt{m\omega\log(e+m\omega)}]}{Cn}
 \ \ge c_0 e^{-C_0\Omega(m)}.
\tag{3}
```

(3) 右侧不依赖 $`Y`$ 的最小点距，即使点非常靠近也成立。常数未量化时，第 6 节给一个较松但完全显式的替代值。

## 3. 定理 A：故意超过一次平均值所能承受的范围

取 $`\mu=\mu^{(n)}`$。正交投影给

```math
q_m:=\sup_{1\le|Y|\le m}\|P_Y V\|\le\sqrt{B^2-b_m^2}<B.
```

$`q_m>0`$ 由 $`G_d>0`$ 得出。任选 $`q_m\le q<B`$，令

```math
 h_n(x)=\tau+\frac{R}{q}\langle V,v_x\rangle .
\tag{4}
```

若要取最强的渐近结论，可直接取 $`q=q_m`$；无需假定上确界达到。若只需明确算得的一条曲线，可将第 6 节给出的 $`b_m^{\rm fin}`$ 代替 $`b_m`$，取 $`q=\sqrt{B^2-(b_m^{\rm fin})^2}`$。这两种选择的保证大小应分开。

对任何至多 $`m`$ 个测点，用 $`f_Y=R P_YV/q`$，范数不超过 $`R`$，且每点误差恰为 $`\tau`$。但在 $`\mu`$ 的全部 $`n`$ 个支点上，对任何允许的 $`f`$，

```math
\begin{aligned}
\max_{\operatorname{supp}\mu}|h_n-Af|
&\ge\int (h_n-Af)\,d\mu
=\tau+R B^2/q-\langle f,V\rangle\\
&\ge\tau+R(B^2/q-B).
\end{aligned}
```

若 $`q\le\sqrt{B^2-b_m^2}`$，则

```math
 B^2/q-B\ge B-q\ge b_m^2/(2B)\ge b_m^2/(2M_0).
```

这就证明定理 A。即使另容许每个读数有大小 $`\eta`$ 的误差，该单一均值证据也最多损失 $`\eta`$。若还要求给出固定的非零容差并让小组一侧留余量，可将 (4) 的常数改成 $`\tau-\min(\tau/2,Rb_m^2/(4M_0))`$。

## 4. 定理 B 下界：不再随测点数换目标

取 $`\mu=\mu^{(\infty)}`$。这次固定

```math
 \boxed{\displaystyle h(x)=\tau+\frac{R}{B}\langle V,v_x\rangle
 =\tau+\frac{R}{B L}\int_l^r G_d(x,u)\frac{du}{u}.}
\tag{5}
```

它甚至不需要知道 (2) 的常数。取 $`f_*=RV/B`$ 给出误差 $`\tau`$；任何允许的 $`f`$ 对 $`\mu`$ 的平均误差至少为 $`\tau`$。故 $`D(h)=\tau`$。

在任意 $`Y`$ 上，$`RP_YV/B`$ 与 $`f_*`$ 给出相同的样本值，却至少省下

```math
 R\left(1-\sqrt{1-b_m^2/B^2}\right)\ge\frac{R b_m^2}{2M_0^2}
```

的范数。把省下的一部分用来抬高所有读数。具体取

```math
 c_m=\min\left(\frac{R b_m^2}{2M_0^2},\frac{\tau}{M_0}\right),
 \qquad f_Y=\frac{R P_Y V}{B}+c_m\frac{v_l}{\|v_l\|}.
```

三角不等式保证范数不超过 $`R`$。对每个 $`x\in Y`$，

```math
0\le h(x)-Af_Y(x)=\tau-c_m G_d(x,l)/\|v_l\|
\le\tau-\frac{g c_m}{M_0}.
```

由 (3) 得 $`D(h)-D_m(h)\ge g c_m/M_0\ge c_1 e^{-C_1\Omega(m)}`$。这里用的是 $`R>0`$ 且 $`\tau>0`$；若禁止任何代价或容差，不能直接照搬。

**甚至可以是一条严格下降的正曲线。** 给定任意 $`x_0>0`$，对称交换 $`k,j`$ 可得

```math
\partial_1G_d(x_0,x_0)=-4d^2x_0\sum_{k,j\ge1}
\frac{(k-j)^2}{[4d^2+(k-j)^2x_0^2]^2 k!j!}<0 .
```

由连续性，在 $`x_0`$ 附近取一个充分短但固定的正紧区间 $`I`$，其上任意 $`x,y`$ 都有 $`\partial_1G_d(x,y)<0`$。此时 (5) 里的 $`h`$ 严格下降且为正；(4) 的例子亦如此。困难并不要求把目标画成来回抖动的锯齿。

例如可直接取 $`d=1`$、$`I=[1,1.01]`$。在 $`(1,1)`$ 只保留 $`(k,j)=(1,2),(2,1)`$ 就有 $`\partial_1G_1(1,1)\le-4/25`$。函数 $`4/(4+u^2)`$ 的二阶导数模至多 $`1/2`$，故移到 $`I^2`$ 内任一点时，一阶偏导的变化不超过 $`(M_2M_0+M_1^2)/200=(2e(e-1)+e^2)/200<21/200`$，仍严格为负。

## 5. 定理 B 上界：少量节点确能逼近，但不能快过这个尺度

取正概率测度 $`\nu_m`$，支于 $`I`$ 的至多 $`m`$ 个点，满足

```math
 \int x^j\,d\nu_m=\int x^j\,d\mu\quad (j=0,\ldots,m-1).
```

存在性只需将曲线 $`(x,x^2,\ldots,x^{m-1})`$ 的积分写成凸组合。紧集的凸包闭，且在 $`\mathbb R^{m-1}`$ 中若用到多于 $`m`$ 项，可沿一个仿射相关方向调整非负权重直到减掉一项，逐次得到所需测度。

置 $`W=v_{\nu_m}`$。直接用其支点作为有限检验，得

```math
\begin{aligned}
D(h)-D_m(h)
&\le R(\|W\|-\langle V/B,W\rangle)\\
&=\frac{R}{2B}[\|V-W\|^2-(B-\|W\|)^2]
\le\frac{R}{2B}\|V-W\|^2 .
\end{aligned}\tag{6}
```

任选整数 $`N\ge1`$，取 $`T=m/[e(r-l)N]`$。对 $`k\le N,\ |t|\le T`$，将 $`e^{-\mathrm i ktx}`$ 在 $`I`$ 的中点处展开到 $`m-1`$ 阶。沿实线的 Taylor 余项至多

```math
 \frac{(N T(r-l)/2)^m}{m!}\le 2^{-m}.
```

低次项的积分相同。其余 $`k>N`$ 的阶乘权总和不超过 $`2/(N+1)!`$。高频 $`|t|>T`$ 的 $`p_d`$ 质量是 $`e^{-2dT}`$，而响应的模总不超过 $`M_0`$。故

```math
 \|V-W\|\le 2\left[M_0(2^{-m}+e^{-dT})+\frac{2}{(N+1)!}\right].
\tag{7}
```

取 $`N=\max(1,\lfloor\sqrt{m/\log(e+m)}\rfloor)`$，有 $`T\asymp\Omega(m)`$，$`\log((N+1)!)\asymp\Omega(m)`$。代入 (6)，与第 4 节合起来即得匹配的指数尺度。这里的“匹配”是指数中相差常数，不是已经确定最优主常数。

特别地，这种误差并不是因为网格选得不好。$`D_m`$ 已经允许针对整条目标挑最能暴露问题的任意 $`m`$ 个点，仍逃不掉这个下界。

## 6. 不用未定常数，怎样给具体的 $`m`$ 一张保守证书

本节独立于 (2) 的 Mellin 估计。代价是下界只能保证 $`e^{-C_I m}`$ 量级（常数还依赖 $`d`$）。它不用于宣称最优层级，只用于给任意指定点数一个可核算的正数。若 $`l,r,d`$ 为正有理数，以下算法可全用有理数。

### 6.1　找出前 $`2m+1`$ 个幂矩中的一个非零量

取 $`\beta=l/r\in(0,1)`$，用 $`u=x/r`$ 将位置缩到 $`[\beta,1]`$。任给至多 $`m`$ 个测点上的任意实符号测度 $`\nu`$，令

```math
 \lambda=\mu-\nu,\qquad s_k=\int (x/r)^k d\lambda(x),\qquad
 S=\max_{0\le k\le2m}|s_k|.
```

取 $`Q`$ 为测点处为零的 $`m`$ 次首一多项式，根为这些测点除以 $`r`$，不足 $`m`$ 个时在 $`[\beta,1]`$ 内补根。$`Q^2`$ 的系数绝对值之和不超过 $`4^m`$，故

```math
4^m S\ge\int Q(x/r)^2 d\mu(x).
```

- **离散均值** $`\mu^{(n)}`$：缩放后的相邻节点间距至少为 $`\delta=\beta(1-\beta)/n`$，因为 $`e^{L/n}-1\ge L/n\ge(1-\beta)/n`$。将 $`Q`$ 以这 $`m+1`$ 个节点作 Lagrange 插值，比较最高项系数，得 $`1\le\max_i|Q(x_i/r)|\,2^m/(\delta^m m!)`$。故可取

```math
 S\ge\sigma:=\frac{\delta^{2m}(m!)^2}{16^m(m+1)} .
```

- **连续均值** $`\mu^{(\infty)}`$：缩放后的密度 $`1/(u\log(1/\beta))\ge\beta/(1-\beta)`$。区间 $`[\beta,1]`$ 上任何首一 $`m`$ 次多项式的平方积分至少为 $`(1-\beta)^{2m+1}/[(2m+1)\binom{2m}m^2]`$，因为同首项的移位 Legendre 多项式与低次项正交。故可取

```math
S\ge\sigma:=\frac{\beta(1-\beta)^{2m}}{4^m(2m+1)\binom{2m}m^2}.
```

### 6.2　高阶幂矩不能失控

记 $`z_i`$ 为 $`Q`$ 的根。将 $`\nu`$ 的矩生成函数乘 $`\prod_{i=1}^m(1-z_i w)`$，得到次数至多 $`m-1`$ 的多项式。前 $`m`$ 个 $`\nu`$ 矩的模至多 $`1+S`$，故该多项式每个系数不超过 $`2^m(1+S)`$。乘回倒数时，其第 $`k`$ 个系数至多 $`\binom{m+k-1}{m-1}\le2^{m+k}`$。因此

```math
 |s_k|\le C_m 2^k S,\qquad C_m=(1+m4^m)(1+1/\sigma).
\tag{8}
```

这一步只用 $`\nu`$ 的原子数有限，不要求 $`\mu`$ 离散，也不依赖 $`\nu`$ 的总变差。因而无须假设测试点之间的最小分离距离。

### 6.3　把幂矩恢复成一个区间上的平方积分下界

设 $`q=\lfloor\log_2(m+1)\rfloor\ge1,\ t_*=q/64`$。在 $`0\le y\le1`$ 有

```math
v_\lambda(t_*y/r)=\sum_{k\ge0}\frac{(-\mathrm i t_*)^k M_k}{k!}s_k y^k .
```

绝对收敛来自阶乘尾。截到第 $`K\ge2m`$ 次。截断多项式至少有一个系数的模达到 $`\gamma S`$，可取

```math
\gamma=\min\left(1,\min_{1\le k\le2m}\frac{(t_* j_k)^k}{k!j_k!}\right),\qquad
j_k=\lceil k/q\rceil .
```

这是 $`M_k\ge j_k^k/j_k!`$ 的直接推论。

任何次数不超过 $`K`$ 的多项式 $`P`$，每个系数模都不超过 $`(K+1)8^K\|P\|_{L^2(0,1)}`$。理由是归一化移位 Legendre 基第 $`j`$ 项的 $`k`$ 次系数模为 $`\sqrt{2j+1}\binom jk\binom{j+k}k\le\sqrt{2j+1}\,8^j`$；用柯西–施瓦茨及 $`\sum_{j=0}^K(2j+1)=(K+1)^2`$ 即得。这里用的移位多项式可由 $`(d/dy)^j[y^j(y-1)^j]/j!`$ 展开，正交性和平方积分 $`1/(2j+1)`$ 可用分部积分核对。

由 (8)，截断尾部的模至多

```math
 C_m S\sum_{k>K}(2t_*)^k M_k/k!
 \le C_m S\,16^{-K-1}\exp(e^{32t_*})
 \le C_m S\,16^{-K-1}3^{m+1}.
```

这里用 $`\sum_{k\ge0}M_k a^k/k!=\exp(e^a)-1`$ 和 $`e^{32t_*}=e^{q/2}\le2^q\le m+1`$。从 $`K=2m`$ 开始递增，直到

```math
 C_m\,3^{m+1}(K+1)8^K\,16^{-K-1}\le\gamma/2 .
\tag{9}
```

左边按固定多项式乘 $`2^{-K}`$ 衰减，必定终止。扣掉尾项，得到 $`\|v_\lambda(t_*\,\cdot\,/r)\|_{L^2(0,1)}\ge\gamma\sigma/[2(K+1)8^K]`$。

最后只在 $`t\in[0,t_*/r]`$ 积分，将 $`\sqrt{d t_*/r}\, e^{-d t_*/r}`$ 向下界，得到

```math
\boxed{
 b_m^{\rm fin}
 =\min(1,z)\,3^{-\lceil z\rceil}\,
 \frac{\gamma\sigma}{2(K+1)8^K},\qquad z=d t_*/r .
}
\tag{10}
```

对两种均值及任意 $`Y,\nu`$，均有 $`\|V-v_\nu\|\ge b_m^{\rm fin}`$（分别使用相应的 $`\sigma`$）。因而 (3) 的全部投影论证在这个明确的下界下仍然成立。有效位数可能很小，不能把它当作真实误差的典型大小。

对固定 $`l,r,d`$，两种 $`\sigma`$ 都不小于 $`e^{-O(m)}`$。又 $`t_* j_k\ge k/64`$，且 $`j_k\le1+2m/q`$，故 $`\gamma\ge e^{-O(m)}`$。因此 (9) 只需 $`K=O(m)`$，(10) 给出了前述完全显式的保守阶。锐阶依旧由第 2 节和第 5 节提供。
