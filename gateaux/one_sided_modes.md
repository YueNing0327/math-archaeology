# 半边 Poisson 模：只朝有衰减的一边转

[上轮次指数构造](subexponential_tolerance.md) · [加窗尾界](finite_modes.md) · [双射线旋转](double_rotation.md)

把整数求和改成光滑密度时，余项原来是正、负两串 Fourier 模之和。不要急着把它们合起来。正模 $`e^{2\pi i\ell z}`$ 在上半平面衰减，负模在下半平面衰减；把其中一串转向合适的方向，就有机会不为这串余项多付延拓代价。在每阶转 $`45^\circ`$ 的例子里，正模余项可按 $`4-2\sqrt2`$ 的费率延拓。这里只证明有利方向的上界，不说反向旋转同样有效。

## 1　精确陈述，含低阶约定

写 $`M_k=\sum_{n\ge1}n^k/n!`$，

```math
 N_{k,\ell}(V)=\int_0^\infty u^k e^{2\pi i\ell u}\frac{V(u)}{\Gamma(1+u)}\,du.
```

给任意正数 $`\epsilon_k\to0`$，$`\log(1/\epsilon_k)=o(k)`$。按[上轮 §§2–4](subexponential_tolerance.md)，对充分大的 $`k\ge k_0`$ 取

```math
 \delta_k=\max\left\{(\log k)^{-1/2},\sqrt{40\log(1/\epsilon_k)/k}\right\},
 \quad k_\ell=\min\{k\ge k_0:|\ell|<\delta_k\log k\},
 \quad R_\ell=k_\ell^{1/3}\quad(\ell\ne0).
```

对非零整数 $`\ell`$，取

```math
 n_\ell=\lceil|\ell|R_\ell\rceil,\quad F_\ell(z)=n_\ell(z/R_\ell)^{3/2},\quad
 V_\ell(z)=e^{-F_\ell(z)}\sum_{m=0}^{n_\ell-1} F_\ell(z)^m/m!,\quad W_\ell=1-V_\ell .
```

幂取主支。记

```math
 \widetilde M_k=N_{k,0}(1)+\sum_{\ell\ne0}N_{k,\ell}(W_\ell),\qquad
 S_{\tau,k}=\sum_{\tau\ell>0}N_{k,\ell}(V_\ell)
 \quad(\tau=\pm1,\ k\ge1).
```

零阶另定义 $`S_{+,0}=S_{-,0}=(M_0-\widetilde M_0)/2`$。则

```math
 M_k=\widetilde M_k+S_{+,k}+S_{-,k}\quad(k\ge0),\qquad
 S_{-,k}=\overline{S_{+,k}},\qquad
 \sum_{\ell\ne0}|N_{k,\ell}(V_\ell)|=o(\epsilon_k M_k)\quad(k\to\infty).
 \tag{1}
```

**半模引理。** 令 $`\lambda=e^{i\theta}`$，在 $`\tau=+1`$ 时取 $`\theta`$ 位于第一或第三象限，在 $`\tau=-1`$ 时取第二或第四象限，均包括边界。即 $`\tau\sin\theta\cos\theta\ge0`$。存在一条 $`f\in C^\infty(\mathbb R,\mathbb C)`$，在 $`\mathbb R\setminus\{0\}`$ 实解析，满足

```math
 f^{(k)}(0)=k!\lambda^k S_{\tau,k},\qquad
 \limsup_{k\to\infty}\left(
 \frac{\sup_{\mathbb R}|f^{(k)}|}{k!M_k}\right)^{1/k}
 \le L(\theta):=\frac{2}{1+|\sin\theta|}. \tag{2}
```

并非每一档取一个不同的 $`f`$。若把给定导数再乘 $`d^k`$，$`d>0`$，只须换 $`f(dx)`$，上界相应乘 $`d`$。正负模配对使用时可取实部。

**为什么零阶要另约定。** 对 $`W_\ell`$，[上轮式 (3)](subexponential_tolerance.md)保证所有阶的绝对积分和收敛。对 $`V_\ell=1-W_\ell`$，当 $`k\ge1`$ 时，$`u^k/\Gamma(1+u)`$ 在负轴延零后连续，右侧二阶导可积。两次分部积分给 $`N_{k,\ell}(1)=O_k(|\ell|^{-2})`$，$`k=1`$ 时第二次的端点项也在这个量级。故周期化后在零点取 Fourier 级数就得到 (1) 的分解，包含 $`k=1`$。两侧共轭由 $`R_{-\ell}=R_\ell`$ 得出。

然而 $`k=0`$ 时，正轴一次分部积分的端点项不为零，

```math
 N_{0,\ell}(1)=\frac{i}{2\pi\ell}+O(|\ell|^{-2}).
```

所以原式的单侧和不收敛。上面的零阶分配只是在两条实现函数上各定一个常数，不拿发散的和当数值。也可在保持总和的前提下另分零阶；若要同时保留共轭关系，两份常数须互为共轭。

(1) 的绝对尾界已经包含在[上轮 §4](subexponential_tolerance.md)的估计中。大模 $`|\ell|\ge\delta_k\log k`$ 直接用[加窗尾界 (2)](finite_modes.md)，至多 $`\epsilon_k^4 M_k`$；小模不超过 $`2\log k`$ 项，均有 $`R_\ell\le k^{1/3}`$。在 $`u\le k/(4\log k)`$ 用 $`|V_\ell(u)|\le1`$，积分相对于 $`M_k`$ 指数小；在其外用 $`|V_\ell(u)|\le e^{-F_\ell(u)/3}`$，$`F_\ell(u)\ge k^{4/3}/[8(\log k)^{3/2}]`$，故取绝对值后仍为 $`o(\epsilon_k M_k)`$。

## 2　从小角度扩大到四十五度

本节只要 $`R_\ell\ge1`$，不需要特定的增长速度。取 $`\tau\ell>0`$，$`z=ue^{i\tau\beta}`$，$`u>0,\ 0\le\beta\le\pi/4`$。有

```math
 \boxed{\quad |V_\ell(z)e^{2\pi i\ell z}|
 \le \exp(-\beta|\ell|u).\quad} \tag{3}
```

若 $`u\le5R_\ell`$，则 $`|F_\ell(z)|\le2\sqrt5\,|\ell|u`$，所以

```math
 \log|V_\ell(z)|\le(1-\cos(3\beta/2))|F_\ell(z)|
 \le (9\sqrt5/4)\beta^2|\ell|u .
```

而 $`2\pi\sin\beta\ge4\sqrt2\,\beta`$，$`4\sqrt2-9\pi\sqrt5/16>1`$。扣掉模上的衰减 $`2\pi|\ell|u\sin\beta`$，便得 (3)。

若 $`u>5R_\ell`$，则 $`|F_\ell|>5^{3/2} n_\ell`$。估截断的指数级数时把 $`8^m`$ 放大到 $`8^{n_\ell}`$，得

```math
 |V_\ell|\le 8^{n_\ell}\exp(|F_\ell|/8-\operatorname{Re}F_\ell)
 \le\exp\left[\left(\frac{\log 8}{5^{3/2}}+\frac18-\cos\frac{3\pi}8\right)|F_\ell|\right]\le1 .
```

最后的严格余量例如用 $`\log8<2.1,\ 5^{3/2}>11,\ \cos(3\pi/8)>3/8`$ 即够。于是 (3) 在整扇形成立。

在有利一侧记 $`P_\tau(z)=\sum_{\tau\ell>0} V_\ell(z)e^{2\pi i\ell z}`$。由 (3)，$`0<\beta\le\pi/4`$ 时，

```math
 |P_\tau(ue^{i\tau\beta})|\le
 \sum_{\tau\ell>0}|V_\ell(ue^{i\tau\beta})e^{2\pi i\ell u e^{i\tau\beta}}|
 \le\frac1{e^{\beta u}-1}\le\frac1{\beta u}. \tag{4}
```

这给出开扇形内的局部一致全纯和外边射线上的连续性。不把 (4) 用到正实轴。

对每个 $`k\ge1`$，先逐个 $`\ell`$ 将 $`N_{k,\ell}(V_\ell)`$ 转到同一条有利射线。大圆弧由扇形 Stirling 和 (3) 消失，小圆弧也由 (3) 消失。再由 (4) 绝对换序，故

```math
 S_{\tau,k}
 = e^{i\tau(k+1)\beta}
 \int_0^\infty
 \frac{u^k P_\tau(ue^{i\tau\beta})}{\Gamma(1+ue^{i\tau\beta})}\,du . \tag{5}
```

转角后原点附近的绝对积分上界为常数乘 $`u^{k-1}`$。这正是先单列零阶的理由。

## 3　一次构造整串导数

先设 $`\lambda\ne\pm i`$。由象限条件，可取 $`0<\beta\le\pi/4`$，使 $`\lambda e^{2i\tau\beta}=\pm i`$。记

```math
 q=\cos\beta,\qquad q^2=(1+|\sin\theta|)/2,\qquad \zeta=e^{i\tau\beta}.
```

若 $`\lambda=\pm i`$，此刻先取任意 $`0<\beta\le\pi/4`$，仍记 $`q=\cos\beta,\ \zeta=e^{i\tau\beta}`$，暂不用 $`q^2`$ 的等式。这两种取法都有 $`|\operatorname{Im}(\lambda\zeta)|=q`$。

定义

```math
 f_\beta(x)=S_{\tau,0}+\zeta\int_0^\infty
 \frac{P_\tau(\zeta u)}{\Gamma(1+\zeta u)}
 \left[\frac1{1-\lambda\zeta u x}-1\right]\,du . \tag{6}
```

方括号在 $`u=0`$ 处为 $`O_x(u)`$，补掉 (4) 的 $`1/u`$。对实 $`x`$，$`|1-\lambda\zeta u x|\ge q`$，因为点 1 到这条过原点的直线距离是 $`q`$。每个非零实 $`x_0`$ 都有复邻域，使分母模一致至少为 $`q/2`$：对有界 $`u`$ 用紧性，足够大 $`u`$ 时取 $`|x|\ge|x_0|/2`$ 即可。由 (4) 和倒 Gamma 的衰减，积分就在此邻域全纯。

正阶导数均可在实轴逐项求取，代 $`x=0`$ 后由 (5) 得所要的全部导数。又由扇形 Stirling，对 $`k\ge1`$，

```math
 \sup_{\mathbb R}|f_\beta^{(k)}|
 \le \frac{C_\beta k!}{q^{k+1}}
 \int_0^\infty u^{k-1}\exp[-q u\log u+C_\beta u]\,du .
```

积分的 $`k`$ 次根至多 $`(1+o(1))k/(e q\log k)`$。例如取 $`v=q(\log k-2\log\log k)`$，提出 $`u^{k-1}e^{-vu}`$ 的最大值；再提出 $`e^{-u}`$ 后余下指数的最大值为 $`q e^{(v+C_\beta+1)/q-1}=o(k)`$。比较 $`M_k^{1/k}\sim k/(e\log k)`$，全实轴增长率至多 $`1/q^2`$。此处统一率是正阶趋于无穷时的量，不用 (6) 来保证零阶函数本身全轴有界。$`\lambda\ne\pm i`$ 时，已经得到 (2)。

**正好在虚轴上。** 设 $`\lambda=\pm i`$，对固定的实 $`x`$，任意 $`0<\beta_1<\beta_2\le\pi/4`$ 之间可以直接变形 (6) 的积分路径。确实，写回 $`z=\zeta u`$ 后，

```math
 \frac{P_\tau(z)}{\Gamma(1+z)}
 \left[\frac1{1-\lambda z x}-1\right]\,dz
```

在两射线间全纯，无分母极点。大弧用 (4) 和 Stirling，小弧用 $`1/(\beta_1|z|)`$ 与方括号的 $`O_x(|z|)`$；若 $`\beta_2=\pi/4`$，可先转到稍内侧再用支配收敛。因此两角给出的实轴函数完全相同。让 $`\beta\downarrow0`$，对**这同一条函数**的统一率得到上界 $`1`$，并未在正实轴对 $`P_\tau`$ 直接求和。

**若还要求零阶也有界。** 最后可将选定的 $`f`$ 乘上 $`\chi(x)=1-e^{-1/x^2}`$（$`\chi(0)=1`$）。这不改变任何端点导数，也不破坏离零实解析性。因 $`f'`$ 有界，$`f(x)=O(1+|x|)`$，故乘积有界。并且

```math
 (1+|x|)|\chi^{(j)}(x)|\le C^{j+1}(j!)^{3/2}
```

一致成立：在 $`x\ne0`$ 取半径 $`|x|/4`$ 的柯西圆，小 $`x`$ 时对指数项用 $`e^{-c/x^2}`$ 后最大化 $`|x|^{-j}e^{-c/x^2}`$，大 $`x`$ 时直接用 $`\chi(z)=O(|x|^{-2})`$。乘积求导中，未对 $`f`$ 求导的项因此增长率为零。其他项用 $`M_j M_{k-j}\le M_0M_k`$ 和[无损乘窗估计](obstruction.md)即可保持 (2)。

以上是对半串 Fourier 模的独立估计。不声称单边余项在每个相位上都一定用尽 (2) 的代价。
