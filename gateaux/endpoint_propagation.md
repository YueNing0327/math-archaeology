# 内部够平滑时，带宽限制会传到端点外侧

[端点延拓及正向保证](jet_extension.md) · [第三轮原问题](threshold.md) · [窗口输运](transport.md) · [等号校正](endpoint.md)

看一条从右端往左画的曲线

```math
 h_d(x)=\sum_{n\ge1}\frac{1}{n!\,[1+nd(r-x)]},\qquad l\le x\le r .
```

它在右端之外没有给定值，区间内实解析，$`D_{[l,r]}(h_d)=d`$。当 $`[l,r]=[1/4,4]`$，取 $`d=1/3`$。这比第三轮稍大区间条件的保证常数 $`0.41765\ldots`$ 低，甚至比 $`1/2`$ 低。仅用伸缩和在实轴上的 $`D\le1`$ 和[端点两倍代价](jet_extension.md)还不能判它出局。

本篇证明它确实做不到。原因是：**一旦核在整个区间内部生成了足够平滑的曲线，右端附近就不能再随意花掉全部带宽**。在这个例子里，右端附近的双侧增长率必须小于 $`2/3`$，而向右接出给定曲线至少需要 $`2/3`$。

## 1　结论

设 $`I=[l,r]\subset(0,\infty),\ l<r`$，沿用

```math
 A=\log l,\quad B=\log r,\quad a=\sqrt{\frac{e^{-A}-e^{-B}}{2(B-A)}},\qquad
 c=aA+a+\frac{e^{-A}}{2a}=aB+a+\frac{e^{-B}}{2a}.
```

记 $`M_k=\sum_{n\ge1}n^k/n!`$，$`D_E`$ 为 $`\sup_E|h^{(k)}|/(k!M_k)`$ 的 $`k`$ 次根上极限，$`d(h;x)=\inf_{\delta>0} D_{[x-\delta,x+\delta]}(h)`$（只用在定义域内的双侧邻域）。

**传播命题。** $`\varphi`$ 在 $`|\operatorname{Im}z|<1`$ 全纯，每个更窄闭子带上有界。写

```math
 g(x)=T\varphi(x)=\sum_{n\ge1}\varphi(nx)/n!,\qquad G(y)=g(e^y).
```

若 $`A<y<B`$ 时

```math
 d(G;y)\le 2/(c-ay)^2, \tag{1}
```

则对每个 $`y<c/a`$，包括 $`A,B`$ 及其稍外侧，同一不等式都成立。特别地

```math
 d(g;e^y)\le \frac{2e^{-y}}{(c-ay)^2}\qquad(y=A,B) .\tag{2}
```

式 (2) 的右边就是[位置判据](position_threshold.md)的 $`Q_I(e^y)`$。这里内点只要逐个有局部率，不要求靠近端点时有统一的导数常数。$`G`$ 在 $`(A,B)`$ 上实解析或恒零当然满足 (1)。命题不需要实值或自然边界。

**只假设闭区间导数界的精确门槛。** 对闭区间上实光滑函数（各阶导数连续到端点），取 $`R=r/l,\ \beta=\log R/(R-1)`$，有

```math
 \boxed{\qquad D_I(h)\le \frac{2\beta}{(1+\beta)^2}
 \quad\Longrightarrow\quad h\text{ 可在 }I\text{ 上实现}.\qquad} \tag{3}
```

等号已由[延拓文 §4](jet_extension.md)证明，并且实现核带有两条自然边界。任意 $`d>2\beta/(1+\beta)^2`$，开头的 $`h_d`$ 都是反例：若可实现，则 $`G`$ 在内部实解析，由 (2) 有 $`d(g;r)\le 4\beta/(1+\beta)^2`$，而[延拓文 §2](jet_extension.md)给 $`d(g;r)\ge 2d`$，矛盾。反射不改变导数绝对值。若要求 $`h`$ 是某邻域上已给定的光滑函数，可先用延拓文把它接出去；$`D_I`$ 和不可实现性均不变。

## 2　把伸缩写成带权平移

约定 $`\widehat f(\xi)=\int e^{-i\xi v} f(v)\,dv`$。下文 $`t`$ 为实数，$`|t|\to\infty`$，记

```math
 s=s(t)=\sqrt{|t|\log(e+|t|)},\quad b=|t|/s,\quad
 \nu_n=\log(n/b),\quad \omega_n=e^{as\nu_n}/n! .
```

定义

```math
 W=\log(2a),\quad p=aW-a,\quad L=A+W,\quad U=B+W,
 \qquad H(v)=av+e^{-v},\quad C=c+p .
```

$`H(L)=H(U)=C`$，且 $`H`$ 严格凸，故在 $`[L,U]`$ 外不小于 $`C`$。这正好给出两侧边界估计；但在里面，$`H`$ 反而较小。

令

```math
 f_t(v)=e^{-asv}\varphi(be^v),\qquad
 (\mathcal P_t f)(y)=\sum_{n\ge1}\omega_n f(y+\nu_n).
```

直接代入得

```math
 \mathcal P_t f_t(y)=e^{-asy}G(y). \tag{4}
```

[窗口输运 §2](transport.md)已证：对任意实数 $`\lambda=o(s)`$ 及固定 $`\delta>0`$，

```math
 \sum_n\omega_n e^{\lambda\nu_n}=e^{ps+o(s)},\qquad
 \sum_{|\nu_n-W|\ge\delta}\omega_n e^{\lambda\nu_n}
 \le e^{(p-\kappa_\delta)s+o(s)},\quad\kappa_\delta>0. \tag{5}
```

由最大项的指数 $`av-e^v/2`$ 在 $`W`$ 处唯一取峰得出，换用 $`\log(e+|t|)`$ 不改渐近式。因而 $`\mathcal P_t`$ 主要向左移 $`W`$。

## 3　所用的三个 Fourier 界

称复频率 $`\xi`$ 在当前频段，是指

```math
 \operatorname{Re}\xi=t+o(|t|),\qquad \operatorname{Im}\xi=o(s).
```

下文的窗均为紧支 $`4/3`$ 阶 Gevrey 窗，见[区间校正 §2](interval.md)。估计允许同一紧集内的统一窗族 $`\|\psi^{(j)}\|_\infty\le D^{j+1}(j!)^{4/3}`$，特别允许把固定窗平移后再与一固定窗相乘。各式沿任一满足频段条件的序列成立；需要一致时取最坏序列即可。

**一、来自核的局部估计。** 若窗的支集在固定紧集 $`E`$，则

```math
 |\widehat{\psi f_t}(\xi)|\le e^{-s\inf_E H+o(s)} .\tag{6}
```

将支集分成固定小片。在 $`[v_1,v_2]`$ 上取柯西半径 $`\rho=(1-\eta)e^{-v_2}/b`$，$`0<\eta<1`$ 固定。对充分大 $`|t|`$，圆内 $`be^z`$ 仍在某个固定更窄的闭带，于是

```math
 |f_t^{(j)}|\le e^{-asv_1+o(s)} j!\rho^{-j}.
```

对 $`e^{-i\xi v}`$ 分部积分 $`k=\lfloor|\xi|\rho\rfloor`$ 次。复频率在紧集上只多 $`e^{o(s)}`$。乘窗的附加和 $`\sum_{j=0}^k(D\rho)^j(j!)^{1/3}`$ 有界，因 $`\rho k^{1/3}\to0`$。而 $`k!/(|\xi|\rho)^k=e^{-(1-\eta)e^{-v_2}s+o(s)}`$。再让片宽、$`\eta`$ 趋零，得 (6)。

**二、来自已知输出的内区估计。** 若 $`\theta`$ 属于共同支在固定紧集 $`K\subset(A,B)`$ 内的统一窗族，则

```math
 |\widehat{\theta e^{-as\,\cdot}G}(\xi)|\le e^{-cs+o(s)} .\tag{7}
```

由 (1)，对任意小的固定 $`\eta>0`$，支集可用有限个足够小的邻域覆盖。在中心为 $`y_j`$ 的片上，乘窗后的 $`G`$ 在实频率 $`\tau`$ 有界 $`C_\eta e^{-(c-ay_j-\eta)s(\tau)}`$，由分部积分约 $`s(\tau)/\sqrt{2D}`$ 次、取略大于局部率的 $`D`$ 得到。再乘稍大一圈的窗和 $`e^{(-as+\operatorname{Im}\xi)y}`$，其 Fourier 变换在实频率 $`u`$ 上有界

```math
 C_\eta e^{(-ay_j+O(\eta))s-\kappa_\eta |u|^{3/4}} .
```

这里可取片宽和柯西半径都小于 $`\eta`$，常数依赖它们但与 $`t`$ 无关。由 $`s(t)/t`$ 在 $`t>0`$ 递减知 $`s`$ 次可加，故可用 $`s(\tau-u)\ge s(\tau)-s(u)`$ 卷积、$`s(\operatorname{Re}\xi)\sim s`$，再令 $`\eta\downarrow0`$ 即得。这里允许固定窗族的划分依赖 $`\eta`$，不依赖 $`t`$。

**三、(6) 用到无界平移时的尾部。** 对任意固定紧集内的统一窗 $`\psi`$ 及任意 $`N>0`$，取 $`V`$ 充分大，

```math
 \sum_{|\nu_n|>V}
 \left|\int\psi(y)e^{-i\xi y}e^{-asy}\varphi(ne^y)\,\frac{dy}{n!}\right|
 \le e^{-Ns} .\tag{8}
```

右尾 $`n>b e^V`$ 用实轴有界和阶乘尾，指数率至多 $`-a\inf\operatorname{supp}\psi-e^V/2`$。左尾 $`n<b e^{-V}`$ 先给定充分大的 $`D_1`$，再取 $`V`$ 使半径 $`D_1/b`$ 的圆内 $`ne^z`$ 落在半宽 $`1/2`$ 的带内。照 (6) 用 $`k=\lfloor |\xi|D_1/b\rfloor`$ 次分部积分，得到指数率至多 $`-a\inf\operatorname{supp}\psi-D_1`$，最后用 $`\sum 1/n!=e-1`$。

## 4　取一个加权频率峰，避免被乘子的零点骗过

固定窗 $`\chi`$，在 $`[L,U]`$ 周围恒为 1。记 $`F=\chi f_t`$，令

```math
 M=\max_{\tau\in\mathbb R} e^{-|\tau-t|^{2/3}}|\widehat F(\tau)| .
```

目标是

```math
 M\le e^{-Cs+o(s)} .\tag{9}
```

反设对某个 $`\epsilon>0`$ 有一列 $`t`$ 使 $`M\ge e^{(-C+3\epsilon)s}`$。最大值存在，取达到点 $`t_0`$，$`M_0=|\widehat F(t_0)|\ge M`$。因 $`\|\widehat F\|_\infty\le e^{O(s)}`$（实频率），$`|t_0-t|=O(s^{3/2})=o(|t|)`$。对所有实 $`u`$，由次可加性，

```math
 |\widehat F(t_0+u)|\le M_0 e^{|u|^{2/3}}.
```

因此当 $`h`$ 复且 $`|h|=o(s)`$，对任意上述统一窗族，

```math
 |\widehat{\psi F}(t_0+h)|\le M_0 e^{o(s)} .\tag{10}
```

确实，$`\psi(v)e^{-ihv}`$ 的实频率变换至多 $`C_1 e^{O(|h|)-\kappa |u|^{3/4}}`$，与上一式卷积即可。令窗等于 1 于 $`\operatorname{supp}\chi`$，也适用于 $`F`$ 本身。

对于乘子

```math
 P_t(\xi)=\sum_n\omega_n e^{i\xi\nu_n}
```

有一个**同点**下界：存在 $`\xi=t_0+o(s)`$（可能非实）使

```math
 |\widehat F(\xi)P_t(\xi)|\ge M_0 e^{ps-o(s)} .\tag{11}
```

这是[窗口输运 §4.1](transport.md)的乘积论证，现在第一因子的圆盘控制由 (10) 提供。为核实，取 $`W_0=s/\sqrt{\log(e+|t|)}`$，满足 $`b=o(W_0), W_0=o(s)`$。半径 $`4W_0`$ 内 (5) 控制乘子模至多 $`e^{ps+o(s)}`$。选 $`n_0`$ 最大化 $`\omega_n`$，有 $`n_0\sim 2ab,\ \omega_{n_0}=e^{ps+o(s)}`$。对 $`P_t(t_0+u)e^{-iu\nu_{n_0}}`$ 用支于 $`[-W_0,W_0]`$ 的质量 1 三角窗平均。其余 $`n\le2n_0`$ 项相对误差至多 $`O((n_0/W_0)^2\sum_{j\ge1}j^{-2})=o(1)`$，因为 $`|\log(n/n_0)|\ge|n-n_0|/(2n_0)`$，而 $`n>2n_0`$ 用 (5)。故某个实 $`t_1`$ 距 $`t_0`$ 至多 $`W_0`$，且 $`|P_t(t_1)|\ge e^{ps-o(s)}`$。

在 $`D(t_0,4W_0)`$ 上，$`\log|\widehat F/M_0|`$ 的正部至多 $`o(s)`$，中心值零，故由次调和均值不等式，负部的面积均值也至多 $`o(s)`$。在 $`D(t_1,W_0)`$ 上对 $`\log|e^{-ps}P_t|`$ 同理。小盘在大盘中，面积比固定，两种负部之和在小盘内某点至多 $`o(s)`$，证得 (11)。

## 5　同一个峰的上界：输出里面看已知值，外面看位移

绝对换序得 $`\widehat{\mathcal P_t F}(\xi)=\widehat F(\xi)P_t(\xi)`$，其中 $`\xi`$ 取 (11) 中的点；复频率平移多出的模因子 $`e^{-\operatorname{Im}\xi\,\nu_n}`$ 已被 (5) 包括。

取很小的固定 $`\delta>0`$，使 $`[L+4\delta,U-4\delta]`$ 非空，且在 $`v\notin(L+4\delta,U-4\delta)`$ 时 $`H(v)\ge C-\epsilon`$。选窗 $`\theta`$ 支于 $`(A+\delta,B-\delta)`$，在 $`[A+2\delta,B-2\delta]`$ 上为 1。

**输出内区。** 用 (4) 写成

```math
 \theta\mathcal P_tF=\theta e^{-as\,\cdot}G-\theta\mathcal P_t[(1-\chi)f_t].
```

第一项由 (7) 在 $`\xi`$ 处至多 $`e^{-cs+o(s)}`$。第二项中，$`|\nu_n|>V`$ 的平移取 $`V`$ 充分大即有 $`\chi(y+\nu_n)=0`$，可用 (8)。其余项令 $`v=y+\nu_n`$，输入窗 $`\theta(v-\nu_n)(1-\chi(v))`$ 在共同紧集内，且支在 $`[L,U]`$ 外。故用 (6) 并按 (5) 求和，得到 $`e^{(-C+p)s+o(s)}=e^{-cs+o(s)}`$。

**输出外区。** 取窗 $`\chi_0`$ 支于 $`(L+3\delta,U-3\delta)`$，在 $`[L+4\delta,U-4\delta]`$ 上为 1。将 $`F`$ 分成 $`(1-\chi_0)F`$ 和 $`\chi_0F`$。
* 第一份在 $`\mathcal P_t`$ 后乘 $`1-\theta`$，换元到 $`v`$，窗为 $`(1-\theta(v-\nu_n))(1-\chi_0(v))\chi(v)`$，是共同紧集内的统一窗族。故用 (6) 和 (5)，总贡献至多 $`e^{(-C+p+\epsilon)s+o(s)}`$。
* 第二份在同一换元后若非零，必有 $`|\nu_n-W|\ge\delta`$：否则输入 $`v`$ 在中段，输出 $`v-\nu_n`$ 就在 $`\theta=1`$ 处。用 (10) 对窗 $`(1-\theta(v-\nu_n))\chi_0(v)`$ 估计，再用 (5) 的离峰部分，总贡献至多 $`M_0 e^{(p-\kappa_\delta)s+o(s)}`$。

因此 (11) 的左侧至多

```math
 e^{(-C+p+\epsilon)s+o(s)}+M_0 e^{(p-\kappa_\delta)s+o(s)} .
```

由 $`M_0\ge e^{(-C+3\epsilon)s}`$，两项都与 (11) 有严格指数间隔，矛盾。故 (9) 成立。特别要注意：中段向外泄出的部分是**乘上未知峰 $`M_0`$** 再付一笔严格亏损；只用实轴上 $`\varphi`$ 有界，不能推出这个结论。

## 6　去掉倾斜，恢复双侧导数界

现在取任意固定紧集内的统一窗族 $`\psi`$，不再要求支于 $`(A,B)`$。对于 $`\xi=t+o(s)`$，

```math
 |\widehat{\psi e^{-as\,\cdot}G}(\xi)|\le e^{-cs+o(s)} .\tag{12}
```

事实上，将 (4) 的输入再分为 $`F`$ 与 $`(1-\chi)f_t`$。后一部分照第 5 节输出内区的第二项估计，并未用到 $`\theta`$ 在 $`(A,B)`$ 内，只用其支集紧。前一部分由 (9) 在实频率有 $`|\widehat F(t+u)|\le e^{-Cs+o(s)+|u|^{2/3}}`$。故照 (10) 的卷积估计，对 $`\psi(v-\nu_n)F(v)`$ 在 $`\xi`$ 处有 $`e^{-Cs+o(s)}`$ 的界，使用时再乘固定窗使平移后的窗限于共同紧集。最后按 (5) 求和。证毕。

若 $`\psi`$ 支于 $`[u_1,u_2]`$，任取固定 $`\eta>0`$，将 (12) 中的窗换成

```math
 \psi(y)e^{as(y-u_2-\eta)}.
```

在窗支集每个实点的半径 $`\eta`$ 柯西圆内，指数因子的模都不超过 1，所以乘积仍在同一紧集的统一窗族内，常数可依赖于 $`\eta`$，与 $`t`$ 无关。取 $`\xi=t`$，再令 $`\eta\downarrow0`$，得到

```math
 |\widehat{\psi G}(t)|\le e^{-(c-au_2)s+o(s)} .
```

这一步不需要移动 $`O(s)`$ 的复频率。

当 $`c-au_2>0`$，令 $`\psi`$ 等于 1 于所考察点附近，取任意 $`0<m<c-au_2`$。由 Fourier 反演，$`\psi G`$ 的第 $`k`$ 阶导数一致地由常数乘 $`\int_0^\infty t^k e^{-m s(t)}dt`$ 控制。固定 $`0<\epsilon<1`$，$`t\le k^{2-\epsilon}`$ 部分相对于 $`k!M_k`$ 超指数小。较大 $`t`$ 时 $`s(t)\ge\sqrt{(2-\epsilon)t\log k}`$，故此段至多

```math
 \frac{2(2k+1)!}{[m^2(2-\epsilon)\log k]^{k+1}}.
```

除以 $`k!M_k`$ 取 $`k`$ 次根上极限，得到 $`4/[m^2(2-\epsilon)]`$。令 $`\epsilon\downarrow0,\ m\uparrow c-au_2`$，再把窗缩向所考察点，即得 (1) 对所有 $`y<c/a`$ 成立。最后[无常数损失的换元](obstruction.md)给 $`d(g;e^y)\le e^{-y}d(G;y)`$，所以 (2) 成立，完成 (3) 的锐性证明。

这个传播命题利用的是内区平滑性和**同一个**带内全纯核。并未断言所有可实现函数无条件满足比 1 更低的局部率，也不是对给定任意函数的充要判据。以上均为本线推演。
