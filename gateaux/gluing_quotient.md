# 二十一抽｜能拼接哪些无限小包：一个精确序列商

## 先看只做开关的例子

沿用第三轮的左段 $`[1/4,9/4]`$ 和右段 $`[1,4]`$。在两段重叠处放无穷多个小振荡包，互不相交，向同一个点聚集。每个包有一个开关。可以把包做成这样：

* 无论打开哪几个开关，左段总能单独实现，右段也总能单独实现，哪怕打开无穷多个。
* **同一个核能做完整段，当且仅当只开了有限个开关。**
* 无论开多少，聚集点处的各阶导数都为零。其余每点附近只有有限个包，局部都是 $`4/3`$ 阶 Gevrey。因此第三轮的**单点**归一化增长率在每一点都是零。
* 两种开关方案的差能在整段实现，当且仅当它们只在有限多个开关上不同。

聚集点是 $`x_*=\tfrac14\exp(\alpha-1)`$，$`\alpha=\log16/(1-1/16)`$，落在 $`(1,9/4)`$。这里说的是导数的归一化增长率，不是说每个点都实解析。

下面把开关换成任意有界实系数，给出包含临界等号的判据；进而说明，左右核之间的差，为什么能被可拼接的差任意逼近，却依然不能拼接。这是对[加托 1919 年刊本 pp.95–96，§§45–46](https://www.numdam.org/item/10.24033/bsmf.995.pdf)中阶乘伸缩和的本线推演，使用[第三轮](threshold.md)和[第四轮](correlation.md)的结果，不归给原作者或整理者，未查新。

## 1. 左右之差落在哪个空间

令 $`I=[l,r]`$，$`L=[l,v]`$，$`R=[u,r]`$，其中 $`0<l<u<v<r`$，$`O=L\cap R`$。取实线性空间 $`\mathcal H`$：在 $`|\operatorname{Im}z|<1`$ 上全纯、实轴实值，且

```math
 B_d(\varphi)=\sup_{|\operatorname{Im}z|\le d}|\varphi(z)|<\infty\qquad(0<d<1).
```

赋予全部 $`B_d`$ 的拓扑（取可数列 $`d\uparrow1`$ 即可），这是 Fréchet 空间。定义

```math
 T\varphi(x)=\sum_{n\ge1}\frac{\varphi(nx)}{n!},\qquad
 K_J=\{\varphi\in\mathcal H:T\varphi|_J=0\},\qquad
 S=K_L+K_R\subset K_O.
```

各 $`K_J`$ 闭，$`K_L\cap K_R=K_I`$。自然边界条件不构成线性空间，故先不加。按[第二轮零输出核](cancellation.md)和[第四轮替代引理](gram.md)，每个可实现输出都能另选具有两条自然边界的核；给定一对核，也能同时加上一个公共零输出核的适当倍数，保持差不变。不能实现的结论则连放宽后的 $`\mathcal H`$ 都已排除。

记 $`\mathcal R_J=T(\mathcal H)|_J`$。有纯代数同构

```math
 \frac{\{h:I\to\mathbb R:\ h|_L\in\mathcal R_L,\ h|_R\in\mathcal R_R\}}{\mathcal R_I}
 \ \simeq\ \frac{K_O}{S},\qquad h\longmapsto [\varphi_L-\varphi_R].       \tag{1}
```

因为两份实现的差在 $`O`$ 输出零；改选实现只改变 $`S`$ 中的项。若差等于 $`a+b`$，$`a\in K_L,\ b\in K_R`$，则 $`\varphi_L-a=\varphi_R+b`$ 给整段实现。反向显然。任给 $`w\in K_O`$，令目标左段为 $`Tw`$、右段为零，即给出满射。

## 2. 精确序列判据

对正紧区间 $`J=[s,t]`$ 定义

```math
 C_J=\alpha_J e^{1-\alpha_J},\qquad
 \alpha_J=\frac{\log(t/s)}{1-s/t}.
```

设 $`A=\log l,\ B=\log r`$，写

```math
 a=\sqrt{\frac{e^{-A}-e^{-B}}{2(B-A)}},\qquad
 y_*=A+\alpha_I-1,\quad x_*=e^{y_*},\qquad
 K=aA+a+\frac{e^{-A}}{2a}=ay_*+2a.
```

$`y_*`$ 严格在 $`(A,B)`$ 中；对任意给定覆盖，不要求它落在重叠区。$`C_I=e^{-y_*}/(2a^2)`$。由于 $`C_J`$ 随端点比严格递减，可以固定

```math
 c_*=\sqrt{\frac{2e^{-y_*}}{\min(C_L,C_R)}}<c<2a,\qquad \gamma=2a-c>0 .
```

**定理。** 有 $`t_j\to\infty`$、$`t_{j+1}\ge2t_j`$，令 $`s_j=\sqrt{t_j\log t_j}`$；有实光滑小包 $`H_j`$，支集两两不交、紧含于 $`I^\circ`$ 且只向 $`x_*`$ 聚集。对任意 $`\xi=(\xi_j)\in\ell^\infty(\mathbb R)`$，

```math
 h_\xi=\sum_{j\ge1}\xi_j e^{-c s_j}H_j
```

光滑、左右各可实现，而

```math
 \boxed{\quad h_\xi\in\mathcal R_I
 \quad\Longleftrightarrow\quad
 \limsup_{j\to\infty}|\xi_j|^{1/s_j}\le e^{-\gamma}.\quad}              \tag{2}
```

**等号属于可拼接一侧**。例如 $`\xi_j=\exp(-\gamma s_j+\sqrt{s_j})`$ 能拼，$`\xi_j=\exp[-(\gamma/2)s_j]`$ 不能。定义理想

```math
 \mathcal E_\gamma=\{\xi\in\ell^\infty:\limsup|\xi_j|^{1/s_j}\le e^{-\gamma}\}.
```

它在有界序列代数中是理想，由三角不等式和有界乘法即得。由 (1)，$`\ell^\infty/\mathcal E_\gamma`$ **作为实向量空间**单射到 $`K_O/S`$；并不主张全部障碍都已由这些包表示，也没有给右边定义乘法。

## 3. 构造前要同时满足的三个估计

记 $`M_k=\sum_{n\ge1}n^k/n!`$。对紧支光滑函数用范数

```math
 \|f\|_D=\sup_{k\ge0,\ x\in\mathbb R}
       \frac{|f^{(k)}(x)|}{D^k k!M_k}\qquad(D>0).
```

允许暂取无穷。以下给出实线性检验 $`J_j`$，作用于 $`I`$ 上的连续函数；积分只看 $`I`$。所有小包和检验**先选好**，不依赖系数列。所需估计是

```math
\begin{aligned}
 &\limsup_j s_j^{-1}\log\|H_j\|_D\le\sqrt{2e^{-y_*}/D}\qquad (D>0),          \tag{3}\\
 &\log J_j(H_j)=(-ay_*+o(1))s_j,\qquad
 \sum_{i\ne j}|J_j(H_i)|\le e^{-j s_j},                                  \tag{4}\\
 &\limsup_j s_j^{-1}\log|J_j(T\varphi)|\le-K\qquad(\varphi\in\mathcal H).    \tag{5}
\end{aligned}
```

约定 $`\log0=-\infty`$。关键是不能直接把第三轮的固定窗改成随频率任意缩小的窗。

### 3.1 每次固定一个窗，再取很高的频率

在 $`(A,B)`$ 内选趋向 $`y_*`$ 的互不相交闭段
$`[y_j-2\rho_j,y_j+2\rho_j]`$，不含 $`y_*`$；例如 $`y_j=y_*+\delta 2^{-j}`$，$`\rho_j=\delta 2^{-j}/10`$，$`\delta>0`$ 足够小。选 $`0\le\psi_j\le1`$ 支于该段，在 $`|y-y_j|\le3\rho_j/2`$ 为 1，取 $`4/3`$ 阶 Gevrey。取 $`\kappa_j=1/j`$。

固定 $`j`$，令 $`t`$ 趋于无穷，$`s=\sqrt{t\log t}`$。按[窗口输运 §§2–4](transport.md)选足够小的内窗损失 $`\varepsilon_j`$（还要求 $`\varepsilon_j<1/j`$），取其中的归一化多项式 $`P`$ 和实窗 $`\chi`$。于是 $`\chi=1`$ 在 $`\operatorname{supp}\psi_j`$ 上，$`\|P\|_\infty=1`$，频率模至多 $`t^{4/5}`$，项数 $`O_j(t^{4/5})`$，每项系数模至多 1，且

```math
 \max_{|y-y_j|\le\rho_j}|P(y)|>e^{-\kappa_j s}.
```

定义

```math
 H_{j,t}(e^y)=\psi_j(y)\operatorname{Re}(\overline{P(y)}e^{ity}),\qquad
 J_{j,t}(f)=\operatorname{Re}\int_A^B \chi(y)P(y)e^{-(as+it)y}f(e^y)\,dy .
```

在 $`x\le0`$ 时 $`H_{j,t}(x)=0`$。

### 3.2 小包的导数代价

固定 $`D,j`$，有

```math
 \limsup_{t\to\infty}\frac{\log\|H_{j,t}\|_D}{s}
 \le\sqrt{2e^{-(y_j-2\rho_j)}/D}.                                        \tag{6}
```

为核清常数，先取 $`0<B_0<D e^{y_j-2\rho_j}`$，再取 $`\lambda>\sqrt{2/B_0}`$。由[窗口输运 §6](transport.md)的两条阶乘渐近式，

```math
 \sup_{k\ge0,\ T\ge e}
 \frac{T^k e^{-\lambda\sqrt{T\log T}}}{B_0^k k!M_k}<\infty ,
```

因为先对 $`T`$ 取上确界再取 $`k`$ 次根，极限为 $`2/(\lambda^2B_0)<1`$。故在 $`y`$ 坐标，频率模 $`t+O(t^{4/5})`$ 的单波的 $`B_0`$ 范数至多 $`C e^{(\lambda+o(1))s}`$；多项式项数不改主指数。

乘固定 $`\psi_j`$ 只多常数。由 $`M_iM_{k-i}\le M_0 M_k`$ 和乘积公式，只要 $`\sum_i\|\psi_j^{(i)}\|_\infty/(B_0^i i!M_i)<\infty`$，而 $`4/3`$ 阶足够。改回 $`x`$ 用[区间障碍 §4 式 (8)](obstruction.md)：第 $`k`$ 阶的附加因子至多

```math
 (D e^{y_j-2\rho_j})^{-k}\sum_{i=1}^k {k-1\choose i-1}B_0^i M_i/M_k.
```

它的 $`k`$ 次根上极限小于 1，因而对 $`k`$ 一致有界。零阶直接估。令 $`\lambda`$ 和 $`B_0`$ 逼近各自界限得 (6)。

### 3.3 对准本包，压掉旧包，也让旧检验看不见新包

$`J_{j,t}(H_{j,t})`$ 的主项为

```math
 \tfrac12\int\psi_j(y)e^{-asy}|P(y)|^2dy .
```

因 $`\|P'\|_\infty=O_j(t^{8/5})`$，有一段长度至少 $`C_j^{-1}t^{-8/5}e^{-\kappa_j s}`$，其上 $`\psi_j=1,\ |P|\ge e^{-\kappa_j s}/2`$。反向频率的误差为 $`\exp(O_j(s)-c_j t^{3/4})`$，见[窗口输运 §6](transport.md)；因为待积窗乘 $`e^{-asy}`$ 后，Gevrey 导数界只多整体因子 $`e^{O_j(s)}`$，频差仍在 $`t`$ 量级。故该检验值最终为正，其对数除以 $`s`$ 的下、上极限分别至少和至多为

```math
 -a(y_j+2\rho_j)-3\kappa_j,\qquad -a(y_j-2\rho_j).
```

此前已经固定的 $`H_i`$ 在 $`y`$ 中是紧支 $`4/3`$ 阶函数，故 $`|J_{j,t}(H_i)|\le e^{O_{i,j}(s)-c_{i,j}t^{3/4}}`$。此前的检验 $`J_i`$ 也有固定光滑密度，$`|J_i(H_{j,t})|\to0`$，同样逐频率分部积分即可。于是本步对有限个 $`i<j`$ 可同时保证

```math
 |J_{j,t}(H_i)|\le 2^{-i}e^{-js},\qquad
 |J_i(H_{j,t})|\le 2^{-j}e^{-i s_i}.                                  \tag{7}
```

第二个不等式是给每个旧检验预留所有未来的尾部预算。

### 3.4 必须固定带宽后再估，不能把核范数藏进余项

取固定列 $`0<d_m\uparrow1`$，起点足够接近 1。令 $`w=\log(2a)`$，$`Q_0=a\log(2a)-a`$。由[窗口输运 §5 式 (8)](transport.md)的同一证明，对每个固定 $`d_m`$ 可在 $`B_{d_m}(\varphi)\le1`$ 上一致取上界：

```math
 \limsup_{t\to\infty}s^{-1}\log\sup_{B_{d_m}(\varphi)\le1}|J_{j,t}(T\varphi)|
 \le \sup_{v\notin(A+w+2\varepsilon_j,B+w-2\varepsilon_j)}
       (Q_0-av-d_m e^{-v}).                                            \tag{8}
```

具体只将紧片上的柯西圆半径由 $`(1-\eta)e^{-v_2}/(t/s)`$ 换成 $`(d_m-\eta)e^{-v_2}/(t/s)`$，左尾的固定半径预先缩到首个带宽允许的范围；高频截断和实轴尾估均不依赖核。先在每个固定窗做有限分片，再令片宽和 $`\eta`$ 趋零。上式右边的函数在 $`\log(d_m/a)`$ 取唯一最大值。由于 $`2a^2`$ 是 $`e^{-y}`$ 在 $`[A,B]`$ 的平均值，$`d_1`$ 足够接近 1、各 $`\varepsilon_j`$ 足够小时此点在被挖去的内窗。故只比较两端，右边不超过

```math
 -K + C_I'(1-d_m+\varepsilon_j),
```

其中 $`C_I'`$ 为只依赖区间的有限常数，利用 $`d_m=1,\ \varepsilon_j=0`$ 时两端恰为 $`-K`$ 及有限邻域内的导数界即可。

### 3.5 一次选定

枚举正有理数 $`D_m`$。在第 $`j`$ 步，择足够大的 $`t_j\ge2t_{j-1}`$，使 (7) 成立，并使 (6)、§3.3 的对角上下界及 (8) 对 $`m\le j`$ 以对数除 $`s`$ 后再放宽 $`1/j`$ 的形式全成立。各步只有有限条件。定 $`H_j=H_{j,t_j},\ J_j=J_{j,t_j}`$。由 (6) 得有理 $`D`$ 的 (3)，再由范数单调性从下逼近任意 $`D`$。§3.3 给出 (4)；对 (5)，先固定 $`m`$，$`B_{d_m}(\varphi)`$ 只是一个固定常数，再令 $`m\to\infty`$。**不**用 $`\log B_{d_j}(\varphi)=o(s_j)`$ 之类无根据的统一假设。

## 4. 证明序列判据

取 $`D`$ 略小于 $`\min(C_L,C_R)`$，使 $`\sqrt{2e^{-y_*}/D}<c`$。由 (3)，$`h_\xi`$ 在 $`\|\cdot\|_D`$ 范数绝对收敛。故它光滑且支集紧含于 $`I^\circ`$。每个有限和在 $`x_*`$ 附近为零，逐阶一致收敛使极限在该点的所有导数为零；其余点附近仅有限个 $`4/3`$ 阶包，故所有单点归一化增长率均为零。由[等号校正](endpoint.md)对两真子段分别求解，目标定义在整条实轴上，不缺邻域余量。

若 (2) 右侧成立，则对任何 $`D>C_I`$，有 $`\sqrt{2e^{-y_*}/D}<2a`$，且

```math
 \limsup_j s_j^{-1}\log(|\xi_j|e^{-c s_j})\le -2a .
```

故在每个这样的 $`\|\cdot\|_D`$ 中也绝对收敛，得到 $`D_{\mathbb R}(h_\xi)\le C_I`$。用等号校正在整个 $`I`$ 求得同一个核。

反过来若 $`h_\xi=T\varphi`$ 于 $`I`$，由 (4)、(5) 得

```math
 |\xi_j|e^{-cs_j}J_j(H_j)
 \le |J_j(T\varphi)|+\|\xi\|_\infty e^{-js_j}.
```

取对数除以 $`s_j`$ 得 $`\limsup_j s_j^{-1}\log|\xi_j|\le c+ay_*-K=-\gamma`$，即 (2)。特别地，二元开关序列必须最终为零；两条二元序列的差则必须最终为零。

## 5. 不只是不封闭：闭包内还差连续统维

取实 Hilbert 核空间 $`X_1`$，即 $`\varphi(z)=\int e^{itz}f(t)\,dt`$，$`f(-t)=\overline{f(t)}`$，范数平方为 $`\int |f(t)|^2e^{2|t|}dt`$。它连续嵌入 $`\mathcal H`$，因为 $`B_d(\varphi)\le (1-d)^{-1/2}\|\varphi\|_{X_1}`$。令 $`K_J^X=K_J\cap X_1,\ S_X=K_L^X+K_R^X`$。

**局部提升引理。** 对 $`J=I,L,R`$ 及任意 $`0<D<C_J`$，从支于 $`I`$、$`\|\cdot\|_D`$ 有限的光滑目标到 $`X_1`$ 有一条有界线性选解映射 $`P_J`$，使 $`T(P_J h)=h`$ 于 $`J`$。这里选解以 $`X_1`$ 范数最小为准，不要求选解本身带自然边界。

证明：上述目标空间是 Banach 空间，因各阶导数分别一致收敛，极限仍保留给定支集和范数界。选 $`b>1`$ 使 $`bD<C_J`$。目标 $`h(bx)`$ 在 $`J/b`$ 上符合[第三轮保证](endpoint.md)，由[第四轮替代引理](gram.md)可用频谱 $`\tilde f\in\bigcap_{d<1}X_d`$ 的核 $`\tilde\varphi`$ 求解。把 $`\tilde\varphi(z/b)`$ 用于 $`J`$；其频谱 $`b\tilde f(bt)`$ 的 $`X_1`$ 范数平方为 $`b\int|\tilde f(t)|^2 e^{2|t|/b}dt<\infty`$。正交投影到 $`(K_J^X)^\perp`$ 得唯一最小范数解。线性由唯一性给出，图像闭由 $`X_1`$ 控制实轴上一致范数及 $`T`$ 连续给出；闭图定理即得有界性。

选第 4 节首段的 $`D`$。令

```math
 \mathcal D(\xi)=P_Lh_\xi-P_Rh_\xi\in K_O^X .
```

这是从 $`\ell^\infty`$ 到 $`X_1`$ 的连续线性映射。将 $`\xi`$ 截成有限列时，每个有限和有 $`D_{\mathbb R}=0`$，所以也有整段 $`X_1`$ 实现，差在 $`S_X`$ 中。由第 4 节的范数绝对收敛和提升引理，

```math
 \mathcal D(\xi)\in\overline{S_X}^{\,X_1}\subset\overline S^{\,\mathcal H},
 \qquad \mathcal D(\xi)\in S\ \Longleftrightarrow\ \xi\in\mathcal E_\gamma. \tag{9}
```

右边只对 $`S`$ 声称充要；在临界等号处不把 $`\mathcal H`$ 解冒充 $`X_1`$ 解。

对每个 $`0<\theta<\gamma`$ 取 $`\xi_j^{(\theta)}=e^{-\theta s_j}`$。任一非平凡有限线性组合都由最小的 $`\theta`$ 主导，不属于 $`\mathcal E_\gamma`$。故 (9) 给出连续统多个在模 $`S`$ 后仍线性无关的向量，在模 $`S_X`$ 后也一样。反过来，核由实轴一个可数稠密集上的值决定，总基数至多连续统。故

```math
 \boxed{\quad \dim_{\mathbb R}(\overline S/S)=\dim_{\mathbb R}(K_O/S)
 =\dim_{\mathbb R}(\overline{S_X}/S_X)=\dim_{\mathbb R}(K_O^X/S_X)
 =2^{\aleph_0}.\quad}                                                  \tag{10}
```

这里均指代数维数，闭包各用自己的拓扑。

此外 $`S`$ 在 $`\overline S`$ 中是**稠密的第一纲集**；$`S_X`$ 也一样。这是因为加法映射 $`K_L\times K_R\to\overline S`$ 是 Fréchet 空间间的连续线性映射，像若非第一纲则必满射。简证：任取平衡凸零邻域 $`U`$，像是 $`nU`$ 的像的可数并，故 $`U`$ 的像的闭包有内点，取差知该闭包包含零邻域。依次选足够小且在每个定义半范数上最终可和的 $`U_j`$，在相应闭包内逐次逼近，把误差放进下一个趋于零的邻域；原像级数由完备性收敛，于是像含零邻域，线性给满射。与 (10) 矛盾。

这说明在 $`\overline S`$ 内，每个障碍类都稠密，且不存在连续线性泛函能在消灭所有可拼差的同时检测出 (9) 中的任一个差。**并未证明 $`\overline S=K_O`$**；能把所有重叠区零核逼近，和能把这里构造的连续统维障碍逼近，是两件事。

## 6. 几何读法：去掉公共零核后，夹角仍可趋零

令 $`m_J(H_j)`$ 表示单个未衰减小包在 $`J`$ 上的最小 $`X_1`$ 实现范数。由提升引理和 (3)，取固定 $`D<C_J`$ 再令 $`D\uparrow C_J`$，得

```math
 \limsup_j s_j^{-1}\log m_J(H_j)\le\sqrt{2e^{-y_*}/C_J}.
```

整段 $`J=I`$ 时等号成立，且是极限：按 (8) 先固定 $`d_m`$，使用 $`B_{d_m}\le(1-d_m)^{-1/2}\|\cdot\|_{X_1}`$，再让 $`m\to\infty`$，与 (4) 比较得到下界 $`K-ay_*=2a`$。这里必须用带单位球上一致的 (8)，不能把随 $`j`$ 变化的最小解直接塞进 (5)。

设 $`f_j`$ 为整段最小解，$`l_j,r_j`$ 为左右最小解。于是 $`f_j-l_j\in K_L^X\ominus K_I^X`$，$`f_j-r_j\in K_R^X\ominus K_I^X`$，二者与 $`\|f_j\|`$ 相比都只差一个指数小的相对误差。略去有限个初项，各自归一为单位向量 $`u_j,v_j`$ 后

```math
 \|u_j-v_j\|_{X_1}\le
 \exp[-(2a-c_*-o(1))s_j].
```

故两边没有统一的正夹角。这是拼接不稳定的一种可量化表现，并非两边存在新的公共零核。

## 7. 临界再分一次：固定 $`X_1`$ 范数有额外的平方和门槛

把先前的小包再取一条子列并重编号，(2)–(10) 都不变。还可保证，记 $`N_j=m_I(H_j)=\exp[(2a+o(1))s_j]`$，则

```math
 \boxed{\quad h_\xi\in T(X_1)|_I\quad\Longleftrightarrow\quad
 \sum_j|\xi_j|^2e^{-2cs_j}N_j^2<\infty .\quad}                             \tag{11}
```

因此 $`\mathcal D(\xi)\in S_X`$ 的充要条件也是 (11)。相同的指数率在开带模型与固定 Hilbert 模型下可能给出不同结论。

**为何可以取这样的子列。** 令 $`Z=(K_I^X)^\perp`$，在其中记 $`e_x`$ 为取值泛函 $`\varphi\mapsto T\varphi(x)`$ 的表示向量，$`x\in I`$。其有限实线性组合组成稠密子空间 $`E`$，因为共同零核正是 $`K_I^X`$。归一化向量 $`w_j=f_j/N_j`$ 弱收敛到零：$`\langle w_j,e_x\rangle=H_j(x)/N_j\to0`$，再用稠密性和单位范数。

令 $`\eta_j=2^{-j-3}`$。逐项取子列，使 $`|\langle w_i,w_j\rangle|\le\eta_i\eta_j`$ 对 $`i\ne j`$ 成立，每步还要求新包避开此前记录的有限个取值点。后一个条件可行，因为各包支集两两不交。选择完第 $`j`$ 项立刻取 $`v_j\in E`$，要求

```math
 \langle w_i,v_j\rangle=\mathbf1_{i=j}\quad(1\le i\le j),
 \qquad \|v_j-w_j\|\le 4\eta_j.
```

把写出 $`v_j`$ 所用的有限个取值点记下，供未来步骤避开。于是 $`i>j`$ 时内积也自动为零。

说明这一步没有额外假设。前 $`j`$ 个 $`w_i`$ 的 Gram 矩阵 $`G`$ 与单位阵之差的算子范数至多 $`\sum\eta_i^2<1/16`$，且最后一列之差的欧氏范数至多 $`\eta_j(\sum\eta_i^2)^{1/2}`$。以 $`G^{-1}`$ 的最后一列为系数合成 $`w_i`$，所得向量满足所需内积，距 $`w_j`$ 小于 $`2\eta_j`$。在保持这 $`j`$ 个内积的同时，可用 $`E`$ 中向量任意逼近它：内积映射把稠密线性空间 $`E`$ 映到整个 $`\mathbb R^j`$，选标准基的有限个原像来校正逼近时的微小误差即可。

因此 $`w_j`$ 的有限和满足 $`\|\sum b_j w_j\|\le 2\|b\|_{\ell^2}`$，$`v_j`$ 因平方可和扰动也满足同型界。若 (11) 右边成立，$`\sum \xi_j e^{-cs_j}N_j w_j`$ 在 $`X_1`$ 中收敛且输出正确。反过来任一整段实现 $`f\in X_1`$ 满足

```math
 \langle f,v_j\rangle=\xi_j e^{-cs_j}N_j ,
```

因为 $`v_j`$ 只使用有限取值，后续包在这些位置都为零，前面的包由内积条件消去。对 $`v_j`$ 的有限和界取对偶，得到 (11) 右侧。

**两种临界例。** $`\xi_j=e^{cs_j}/N_j`$ 是有界列，根上极限恰为 $`e^{-\gamma}`$，所以整段有 $`\mathcal H`$ 解，却没有任何 $`X_1`$ 解；再将系数除以 $`j`$，根上极限不变而 $`X_1`$ 也有解。这里 $`X_1`$ 是固定指数谱权，并非[第四轮的可变包络](gram.md)，两种结论不矛盾。

以上只使用本线第一至四轮相关估计。尚未解决的是 $`\overline S`$ 是否等于整个 $`K_O`$，以及固定 Hilbert 空间下对应的闭包问题。
