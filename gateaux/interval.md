# 真能在整段上抵消：加托伸缩和的区间校正

[加托研究入口](README.md) · [数学考古首页](../README.md)

取 $`\mathcal T f(x)=\sum_{m\ge1} f(mx)/m!`$。在[加托 1919 年刊本第二篇，§§45–46，印刷 pp.94–96](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=26) 的条件下，原点的泰勒半径必为零（见[第一轮](dilations.md)）。但离开原点，情形可以完全不同。

**结论。** 给定任意 $`I=[l,r]\subset(0,\infty)`$，$`l<r`$，存在一个在 $`|\operatorname{Im}z|<1`$ 全纯、在每条闭子带上有界、上下两边都是自然边界的核 $`\varphi`$，在实轴上取实值，且

```math
                     \mathcal T\varphi(x)=0\quad(x\in I).
```

例如可以让它在 $`[1,2]`$ 上完全平直，却在原点不解析。这里是给每个指定区间造一个核，不是用一个核同时消掉所有正区间。以下为本线独立推演；存在性证明，不给出数值稳定的求核算法。

## 1　更一般的工具与证明路线

设 $`S_2=\{z:|\operatorname{Im}z|<2\}`$，$`H^\infty(S_2)`$ 以带上上确界为范数。称函数在某紧区间上有 $`p`$ 阶 Gevrey 界，若其各阶导数满足 $`\sup |u^{(k)}|\le C^{k+1}(k!)^p`$。

**区间校正引理。** 若 $`h(e^y)`$ 在 $`\log I`$ 的实邻域上有 $`3/2`$ 阶 Gevrey 界，就有 $`f\in H^\infty(S_2)`$ 使 $`\mathcal T f=h`$ 于 $`I`$。若 $`h`$ 实值，$`f`$ 可在实轴上取实值。

宽带上的 $`f`$ 能校正窄带核在 $`I`$ 上的输出，而不改动窄带的自然边界。证明要点是：**先只看有限多个采样点的任意线性组合，再证明所需的校正范数与采样点个数无关。**

固定 $`1/2<\beta<2/3`$，另取 $`\gamma=3/4`$。设 $`\mu`$ 是支在 $`I`$ 的有限个点质量的复线性组合，记

```math
 M(\zeta)=\int x^\zeta\,d\mu(x),\qquad
 L=\max_{t\in\mathbb R} e^{-|t|^\beta}|M(it)|,\qquad
 E=\sup_{\|f\|_{H^\infty(S_2)}\le1}\left|\int\mathcal T f\,d\mu\right|.
```

正实数的幂总用实对数定义。$`M`$ 是整函数；最大值存在，因为 $`M(it)`$ 有界。非零 $`\mu`$ 有 $`L>0`$，由有限个不同指数函数的线性独立性可知。核心是证明

```math
                          L\le C_I E. \tag{1}
```

常数可依赖固定指数和区间，但**不依赖 $`\mu`$、采样点个数或总变差**。

在 $`L`$ 的最大频率 $`t`$ 附近测试幂函数 $`v^\zeta`$，伸缩求和变成乘法。两个困难是：乘数可能恰为零，且幂函数不是合法的宽带有界试验。第 3 节在小复圆盘内避开零点，第 4 节在实变量及频率上各截一次，控制截断误差。第 5 节处理有界频率，第 6 节给出所需的核。

## 2　截断与 Fourier 界

约定 $`\widehat u(\xi)=\int u(y)e^{-i\xi y}\,dy`$，定义

```math
 \|u\|_{\beta}=(2\pi)^{-1}\int|\widehat u(\xi)|e^{|\xi|^\beta}\,d\xi .
```

由 Fourier 反演

```math
 \left|\int u(\log x)\,d\mu(x)\right|\le L\|u\|_\beta .\tag{2}
```

频移 $`u(y)\mapsto e^{i\tau y}u(y)`$ 增加范数至多因子 $`e^{|\tau|^\beta}`$，因为 $`|\xi+\tau|^\beta\le|\xi|^\beta+|\tau|^\beta`$。

**所需截断。** 以下固定光滑窗均取 Gevrey 阶 $`1/\gamma=4/3`$。可将 $`q(v)=e^{-1/v^3}`$（$`v>0`$，否则为零）作成阶跃
$`\eta_0(v)=\int_{-\infty}^v q(w)q(1-w)\,dw/\int_0^1 q(w)q(1-w)\,dw`$。
正轴上用半径 $`c v`$ 的小圆，$`|q|\le e^{-c'/v^3}`$，柯西估计后最大化 $`v^{-k}e^{-c'/v^3}`$ 即得导数界。平移、固定伸缩、有限乘积保持该阶；与固定实解析映射在紧区间上复合也保持。后者可从链式公式看出：对 $`a\circ P`$ 的 $`k`$ 阶导数，除以 $`k!`$ 后，$`a^{(j)}/j!`$ 之外的系数至多 $`C^k\binom{k-1}{j-1}`$，这是把 $`k`$ 写成 $`j`$ 个正整数之和并使用 $`|P^{(i)}|/i!\le C^i`$ 得到的。

**两个估计。** 紧支 $`p`$ 阶 Gevrey 函数的 Fourier 变换满足 $`|\widehat u(\xi)|\le C e^{-c|\xi|^{1/p}}`$，由分部积分 $`k=\lfloor\epsilon|\xi|^{1/p}\rfloor`$ 次得到。若导数界整体多一个因子，该估计也只多同一因子。特别地，把固定紧支窗乘以在其支集固定复邻域上模不超过 $`B`$ 的全纯函数，所得 $`\|\cdot\|_\beta\le C B`$，由柯西估计及乘积法则即得。

还需要带振荡的版本：$`a_0`$ 是紧支 $`4/3`$ 阶窗，$`P`$ 是支集附近实解析的实值相位，$`b_0`$ 在固定复邻域全纯且 $`|b_0|\le B`$。则

```math
 |\widehat{a_0 b_0 e^{i\omega P}}(\xi)|\le C B e^{-c|\xi|^\gamma}
 \quad (|\xi|\ge C_0(1+|\omega|)),\qquad \omega\in\mathbb R . \tag{3}
```

为证此式，取半径 $`\rho=c_0 k/(k+|\omega|)`$ 的圆，$`|\operatorname{Im}P|\le C\rho`$。对 $`0\le j\le k`$，柯西估计给
$`|(b_0 e^{i\omega P})^{(j)}|\le B e^{Ck}[C(k+|\omega|)]^j`$。
乘上 $`a_0`$ 后的 $`k`$ 阶导数至多 $`C B[C(k^{1/\gamma}+|\omega|)]^k`$。分部积分 $`k=\lfloor\epsilon|\xi|^\gamma\rfloor`$ 次，先取 $`C_0`$ 大再取 $`\epsilon`$ 小，即得 (3)。

固定窗 $`\rho_0(y)`$，等于 1 于 $`\log I`$，支于 $`[-R,R]`$。将 (2) 用于 $`\rho_0(y)e^{\zeta y}`$，并在 (3) 取 $`P(y)=e^y`$（低频直接用模界），得到

```math
 |M(\sigma+i\tau)|\le C L e^{|\tau|^\beta+C|\sigma|},\qquad
 \left|\int e^{i\omega x}d\mu(x)\right|\le C L e^{C|\omega|^\beta}.\tag{4}
```

## 3　大频率下，在同一点取得两个下界

取 $`t`$ 是 $`L`$ 的任一最大点，$`T=|t|`$，先设 $`T`$ 充分大。记

```math
 s=\sqrt T,\quad z_0=s+it,\qquad
 a\in\operatorname*{argmax}_{m\ge1} m^s/m! .
```

因相邻项之比 $`(1+1/m)^s/(m+1)`$ 单调递减，在 $`m\sim c s/\log s`$ 时其对数为 $`(1/c-1+o(1))\log s`$，故 $`a\sim s/\log s`$。定义整函数

```math
 F(\zeta)=M(\zeta)/(Le^{T^\beta}),\qquad
 G(\zeta)=\sum_{m\ge1}\frac{(m/a)^\zeta}{m!}.
```

**第一因子。** 圆盘 $`D_1=\{|\zeta-it|<2s\}`$ 上，由 (4) 和 $`|t+O(s)|^\beta-T^\beta=o(s)`$ 有 $`|F|\le e^{Cs}`$，且 $`|F(it)|=1`$。由 $`\log|F|`$ 的次调和面积均值不等式，$`\log^-|F|=\max\{0,-\log|F|\}`$ 在 $`D_1`$ 上的面积平均值至多 $`Cs`$。

**第二因子。** 在 $`|\zeta-z_0|\le s/2`$ 内，$`\sigma=\operatorname{Re}\zeta\in[s/2,3s/2]`$。最大化 $`m^\sigma e^{-m\log a}`$，有

```math
 |G(\zeta)|\le e^a\left(\frac{\sigma}{e a\log a}\right)^\sigma\le e^{Cs}.
```

在 $`\zeta=s+i(t+v)`$，$`|v|\le s/16`$，用总质量 1 的三角窗平均 $`G`$。三角窗可看作两个宽 $`s/16`$ 的均匀窗的卷积，故其 Fourier 变换在 $`\xi\ne0`$ 处模至多 $`C/(s|\xi|)^2`$。$`m=a`$ 给出 $`1/a!`$。其余各项在平均前的模不超过 $`1/a!`$；对 $`m\le2a,\ m\ne a`$，由 $`|\log(m/a)|\ge |m-a|/(2a)`$，平均后相对模之和至多 $`C(a/s)^2\sum_{j\ge1}j^{-2}=o(1)`$。对 $`m>2a`$，相邻权重之比（从 $`2a`$ 起）至多 $`e^{s/(2a)}/(2a+1)=o(1)`$，故尾部相对于 $`1/a!`$ 也趋零。因此有 $`|\zeta_1-z_0|\le s/16`$ 使 $`|G(\zeta_1)|\ge 1/(2a!)\ge e^{-Cs}`$。

**不能把两个不同点的最大值直接相乘。** 在 $`D_2=\{|\zeta-\zeta_1|<s/4\}`$ 上，由次调和均值，$`\log^-|G|`$ 的面积平均值至多 $`Cs`$。且 $`D_2\subset D_1`$，两盘面积比为常数，所以 $`\log^-|F|`$ 在 $`D_2`$ 的面积平均值也是 $`O(s)`$。负部相加，必有**同一个** $`\zeta=\sigma+i\tau\in D_2`$ 满足

```math
 |M(\zeta)G(\zeta)|\ge L e^{T^\beta-C_* s},\qquad
 2s/3\le\sigma\le4s/3,\quad |\tau-t|\le s/3 . \tag{5}
```

其中 $`C_*`$ 在下面所有截断尺度选取之前就已固定。

## 4　让幂函数成为合法的宽带试验

理想的试验是 $`(z/a)^\zeta`$，在 $`x\in I`$ 处施加 $`\mathcal T`$ 再与 $`\mu`$ 配对，恰给 (5) 左边取模前的值。要替换它，下面每一步的误差都要相对 $`L`$ 而非 $`\|\mu\|_{\rm TV}`$ 估计。

### 4.1　先截实变量

取固定大数 $`U>2`$。令 $`\chi(v)=0`$ 于 $`v\le0`$，对 $`v>0`$ 令

```math
 \chi(v)=\eta_0(\log v+\log U+R+1)\eta_0(-\log v+\log U+R+1).
```

记 $`H(v)=\chi(v)v^\zeta`$（负半轴及零延为 0）。当 $`u=m/a\in[1/U,U]`$ 时，$`\chi(u e^y)=1`$ 于 $`\rho_0`$ 的支集。其余 $`u`$，$`\rho_0(y)(1-\chi(ue^y))`$ 的 $`4/3`$ 阶界**与 $`U,u`$ 无关**，因为两个阶跃在 $`y`$ 上只是平移或反向平移。乘以 $`e^{\sigma y}`$ 再用频移、(2)，第 $`m`$ 项截断的配对误差（未除 $`m!`$）至多

```math
                 C L u^\sigma e^{|\tau|^\beta+C\sigma}.
```

当 $`m<a/U`$ 时，$`\sum u^\sigma/m!\le(e-1)U^{-2s/3}`$。当 $`m>Ua`$ 时，项比至多 $`e^{4s/(3Ua)}/(Ua)=o(1)`$；第一项的对数至多
$`[(4/3)\log(U+1)-U+o(1)]s`$，由 $`\log(m!)=m\log m-m+O(\log m)`$ 即得。因 $`|\tau|^\beta=T^\beta+o(s)`$，先固定足够大的 $`U`$，再取 $`T`$ 足够大，有

```math
 \left|\sum_{m\ge1}\frac{1}{m!}\int H(mx/a)\,d\mu(x)-M(\zeta)G(\zeta)\right|
 \le \tfrac14 L e^{T^\beta-C_*s}. \tag{6}
```

### 4.2　再截 Fourier 频率

现在 $`U`$ 已固定，以下常数可依赖 $`U`$。$`H`$ 支于固定的正紧区间。应用 (3)，取 $`P(v)=\log v,\ b_0(v)=v^\sigma`$，在该紧区间的固定复邻域用正轴附近的对数支，得到

```math
 |\widehat H(\xi)|\le C e^{Cs-c|\xi|^\gamma}\quad(|\xi|\ge C_1 T),
 \qquad \|\widehat H\|_\infty\le C e^{Cs}.
```

取紧支 $`4/3`$ 阶窗 $`\eta`$，在 $`[-C_1,C_1]`$ 上为 1，支于 $`[-C_2,C_2]`$。设

```math
 J(v)=\frac1{2\pi}\int e^{iv\xi}\eta(\xi/T)\widehat H(\xi)\,d\xi,\qquad f(z)=J(z/a).
```

于是 $`f`$ 整，且

```math
 \|f\|_{H^\infty(S_2)}\le C T \exp(Cs+2 C_2 T/a)=\exp(o(T^\beta)),\tag{7}
```

因为 $`T/a=O(\sqrt T\log T)`$。还需证明对**全部** $`u=m/a>0`$ 一致成立

```math
           \left|\int (J-H)(ux)\,d\mu(x)\right|\le L e^{-c'T^\gamma}. \tag{8}
```

**有界 $`u`$。** 对 $`0<u\le V`$，$`V`$ 是下段所需的固定常数。将 $`J-H`$ 的高频逆变换代入 (4) 的第二式，右边至多

```math
 C L\int_{|\xi|\ge C_1T}
     \exp(Cs-c|\xi|^\gamma+C V^\beta|\xi|^\beta)\,d\xi
 \le L e^{-c'T^\gamma},
```

因为 $`\gamma>\beta>1/2`$。

**大 $`u`$。** 对 $`u>V`$ 取 $`V`$ 足够大，则 $`ue^y`$ 在 $`y\in[-R,R]`$ 时到 $`H`$ 的支集距离至少 $`c_R u`$。在实轴上 $`J=H*K_T`$，这里 $`K_T(v)=T\check\eta(Tv)`$，$`\check\eta`$ 表示逆 Fourier 变换，故 $`|K_T(v)|\le CT e^{-c(T|v|)^\gamma}`$。对 $`W(y)=\rho_0(y)J(ue^y)`$ 有

```math
 |\widehat W(\lambda)|\le CT e^{Cs-c(Tu)^\gamma}.
```

这足以控制 $`|\lambda|\le C_3 Tu`$ 的加权积分：区间长度为 $`2C_3 Tu`$，附加权至多为 $`\exp((C_3 Tu)^\beta)`$。对 $`|\lambda|>C_3 Tu`$，将 $`J`$ 的带限表示代入 $`\widehat W`$，每个相位都是 $`\xi u e^y`$，$`|\xi|\le C_2 T`$，取固定 $`C_3`$ 足够大可由 (3) 得

```math
 |\widehat W(\lambda)|\le CT e^{Cs-c|\lambda|^\gamma}.
```

这也压住剩余的加权积分。两段给出 $`\|W\|_\beta\le e^{-c'(Tu)^\gamma}`$，由 (2) 即得 (8)。此处不能只对大 $`m`$ 粗乘 $`e^{C(uT)^\beta}`$ 而指望 $`m!`$ 自动补救。

最后将 (8) 乘 $`1/m!`$ 求和，所得误差比 (6) 右边还小。结合 (5)–(7)，当最大点的 $`T`$ 足够大，

```math
 E\ \ge\ \tfrac12 L\exp(T^\beta-C_* s-o(T^\beta))\ \ge\ L .\tag{9}
```

## 5　剩下的有界频率与精确校正

**有界频率不能漏掉。** 反设 (1) 不成立。取 $`\mu_j`$ 使 $`L_j=1`$ 且 $`E_j\to0`$。由 (9)，它们的最大点 $`t_j`$ 有界。由 (4) 的第一式及正规族定理，取子列使 $`t_j\to t_*`$ 且 $`M_j`$ 在复平面局部一致收敛到整函数 $`M_*`$。则 $`|M_*(it_*)|=e^{|t_*|^\beta}>0`$。

对每个固定 $`v>0`$，$`f_v(z)=e^{-v z^2}`$ 在 $`S_2`$ 上的模不超过 $`e^{4v}`$。因而

```math
 A_j(v)=\int\sum_{m\ge1}\frac{e^{-v m^2x^2}}{m!}\,d\mu_j(x)\longrightarrow0 .
```

在 $`[-R,R]`$ 的一个固定小复邻域，$`\operatorname{Re}e^{2y}\ge c>0`$。故把 $`x=e^y`$ 代入被积和，它在这个邻域全纯，模至多 $`(e-1)e^{-cv}`$。乘以 $`\rho_0`$ 后用第 2 节及 (2)，得到 $`|A_j(v)|\le C e^{-cv}`$，与 $`j`$ 无关。对任意 $`p>0`$ 现在可支配收敛：

```math
 0=\lim_j \int_0^\infty v^{p-1} A_j(v)\,dv
   =\Gamma(p)\left(\sum_{m\ge1}\frac{m^{-2p}}{m!}\right)M_*(-2p).
```

逐个 $`j`$ 的交换只涉及有限测度、$`x\ge l>0`$ 和绝对可和的正界。前两个因子为正，所以 $`M_*`$ 在整条负实轴上为零，矛盾。至此 (1) 得证。

**由有限点到整段。** 取紧支 $`4/3`$ 阶窗，在 $`\log I`$ 上等于 1，支集留在 $`h(e^y)`$ 有 $`3/2`$ 阶界的邻域内。乘上 $`h(e^y)`$ 后记所得为 $`u`$。则 $`|\widehat u(\xi)|\le C e^{-c|\xi|^{2/3}}`$，故 $`\|u\|_\beta<\infty`$。由 (1)、(2)，

```math
 \left|\int h\,d\mu\right|\le C_I\|u\|_\beta E =:B_h E.
```

任取有限个点 $`x_1,\ldots,x_N\in I`$，让 $`\mu`$ 在这些点任取复系数。有限维凸集分离表明 $`(h(x_j))_{j=1}^N`$ 属于

```math
 \{(\mathcal T f(x_j))_{j=1}^N:\ \|f\|_{H^\infty(S_2)}\le B_h\}
```

的闭包；否则有一实线性泛函把它严格分离，写成复线性组合的实部就违反上式，因为球对复相位不变。取 $`I`$ 的可数稠密点列，逐 $`N`$ 选 $`f_N`$ 在前 $`N`$ 点误差小于 $`1/N`$，范数不超过 $`B_h`$。取局部一致收敛子列，极限 $`f\in H^\infty(S_2)`$ 仍满足同一界。由支配项 $`B_h/m!`$，在每个固定点都有 $`\mathcal T f_N\to\mathcal T f`$（沿该子列），再由连续性即得 $`\mathcal T f=h`$ 于整个 $`I`$。$`h`$ 实值时可把 $`f(z)`$ 换成 $`(f(z)+\overline{f(\bar z)})/2`$。校正引理得证。

## 6　造出原条件内的反例

取

```math
 \psi(z)=\sum_{j\ge1}e^{-j!}\cos(j!z),\qquad
 \varphi_0(z)=e^{-z^2}\psi(z).
```

在每条 $`|\operatorname{Im}z|\le q<1`$ 上，$`\psi`$ 受 $`\sum_j e^{-(1-q)j!}`$ 控制。若 $`x=2\pi p/d`$，对充分大的 $`j`$，$`\cos(j!(x\pm iy))=\cosh(j!y)`$；当 $`y\uparrow1`$，这些加权项逐项趋向至少 $`1/2`$，实部发散。故两条边界线上各有稠密的奇点，均为自然边界。乘以整且无零的高斯不改变这一点，闭子带上仍有界。

令 $`h(x)=-\mathcal T\varphi_0(x)`$。在包含 $`\log I`$ 的任一固定实紧区间上，对实中心 $`y`$ 使用半径 $`\delta/m`$ 的复圆，取 $`\delta>0`$ 充分小可在圆盘内同时保证

```math
 |\operatorname{Im}(me^{y+w})|\le1/2,\qquad
 \operatorname{Re}((me^{y+w})^2)\ge c m^2,\qquad |w|\le\delta/m .
```

所以

```math
 \left|\frac{d^k}{dy^k}\varphi_0(me^y)\right|
 \le C k!(m/\delta)^k e^{-c m^2}
 \le C_1^{k+1}(k!)^{3/2}.
```

最后一步最大化 $`v^k e^{-c v^2}`$ 即可。乘 $`1/m!`$ 求和，证明 $`h(e^y)`$ 具有所需的 $`3/2`$ 阶界。用引理取实轴上实值的 $`f\in H^\infty(S_2)`$，令 $`\varphi=\varphi_0+f`$。则 $`\mathcal T\varphi=0`$ 于 $`I`$。修正项在两条原边界附近全纯，若和能穿过任一边界点，减去它即可让 $`\varphi_0`$ 穿过该点，矛盾。

最后，$`\varphi`$ 在原点的泰勒半径恰为 1，实轴上每一固定阶导数有界。故

```math
 \frac{(\mathcal T\varphi)^{(k)}(0)}{k!}
 =\frac{\varphi^{(k)}(0)}{k!}\sum_{m\ge1}\frac{m^k}{m!}.
```

右端第二因子的 $`k`$ 次根趋于无穷（只取任意一个固定 $`m`$ 即得下界）。第一因子绝对值的 $`k`$ 次根上极限为 1，因而乘积的根上极限为无穷。**在原点零半径和在正区间恒零并不矛盾。** 这排除了“所有加托核的伸缩和处处不解析”这一加强说法，没有推翻 §46 的原例用意。

**顺手区分“级数收敛”和“级数代表本函数”。** 在同一个 $`I`$ 上，亦可把校正目标取成 $`h(x)=b(x)-\mathcal T\varphi_0(x)`$，其中选内点 $`x_0\in(l,r)`$，令

```math
 b(x)=
 \begin{cases}
 0,&x\le x_0,\\
 \exp\big(-1/\log^2(x/x_0)\big),&x>x_0.
 \end{cases}
```

$`y\mapsto b(e^y)`$ 是 $`3/2`$ 阶 Gevrey 函数：第 2 节中把 $`e^{-1/v^3}`$ 换成 $`e^{-1/v^2}`$，导数界便为 $`C^{k+1}k!(k!)^{1/2}`$，且各阶导数在接点都为零。于是另一个同样满足原条件的核可使 $`\mathcal T\varphi=b`$ 于整个 $`I`$。在 $`x_0`$，形式泰勒级数是恒零多项式，半径无穷，却不在任何邻域等于原函数；而在 $`I`$ 内接点的两侧都局部解析。
