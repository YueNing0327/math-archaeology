# 从一串导数到一条真曲线：只让指定点保留不解析性

[上一轮端点判据](endpoint_jets.md) · [旋转上界](phase_rotation.md) · [最坏两倍的通用构造](jet_extension.md)

只求出一串导数的最低代价，还不能立刻断言它对应的区间最宽能做到哪一步。构造出来的函数可能在别处也很难实现。这里给一种去掉其他障碍的方法：保持指定点的每阶导数，把其余每一点都变成实解析点，并且不增加原先给定的统一增长率上界。

## 1　一个不损失主增长率的平滑法

记 $`M_k=\sum_{n\ge1}n^k/n!`$，$`D_E(f)=\limsup_k(\sup_E|f^{(k)}|/(k!M_k))^{1/k}`$。若 $`f`$ 在零点某固定闭邻域光滑、$`D_{[-a,a]}(f)\le D<\infty`$，则存在整条实轴上的光滑函数 $`h`$，满足

```math
 h^{(k)}(0)=f^{(k)}(0)\quad(k\ge0),\qquad
 D_{\mathbb R}(h)\le D,\qquad h\text{ 在 }\mathbb R\setminus\{0\}\text{ 实解析}.
```

实函数可取实函数。这里要求有一段固定的统一上界，不把下确界未经证明地当成已取到。

乘一枚支在 $`(-a,a)`$ 内、在零点附近为 1 的 $`4/3`$ 阶 Gevrey 窗后延零为 $`g`$。按[乘窗与 Fourier 衰减](tilted.md) §3，$`D_{\mathbb R}(g)\le D`$，且对每个 $`0<b<\sqrt{2/D}`$，

```math
 |\widehat g(t)|\le C_b e^{-b s(t)},\qquad s(t)=\sqrt{|t|\log(e+|t|)}.
```

$`D=0`$ 时上限读作无穷。置 $`\epsilon(x)=e^{-1/x^2}`$，$`\epsilon(0)=0`$，并定义

```math
 h(x)=\frac1{2\pi}\int_{\mathbb R} e^{itx-|t|\epsilon(x)}\widehat g(t)\,dt .
```

这是把通常 Poisson 平滑的深度改成随位置变化的数。对 $`x\ne0`$，在其充分小的复邻域内有 $`\operatorname{Re}\epsilon(z)>|\operatorname{Im}z|`$，积分局部一致全纯。实值性由对称性给出。需要核实的只有：趋近零点时高阶导数不丢常数。

## 2　核的高阶界

令 $`A_t(x)=\exp(-|t|\epsilon(x))`$。对任意 $`\delta>0`$ 有

```math
 \sup_{x\in\mathbb R}|A_t^{(j)}(x)|
 \le C_\delta^{j+1}(j!)^{3/2} e^{\delta s(t)}
 \qquad(j\ge0).                                                       \tag{1}
```

$`j=0`$ 显然。$`j\ge1`$ 时在 $`x=0`$ 导数皆零；$`|x|\ge1/2`$ 可用一致小的柯西圆使 $`\operatorname{Re}\epsilon(z)>0`$，因 $`\epsilon(z)\to1`$ 于无穷远。以下设 $`0<|x|<1/2`$，$`u=x^{-2}`$。

- 若 $`|t|\le e^{u/4}`$，在半径 $`c|x|`$ 的圆上取 $`c`$ 充分小而固定，有 $`\operatorname{Re}(1/z^2)\ge 3u/4`$。故 $`|A_t(z)-1|\le C e^{-u/2}`$，柯西估计给 $`C^{j+1}j!\,u^{j/2} e^{-u/2}\le C_1^{j+1}(j!)^{3/2}`$。
- 若 $`|t|>e^{u/4}`$，改半径为 $`c|x|^3`$，则 $`|z^{-2}-x^{-2}|<1`$，故 $`\operatorname{Re}\epsilon(z)>0`$。柯西估计给 $`C^j j! u^{3j/2}\le C_2^j j!(\log |t|)^{3j/2}`$。因 $`(\log |t|)^3\le C_3 s(t)`$ 在此范围成立，用 $`\sup_{v\ge0}v^{j/2}e^{-\delta v}\le C_\delta^j\sqrt{j!}`$ 得 (1)。

所以可逐次在积分号内求导，且 $`A_t(0)=1`$、各正阶导数在零点为零，正好保留所有导数。固定 $`b`$ 如上，$`0<\delta<b`$，乘积求导得

```math
 \|h^{(k)}\|_\infty\le C_b\sum_{j=0}^k {k\choose j}
 C_\delta^{j+1}(j!)^{3/2}
 \int_{\mathbb R}|t|^{k-j}e^{-(b-\delta)s(t)}dt .
```

右端积分以 $`m=k-j`$ 记，除以 $`m!M_m`$ 后的根上极限不超过 $`2/(b-\delta)^2`$：先留任意小的一部分指数作可积因子，对其余用[矩极大值估计](transport.md) §6，再令预留量趋零。而 $`C_\delta^{j+1}(j!)^{3/2}/(j!M_j)`$ 的根趋零。用 $`M_j M_{k-j}\le M_0 M_k`$（同增函数的协方差非负），归一后得到这两列的普通卷积；以任一略大的几何比压住两列即可。最后令 $`\delta\downarrow0,\ b\uparrow\sqrt{2/D}`$，得到 $`D_{\mathbb R}(h)\le D`$。构造的函数没有随这些参数改变。

## 3　任意正负串的区间落地

给定 $`a_k=\sigma_k d^k k!M_k`$，$`\sigma_k\in\{-1,1\}`$，$`d>0`$，令 $`J`$ 为双侧局部率的下确界。按本轮的分类，这个值在某固定邻域的统一率上也能取到：

* 若最终周期，用[有限旋转的上界](phase_rotation.md)逐项相加；改动有限个导数只需加多项式。
* 若不最终周期，由[不循环定理](aperiodic_signs.md)有 $`J=2d`$，用[上一轮 §3](jet_extension.md)向两侧各造一半即可。

套用本篇得到一个两侧光滑、仅允许在 0 处不解析的实函数。平移到右端 $`r`$，记作 $`h`$，则 $`h^{(k)}(r)=a_k`$。对同一条 $`h`$，**同时对每个** $`0<l<r`$，在 $`[l,r]`$ 上能用到的最大带半宽恰为

```math
 \boxed{\qquad w_{\max}([l,r])=\frac{Q_{[l,r]}(r)}{J}
 =\frac{4\beta}{J(1+\beta)^2},\qquad
 \beta=\frac{\log(r/l)}{r/l-1}.\qquad}                              \tag{2}
```

因为内部及左端的增长率为零，右端的单侧率不超过 $`J`$，而任何双侧延拓都至少要 $`J`$。由[端点判据 §3](endpoint_jets.md)即得。也可直接用[位置判据](position_threshold.md)给含等号的充分性，以[端点传播](endpoint_propagation.md)给必要性。

如果原来已有同一列端点导数但另选了别的目标，(2) 不一定原样成立；内部或单侧的增长率可能改变。这里的结论是**每一种符号代价都有真正的曲线承载**，不把形式泰勒级数当成函数。因为绝对值为 $`d^k k!M_k`$，所有这些端点的泰勒半径都是零。
