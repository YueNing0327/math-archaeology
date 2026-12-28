# 二十三抽｜只翻第 $`1,2,4,8,\ldots`$ 阶：逐阶容差能省多少

## 1. 先看一个百分之一的例子

原来的符号按 $`++--`$ 循环，从第 0 阶开始。在第 $`1,2,4,8,\ldots`$ 阶翻转符号，记新串为 $`\sigma`$。如果每阶的大小固定不动，按[上轮分类](derivative-signs.md)，这串导数的双侧延拓代价是 $`2d`$。

现在仍然**一个符号也不能改**，只允许在每阶原有大小上有百分之一的误差。就能把代价做到小于 $`1.985d`$。反过来，这份误差预算不可能把代价降到 $`1.969d`$。有限多个指定的阶还可以完全不动。

这里的误差允许沿无穷多个阶持续存在。若要求归一化误差随阶数趋零，仍要付 $`2d`$。分界不在于误差是否很小，而在于它是否可以一直留到任意远的翻号位置。

以下为本轮独立推演。用到[上轮的圆周右极限引理](aperiodic_signs.md)、[阶乘矩比](moment_ratios.md)和[本轮连续矩的双旋转](double_rotation.md)。不是原稿断言，不作查新判断。

### 精确定义

记 $`\tau_k=(-1)^{\lfloor k/2\rfloor}`$，$`\sigma_k=\tau_k`$，但在 $`k=2^j,\ j=0,1,\ldots`$ 取 $`-\tau_k`$。令

```math
 M_k=\sum_{n\ge1}n^k/n!,\qquad a_k(x)=k! M_k d^k x_k,\quad d>0.
```

$`J(a)`$ 为实现 $`f^{(k)}(0)=a_k`$ 的双侧光滑函数的局部增长率下确界，具体按[端点判据 §2](endpoint_jets.md)。对 $`0<\epsilon<1`$，定义

```math
 J_\epsilon=\inf\{J(a(x)): x_k\in\mathbb R,\ \sup_{k\ge0}|x_k-\sigma_k|\le\epsilon\}.
```

因 $`\epsilon<1`$，符号自动保留。若只想对任意给定 $`\epsilon>0`$ 省出正数，先把容差缩到小于 1 即可。

**两条显式界**（第 2、3 节）：

```math
 \boxed{\quad
 \frac{2}{1+\sin(\pi\epsilon/2)}
 \ \le\ \frac{J_\epsilon}{d}
 \ \le\ \frac{2}{1+\sin(\pi\epsilon/4)}<2.\quad}                         \tag{1}
```

右边有一条实际序列满足严格小于 $`\epsilon`$ 的误差和不超过所写上界的代价。第 4 节给出最优下确界的变分式，第 5 节求出小误差的一阶系数。

## 2. 从一处孤立翻号得到下界

取圆周坐标 $`\theta\bmod 2\pi`$，

```math
 E_\alpha=\{\theta:\operatorname{dist}(\theta,\pi\mathbb Z)<\alpha\},
 \quad 0<\alpha<\pi/2,\qquad
 D(\alpha)=\frac{2d}{1+\sin\alpha}.
```

用归一化积分 $`d\theta/(2\pi)`$，$`\widehat\psi(n)=\int \psi(\theta)e^{-in\theta}\,d\theta/(2\pi)`$。对双向有界列 $`y`$，记 $`[y]=\sum_{n\in\mathbb Z}y_ne^{in\theta}`$，按分布理解，即在光滑 $`\psi`$ 上取值 $`\sum y_n\widehat\psi(-n)`$。

**右极限规则。** 若 $`J(a(x))<D(\alpha)`$，则 $`x`$ 的任一逐坐标双向右极限 $`y_j=\lim_{\ell\to\infty}x_{n_\ell+j}`$ 都满足 $`[y]|_{E_\alpha}=0`$。理由是选 $`J(a(x))<D<D(\alpha)`$，由[上轮不循环文 §§4–5](aperiodic_signs.md)，

```math
 \sum_{k\ge0} m_k x_k z^k,\qquad
 m_k=\frac{M_k}{k!}\int_0^\infty e^{-e^u}u^k\,du\sim 1/k
```

能穿过满足 $`1+|\sin\theta|<2d/D`$ 的圆弧。从光滑边值乘 $`e^{-in_\ell\theta}/m_{n_\ell}`$ 后取极限即可：在弧上分部积分两次给零，而系数比 $`m_{n_\ell+j}/m_{n_\ell}\le C(1+|j|)`$，固定 $`j`$ 时趋 1，足以对测试函数逐项取极限。这一步只需 $`x`$ 有界，不要求有限字母。

取 $`n_\ell`$ 为 $`2^j`$ 的一条子列，用对角选取使误差列有双向右极限 $`e`$，$`\|e\|_\infty\le\epsilon`$。在这些平移下，基串的极限仍为 $`\tau`$，其他翻号全都远去。于是

```math
 y=\tau-2\mathbf1_{\{0\}}+e,\qquad [e]|_{E_\alpha}=2.                   \tag{2}
```

因为 $`[\tau]`$ 只支于 $`\pm\pi/2`$，而单个第零位的分布是常数 1。这也立刻证明：若归一化误差趋零，就不可能使代价低于 $`2d`$；反向上界来自[双倍延拓](jet_extension.md)，分别对两侧做延拓后在零点拼接。

对任何光滑、紧支于 $`E_\alpha`$ 的 $`\psi`$，(2) 给

```math
 2|\widehat\psi(0)|\le\epsilon\sum_n|\widehat\psi(n)| .                 \tag{3}
```

取 $`0<u<\alpha`$，在 $`0,\pi`$ 各放一个底宽 $`2u`$、高 1 的三角窗。所得 $`\pi`$ 周期函数的 Fourier 系数非负（单个三角窗是矩形窗的自相关，两份相加只保留偶频），系数和为在 0 的值 1，常数项为 $`u/\pi`$。先用非负光滑对称近似单位卷积，支集仍在 $`E_\alpha`$，常数项不变，系数绝对和不增，故可代入 (3)。令 $`u\uparrow\alpha`$，得到 $`\alpha\le\pi\epsilon/2`$。因此若低于 (1) 左端，略增 $`\alpha`$ 后仍有 $`J<D(\alpha)`$，矛盾。

## 3. 显式上界：每个翻号只抹掉一小段角度

### 3.1 有界系数的角度缺口足够，允许用分布

令 $`N_k=\int_0^\infty u^k/\Gamma(1+u)\,du`$。若双向实有界列 $`v`$ 满足 $`[v]|_{E_\alpha}=0`$，则

```math
 J\big((k! N_k d^k v_k)_{k\ge0}\big)\le D(\alpha).                     \tag{4}
```

**这里不能直接把无穷个翻号当作有限测度叠加。** 以下核查所需的角度导数。

在上、下两个开半圆分别使用[双旋转公式 (2)](double_rotation.md)中相位为 $`-\theta`$ 的函数 $`F_\theta(x)`$。令 $`-\theta+2\beta`$ 等于较近的 $`\pm\pi/2`$（模 $`2\pi`$），$`\beta`$ 在各半圆是斜率 $`1/2`$ 的仿射函数。其零点导数为 $`k!N_k d^k e^{-ik\theta}`$。对固定 $`0<\alpha'<\alpha`$，在远离实轴角至少 $`\alpha'`$ 的闭集上，
$`\cos\beta\ge q_*=\sqrt{(1+\sin\alpha')/2}`$。

取 $`0<p<q_*`$。将 $`\theta`$ 在各自半圆上略作复变化，仍可使 $`\operatorname{Re}(e^{i\beta})>p`$ 且与 $`p`$ 留固定正差。双积分中振荡项 $`\exp(\pm i d xuv)`$ 与 $`\beta`$ 无关，实 $`x`$ 时模为 1；扇形 Stirling 估计给

```math
 |\Gamma(1+u e^{i\beta})^{-1}|\le C_p e^{-p u\log u-u}.
```

故积分对角度全纯，前两阶角度导数可用固定半径的柯西估计。对 $`j=0,1,2`$，

```math
 \sup_{x,\theta}|\partial_\theta^j\partial_x^kF_\theta(x)|
 \le C_p d^k\,k!p^{-k-1}\int_0^\infty u^k e^{-p u\log u-u}\,du .
```

上确界在刚才的实角闭集上取。按[双旋转 §3](double_rotation.md)，右侧除以 $`k!M_k`$ 后的 $`k`$ 次根上极限至多 $`d/p^2`$。

取光滑截断 $`\chi`$，在 $`E_\alpha`$ 的补集附近等于 1，在 $`E_{\alpha'}`$ 上为零。定义

```math
 f(x)=\operatorname{Re}\langle[v],\chi(\theta)F_\theta(x)\rangle .
```

因为 $`\sum_n|\widehat g(n)|\le C(\|g\|_\infty+\|g''\|_\infty)`$，上述估计允许逐阶求导，且给出率至多 $`d/p^2`$。换截断不改该配对，零点导数恰为 (4) 的数据。让 $`p\uparrow q_*`$、$`\alpha'\uparrow\alpha`$ 即得 (4)，甚至由同一个函数达到此上界。

### 3.2 两个矩相除趋于一

设 $`g_k(u)=u^k/\Gamma(1+u)`$。对 $`k\ge1`$ 它从 0 先增后减（对数严格凹），故分段比较单位格积分与格点和给

```math
 |N_k-M_k|\le 2\sup_{u>0}g_k(u).
```

取 $`x_k>1`$ 满足 $`x_k\log x_k=k-1/2`$，置 $`G_k(u)=(k-1/2)\log u-u\log u+u`$。由实 Stirling 公式，$`u\ge1`$ 时 $`g_k(u)`$ 与 $`\exp G_k(u)`$ 在固定因子内可比；$`0<u<1`$ 时一致有界。$`G_k`$ 最大于 $`x_k`$，在 $`|u-x_k|\le(x_k/\log x_k)^{1/4}`$ 上二阶导数为 $`O(\log x_k/x_k)`$，故该段 $`G_k(u)=G_k(x_k)+o(1)`$。区间长度趋于无穷，得到 $`\sup g_k=o(N_k)`$，从而

```math
 N_k/M_k\longrightarrow1.                                              \tag{5}
```

注意换矩是为了在容许误差内改动**实际的导数列**；不能据 (5) 断言不改导数也能取得 (4) 的代价。

### 3.3 一个三段式的角度滤波器

取 $`\alpha=\pi\epsilon/4`$，令 $`I=\mathbf1_{E_\alpha}`$，取

```math
 H(\theta)=2I(\theta)-\tfrac1{13}\big(I(\theta-2\alpha)+I(\theta+2\alpha)\big),\qquad h_n=\widehat H(n).
```

因 $`\alpha<\pi/4`$，两块侧翼都不进入正中的双弧，$`H`$ 在 $`E_\alpha`$ 上恰等于 2。奇数 $`n`$ 时 $`h_n=0`$，偶数时

```math
 h_n=\frac{4\alpha}{\pi}
       \frac{\sin(n\alpha)}{n\alpha}\left(1-\frac{\cos(2n\alpha)}{13}\right)
 \qquad(n=0\text{ 时取连续极限}).
```

设 $`s=|\sin v|`$，则 $`|v|\ge\arcsin s\ge s+s^3/6`$。因此

```math
 \left|\frac{\sin v}{v}\right|\left(1-\frac{\cos 2v}{13}\right)
 =\left|\frac{\sin v}{v}\right|\frac{12}{13}(1+s^2/6)\le\frac{12}{13}.
```

这点余量留给相邻翻号和换矩。具体有

```math
 \sup_n|h_n|\le\frac{12}{13}\epsilon,\qquad
 |h_n|\le\frac{56}{13\pi|n|}\quad(n\ne0).                               \tag{6}
```

取整数 $`j_0\ge2`$ 使 $`2^{j_0}\ge256/\epsilon`$，令 $`\mathcal P=\{2^j:j\ge j_0\}`$。先在全体整数上定义

```math
 v_k=\tau_k-2\mathbf1_{\mathcal P}(k)+\sum_{p\in\mathcal P}h_{k-p}.        \tag{7}
```

对每个整数 $`k`$ 选最近的 $`p_*=2^j`$，同距任选。其他翻号到 $`k`$ 的距离至少为到 $`p_*`$ 距离的一半，故

```math
 \sum_{p\ne p_*}\frac1{|k-p|}
 \le 4(j-j_0+1)2^{-j}\le4\cdot2^{-j_0}.
```

确实，较小的 $`j-j_0`$ 项到 $`p_*`$ 至少有 $`2^{j-1}`$，较大的 $`2^i`$ 到 $`p_*`$ 至少有 $`2^{i-1}`$。所以 (7) 中最后一项的绝对和一致不超过

```math
 \left(\frac{12}{13}+\frac{224}{13\pi\cdot256}\right)\epsilon<0.95\epsilon.
```

每个 $`p`$ 的两项改动在圆上合成 $`e^{ip\theta}(H-2)`$，故在 $`E_\alpha`$ 上消失。上面的一致绝对和乘测试函数的绝对可和 Fourier 系数，允许交换求和；不需给一个任意分布乘不连续函数。加上基串也避开这两弧，故 $`[v]|_{E_\alpha}=0`$。

对充分大的 $`k`$，取 $`x_k=(N_k/M_k)v_k`$。只要 $`k\ge2^{j_0}`$ 且 $`|N_k/M_k-1|<\epsilon/100`$，因 $`|v_k|<2`$，便有

```math
 |x_k-\sigma_k|<0.97\epsilon .
```

在此前以及任何另外指定的有限处直接取 $`x_k=\sigma_k`$。改动有限个导数只需增减一个多项式，不改 $`J`$，故 (4) 证明了 (1) 的右边。即使省下这笔代价，所实现的符号仍完全等于原来的非周期串。

## 4. 最优下确界等于一个孤点问题

定义

```math
 C(\alpha)=
 \sup_{0\ne\psi\in C_c^\infty(E_\alpha)}
 \frac{|\widehat\psi(0)|}{\sum_{n\in\mathbb Z}|\widehat\psi(n)|},\qquad
 \alpha_\epsilon=\sup\{0<\alpha<\pi/2:2C(\alpha)\le\epsilon\}.
```

三角窗与矩形窗分别给 $`\alpha/\pi\le C(\alpha)\le2\alpha/\pi`$；后者因积分平均至多为双弧的长度占比乘一致范数。因此 $`\pi\epsilon/4\le\alpha_\epsilon\le\pi\epsilon/2<\pi/2`$。

**精确反演：**

```math
 \boxed{\qquad J_\epsilon/d=\frac{2}{1+\sin\alpha_\epsilon}.\qquad}        \tag{8}
```

这是下确界的值，未声称最优角度处一定存在最优序列。下界由 (3) 立即得到：若某列低于右边，稍增角度仍由 (3) 得 $`2C(\alpha)\le\epsilon`$，矛盾。

上界固定 $`\alpha<\alpha_\epsilon`$，取 $`\beta>\alpha`$ 仍有 $`2C(\beta)\le\epsilon`$。把支于 $`E_\beta`$ 的光滑函数嵌入 Fourier 系数空间 $`\ell^1(\mathbb Z)`$，把泛函 $`\psi\mapsto2\widehat\psi(0)`$ 以同范数延拓。由 Hahn–Banach 和 $`\ell^1`$ 的对偶描述，得到系数模不超过 $`\epsilon`$、在 $`E_\beta`$ 上恒为 2 的分布。通过反射、共轭、平移 $`\pi`$ 取平均，仍有这些性质，且分布实、偶、$`\pi`$ 周期。

将它与支于 $`(-(\beta-\alpha),\beta-\alpha)`$ 的非负偶光滑函数作圆周卷积，卷积核平均为 1、在某段内严格正。所得光滑函数在 $`E_\alpha`$ 上仍为 2。卷积核每个非零 Fourier 系数模严格小于 1，且趋零，所以这些频率有**共同的严格余量**。若零频恰好用尽 $`\epsilon`$，再于两弧闭包外放一个实偶、$`\pi`$ 周期、平均为 1 的非负光滑窗，往正确方向加极小倍数，把零频也压进严格范围。

将所得函数代替 (7) 中的 $`H`$。它的系数绝对可和，因此只需把 $`j_0`$ 取得足够大，就使除最近一项外的和一致小于余量的一半。理由是所有其他下标 $`k-p`$ 互不相同且绝对值至少 $`2^{j_0-1}`$。由 (5) 再取足够长的精确前缀，就得到容差内的序列，且代价不超过 $`D(\alpha)`$。令 $`\alpha\uparrow\alpha_\epsilon`$ 得 (8)。

**适用范围。** 同一结论适用于正负基串 $`++--`$ 上任意无穷多处翻号，只要相邻翻号的间距趋于无穷。下界选同一模 4 剩余类的翻号子列，若翻动方向相反把误差分布整体换号。上界采用本节的光滑滤波器，每个翻号按基串的原符号乘上相应修正；有限前缀仍可原样保留。若只翻有限多个，孤立右极限不存在，结论不再适用。

## 5. 一阶系数来自实直线上的短窗

实线 Fourier 变换约定 $`\widehat f(t)=\int_{\mathbb R} f(x)e^{-itx}\,dx`$。置

```math
 \Lambda=\sup_{0\ne f\in C_c^\infty(-1,1)}
             \frac{2\pi|\int f|}{\int_{\mathbb R}|\widehat f(t)|\,dt}.
```

有

```math
 \boxed{\quad J_\epsilon/d=2-\frac{\pi}{\Lambda}\epsilon+O(\epsilon^2),
 \qquad 1.02<\Lambda\le24/13.\quad}                                     \tag{9}
```

**从圆周到实线。** 计算 $`C(\alpha)`$ 时可把 $`\psi`$ 与其平移 $`\pi`$ 的版本平均，常数项不变而分母不增。于是只需在第一段写 $`\psi(\theta)=f(\theta/\alpha)`$，第二段重复。奇频消失，$`\widehat\psi(2n)=(\alpha/\pi)\widehat f(2n\alpha)`$。故

```math
 C(\alpha)=\sup_f\frac{|\int f|}{\sum_n|\widehat f(2n\alpha)|}.
```

这里一致的求积误差必不可少。取固定 $`\chi\in C_c^\infty(\mathbb R)`$ 在 $`[-1,1]`$ 恒为 1；由 $`\widehat f'=\widehat{(-ix\chi)f}`$ 及卷积，有 $`\|\widehat f'\|_1\le C\|\widehat f\|_1`$，常数只依赖 $`\chi`$。逐段积分给

```math
 \left|2\alpha\sum_n|\widehat f(2n\alpha)|-\|\widehat f\|_1\right|
 \le 2\alpha\|\widehat f'\|_1 .
```

所以 $`C(\alpha)=\alpha\Lambda/\pi+O(\alpha^2)`$。由 $`\alpha_\epsilon\asymp\epsilon`$，把上下误差各放宽一个固定倍数即可夹出 $`\alpha_\epsilon=\pi\epsilon/(2\Lambda)+O(\epsilon^2)`$，不需要预设上确界取到。代入 (8) 即得 (9)。

**给常数两边各一个严格可核的估计。** 上界直接用 §3.3 的窄窗 $`H`$；只要 $`\alpha\le\pi/4`$，其系数界即 $`2C(\alpha)\le (4\alpha/\pi)(12/13)`$。令 $`\alpha\downarrow0`$ 得 $`\Lambda\le24/13`$。

下界用抛物窗 $`f(x)=(1-x^2)_+`$。它在 $`H^1`$ 中可先略缩支集再光滑卷积，故能用支于 $`(-1,1)`$ 的光滑窗逼近。对任一这样的窗，Cauchy 与 Plancherel 给

```math
 \|\widehat f\|_1
 \le \left(\int\frac{dt}{a^2+t^2}\right)^{1/2}
     \left(\int(a^2+t^2)|\widehat f(t)|^2\,dt\right)^{1/2}
 \le 2\pi\sqrt{\|f\|_2\|f'\|_2}
```

其中最后选 $`a=\|f'\|_2/\|f\|_2`$。同一估计施于差说明 $`H^1`$ 逼近足以传递 Fourier 的 $`L^1`$ 范数。代入 $`\int f=4/3,\ \|f\|_2^2=16/15,\ \|f'\|_2^2=8/3`$ 得

```math
 \Lambda\ge\frac{4/3}{(128/45)^{1/4}}>1.02 .
```

## 6. 有限检查能复核哪些量

[核验程序](sparse_flips.py)通过有理数和 $`\pi`$ 的严格夹界检查 (1) 的百分之一例子、(6) 的余量、(9) 的常数，并在前若干个稀疏翻号附近检查最近一项之外的倒距离和。数值只检验这些有限不等式；双侧延拓和最优下确界依赖上述解析证明，不是从有限精度导数外推。

~~~powershell
python -I -B -OO -X utf8 sparse_flips.py
~~~

本次百分之一例的有理检查给 $`1.969069921<J_{0.01}/d<1.984414605`$。角度滤波从 $`2^{15}=32768`$ 起保留翻号，在 204 个整数位置核对了带无穷尾部上界的倒距离和。这个起点只用于角度滤波，不是换矩比值已进入误差带的数值保证；后者在 (5) 中以极限处理。
