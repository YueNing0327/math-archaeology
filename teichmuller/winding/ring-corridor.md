# 两面幂函数护栏：奇数环的正修正至多为 $`k^{-2/3}`$

沿用[等距环](ring.md)的记号。$`k=2m+1`$，定重词 $`\sigma_i=\pm1,\ \sum_i\sigma_i=1`$，$`R=D_A D_B/k^2`$，$`G_k=\max\log(16R)`$。

**定理。** 对奇数 $`k\ge5`$，存在与词和环长无关的常数 $`C`$，使
```math
 \boxed{\displaystyle G_k\le C k^{-2/3}.} \qquad (1)
```
这是全体定重词的单侧界。**不假定**二次原函数的全环振幅是 $`o(k)`$，不要求配对、反射对称或辅助能量稳定。常数没有数值化，未给出次阶等价式。通过[真圆域误差界](ring.md)，对 $`t\ge8k`$，相对 $`t-\frac12\log k+\log4`$ 的正向节省也至多为 $`O(k^{-2/3})`$。

更细地，§8 给出 $`\log(16R)\lesssim (1+\mathrm{osc}V)^{1/3}/k`$。这也能反过来检验一条好词的周期二次原函数 $`V`$ 至少需要多大起伏。

关键不是在整圈上控制二次原函数，而是选准一个原点。在 $`\mathrm{osc}u\le2a`$ 的情形（定义见 §1），把它抬成一张非负偶整数图，取**最后一个零点**。在其右侧，图像不能高于
```math
 C(1+n^{3/2}/\sqrt k),\qquad 0<n<c k. \qquad (2)
```
而且至少在 $`1\le n\le c'k^{1/3}`$ 上精确等于 2。左边只用非负性。比较原点附近相距三格的两峰，右边的远尾只需对 $`n^{-3}`$ 求和，就得到 (1)。

为什么是 $`3/2`$？若一面上护栏被顶穿，就在它下面再放一面略低的下护栏。用上、下两个接触点分别产生正、负纪录。两峰做差的核在中点只变一次号，因此能把左右两边分别换成下、上护栏。连续计算中，单边幂 $`x_+^p`$ 的一项系数在 $`p=3/2`$ 恰好为零。为得到端点而不丢任意小的幂，在主幂两侧各加一项，符号相反，分别支付远尾和格点误差。

## 1. 找出最后一个零点

记 $`\Delta_l^2 V_i=V_{i+l}+V_{i-l}-2V_i`$。对数核及其势为
```math
 g_0=\log\sin(\pi/k),\qquad g_j=\log(2\sin(\pi j/k))\ (0<j<k),\qquad u=g*\sigma .
```
令 $`a_0=\log(4/\pi),\ a=a_0+2\log2`$。由[振幅恒等式](ring-windows.md)，
```math
 \log(16R)=a-\tfrac12\mathrm{osc}u+
       \log\frac{\pi/k}{\sin(\pi/k)}.
```
最后一项为 $`O(k^{-2})`$，故以下只须处理 $`\mathrm{osc}u\le2a`$。将 $`u`$ 减去其均值。取周期解 $`\Delta_1^2 V=\sigma-1/k`$。由[密度稿 §2](ring-density.md)，
```math
 u_i=-\sum_{l=1}^m w_l\Delta_l^2V_i,\qquad
 w_l=2g_l-g_{l-1}-g_{l+1},\qquad
 \sum_{l=1}^m w_l=\log2,\qquad
 \sum_{l=1}^m l^2w_l\le 3m.
```
记 $`f_0=f_1=0,\ f_l=\log(l^2/(l^2-1))`$（$`l\ge2`$）。有 $`w_l\ge f_l`$，$`\sum_{l\le m}(w_l-f_l)\le1/m`$（从 1 起算），$`\sum_{l\ge2}f_l=\log2`$，奇数项和为 $`a_0`$。

在整数轴上取 $`\tau_n=(-1)^n,\ W_n=-\tau_n/4`$，把
```math
 E(n)=V_n-W_n+\frac{n^2}{2k}+\ell n+b
```
调成全为偶整数：选 $`\ell,b`$ 使前两项是偶数，因 $`\Delta_1^2E=\sigma-\tau`$ 为偶数，余项自动满足。$`E`$ 在两端趋于正无穷，减去最小值，再平移至最后一个最小点为 0。平移后仍用原记号，$`\tau`$ 允许整体换号，线性项和常数项相应调整。于是
```math
 E(0)=0,\qquad E(n)\ge0,\qquad E(n)\ge2\quad(n>0). \qquad (3)
```
由 $`\Delta_1^2 E(0)\le2`$ 得 $`E(1)=2,\ E(-1)=0,\ \tau_0=-1`$，又 $`\Delta_1^2E(-1)\le0`$ 给 $`E(-2)=0`$。

### 1.1. 两个不依赖全环振幅的界

有统一估计
```math
 |\Delta_l^2E(n)|\lesssim l\quad(1\le l\le k),\qquad
 \sum_{1\le |t|\le k}\frac{E(t)}{t^2}\lesssim1 . \qquad (4)
```
本文 $`\lesssim`$ 的常数均为绝对常数，除非特别注明固定了某个参数。

第一式：用[逆核公式](ring-limit.md) $`\sigma-1/k=-\beta_k*u`$，其中 $`\beta_k`$ 偶、和为零、$`|\beta_{k,j}|\lesssim(1+j^2)^{-1}`$。下标按整数轴求和，$`u`$ 周期延拓。取帐篷核 $`A_l(n)=(l-|n|)_+`$，则 $`\Delta_l^2 V=-A_l*\beta_k*u`$。有
```math
 \|A_l*\beta_k\|_1
 \le\sum_{j\ge1}|\beta_{k,j}|\ \|\Delta_j^2 A_l\|_1
 \lesssim \sum_{j\ge1}\frac{\min(j^2,l^2)}{j^2}\lesssim l .
```
因为一步二阶差分的绝对和为 4，$`j`$ 步差分是 $`j^2`$ 个平移和；另一界用 $`\|A_l\|_1=l^2`$。加上交替项和 $`l^2/k`$ 即得。特别地，由 (3)，$`E(\pm l)\lesssim l`$。

第二式：$`-\sum_{l\le m}w_l\Delta_l^2 E(0)`$ 有界，因 $`u_0`$ 有界、交替项有界、二次项贡献 $`O(1)`$。而所有 $`\Delta_l^2 E(0)=E(l)+E(-l)`$ 都非负，且 $`w_l\ge l^{-2}`$ 对 $`l\ge2`$ 成立。剩下 $`l=1`$ 和 $`m\lt l\le k`$ 用 $`E(\pm l)\lesssim l`$。

### 1.2. 选一个宏观外边界

任给充分小的固定 $`\varepsilon\gt0`$，对充分大的 $`k`$，有整数
```math
 c(\varepsilon)k\le N\le k/16,\qquad
 E(t)\le \tfrac14\varepsilon^3 t\quad(\varepsilon^4 N\le t\le N). \qquad (5)
```
事实上，若一个整数 $`t`$ 有 $`E(t)\gt\delta t`$，则 (4) 给出 $`E(t-j)+E(t+j)\ge\delta t`$ 对 $`1\le j\le c\delta t`$ 成立。只要 $`t`$ 足够大，这就在 $`[t/2,2t]`$ 内花掉至少常数乘 $`\delta^2`$ 的加权和。令 $`\delta=\varepsilon^3/4`$，从 $`\lfloor k/16\rfloor`$ 开始，按固定比例 $`\varepsilon^4/8`$ 缩小、向下取整。各候选的 $`[\varepsilon^4 N/2,2N]`$ 不交；由 (4) 只须有限多次就有一段合格，次数只依赖 $`\varepsilon`$。

## 2. 双峰的核为何允许两面护栏

在接下来的论证中取正向纪录 $`r`$ 和负向纪录 $`y`$，$`0\le y\lt r`$，记
```math
 x=r+1,\qquad z=y-1,\qquad D=r-y.
```
要求 $`\tau_r=1,\ \tau_y=-1`$，故 $`\tau_x=-1,\ \tau_z=1`$。当 $`x\le N/4`$ 时，有
```math
 \begin{aligned}
 u_x-u_z
  &=2a_0+2\log2\,(E(x)-E(z))+
      \sum_{|t|\le N}K(t)E(t)+O((D+2)/N),\\
 K(t)&=f_{|t-z|}-f_{|t-x|}.
 \end{aligned} \qquad (6)
```
二次项的二阶差分只依赖步长，做差时完全消失；交替项给 $`2a_0+O(1/k)`$。以下说明剩余核误差，不能把两条远尾各自粗估。

* 距离 $`l\ge2`$ 时，$`w_l-f_l`$ 是 $`J(s)=\log(\sin(\pi s)/(\pi s))`$ 在 $`s=l/k`$ 处步长 $`1/k`$ 的负二阶差分。$`J`$ 在 $`[0,3/4]`$ 光滑，故误差的大小为 $`O(k^{-2})`$，相邻差为 $`O(k^{-3})`$。步长 1 的权另有 $`w_1=O(k^{-2})`$。因此 $`|t|\le N`$ 内两个误差相减后，除中心和它们的直接邻居外，系数为 $`O((D+2)/k^3)`$；例外六项只用 $`O(k^{-2})`$。由 $`E(t)\lesssim k`$，总误差 $`O((D+2)/k)`$。
* 外面 $`|t|\gt N`$，若两臂都有此项，系数差为 $`O((D+2)/|t|^3)`$，因为 $`|f_{l+1}-f_l|\lesssim l^{-3}`$，且两距离均与 $`|t|`$ 同阶。用 (4) 得 $`O((D+2)/N)`$。截在 $`m`$ 处的单臂余项只有 $`O(D+2)`$ 个，权重 $`O(k^{-2})`$，也够用。

除 $`x,z`$ 及其直接邻居，$`K(t)`$ 在中点 $`(r+y)/2`$ 以左非负，以右非正。**所以为给势差作下界，左侧只需要 $`E`$ 的下护栏，右侧只需要上护栏。** 这六个例外稍后单独处理。还有：若在 (6) 中引入某个有界的理想台阶作比较，可把该台阶的核和延至整个整数轴，代价是其上界乘 $`O((D+2)/N^2)`$。

## 3. 三个幂次给出触顶障碍

固定
```math
 \gamma=1/128,\qquad p_0=3/2,\quad p_\pm=3/2\pm\gamma,\qquad
 \lambda=\varepsilon/\sqrt N,\qquad T=\lambda^{-2/3}.
```
令 $`t_+=\max(t,0)`$，并令
```math
 P(t)=\lambda\left(t_+^{p_0}
       -\tfrac14 N^{-\gamma}t_+^{p_+}
       +T^\gamma t_+^{p_-}\right). \qquad (7)
```
在 $`[0,N]`$ 上 $`P`$ 严格递增且凸。$`P'(N)=O(\varepsilon)`$（取 $`N`$ 足够大使 $`T\le N`$）。$`P(t)\asymp\lambda t^{3/2}`$ 对 $`T\le t\le N`$ 成立，在 $`[0,T]`$ 上 $`P=O(1)`$。由 (5) 可知 $`E\lt P`$ 于 $`[\varepsilon^4 N,N]`$。

**主张。** 可以固定一个充分小的 $`\varepsilon`$，使所有充分大的环、按 (5) 所选的 $`N`$ 均有
```math
 b:=\max_{0\le t\le N,\ t\in\mathbb Z}(E(t)-P(t))=O(1). \qquad (8)
```
若否，可取 $`\varepsilon\to0`$，$`k,N`$ 任意充分大，$`b\to\infty`$ 的反例列。下面直至 §5 都沿此列估计。取最大点 $`r`$，记
```math
 h=E(r)=b+P(r),\qquad
 A=\lambda r^{3/2},\qquad
 \rho=\min\{1,(r/N)^\gamma+(T/r)^\gamma\}.
```
则 $`h\to\infty,\ r\to\infty,\ r/N\le\varepsilon^4`$，其中 $`r\to\infty`$ 来自 (4)。有
```math
 \rho\gtrsim h^{-2\gamma/3}. \qquad (9)
```
因为 $`(T/r)^\gamma=A^{-2\gamma/3}`$，且 $`A\lesssim h`$。

取一个稍后固定的常数 $`0\lt\xi\lt1/2`$，$`\mu=1-\xi\rho`$。在 $`[0,r]`$ 取 $`E(t)-\mu P(t)`$ 的**最后一个**最小点 $`y`$，记 $`e=E(y)`$。于是
```math
 y<r,\qquad 0\le e\le\mu P(y),\qquad
 h-e\ge b+\xi\rho P(r)\ge \xi\rho h .
```
在两个接触点有
```math
 \begin{array}{rll}
 E(t)\le h+P(t)-P(r) & (0\le t\le N),\\
 E(t)\ge e+\mu(P(t)-P(y)) & (-N\le t\le r).
 \end{array} \qquad (10)
```
后者在负半轴只用了 (3)。

### 3.1. 确实有两道台阶

上峰的左邻严格较低，右邻增加不到 2；下谷的右邻严格较高，左邻减少不到 2（$`y=0`$ 时直接用 (3)）。偶整数性和 $`|\Delta_1^2E|\le2`$ 迫使
```math
 E(r-1)=h-2,\quad E(r+1)=h,\quad \tau_r=1;
 \qquad E(y-1)=e,\quad E(y+1)=e+2,\quad \tau_y=-1 .
```
所以 (6) 的 $`E(x),E(z)`$ 分别是 $`h,e`$。另有 $`E(x+1)=h,\ E(z-1)=e`$：由上下护栏给一侧界，另一侧由 $`\tau_x=-1,\tau_z=1`$ 和一步差分给出。由从 $`y`$ 开始的斜率是 2 且一步差分最多改变 2，
```math
 D(D+1)\ge h-e,\qquad D\gtrsim_\xi h^{(1-2\gamma/3)/2}.
```
取 $`\eta=h^{-1/20},\ M=\lfloor\eta D\rfloor`$。有 $`M\to\infty`$，且 (6) 的远尾误差是 $`o(\rho h/D)`$，因为
```math
 \frac{D^2}{Nh}\lesssim
 \frac1\varepsilon\sqrt{r/N}
 =o((r/N)^\gamma)\le o(\rho).
```

### 3.2. 短臂必须保留偶整数；两次共振损失都很小

在 $`2\le l\le M`$，我们要证
```math
 \begin{aligned}
 \sum_{l=2}^M f_l(2h-E(x+l)-E(x-l))&\ge 2\log2-o(\rho h/D),\\
 \sum_{l=2}^M f_l(E(z+l)+E(z-l)-2e)&\ge 2\log2-o(\rho h/D).
 \end{aligned} \qquad (11)
```
这里第二式的方向与第一式相反。先注意 $`1/M=o(\rho h/D)`$，故截去理想台阶的尾部无碍。置 $`s=P'(r)\gt0`$，则
```math
 s\lesssim P(r)/r\lesssim h/D,\qquad s=o(\rho).
```
后一项在 $`r\le T`$ 时由 $`s=O(\varepsilon)`$ 即得，在 $`r\ge T`$ 时用 $`s\lesssim\varepsilon\sqrt{r/N}`$。在 $`[r/2,2r]`$ 上，$`|P''|\lesssim s/r`$。

下谷一侧，由凸性，$`E(z\pm l)-e`$ 至少为 $`s'( \pm l-1)`$ 向上取到的偶整数，其中 $`s'=\mu P'(y)\le s`$。若 $`s'=0`$，则 $`y=0`$，由 (3) 两项之和至少为 2。否则和至少为 2，除非 $`|s'l-2n|\le s'`$，此时也至少为 0。这里 $`n\ge1`$；每个 $`n`$ 至多三个整数 $`l`$，且 $`l\gtrsim n/s'`$。即使算入所有端点碰撞，损失也只有 $`O((s')^2)=o(\rho h/D)`$。

上峰一侧，用[分别取偶数的方法](ring-next-rate.md)，$`E(x\pm l)-h`$ 至多为
```math
 s(\pm l+1)+C s(l+1)^2/r
```
向下取到的偶整数。若 $`sr`$ 保持有界，则 $`s(M+1)\to0`$，由 (10) 的严格单调性和偶整数性，左臂至少低 2、右臂不升。否则取子列使 $`sr\to\infty`$。令 $`B=(sr)^{1/8}`$，先看 $`l\le\min(M,B/s)`$。在这里
```math
 d_l=s+C s(l+1)^2/r\le s+C'(sr)^{-3/4}=o(1),\qquad d_l<sl
```
（第二式由 $`l\ge2,\ M/r\to0`$）。两次下取整之和至多 $`-2`$，除非 $`|sl-2n|\le d_l`$，此时仍至多 0。坏距离每个 $`n\ge1`$ 至多 $`O(1+(sr)^{-3/4}/s)`$ 个，且 $`l\gtrsim n/s`$，故损失为 $`O(s^2+s(sr)^{-3/4})`$。剩下 $`B/s\lt l\le M`$ 直接去掉下取整，损失至多
```math
 O\left(\sum_{l>B/s} f_l + \sum_{l\le M} f_l\,s(l+1)^2/r\right)
 =O(s/B+s\eta).
```
这些误差都是 $`o(\rho h/D)`$。确实，$`sr\to\infty`$ 时 $`sr\asymp A\to\infty`$，而 $`\rho\ge\min(1,A^{-2\gamma/3})`$；再用 (9) 和 $`s\lesssim h/D`$。这证明了 (11)。前述两种子列已足够，因为任何反例都可再抽至其中一种。

### 3.3. 两个短窗不要各自重复计费

把 (6) 中除 $`2a_0`$ 外的主和写成
```math
 \sum_{t\in\mathbb Z}
   \left[f_{|t-x|}(h-E_N(t))+f_{|t-z|}(E_N(t)-e)\right],\qquad
 E_N=E\,\mathbf1_{[-N,N]} .
```
在 $`|t-x|\le M`$ 的窗里，第一项由 (11) 给出，第二项每个至多损失 $`O(h/D^2)`$，因为 $`E\ge0`$。在 $`|t-z|\le M`$ 的窗里，若 $`t\lt0`$，$`E(t)`$ 未必是 $`O(h)`$，故不能照抄。先在这个窗内把 $`E(t)`$ 换成 (10) 的下界向上取到的偶整数，但 $`z,z\pm1`$ 保持原值。这样只会降低总和，因为其余位置的 $`K(t)`$ 非负；新值为 $`O(h)`$，且 (11) 第二式的证明仍适用。若 $`y=0`$，还须在 $`t\gt0`$ 处保留 (3) 的下界 2。于是两个短窗合计至少
```math
 4\log2-o(\rho h/D),
```
因为 $`Mh/D^2=O(\eta h/D)=o(\rho h/D)`$。

## 4. 余下两臂：一个实变量积分

记
```math
 q=y/r,\qquad d=1-q=D/r,\qquad v=(t-y)/D,\qquad
 \mathcal P(s)=P(rs)/h .
```
$`\mathcal P`$ 是三个单边幂的线性组合，系数一致有界。把 (10) 中的下壁放在中点左边、上壁放在右边，按 $`h`$ 归一化得
```math
 F(v)=
 \begin{cases}
 e/h+\mu(\mathcal P(q+dv)-\mathcal P(q)),&v<1/2,\\
 1+\mathcal P(q+dv)-\mathcal P(1),&v\ge1/2.
 \end{cases}
```
由 $`K`$ 的符号，§3.3 所剩各项之和至少为
```math
 \frac hD\,[J-o(\rho)],\qquad
 J=\mathrm{pv}\int_{\mathbb R}
 \left(\frac{1-F(v)}{(1-v)^2}+\frac{F(v)-e/h}{v^2}\right)\,dv. \qquad (12)
```
主值分别在 0、1 对称截取。

**离散到连续的误差。** 这里不能仅以逐点极限代替 $`o(\rho)`$。给出细节：

* 在短窗外且 $`|t|\le N`$，可以用 $`hF(v)`$ 代替 $`E_N(t)`$ 求下界。再把同一公式延伸到 $`|t|\gt N`$ 作比较，此时不主张它仍是护栏。因 $`|F(v)|\lesssim1+|v|^{p_+}`$，尾部系数差 $`O(D/|t|^3)`$，此延伸的代价除以 $`h/D`$ 至多为 $`O((D/N)^{2-p_+})=o(\rho)`$。最后一步用 $`D\le r,\ r/N\to0`$ 和 $`2-p_+\gt\gamma`$。
* 在 $`v`$ 坐标中网格为 $`1/D`$，两个实际中心是 $`1+1/D`$ 和 $`-1/D`$。短窗外把 $`D^2 f_{|t-x|}`$ 换成 $`(v-1)^{-2}`$，逐点误差 $`O(D^{-1}|v-1|^{-3})`$，另一个中心同理。这由 $`f_j=j^{-2}+O(j^{-4})`$ 和移标一格得到。乘上 $`1+|v|^{p_+}`$ 对网格求平均，误差 $`O(1/(D\eta^2))`$；无穷远可积，因为 $`p_+\lt2`$。所截短窗与标准的 $`|v|,|v-1|\le\eta`$ 两个缺口的差只有常数个网格，也在此界内。
* 标准缺口外的被积函数分段光滑，总变差 $`O(\eta^{-2})`$。在有界区间直接对两项求导而用 $`F,F'`$ 分段有界；无穷远处 $`|F'|\lesssim |v|^{p_+-1}`$，逐项求导后是 $`O(|v|^{p_+-3})`$。故黎曼和误差也是 $`O(1/(D\eta^2))`$。在 0、1 附近 $`F(0)=e/h,\ F(1)=1`$，各有一致 $`C^{1,p_--1}`$ 界。消去奇的一次项，两个缺口的主值贡献为 $`O(\eta^{p_--1})`$。由 (9)、§3.1 的 $`D`$ 下界和 $`\eta=h^{-1/20}`$，这些误差均为 $`o(\rho)`$。

### 4.1. 单边幂的主值

对 $`1\lt p\lt2`$ 定义
```math
 B_p=p\int_0^1\frac{t^{p-2}-t^{1-p}}{1-t}\,dt.
```
对 $`F(v)=(q+dv)_+^p`$，把 (12) 分子中的常数 1、$`e/h`$ 也分别换成 $`F(1),F(0)`$，则该积分为
```math
 d B_p(1-q^{p-1}). \qquad (13)
```
证明：先在实轴上比较幂函数在 1 与 0 的积分，得
```math
 \mathrm{pv}\int_{\mathbb R}
 \left(\frac{1-t_+^p}{(1-t)^2}+\frac{t_+^p}{t^2}\right)\,dt=B_p .
```
负半轴给 1；正半轴被积函数是
```math
 \frac{d}{dt}\left(\frac{1-t^p}{1-t}-t^{p-1}\right)
       +p\,\frac{t^{p-2}}{1-t}.
```
导数项给 $`-1`$，余下在 $`t\gt1`$ 用 $`t\mapsto1/t`$。比较 $`q`$ 与 0 只须缩放，得到 $`q^{p-1}B_p`$。两式相减并令 $`t=q+dv`$ 即得 (13)。全程使用收敛的差，不把两个发散的远尾分别赋值。

注意 $`B_{p_0}=0,\ B_{p_-}\gt0,\ B_{p_+}\lt0`$。这是 (7) 需要正负两项的原因。

### 4.2. 将两面护栏拆成公共幂、台阶和小改动

把 $`J`$ 写成一个线性泛函：积分分子常数总取所用函数在 1、0 的值。先放入公共函数 $`\mathcal P(q+dv)`$，其贡献由 (13) 为
```math
 J_0=\frac Ah\, d\left[
    (T/r)^\gamma B_{p_-}(1-q^{p_--1})
    -\tfrac14 (r/N)^\gamma B_{p_+}(1-q^{p_+-1})\right]
 \ \ge\ c\,\frac Ah\,\rho d^2 . \qquad (14)
```
再在两侧分别加常数 $`1-\mathcal P(1)=b/h`$（右）和 $`e/h-\mathcal P(q)`$（左）。这样的台阶贡献为右减左的 4 倍，因为两臂跨过中点的逆平方积分各为 2。还须在左侧加 $`-\xi\rho(\mathcal P(q+dv)-\mathcal P(q))`$。故
```math
 \begin{aligned}
 J&=J_0+4(b/h+\mathcal P(q)-e/h)-\xi\rho\,L,\\
 L&=\mathrm{pv}\int_{-\infty}^{1/2}
  (\mathcal P(q+dv)-\mathcal P(q))
  \left(\frac1{v^2}-\frac1{(1-v)^2}\right)\,dv .
 \end{aligned} \qquad (15)
```
有 $`|L|\lesssim d`$。确实，$`|v|\lt1/4`$ 时分离一次项，余项 $`O(d^{p_-}|v|^{p_-})`$ 可积地抵消二阶奇性；其余位置用 $`O(d|v|)`$ 和远端的 $`O(|v|^{-3})`$ 差核。

## 5. 排除触顶

从 (15) 与 $`e\le(1-\xi\rho)P(y)`$ 得
```math
 J\ge J_0+4b/h+\xi\rho(4\mathcal P(q)-L).
```
选定充分小的固定 $`\xi`$ 后，右端一致不小于 $`c_\xi\rho`$：

* 若 $`b\ge h/2`$，由 $`L`$ 有界即得。
* 否则 $`P(r)\gt h/2\to\infty`$，故 $`r/T\to\infty,\ A/h\gtrsim1`$。若 $`d`$ 很小，由 $`\mathcal P(1)\gt1/2`$、$`\mathcal P'`$ 在 $`[0,1]`$ 一致有界及 $`|L|\lesssim d`$，括号有固定正下界。其余 $`d`$ 有正下界，由 (14) 的 $`J_0`$ 吸收 $`\xi\rho |L|`$。先定 $`d`$ 的分界再定 $`\xi`$，没有随环长移动常数。

合并 (6)、(11)、(12) 及 $`2a_0+4\log2=2a`$，即得
```math
 u_x-u_z\ge2a+\frac hD(c_\xi\rho-o(\rho))>2a ,
```
与振幅假设矛盾。故 (8) 成立。固定这样的 $`\varepsilon`$ 后，$`N\asymp k,\ T\asymp k^{1/3}`$，由 (7) 即得 (2)，且该界一直适用至所选的 $`N`$。

## 6. 有界高度还不够：排除第二道台阶

由 (2)，整个 $`[0,T]`$ 上 $`E`$ 一致有界。我们证明存在固定 $`c\gt0`$ 使
```math
 E(t)=2\qquad(1\le t\le cT). \qquad (16)
```
若否，沿某列环在 $`o(T)`$ 以内已有 $`E\ge4`$。把 $`[1,T]`$ 内的严格新高逐一列出，个数一致有界，因为 $`E`$ 有界且为偶数。取子列后可使个数固定、每个位置除以 $`T`$ 都收敛。取最后一个位置比趋于零的纪录 $`r`$，则
```math
 h=E(r)\ge4,\quad r=o(T),\quad
 E(t)\le h-2\ (1\le t<r),\qquad E(t)\le h\ (r\le t\le J)
```
可取某个 $`J\asymp T`$。由一步差分，如 §3.1，$`E(r+1)=E(r+2)=h,\ \tau_r=1`$。此时在 (6) 取 $`y=0,\ z=-1,\ x=r+1`$。

与有界序列
```math
 S(t)=2\mathbf1_{t\ge1}+2\mathbf1_{t\ge r}
      +(h-4)\mathbf1_{t>r/2}
```
比较。左半边 $`E\ge S`$，右半边到 $`J`$ 为止 $`E\le S`$，中点相等距离的项权为零。六个例外位置 $`z,z\pm1,x,x\pm1`$ 的值均与 $`S`$ 相同。故可以用 $`S`$ 代替 $`E`$ 作势差下界，除 $`t\gt J`$ 还要支付至多
```math
 C(r+2)\sum_{J<t\le N}\frac{1+t^{3/2}/\sqrt k}{t^3}
 =O((r+2)/T^2)
```
的代价，这里用 (2) 和 $`J\asymp T`$。外截断及 (6) 的误差也在此界内。

对有界列 $`X`$ 记 $`\mathscr D X=-\sum_{l\ge2}f_l\Delta_l^2 X`$。$`S`$ 最后一项在 $`x,z`$ 的 $`\mathscr D`$ 值之差非负，因为是非降台阶且两点分处两侧。前两个台阶则精确给出
```math
 (\mathscr D S)_x-(\mathscr D S)_z\ge
 4\log2+4\sum_{l\ge r+1} f_l=4\log2+4\log(1+1/r).
```
右峰看第二道台阶、左峰看第一道台阶，各有 $`2\log2`$；看另一道台阶则从 $`l=r+1`$ 才跨过。于是
```math
 u_x-u_z\ge2a+4\log(1+1/r)-O((r+2)/T^2)>2a ,
```
矛盾。此处即使 $`r`$ 有界也成立。由此得到 (16)。

## 7. 第一对峰已足够

最后取 $`r=1,\ y=0`$，比较 $`x=2,\ z=-1`$。仍有 $`\tau_1=1,\ E(2)=2`$。这次只取一个理想台阶 $`S(t)=2\mathbf1_{t\ge1}`$。由 (3)、(16)，左侧偏差有利，右侧一直到 $`cT`$ 没有偏差。与 §6 相同的尾估计给出
```math
 u_2-u_{-1}\ge 2a_0+4\log2-O(T^{-2})=2a-O(k^{-2/3}).
```
代回振幅公式即为 (1)。

整个证明只在一个选中的零点右侧控制了 $`E`$。它**没有**假定全局冠军的周期二次原函数有界，也不要求另一侧同样长的平坦段。它给所有振幅不超过 $`2a`$ 的词一段强制的单侧交替背景；近邻权 $`f_1=0`$ 使这个背景紧贴的两点刚好是所需的极值证人。

## 8. 反过来，想达到这个量级，全环起伏必须多大？

令 $`C_V=1+\mathrm{osc}V`$，其中 $`V`$ 是未抬升的周期解。可以进一步证明
```math
 \boxed{\displaystyle \log(16R)\ \lesssim\ \frac{C_V^{1/3}}{k}.} \qquad (17)
```
这把[双峰稿](ring-next-pair.md)中右端的线性依赖改为立方根。在 $`\mathrm{osc}u\le2a`$ 的情形，由 (4) 的证明，$`|\Delta_l^2 V_i|\lesssim l`$。在最大点取步长使一臂到最小点，即知 $`C_V=O(k)`$。另一情形已有 $`\log(16R)\le O(k^{-2})`$，所以 (17) 的表述比 (1) 更强。

特别地，**任何**达到 $`\log(16R)\ge c k^{-2/3}/L`$ 的词，必有 $`C_V\gtrsim_c k/L^3`$。结合[前沿刚性的下界](ring-rigid-front.md)，可取 $`L=1`$。故所有充分大奇数环的离散冠军均满足
```math
 \boxed{\displaystyle \mathrm{osc}V\asymp k.}
```
对 $`t\ge8k`$ 的真圆域冠军也一样，因为[等距环 §4](ring.md)的分数损失至多 $`1/(100k^2)`$。

### 8.1. 小起伏时重新选择外边界

反设有 $`k\log(16R)/C_V^{1/3}\to+\infty`$ 的反例列。由 (1) 知 $`C_V/k\to0`$，仍可假定振幅不超过 $`2a`$。这次**不使用 (5)**，而取
```math
 N=\lfloor\sqrt{k C_V}\rfloor,\qquad C_V/N\longrightarrow0.
```
仍在最后一个零点写 $`E(t)=X(t)+Q(t)`$，其中 $`X=V-W`$ 可调成 $`X(0)=0`$，$`\|X\|_\infty\le C_V`$，$`Q(t)=t^2/(2k)+\ell t`$。由 $`E(\pm N)\ge0`$ 有 $`|\ell|\lesssim C_V/N`$。所以
```math
 \sup_{|t|\le N}(|E(t)|+|Q(t)|)\lesssim C_V,\qquad
 \sup_{|t|\le N}|Q'(t)|\lesssim C_V/N .
```

式 (6) 仍成立，可以把余项替换为
```math
 O((D+2)C_V/N^2). \qquad (18)
```
先用 $`X`$ 而不是 $`E`$ 推 (6)：内段换核的误差及最外端失配项合计 $`O((D+2)C_V/k^2)`$，外段差核的绝对和为 $`O((D+2)/N^2)`$。交替项误差 $`O(1/k)`$ 也包含于 (18)。再只在 (6) 的主和内加回 $`Q`$。把中心系数按 $`2\sum_{l\ge2}f_l`$ 展开，$`l\le N/2`$ 的二阶差分完全抵消。余下中心项至多为 $`O(|Q(x)-Q(z)|/N)`$；两臂按位置移标，失配项有 $`O(D+2)`$ 个，各为 $`O(C_V/N^2)`$，重叠项权差为 $`O((D+2)/N^3)`$，也够用。若不先剥去抛物线，直接用 $`|E(t)|`$ 估计远尾，就会丢掉这一步的精度。

### 8.2. 同一护栏的缩放

保留 (7) 的形式，把参数换成
```math
 \lambda=B C_V/N^{3/2},\qquad T=\lambda^{-2/3}=N/(B C_V)^{2/3}.
```
沿假想反例列，存在**固定** $`B\ge1`$ 使 (8) 成立。否则可再取子列使 $`B\to\infty,\ B C_V/N\to0,\ b\to\infty`$（对每个固定 $`B`$，截距在任意尾部都无界）。重做 §§3–5，只需核对以下输入：

* $`T\le N`$，$`P'(N)=O(B C_V/N)=o(1)`$。由 $`P(r)\le h\lesssim C_V`$ 得 $`r/N=O(B^{-2/3})\to0`$。此时 $`s=o(\rho)`$ 仍成立：当 $`r\ge T`$ 时 $`s\lesssim (B C_V/N)\sqrt{r/N}`$，而 $`r\lt T`$ 时 $`\rho=1`$。
* (18) 除以 $`h/D`$ 后，至多为
  ```math
   O\left(\frac{C_V D^2}{N^2 h}\right)
   =O\left(\frac1B\sqrt{r/N}\right)=o(\rho),
  ```
  因 $`h\gtrsim\lambda r^{3/2}`$。延伸比较函数至 $`|t|\gt N`$ 的误差仍只用 $`r/N\to0`$。
* 其余估计只涉及幂次、接触高度、相对距离和 $`T=\lambda^{-2/3}`$。特别是 (9) 与 $`D`$ 的下界不变，(14) 的两项仍同号。

所以仍会推出 $`u_x-u_z\gt2a`$，排除了无界截距。固定所得 $`B`$ 后，$`T\to\infty`$，$`E(t)\lesssim 1+(t/T)^{3/2}`$ 于 $`0\le t\le N`$。在 §§6–7 中，$`J`$ 可取不超过 $`T`$；右侧截尾仍为 $`O((r+2)/T^2)`$，因为
```math
 \sum_{J<t\le N}\frac{1+(t/T)^{3/2}}{t^3}=O(T^{-2})
 \quad (J\asymp T),\qquad
 \frac{C_V}{N^2}\le\frac1{T^2}.
```
得到 $`\log(16R)\lesssim T^{-2}\asymp_B C_V^{1/3}/k`$，与所取反例列矛盾。故 (17) 对所有词成立。

## 9. 另一侧后来怎样补齐

**以下是原猜想，现已在[前沿刚性稿](ring-rigid-front.md)中证明，不用于本稿上界。** 对[倾斜能量](ring-tilt.md)的固定负偏置稳定词，把前沿右侧的连续密度 $`F_*`$ 按质量 2 划成小段，取各段质量中点 $`z_i`$，将实际正向对的中心按序记作 $`c_i'`$。若能证明在前沿附近有 $`|c_i'-z_i|=O(k^{1/3})`$，就有望把正修正下界中的 $`(\log k)^{1/3}`$ 损失消掉。

可尝试用删去自身后的单步移动条件比较位置，而不是比较累计势。前沿的自然网格是 $`x_i=(i-1/2)^{2/3}`$。猜想的比较权取 $`\phi(x)=(X+x)^{-1/4}`$，在最大归一偏差 $`A=\max_i |c_i'-z_i|/k^{1/3}`$ 假定很大时用 $`X=A^{3/2}`$。一个有利的信号是：把 $`\phi`$ 写成 $`(a+x)^{-1}`$ 对 $`(a-X)^{-1/4}\,da`$ 在 $`a\gt X`$ 上的正叠加（差常数因子），线性化的差核就出现
```math
 \mathrm{pv}\int_0^\infty\sqrt y
 \left(\frac1{y-x}-\frac1{y+a}\right)dy=\pi\sqrt a\qquad(x,a>0),
```
可用 $`y=t^2`$ 直接积分。还须把此连续符号转为离散稳定性估计，统一处理非线性位移、远端和粒子数不匹配。

## 10. 复算

[复核脚本](verify_ring_corridor.py)只用标准库，在本目录运行：

~~~text
python -B verify_ring_corridor.py
~~~

脚本检查偶整数抬升及最后零点、两种纪录的符号、核的单次变号、台阶的精确乘积和各误差的幂次关系。有限实验不替代触顶反证和连续主值计算。
