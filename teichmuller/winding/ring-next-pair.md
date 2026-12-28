# 稀疏异常不够用：从单峰的平方根误差到相邻双峰的一阶误差

沿用[奇环](ring.md)的记号：$`k=2m+1`$，$`\sigma_i=1-2n_i=\pm1`$，$`\sum_i\sigma_i=1`$，$`R=D_AD_B/k^2`$。写
```math
 \Delta_l^2 V_i=V_{i+l}+V_{i-l}-2V_i,\qquad
 \Delta^2 V=\Delta_1^2 V=\sigma-1/k,\qquad C=1+\mathrm{osc}V .
```
取周期解，加常数无关紧要。[锐界](ring-sharp.md)说明最佳 $`R`$ 趋于 $`1/16`$。下文关心从上面超过它的部分。

**定理（有限尺度、单侧）。** 有绝对常数 $`K`$，所有定重奇环都满足
```math
 \boxed{\displaystyle \log(16R)\le K\,\frac{C}{k}.} \qquad (1)
```
有内容的情形是 $`C=o(k)`$。特别地，若二次原函数振幅一致有界，**超过极限的好处至多在 $`1/k`$ 量级**，而不是分别估计两个峰时得到的 $`1/\sqrt k`$。这不是绝对值估计：某个词从下方逼近 $`1/16`$ 完全可能慢得多。也没有假定全局冠军的 $`C`$ 有界。

还有一个形状结论。若 $`R\ge1/16`$ 且 $`C=o(k)`$，环中必有一个长至少常数乘 $`\sqrt{k/C}`$ 的窗口，原本是纯交替，只在中心交换了一对相邻符号。真正起作用的是同一次交换产生的两个相距三格的势峰。远处的场对单个峰可以有较大的影响，在这两个点相减时却抵消了大部分。

证明使用反证法中的小量，未优化或计算 $`K`$。所有 $`O(\cdot)`$ 界的隐含常数与词无关。

## 1. 无限直线上的局部引理

令
```math
 f_l=\log\frac{l^2}{l^2-1}\ (l\ge2),\quad
 (Dx)_i=\sum_{l\ge2}f_l(2x_i-x_{i-l}-x_{i+l}),\quad
 a_0=\log(4/\pi),\quad a=\log(16/\pi).
```
用到 $`l^{-2}\le f_l\le 1/(l^2-1)`$，$`\sum_{l\ge2} f_l=\log2`$，$`a=a_0+2\log2`$。对交替符号 $`\tau_i=\pm(-1)^i`$，$`W_i=-\tau_i/4`$，有 $`\Delta^2 W=\tau`$，$`DW=-a_0\tau`$。见[无限词计算](ring-limit.md)。

**引理。** 不存在以下一列数据：$`n\to\infty`$，$`d`$ 为整数轴上有限支撑的非负偶整数列，$`d_0\ge2`$，总质量 $`B=\sum_i d_i=o(n)`$，而在 $`[-n,n]`$ 内
```math
 \Delta^2 d_i=\tau_i-\sigma_i,\quad \sigma_i\in\{\pm1\},\qquad
 a_0\tau_i+(Dd)_i\le a+O(1/n). \qquad (2)
```
该引理只需要这一侧的势上界。下文所有极限都沿假想的反例列。

### 1.1. 找到有空间的峰

取 $`q_0`$ 最大化 $`d_i(n-|i|)`$，$`|i|\le n`$。写 $`h=d_{q_0}, L=n-|q_0|`$。则
```math
 hL\ge 2n,\qquad B=o(hL),\qquad L\to\infty,\qquad
 d_i\le 2h\quad (|i-q_0|\le L/2).
```
在 $`|c-q_0|\le L/128`$ 中选整数 $`c`$，使得以 $`c`$ 为中心的每个整数区间上，$`d`$ 的平均都为 $`o(h)`$，且这个小量对半径一致。理由是：平均大于 $`\lambda`$ 的那些中心至多有 $`3B/\lambda`$ 个。取每个坏中心的一个见证区间，按长度从大到小保留互不相交者，三倍放大后即覆盖所有坏中心。取 $`\lambda=h\sqrt{B/(hL)}`$ 即可。

令 $`\kappa=10h/L`$，在 $`|i-q_0|\le L/2`$ 内最大化
```math
 d_i-\kappa|i-c|.
```
取最大点 $`q`$，比较 $`q_0`$ 得 $`d_q\ge(1-10/128)h\gt0.9h`$，且 $`b=|q-c|\lt L/8`$。由 $`c`$ 的平均性质，$`b\to\infty`$。反射坐标使 $`q\gt c`$。取
```math
 T=\min(\lceil100 B/h\rceil,\lfloor b/2\rfloor).
```
于是 $`T\ge2,\ T=o(L)`$。对 $`x=q,q+1`$ 都有
```math
 \sum_{l\ge T}f_l(d_{x-l}+d_{x+l})\le \frac{h}{10T}. \qquad (3)
```
若 $`T=\lceil100B/h\rceil`$，则用 $`2B/T^2`$ 即可。否则 $`|x-c|\le 2T+2`$，把 $`l\ge T`$ 分成 $`[2^jT,2^{j+1}T)`$；每段两侧所有位置都在 $`c`$ 的半径 $`O(2^jT)`$ 内，质量为 $`o(h)2^jT`$，加权求和为 $`o(h/T)`$。

### 1.2. 内侧必须是整数台阶

在 $`2\le l\lt T`$，试探函数在 $`q\pm l`$ 之间是仿射的，故 $`\Delta_l^2d_q\le0`$。又 $`\sum_{l\ge T} f_l\ge1/T`$。由 (2)、(3) 得
```math
 O(1)\ge (Dd)_q\ge (2d_q-h/10)/T\ge h/T .
```
因 $`T\le101B/h`$，有 $`h^2=O(B)`$，从而 $`\kappa=O(h/L)=o(1)`$。

左邻 $`d_{q-1}`$ 严格较小，右邻至多比 $`d_q`$ 高 $`\kappa\lt2`$。由偶整数性以及 (2) 中 $`\Delta^2 d_q\ge-2`$，必有
```math
 d_{q-1}=d_q-2,\quad d_{q+1}=d_q,\quad \tau_q=-1 .
```
换到 $`z=q+1`$，此处 $`\tau_z=1`$。对 $`2\le l\lt T`$，两臂仍在罚函数同一侧，$`\Delta_l^2 d_z\le 2\kappa`$。若另有 $`\kappa(l+1)\lt2`$，则左臂严格低于 $`d_q`$，右臂不高于 $`d_q`$，故 $`-\Delta_l^2 d_z\ge2`$。因而相对基准 $`2\sum f_l=2\log2`$，短段至多损失 $`O(\kappa)`$（只在 $`l\gtrsim1/\kappa`$ 才有损失）。长段用 (3) 及 $`h\ge2`$：
```math
 (Dd)_z-2\log2\ge
 \frac{2d_q-2-h/10}{T}-O(\kappa)
 \ge\frac{0.7h}{T}-O(h/L).
```
这与 (2) 给出的上界 $`O(1/n)`$ 矛盾：$`T=o(L)`$ 且 $`h/T\ge h^2/(101 B)\gg 1/n`$，最后的比值趋于无穷。引理得证。

直观地说，少量散落的异常无法靠相互抵消藏起来。它们中总有一个处在足够空旷的区域，那个异常自己就会制造一个超过预算的新峰。

## 2. 在有限奇环上找到一道有预算的台阶

只须处理 $`R\ge1/16`$ 且 $`C/k\to0`$ 的情形；否则左端非正或由 $`R\le1/4`$ 已够。令 $`\varepsilon=\sqrt{C/k}`$。以下 $`u`$ 已减去全环平均。由[护栏稿 §2](ring-embed.md)的正反峰下界，它的最大值和负的最小值均不低于 $`a-O(\varepsilon)`$。又由[振幅恒等式](ring-windows.md)
```math
 \mathrm{osc}u=2\log\frac1{k\sin(\pi/k)R}\le 2a+O(1/k^2),
 \qquad |u_i|\le a+O(\varepsilon). \qquad (4)
```
将 $`V`$ 周期延拓到整数轴，取 $`\|V\|_\infty\le C`$。由[密度稿 §2](ring-density.md)有限与无限二阶差分核的绝对和误差 $`O(1/k)`$，
```math
 u_i=(DV)_i+O(C/k). \qquad (5)
```

重用[护栏稿 §2.1](ring-embed.md)的正向峰，移标让峰点在 0。具体地，$`L=\lceil10\sqrt{kC}\rceil`$，$`H=\lfloor L/8\rfloor`$。在 $`|i|\le 2H+2`$ 有
```math
 E_i=V_i-W_i+Q(i)\in 2\mathbb Z,\qquad E_0=0,\quad
 E_i\le\phi(i)-\phi(0).
```
这里 $`Q`$ 为二次多项式，$`Q''=1/k`$，$`\phi''=3/(2k)`$，$`|Q'|+|\phi'|=O(\varepsilon)`$，且 $`\phi'\gt0`$。这些量来自将二次原函数与交替背景的一阶差对齐到偶整数格，再在一个长度 $`2L`$ 的窗口内加抛物惩罚取最大，峰离两端都超过 $`L/2`$。加法常数已调到 $`E_0=0`$。由该稿的台阶论证，$`\tau_0=1`$，$`E_{-1}=-2,\ E_1=0`$。

定义理想台阶 $`S_i=-2`$ 于 $`i\lt0`$，$`S_i=0`$ 于 $`i\ge0`$。令
```math
 d_i=S_i-E_i\quad(|i-1|\le H),\qquad d_i=0\quad\text{其余位置}.
```
有 $`d_{-1}=d_0=d_1=d_2=0`$，最后一项用 $`\Delta^2 E_1=\sigma_1+1\ge0`$ 和峰点比较。对某个固定小常数 $`c_0\gt0`$，取 $`N=\lfloor c_0/\varepsilon\rfloor\le H/4`$。因 $`\phi`$ 严格递增且右半边在这段范围内上升不到 2，偶整数性给出
```math
 d_i\ge0\quad (|i-1|\le N).
```
更远处不假设非负。整个支撑上 $`|d_i|=O(C)`$，因为 $`Q(i)-Q(0)=O(\varepsilon H)=O(C)`$。

### 2.1. 从峰高读出加权异常量

在 $`|i-1|\le H/3`$ 内，
```math
 u_i=D(W+S)_i-(Dd)_i+O(\varepsilon). \qquad (6)
```
事实上，在 $`l\le H/2`$ 的核和里，二次项只付 $`\sum_{l\le H/2} f_l l^2/k=O(H/k)`$；更远处各个有界列的尾部为 $`O(C/H)`$。两者都是 $`O(\varepsilon)`$。又
```math
 D(W+S)_1=a,\qquad D(W+S)_{-2}=-a ,
```
因为 $`D W=-a_0\tau`$，而从 1 或 $`-2`$ 看，所有 $`l\ge2`$ 的偏移都有且只有一侧跨过台阶。

记 $`b_l=d_{1-l}+d_{1+l}`$，$`l\ge2`$。由 (4)、(6) 及 $`d_1=0`$，$`\sum f_l b_l\le O(\varepsilon)`$。前 $`N`$ 范围内 $`b_l\ge0`$，其后直至 $`H`$ 有
```math
 b_l\ge-2-2(\phi(1)-\phi(0))-3l^2/(2k).
```
故加权负部至多为 $`O(1/N+H/k)=O(\varepsilon)`$。得到
```math
 \sum_{l\ge2} f_l |b_l|=O(\varepsilon),\qquad
 \sum_{2\le |i-1|\le N}\frac{d_i}{|i-1|^2}=O(\varepsilon). \qquad (7)
```

### 2.2. 往远处移几格要付多少？

分开两臂时可能有很大的一次项，不能直接把 (7) 的绝对值移进括号。不过峰点比较给出每个 $`d_{1\pm l}\ge-2-O(\varepsilon l)`$。故对于 $`l\gt N`$，
```math
 |d_{1-l}|+|d_{1+l}|\le |b_l|+O(1+\varepsilon l).
```
多除一次距离，就得到
```math
 \sum_{|i-1|>N}\frac{|d_i|}{|i-1|^3}
 =O(\varepsilon/N+1/N^2)=O(\varepsilon^2). \qquad (8)
```
令 $`d^0`$ 为只保留 $`|i-1|\le N`$ 的非负部分，其他位置赋零。在 $`|x-1|\le N/2`$，
```math
 u_x=D(W+S)_x-(D d^0)_x+O(\varepsilon). \qquad (9)
```
确实，删去的尾部在 1 处按 (7) 只有 $`O(\varepsilon)`$，平移到 $`x`$ 时每个权重的变化为 $`O(|x-1|/|i-1|^3)`$，再用 (8)。

## 3. 从加权界到一整段没有异常

我们证明某个与词无关的 $`c_1\gt0`$ 使得
```math
 d_i=0\qquad (|i-1|\le c_1/\varepsilon). \qquad (10)
```
否则沿反例子列有一点 $`q`$ 满足 $`d_q\gt0`$，且 $`s=|q-1|=o(1/\varepsilon)`$。由 (7) 中的单项及 $`d_q\ge2`$，必有 $`s\to\infty`$。取 $`d^*`$ 为 $`d^0`$ 在 $`[q-s/2,q+s/2]`$ 内的截取，其总质量由 (7) 至多为 $`O(\varepsilon s^2)=o(s)`$。

考察 $`|x-q|\le n=\lfloor s/4\rfloor`$。此时 $`S`$ 的跳点离 $`x`$ 有 $`\gtrsim s`$ 格，故 $`DS_x=O(1/s)`$。从 $`d^0`$ 截为 $`d^*`$ 时删去的位置满足 $`|i-x|\gtrsim|i-1|`$，故由 (7) 删去的贡献为 $`O(\varepsilon)`$。由 (4)、(9)，
```math
 a_0\tau_x+(Dd^*)_x\le a+O(1/s).
```
且该区间内 $`S`$ 为常数，故 $`\Delta^2d^*=\tau-\sigma`$。平移到 $`q`$ 为原点后，这正是 §1 排除的情形。于是 (10) 成立。再取二阶差分，只有 $`-1,0`$ 两个位置把原交替符号交换了。

## 4. 双峰相减，提升一个尺度

这次不能直接相减 (6) 的两个误差项。写 $`Z=V-W-S`$。将 $`Z`$ 在 $`|i-1|\le H`$ 内写成 $`-d_i-Q(i)`$。对 $`x=1,-2`$ 取 $`2\le l\le J=\lfloor H/2\rfloor`$，二次项的二阶差分只依赖 $`l`$，所以相减时整项消失。由 (10)，$`d_1=d_{-2}=0`$。把两边的 $`d`$ 项平移到同一位置相减，权重之差为 $`O(1/|i-1|^3)`$。短和端点漏掉的常数多个项至多贡献 $`O(C/H^2)`$。而
```math
 \sum_{i\ne1}\frac{|d_i|}{|i-1|^3}=O(\varepsilon^2)
```
来自 (8) 及 (7)、(10) 的合用：近侧每个有贡献的项都可以再省一个 $`O(\varepsilon)`$。

对 $`l\gt J`$ 的长尾，$`Z_1-Z_{-2}=Q(-2)-Q(1)=O(\varepsilon)`$，故中心项相减贡献 $`O(\varepsilon/H)`$。两臂平移后用 $`\|Z\|_\infty=O(C)`$ 和 $`f_l`$ 的单调性，绝对值合计至多为 $`O(C f_J)=O(C/H^2)`$。这些量都为 $`O(\varepsilon^2)`$。由 (5)，
```math
 \boxed{\displaystyle
 u_1-u_{-2}=D(W+S)_1-D(W+S)_{-2}+O(\varepsilon^2)
 =2a+O(C/k).} \qquad (11)
```
这就是所需的局部双峰证书。由 (4) 的恒等式，
```math
 \log(16R)=a-\tfrac12\mathrm{osc}u+
 \log\frac{\pi/k}{\sin(\pi/k)}\le O(C/k).
```
若不存在统一常数 $`K`$，可取 $`\log(16R)/(C/k)\to+\infty`$ 的反例列，自动满足起始的两个假设，与上式矛盾。

## 5. 它限制什么？

1. 若 $`C=O(1)`$，优于 $`R=1/16`$ 的幅度至多是 $`O(1/k)`$。两个单峰可以有更大的**共同偏移**；把它们当成独立误差会漏掉 (11)。
2. 反过来，若存在某族词有 $`\log(16R)\ge c k^{-\beta}`$，$`0\lt\beta\lt1`$，就必有 $`\mathrm{osc}V\gtrsim k^{1-\beta}`$。这给出了检验更快改善方案所需的结构条件。
3. 没有推出真实赢家的 $`C`$ 有界；也没有推出所有 $`C`$ 有界的参考词都优于 $`1/16`$。估计的是接近极限时能得到的正向优势，不是对劣质排列的保底保证。
