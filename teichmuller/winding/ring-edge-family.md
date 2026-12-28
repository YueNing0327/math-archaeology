# 相邻多一份排斥：从一个反例到一族唯一的边缘刻度

[原始力差判据](ring-edge.md) · [格点实现与精确适用范围](ring-edge-grid.md) · [前四点反例](ring-edge-counter.md)

令 $`x_1\lt x_2\lt\cdots\lt x_N`$，$`d_i=x_{i+1}-x_i`$，$`b_i=1/d_i`$，补 $`b_0=b_N=0`$。给相邻点之间的对数排斥多加一份权重 $`\eta_N\ge0`$。新的总排斥力为
```math
 T_i=\sum_{j\ne i}\frac1{x_i-x_j}+\eta_N(b_{i-1}-b_i).
```

**定理。** 设 $`N\to\infty,\ \eta_N\to\eta\in[0,\infty)`$。记 $`\delta=d_1`$。允许一个共同的非负线性斜率 $`k_N\ge0`$，假设每个固定 $`i\ge1`$ 都有
```math
 d_i(T_{i+1}-T_i)= k_N d_i^2 + o(1). \qquad (1)
```
那么 $`k_N\delta^2\to0`$，且存在一列只依赖 $`\eta`$ 的数 $`A_i(\eta)`$，使
```math
 \boxed{\displaystyle
 \frac{x_i-x_1}{\delta}\ \longrightarrow\ A_i(\eta),\qquad
 A_1(\eta)=0,\quad A_2(\eta)=1.} \qquad (2)
```
每一列都存在，随 $`\eta`$ 逐坐标连续。**两个不同的权重不可能给同一列刻度**，即使允许整体平移、缩放。$`\eta=0`$ 时就是[归一化 Airy 零点](ring-edge.md)；$`\eta\gt0`$ 时这里用平衡条件和无穷远归一化定义这族数，不假设能用已知特殊函数表示。

## 1. 从有限排法到一个至多二次的多项式

先平移、缩放为 $`x_1=0,x_2=1`$，沿用 $`x_i,d_i,b_i,T_i`$，同步把 $`k_N`$ 换成 $`\kappa_N=k_N\delta^2`$。由[原始稿 (3)](ring-edge.md)，(1) 等价于
```math
 \begin{aligned}
 2(1+\eta_N)+o(1)
 &=\kappa_N d_i^2+\eta_N d_i(b_{i-1}+b_{i+1})\\
 &\quad+d_i^2\sum_{j\ne i,i+1}\frac1{(x_i-x_j)(x_{i+1}-x_j)} .
 \end{aligned} \qquad (3)
```
右边所有部分均非负，且含有原来的邻距比控制项。故原始稿 §2 的紧性全部保留：可沿子列使 $`x_i\to Z_i`$ 严格递增，$`\kappa_N\to\kappa\ge0`$，且
```math
 M=\lim\sum_{j>1}x_j^{-2}-\sum_{j>1} Z_j^{-2}\ge0
```
有穷。写 $`\beta_i=1/(Z_{i+1}-Z_i),\ \beta_0=0`$。由 (1)，$`T_i-T_1=\kappa_N x_i+o(1)`$。因而
```math
 \begin{aligned}
 L_N(z)&=\sum_j\frac1{z-x_j}-T_1-\kappa_N z\\
 &=\frac1z+\eta_N-\kappa_N z+\sum_{j>1}\left(\frac1{z-x_j}+\frac1{x_j}\right)\\
 &\longrightarrow L(z)=\frac1z+\eta-Dz+\sum_{j>1}\left(\frac1{z-Z_j}+\frac1{Z_j}\right),
 \qquad D=\kappa+M .
 \end{aligned} \qquad (4)
```
按原始稿 §3，这在避开极点的紧集上一致，扣掉单个移动极点后也局部一致。故 $`L`$ 在 $`Z_i`$ 的有限部为 $`\eta(\beta_i-\beta_{i-1})`$，不再都是 0。

令
```math
 W(z)=\sum_{j\ge1}\frac1{(z-Z_j)(z-Z_{j+1})},\qquad
 Q=L'+L^2+2\eta W. \qquad (5)
```
$`W`$ 在 $`Z_i`$ 的留数为 $`\beta_{i-1}-\beta_i`$，故 $`Q`$ 仍为整函数。由算术几何平均，$`|W(z)|\le\sum_j |z-Z_j|^{-2}`$。于是原始稿 §4 的面积估计仍成立，$`Q`$ 至多二次。在虚轴无穷远，$`L(\mathrm i r)=-D\mathrm i r+o(r)`$，$`L'(\mathrm i r)=-D+o(1)`$，$`W(\mathrm i r)=o(1)`$。故二次项系数是 $`D^2`$。

## 2. 在最靠近极点的地方排除二次项

$`L`$ 不再直接给线性二阶方程，但保留了一个符号。在 $`z=x+\mathrm i y,\ y\gt0`$ 处写 $`L=u-\mathrm i v`$，则
```math
 v=Dy+y\sum_j|z-Z_j|^{-2}>0,\qquad
 |L^2-Q|\le C v/y,\qquad C=1+2\eta . \qquad (6)
```
假定 $`D\gt0`$。让 $`X=Z_j\to\infty`$，取 $`z=X+\mathrm i y,\ y=X^{-1/2}`$。配方得
```math
 u^2\ge\Re Q+v^2-Cv/y\ge D^2 X^2-O(X).
```
故由虚部 $`(2|u|-C/y)v\le|\Im Q|=O(Xy)`$ 知 $`v=O(y)`$，却有正下方的极点贡献 $`v\ge 1/y`$，矛盾。因此 $`D=0`$，非负的 $`\kappa,M`$ 也分别为零。

负轴上 $`Q(-r)-L(-r)^2\to0`$（误差至多 $`C\sum_j(r+Z_j)^{-2}`$），故一次项系数不可能为正。若 $`Q`$ 恒定，$`L(-r)`$ 单增有界，由 (4) 取极限得
```math
 \ell=\eta+\sum_{j>1}Z_j^{-1}\ge1,\qquad
 Q=\ell^2,\qquad S=\ell-L(-r)=\sum_{j\ge1}(r+Z_j)^{-1}>0 .
```
于是 $`|2\ell-S|S\le C S/r`$，与 $`S\to0`$ 矛盾。只剩
```math
 Q(z)=-B(z-s),\qquad B>0,\quad s\in\mathbb R. \qquad (7)
```
并且 $`L(-r)-\sqrt{B(r+s)}\to0`$，正支由单调性选定。

## 3. 两个常数已经决定远处的位置，误差趋零

这里证明够用的计数式。令 $`n(X)=\#\{j:Z_j\le X\}`$，则
```math
 n(X)=\frac{2\sqrt B}{3\pi}(X-s)^{3/2}+O(\log X)\qquad(X\to\infty). \qquad (8)
```

上半平面内取 $`P=\sqrt Q`$ 的负虚部支。由 $`|L+P|\ge v`$ 和 (6)，
```math
 |L(z)-P(z)|\le C/y,\qquad
 \#\{j:|Z_j-u|\le t\}\le -2t\Im L(u+\mathrm i t)\lesssim t\sqrt X+1
 \quad (|u|\le 3X,\ 0<t\le 3X). \qquad (9)
```
第二式因为每个命中的点贡献至少 $`1/(2t)`$。以下常数可依赖极限列。

取 $`h=X^{-1/2}`$。从 $`\mathrm i h`$ 到 $`X+\mathrm i h`$ 积分 $`L-P`$，经由 $`\mathrm i X`$ 和 $`X+\mathrm i X`$，由 (9) 上下两段总误差 $`O(\log X)`$，横段 $`O(1)`$。$`P`$ 的积分可落回实轴，两端误差 $`O(h\sqrt X)=O(1)`$。故
```math
 -\frac1\pi\Im\int_{\mathrm i h}^{X+\mathrm i h} L(z)\,dz
 =\frac1\pi\int_0^X\sqrt{B(t-s)_+}\,dt+O(\log X).
```
左端沿高度 $`h`$ 的直线积分，恰为用核 $`h/[\pi(t^2+h^2)]`$ 平滑后的 $`[0,X]`$ 点数，因为 (4) 的正则化常数全是实数且 $`D=0`$。

还原到未平滑计数。对 $`Z_j\le 2X`$，每个端点引起的误差至多 $`C\min(1,h/r)`$，$`r`$ 为到该端的距离，距离为零时取 1。距离小于 $`h`$ 的点由 (9) 只有 $`O(1)`$ 个；距离 $`2^m h`$ 至 $`2^{m+1}h`$ 每层有 $`O(2^m+1)`$ 个，每层损失 $`O(1)`$，合计 $`O(\log X)`$。对 $`Z_j\gt2X`$ 单点至多 $`O(hX/Z_j^2)`$，用 (9) 在每个倍长区间 $`[R,2R]`$ 上得 $`O(R^{3/2})`$ 个点，合计误差 $`O(1)`$。这就证明 (8)。反演得
```math
 Z_j=s+\left(\frac{3\pi j}{2\sqrt B}\right)^{2/3}
           +O(j^{-1/3}\log(2j)). \qquad (10)
```
特别地，给定 $`B,s`$ 后，远处的位置误差已经趋零。 [进一步的相位公式](ring-edge-phase.md)把计数误差压到有界，并确定大编号处的首个相位差。

## 4. 尺度选定后的唯一性

正仿射变换 $`z\mapsto a(z-s)`$ 下，点、场、二次式分别变成 $`a(Z_j-s),L(z)/a,Q(z)/a^2`$（在对应新坐标读取），取 $`a=B^{1/3}`$ 即使新多项式为 $`-z`$。称此时的数列为 $`U_j(\eta)`$。本节先对同一权重、同一 $`Q=-z`$ 的两列 $`U,V`$ 作比较。

由 (10)，$`\Delta_j=U_j-V_j\to0`$。两场之差恰等于
```math
 L_U(z)-L_V(z)=\sum_j\left(\frac1{z-U_j}-\frac1{z-V_j}\right).
```
逐项差绝对收敛。两边本可差实常数（例如先对 $`z`$ 求导），但令 $`z=-r\to-\infty`$，左边由 §2 趋零，右边由 $`O(j^{-4/3})`$ 的可和控制也趋零。扣去第 $`i`$ 项后，分别在 $`U_i,V_i`$ 比较有限部，即得
```math
 \sum_{j\ne i}
 \frac{(1+\eta\,{\bf1}_{|j-i|=1})(\Delta_j-\Delta_i)}
 {(U_i-U_j)(V_i-V_j)}=0 . \qquad (11)
```
具体地，对两个场用同样的编号截断，正则化常数之差趋零，在各自的 $`i`$ 处分别代入。有限部之差是 $`\eta`$ 乘两个相邻倒数差的反号，移到左边恰好使近邻权从 1 变为 $`1+\eta`$。

若 $`\Delta`$ 有正项，则有某个固定编号取到正最大值。分母全正，(11) 中各项非正，且因远端趋零有严格负项，矛盾。换序同样排除负项，故 $`U=V`$。还原 $`Z_1=0,Z_2=1`$ 的归一化后，所有子列必给同一列 $`A_i(\eta)`$，连 $`B,s`$ 也唯一。于是 (2) 成立。

**不同权重。** 如果两个 $`\eta`$ 有相同的 $`Z`$，(10) 依次决定同一个 $`B`$ 和同一个 $`s`$。由 (4) 两场的差恒为权重之差，负轴渐近又使它趋于零，所以两权重相等。这比只在 $`\eta=1`$ 排除标准 Airy 更强。

## 5. 存在性、连续性与绝对位置

对每个 $`\eta\ge0`$，取[二次束缚的实数模型](ring-edge-counter.md)，即在中心化的严格递增实点上最小化
```math
 \mathcal E_N=\frac N2\sum_j x_j^2-\sum_{i<j}\log(x_j-x_i)
                  -\eta_N\sum_{i<N}\log d_i . \qquad (12)
```
取 $`\eta_N=\eta`$。严格凸性给唯一最优解，且 $`T_i=Nx_i`$，取 $`k_N=N`$ 使 (1) 精确成立。这给每个权重提供了存在例。若 $`\eta^{(m)}\to\eta`$，对每个 $`m`$ 选择点数严格增长的 (12) 最小点，使归一化前 $`m`$ 个位置与 $`A_i(\eta^{(m)})`$ 相差不超过 $`1/m`$。将 (2) 用于这个三角阵，即得各个 $`A_i`$ 的连续性。

**对实数模型还可以恢复绝对刻度。** 回到 (12) 的原始坐标，允许 $`\eta_N\to\eta`$。令
```math
 \ell_N=(2\sqrt2\,N^2)^{-1/3},\qquad
 \widehat L(t)=\sum_j(t-x_j)^{-1}-Nt,\qquad
 \widehat W(t)=\sum_{j<N}\frac1{(t-x_j)(t-x_{j+1})}.
```
由精确平衡，$`\widehat L'+\widehat L^2+2\eta_N\widehat W`$ 的极点全部消去。在无穷远展开，恰为 $`N^2t^2-2N^2-N`$。归一化的 (4) 是 $`\delta\widehat L(x_1+\delta z)`$，对应的 (5) 因而给出
```math
 \delta^2[N^2(x_1+\delta z)^2-2N^2-N]\longrightarrow -B(z-s). \qquad (13)
```
这里 $`L_N`$ 的导数由避开极点的局部一致收敛传递，邻边和由 $`M=0`$ 的平方尾控制，三点代入即可得系数收敛。

这里甚至可以不输入宏观密度。常数项和一次项相除，利用 $`N\delta^2\to0`$，得到 $`(x_1^2-2)/(2\delta x_1)\to-s`$。因 $`\delta\to0`$ 且 $`x_1\lt0`$，必有 $`x_1\to-\sqrt2`$，继而 $`(x_1+\sqrt2)/\delta\to-s`$。一次项给 $`\delta/\ell_N\to B^{1/3}`$。合起来，
```math
 \boxed{\displaystyle
 \frac{x_i+\sqrt2}{\ell_N}\longrightarrow
 U_i(\eta)=B^{1/3}(A_i(\eta)-s).} \qquad (14)
```
特别地 $`U_i(0)=|a_i|`$。这说明在 (12) 里，所有权重可以用**相同的原点和同一把物理尺子**比较。该绝对定标的证明用了精确的连续驻点方程；[格点定理](ring-edge-grid.md)只保证间距比。

[继续：从权重直接算刻度](ring-edge-motion.md) · [强权重的调和数极限](ring-edge-harmonic.md) · [二阶方程排除](ring-edge-obstruction.md)

**复核范围。** 本文是解析证明，(1) 不要求随机模型、未知密度或无限精度的全行求解。有限恒等式的独立抽查见[力差脚本](verify_ring_edge.py)和[加权反例脚本](verify_ring_edge_counter.py)。式 (13) 的有理部分可用原始坐标下点值直接核对，但从有限行到极限仍需 §§1–4。
