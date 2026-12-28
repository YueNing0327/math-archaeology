# 第一对不再只知量级：离散前沿的唯一极限

[前沿刚性稿](ring-rigid-front.md)把第一个正向对的位置压到宽 $`O(k^{1/3})`$ 的窗口。这里在同一尺度上继续放大。**各个固定编号的位置都有极限，彼此分开，而且换一张稳定词、换奇数余类、换固定偏置，都得到同一列数。** 下面只用离散交换与实变量比较来确定它所满足的方程。

[下一步：由此方程识别 Airy 零点并估计修正常数](ring-airy.md) · [回到奇环主结论](ring-order.md)

## 1. 定理

固定 $`-\log(4/\pi)\lt\lambda\lt0`$。对每个充分大的奇数 $`k=4h+2b+1`$，$`b=0,1`$，任取[倾斜能量稿](ring-tilt.md)的一个稳定镜像词。稳定指任意单对翻转或任意两个异号对交换（均同步反射）都不使辅助能量严格下降。把 $`s_j=1`$ 的对子中心 $`2j+b-1/2`$（$`1\le j\le h`$）按递增顺序记为 $`y_1,y_2,\ldots`$。沿用刚性稿的归一化
```math
 \begin{gathered}
 \gamma=\pi^{-1}\arccos(e^\lambda),\quad x_*=\gamma k,\quad
 T=k^{1/3},\quad c_f=\sqrt{2\tan(\pi\gamma)/\pi},\quad c=(3/c_f)^{2/3},\\
 x_i=(i-1/2)^{2/3},\qquad
 \xi_i=\frac{y_i-x_*}{cT}=x_i+u_i,\qquad
 L=1+(\log k)^2,\quad J=\lceil L^{30}\rceil.
 \end{gathered}
```

**定理。** 存在严格递增的实数列 $`(Z_i)_{i\ge1}`$，对每个固定的 $`i`$，
```math
 \boxed{\displaystyle \xi_i\longrightarrow Z_i,\qquad
 \frac{y_{i+1}-y_i}{cT}\longrightarrow Z_{i+1}-Z_i>0.} \qquad (1)
```
它满足
```math
 \boxed{\begin{aligned}
 Z_i&=x_i+O(i^{-1/3}),\\
 0&=\lim_{N\to\infty}
 \left(\sum_{\substack{1\le l\le N\\l\ne i}}
          \frac{1}{Z_i-Z_l}+3N^{1/3}\right)\qquad(i\ge1).
 \end{aligned}} \qquad (2)
```
在严格递增且 $`Z_i-x_i\to0`$ 的序列中，这组平衡方程只有一个解。这里的衰减条件很重要：平衡式本身允许整列平移。有限环上的估计依赖固定的 $`\lambda`$，不要求对趋向端点的偏置一致。

这是特定稳定词族的结论。**没有**证明全局冠军属于这个族，也没有从位置极限直接推断冠军分数的下一阶常数。

## 2. 先望远一点：大编号粒子的位移必须变小

由[刚性稿 (3)、(5)](ring-rigid-front.md)，前 $`J`$ 个粒子已存在，且
```math
 |u_i|\le A_0,\qquad |u_i|\lesssim L i^{-1/3}\quad(1\le i\le J), \qquad (3)
```
其中 $`A_0`$ 与 $`k`$ 无关。第一项不随编号变小，第二项又有 $`L`$ 的损失。我们将同时改进为
```math
 \boxed{\displaystyle |u_i|\lesssim i^{-1/3}+L^{-1}i^{-1/6}
 \quad(1\le i\le J).} \qquad (4)
```
关键是临时加入衰减较慢的第二项，防止最坏的加权误差跑到截断处。

### 2.1. 两种衰减共用的比较核

固定充分大的 $`X\ge1`$，写 $`Y=X+x_i`$。对
```math
 \phi(x)=(X+x)^{-1/2}+L^{-1}(X+x)^{-1/4},\qquad \phi_i=\phi(x_i),
```
存在绝对常数 $`c_0\gt0`$，使
```math
 \begin{aligned}
 \sum_{l\ne i}\frac{\phi_l/\phi_i-1}{(x_l-x_i)^2}
      &\le -c_0 Y^{-1/2},\\
 \sum_{l\ne i}\frac{(\phi_l/\phi_i-1)^2}{|x_l-x_i|^3}
      &\lesssim Y^{-3/2}\log(2+Y),\\
 \frac{|\phi_l/\phi_i-1|}{|x_l-x_i|}&\le 1/X\qquad(l\ne i).
 \end{aligned} \qquad (5)
```
这里的和遍历所有正整数。只需分开证明两种幂次的情形，因为 $`\phi_l/\phi_i`$ 是两个相应比值的凸组合，系数只依赖于 $`i,X,L`$；第二行用平方的凸性。幂次 $`1/4`$ 已见[刚性稿 §§2.2–2.3](ring-rigid-front.md)。

对 $`1/2`$ 次幂仍用同一正叠加：
```math
 (X+x)^{-1/2}=\frac1\pi\int_X^\infty\frac{(a-X)^{-1/2}}{a+x}\,da .
```
由刚性稿 (9) 及其紧随的核恒等式，不除以 $`(X+x_i)^{-1/2}`$ 时，第一行的和为负，负的模至少为常数乘
```math
 \int_Y^{2Y}\frac{\sqrt a\,(a-X)^{-1/2}}{(a+x_i)^2}\,da
 \gtrsim Y^{-1}.
```
每个差项的符号在积分中不变，积分后的绝对值和可由远端 $`\sum l^{-4/3}`$ 控制。除回即得第一行。平方根有理化则给
```math
 \frac{|\sqrt{Y/(X+x_l)}-1|}{|x_l-x_i|}
 =\frac1{\sqrt{X+x_l}(\sqrt Y+\sqrt{X+x_l})}
 \le\frac1{\sqrt{Y(X+x_l)}}\le1/X.
```
故第二行在 $`x_l\le2Y`$ 上只须估计
```math
 \frac1Y\sum_{\substack{l\ne i\\x_l\le2Y}}\frac1{(X+x_l)|x_l-x_i|}.
```
在 $`x_i/2\le x_l\le2Y`$，有 $`X+x_l\ge Y/2`$，且 $`|x_l-x_i|\gtrsim |l-i|/\sqrt Y`$，给出所需的调和和上界。在 $`x_l\lt x_i/2`$，用
```math
 \sum_{x_l<x_i/2}\frac1{X+x_l}\lesssim
 \min(x_i^{3/2}/X,\sqrt{x_i})\lesssim x_i/\sqrt Y .
```
其余 $`x_l\gt2Y`$ 只需用比值差的绝对值至多为 1，尾部为 $`O(Y^{-3/2})`$。这就证明了 (5)。

### 2.2. 单侧力不等式，近邻项暂不展开

记 $`G(t)=\log|2\sin(\pi t/k)|`$，$`K=k/2`$。只要第 $`i`$ 个粒子左侧紧邻的对子为负，就可取 $`\epsilon=1`$；右侧紧邻为负则可取 $`\epsilon=-1`$。设
```math
 P_\epsilon(t)=\epsilon[G(t)-G(t-2\epsilon)],\quad
 B_{\epsilon,k}(v)=\frac{cT}{2}P_\epsilon(cT v),\quad
 I_i(J)=\mathrm{pv}\int_0^J\frac{ds}{x_i-s^{2/3}}.
```
当 $`i\lesssim L^{12}`$，每个允许的方向都给出
```math
 \boxed{\displaystyle
 \epsilon\left[\sum_{\substack{l\le J\\l\ne i}} B_{\epsilon,k}(\xi_i-\xi_l)
                     -I_i(J)\right]\ge -O(L^{-9}).} \qquad (6)
```

这是[刚性稿 (13)–(15)](ring-rigid-front.md)在**尚未替换**前 $`J`$ 个粒子的直接项时的形式。为明确扩大 $`i`$ 的范围及相邻距离很小时的适用性，现核对误差。先把第 $`i`$ 个粒子及其镜像移除，令 $`v_i`$ 是该稿 (13) 所用两格的中心化势均值。则
```math
 \begin{aligned}
 \epsilon(v_i-\lambda)&\ge-O(1/k),\\
 v_i&=G(y_i-K-\epsilon)-\bar u+
       \sum_{l\ne i}\left[P_\epsilon(y_i-y_l)-P_\epsilon(y_i+y_l)\right],
 \qquad \bar u=k^{-1}\log(k\sin(\pi/k)).
 \end{aligned}
```
求和此时含全部其他粒子。用连续参考位置 $`x_*+cT x_i`$ 代入刚性稿 (14) 的连续力公式减去 $`\lambda`$，再乘 $`cT/2`$。

* 基准项与全部镜像核离奇点均有 $`k`$ 量级距离。用 (3) 的位移界和刚性稿 (4) 的计数界，缩放后比较误差为 $`O(T(1+A_0 T+L)/k)`$。
* $`x_i\lesssim L^8=o(J^{2/3})`$，故外尾第 $`l\gt J`$ 个粒子离两个观察位置均至少常数乘 $`Tl^{2/3}`$。用导数代替长度 2 差商并移动观察点，再用计数界分部积分，总误差在缩放后至多为
  ```math
   O\left((1/T+A_0)J^{-1/3}+L J^{-2/3}\right).
  ```
  两个外尾的累计差仍为 $`O(L)`$，因为都在半质量单位下扣去 $`J`$ 并取正部。
* 连续内段以质量 $`2J`$ 截断，令 $`t=x_*+cT v`$，上端为 $`J^{2/3}+O(J^{4/3}/T^2)`$。用 $`cT F_*(x_*+cT v)=3\sqrt v+O(v^{3/2}/T^2)`$ 和 $`G'(w)=1/w+O(|w|/k^2)`$ 得 $`I_i(J)`$。余项在主值点先减去该点的值，用其 $`O(\sqrt v/T^2)`$ 导数界，再加回一个对数项；因 $`x_i`$ 有正下界且远离上端，缩放后误差为 $`O(L^C/T^2)`$，$`C`$ 为固定常数。
* 离散内段直接项不作估计，保留原样。允许的移动保证 $`P_\epsilon`$ 不会跨过奇点，反向紧邻即使是正对子也无妨。

这些项给出 (6)，不要求任何未知的粒子间距下界。

### 2.3. 加权比较

取 $`X`$ 足够大，稍后只要由 $`A_0`$ 和 (5) 的常数确定即可。若
```math
 M=\max_{l\le J}|u_l|/\phi_l
```
沿某列趋于无穷，取达到最大值的 $`i`$，置 $`\epsilon=\mathrm{sgn}u_i`$。由 (3) 和 $`\phi_i\gtrsim_X L^{-1}i^{-1/6}`$，
```math
 M\lesssim_X L^2 i^{-1/6},\qquad i\lesssim_X L^{12}.
```
可用 (6) 的尺度范围。取 $`\widehat\xi_l=x_l+u_i\phi_l/\phi_i`$，则
```math
 \epsilon\xi_l\le\epsilon\widehat\xi_l,\qquad
 \frac{\widehat\xi_l-\xi_i}{x_l-x_i}=1+O(A_0/X)\qquad(l\ne i).
```
若 $`\epsilon=1`$，在 $`i`$ 左侧，直到上一粒子都至少隔了常数乘 $`T J^{-1/3}`$ 格；若 $`\epsilon=-1`$，在右侧有此结论。因为比较后的间距有此下界，原来该侧的距离只会更远。若 $`i=1`$ 而要向左，离中心轴也还有正比例的距离。因此所需方向的交换一定合法。$`B_{\epsilon,k}`$ 在每一条替换路径上递减（由 $`G''\lt0`$），故在 (6) 中把 $`\xi_l`$ 换成 $`\widehat\xi_l`$ 只增大左端。

比较后的间距已远离奇点。在 $`1/T\ll |v|\lesssim J^{2/3}`$ 且 $`cT|v|\ge4`$ 时，
```math
 B_{\epsilon,k}(v)=\frac1v+
       O\left(\frac1{T v^2}+\frac{T^2|v|}{k^2}\right). \qquad (7)
```
由间距至少为常数乘 $`J^{-1/3}`$（缩放后），代入的总误差为 $`O(L^C/T)=o(L^{-9})`$。展开比较位置的倒数，得 (6) 左端的上界
```math
 O(1/x_i)-c_0\frac{|u_i|}{\sqrt Y}
 +O\left(|u_i|^2\frac{\log(2+Y)}{Y^{3/2}}\right)
 +O(A_0 J^{-1/3})+o(L^{-9}). \qquad (8)
```
这里常数项用刚性稿的中点公式 (8)，一次项和二次余项用本文 (5)。具体地，若 $`t=x_i-x_l,\ \delta=u_i(1-\phi_l/\phi_i)`$，则 $`|\delta/t|\le A_0/X\le1/2`$，
```math
 \frac1{t+\delta}=\frac1t-\frac{\delta}{t^2}
     +O(|\delta|^2/|t|^3).
```
一次项补全到无穷和的尾部为 $`O(A_0J^{-1/3})`$，因为 $`l\gt J`$ 时 $`x_l\gg x_i`$ 且 $`\phi_l/\phi_i\lt1`$。

先固定足够大的 $`X`$，使二次余项与负的一次项之比不超过 $`1/2`$，这是因为该比值至多为绝对常数乘 $`A_0\log(2+X)/X`$。其后让 $`M`$ 发散，却有
```math
 \frac{|u_i|}{\sqrt Y}\ge \frac M{X+x_i},\qquad
 1/x_i=o\left(\frac M{X+x_i}\right),\qquad L^{-9}=o(1/x_i).
```
故 (8) 与 (6) 矛盾。于是 $`M`$ 一致有界，证得 (4)。

## 3. 不能有两个固定编号的粒子塌到一点

从任意环长趋于无穷的序列逐个坐标取子列，使每个固定 $`i`$ 都有 $`\xi_i\to Z_i`$。由 (4)，
```math
 Z_1\le Z_2\le\cdots,\qquad Z_i=x_i+O(i^{-1/3}).
```
先不假设它们严格递增，也不假设第一个极限位置一定在连续前沿的右侧。

**如何控制远处。** 固定 $`i`$，对充分大的固定 $`n\gt i`$，以及 $`n\lt l\le J`$，由 (3) 有 $`|\xi_i-\xi_l|\gtrsim x_l`$。故 (7) 给出
```math
 B_{\epsilon,k}(\xi_i-\xi_l)-\frac1{x_i-x_l}
 =O_i(l^{-4/3})+O_i(T^2 l^{2/3}/k^2). \qquad (9)
```
最后一项求和为 $`o(1)`$。而
```math
 I_i(J)=-3J^{1/3}+
 \tfrac32\sqrt{x_i}\log\left|\frac{J^{1/3}+\sqrt{x_i}}{J^{1/3}-\sqrt{x_i}}\right|
 =-3J^{1/3}+o(1) \qquad (10)
```
由 $`s=t^3`$ 直接积分。因此 (6) 中 $`l\gt n`$ 的和减去 $`I_i(J)`$ 对固定 $`n`$ 保持有界。事实上 $`1/(x_i-x_l)=-1/x_l+O_i(l^{-4/3})`$，而
$`\sum_{l=1}^N1/x_l-3N^{1/3}`$ 收敛：逐格比较 $`s^{-2/3}`$ 的中点值与积分，首格可积，其余绝对误差由总变差控制。

**若有塌缩。** 选取任一重合簇的最左编号 $`i`$，即 $`Z_i=Z_{i+1}`$，且 $`i=1`$ 或 $`Z_{i-1}\lt Z_i`$。左移一定合法，可用 $`\epsilon=1`$。若 $`d=y_{i+1}-y_i`$，则 $`2\le d=o(T)`$，所以
```math
 B_{+,k}(\xi_i-\xi_{i+1})
 =-\frac{cT}{2}\log\frac{\sin(\pi(d+2)/k)}{\sin(\pi d/k)}
 \le -\frac{cT}{2(d+2)}\longrightarrow-\infty .
```
不等式是将 $`G'(s)\ge1/(2s)`$ 从 $`d`$ 积到 $`d+2`$。同簇其余粒子都在右边，直接项也为负；它们只有有限个，因为 $`Z_l\to\infty`$。其余固定编号在极限中与 $`Z_i`$ 分开，项保持有界。取 $`n`$ 足够大覆盖整簇，远处用 (9)、(10)，(6) 左端便趋于负无穷，矛盾。于是每个固定 $`i`$ 都有 $`Z_{i+1}\gt Z_i`$。

## 4. 两个移动方向给出等号

现在对任一固定编号，充分大时相邻粒子距离都至少为常数乘 $`T`$（常数可依赖子列和编号），故左右两个方向都允许。对 $`l\ne i`$ 固定，(7) 给出
```math
 B_{\epsilon,k}(\xi_i-\xi_l)\longrightarrow\frac1{Z_i-Z_l}.
```
而且 (6) 方括号的极限对两个方向相同。为看清截断次序，先在和中逐项减去 $`1/(x_i-x_l)`$。由 (9) 得差的尾部至多 $`O_i(n^{-1/3})+o(1)`$。先对前 $`n`$ 个编号取极限，再令 $`n`$ 增长，就得到绝对收敛的差级数。余下参考和由 (10) 收敛。因此两方向的方括号都趋于
```math
 \lim_{N\to\infty}
 \left(\sum_{\substack{l\le N\\l\ne i}}\frac1{Z_i-Z_l}+3N^{1/3}\right).
```
(6) 的正方向说它非负，负方向说它非正。这就证明了 (2)。这里不能先将未减去参考项的和直接移到无限轴上，那样会发散。

## 5. 平移自由度被渐近条件固定

若另有严格递增解 $`Z'_i=x_i+o(1)`$，记 $`e_i=Z_i-Z'_i\to0`$。两式相减，逐项之差在远端为 $`O_i(l^{-4/3})`$，所以
```math
 0=\sum_{l\ne i}
   \frac{e_l-e_i}{(Z_i-Z_l)(Z'_i-Z'_l)} .
```
若某个 $`e_i`$ 为正，必有一个有限编号取到正的全局最大值。在该编号，分母全正，分子非正且有严格负项，矛盾。交换两列同样排除任何负值。故两列相同。

于是任何收敛子列都给出同一极限；由有界性和逐坐标取子列，这就证明了 (1)。极限方程及其归一化没有残留 $`\lambda`$ 或 $`b`$，故换固定偏置或奇数余类也不改变答案。

[回到前沿刚性与有限核验](ring-rigid-front.md) · [单步移动的两方向检查](verify_ring_rigid_front.py)
