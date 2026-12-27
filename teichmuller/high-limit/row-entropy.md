# 按行计算截长熵：任意维、任意集合的一段安全区间

**结论。** 在任意有限维数 $`n\ge 2`$，每一方向的单价都可独立取系数严格为正的对角加权 $`\ell^p`$ 范数，只要每个有限指数 $`p\ge1`$ 都满足下面的条件，最佳轴平行盒就是全局最优解。单价也可以是这些项的有限正和。对竞争者不假定凸、连通、轴对称或在象限内向下封闭。本篇只证明充分性，不宣称文献优先权。指数条件为
```math
\boxed{\displaystyle
h_p(v)=\left(1-\frac1p\right)\frac{1-v}{v}\,[1-(1-v)^p]\le-\log v
\quad\text{对所有 }0\lt v\le1 .}
\qquad (H)
```
例如 $`1\le p\le2`$ 整段都满足该条件，包括各行分别给定的加权欧氏范数。

关键是对**每一行单独**把沿本方向的截线压到底。对另一行结算时从原集合重新开始，不要求存在一个同时改进所有费用的压缩。各行承担的补偿项是不同方向的截长熵之差；盒子驻定时它们逐项抵消。

## 1. 单行命题和整体结论

先在正象限考虑有界可测集 $`H\subset(0,\infty)^n`$。记 $`s_j(x_{\widehat j})`$ 为第 $`j`$ 个方向截线的总长度，$`x_{\widehat j}`$ 表示删掉该坐标。定义

```math
\mathcal L_j(H)=\int s_j\log s_j\,dx_{\widehat j},\qquad 0\log0=0 .
```

对第 $`i`$ 行单价 $`w(x)=(\sum_\ell a_\ell |x_\ell|^p)^{1/p}`$，$`a_\ell\gt0`$，写
```math
F=\mathbb E\, w(U),\qquad q_j=\mathbb E[U_j\partial_j w(U)]\quad (j\ne i),\qquad Q=\sum_{j\ne i}q_j,
```
其中 $`U_i=1`$，其余坐标为独立的 $`[0,1]`$ 均匀变量。定义只看截长的成本
```math
\mathcal A_i(H)=\int_{\{s_i>0\}} w(x_i=s_i,x_{\widehat i})\,dx_{\widehat i}.
```
特别注意，零长截线不付费。我们将证明
```math
\boxed{\displaystyle
\mathcal J_i(H)=\mathcal A_i(H)-F|H|+Q\mathcal L_i(H)
-\sum_{j\ne i}q_j\mathcal L_j(H)\ \ge0 .}
\qquad (1)
```
此式在 $`n=1`$ 自动取等，作为归纳起点。对有限正和按行内各项相加。

**为何这已足够？** 全空间费用为 $`P(E)=\sum_i\int w_i\,d|D_i\mathbf1_E|`$。先在中心盒内优化半边比，将最优盒变换成单位盒，单价同步换成 $`w_i(Dx)/s_i^*`$，其中 $`D=\mathrm{diag}(s^*)`$；此处 $`s_i^*`$ 为最优半边。变换前后单位体积费用不变。盒目标是各面平均之和；在对数半边上凸，在去掉共同缩放后严格凸、趋于无穷，因每一行都严格逐坐标递增，并且包含每种边比的正倍数下界。平移费用为偶凸函数，居中不增费用。对数半边驻定给出
```math
\sum_{j\ne i}q_{ij}=\sum_{j\ne i}q_{ji},\qquad C=\sum_i F_i ,
```
这里恢复行号 $`i`$；参见[盒子归一化](../norm-frontier/downsets.md)。因此对同一个 $`H`$ 的所有行求和，截长熵全部消掉。

对任意有限周长、有限体积集 $`E`$，将各开象限分别反射到正象限后与 $`(0,R)^n`$ 相交，得到 $`H_\sigma`$。逐方向一维 BV 切片给
```math
\int w_i\,d|D_i\mathbf1_E|\ \ge\ \sum_\sigma \mathcal A_i(H_\sigma).
```
确实，几乎每条整线截面都是有限个有界区间的并（忽略零测集），每侧只要有正截长就有一个最远端点。该端点到坐标面的距离不小于同侧截线的总长，更不小于截断后的长度；单价随本坐标绝对值非减。各侧端点不会重复，额外间断点的费用可舍去。此处使用的是原集合的端点，不是截断后人为增加的边界。逐行、逐象限用 (1)，再令 $`R\to\infty`$，即得 $`P(E)\ge C|E|`$。原最优盒取等，故不用在无界集合上处理可能发散的单个熵积分。

## 2. 两种压缩及其方向

在一个有界坐标盒中，沿某方向将每条截线替换成等长的初始区间，或全部替换成等长的末端区间。该方向的截长不变；其余方向的截长在积分凸函数意义下更分散。

证明只需固定其他坐标，在一个二维切片中沿 $`x`$ 压缩。设原 $`x`$ 截长为 $`f(y)`$，原 $`y`$ 截长为 $`g(x)`$，压缩后为 $`\widetilde g(x)`$。对任意长度为 $`l`$ 的可测集合 $`B`$，
```math
\int_B g(x)\,dx\le\int\min(f(y),l)\,dy
=\int_{I_l}\widetilde g(x)\,dx ,
```
其中 $`I_l`$ 是相应端点起的长 $`l`$ 区间。故对任意实数 $`b`$，通过取 $`\sup_B\int_B(g-b)`$ 得 $`\int(g-b)_+\le\int(\widetilde g-b)_+`$。总积分相等，分段线性凸函数逼近即给所有连续凸函数的结论。

对 (1) 沿 $`i`$ 压到初始区间，$`\mathcal A_i,\mathcal L_i,|H|`$ 不变，其余 $`\mathcal L_j`$ 不减。因此只需证明 $`H=\{0\lt x_i\lt f(x_{\widehat i})\}`$ 的情形。**不对 $`f`$ 作任何单调性假设。**

## 3. 法向损失：任意可测截面，不限矩形

令 $`m=n-1`$，在单位面上用 $`y`$ 表示除 $`i`$ 外的坐标。记 $`g(y)=\partial_i w(1,y)`$，$`\bar g=F-Q`$（Euler 公式），以及
```math
h_p(v)=\left(1-\frac1p\right)\frac{1-v}{v}[1-(1-v)^p],\quad 0\lt v\le1 .
```
对任意可测 $`S\subset(0,1)^m`$，令 $`v_j`$ 是它在 $`j`$ 方向的截长。则
```math
\int_S(\bar g-g)\,dy\le
\sum_{j\ne i}q_j\int v_j h_p(v_j)\,dy_{\widehat j}.
\qquad (2)
```
零长处按连续延拓取零。此式对任意 $`p\ge1`$ 成立；当 $`p=1`$ 时两侧为零。

**第一步，取最坏排列。** $`g`$ 逐坐标非增，逐轴将 $`S`$ 压到顶端使左侧不减。函数 $`v h_p(v)=(1-1/p)[(1-v)-(1-v)^{p+1}]`$ 凹，故由 §2 右侧不增。每次压缩保留先前各轴的向上封闭性，因为嵌套截线变成同向嵌套区间。于是只需检验上集，补集 $`N`$ 为下集，截长 $`l_j=1-v_j`$。

**第二步，把下集坐标独立化。** 置 $`\xi=1-1/p,\ c=a_i^{1/p},\ \lambda_j=a_j/a_i`$，则
```math
b(y)=c-g(y)=c\Big[1-\Big(1+\sum_{j\ne i}\lambda_j y_j^p\Big)^{-\xi}\Big].
```
这是非减凹函数作用在非负坐标贡献之和上，因此有递减差分。用独立均匀变量 $`U_j`$，
```math
\int_N b(y)\,dy\ \ge\;
\int_N\mathbb E\,b\big((U_jl_j(y_{\widehat j}))_{j\ne i}\big)\,dy .
```
理由是逐个用 $`U_jl_j`$ 替换第 $`j`$ 个输入。固定其他原始坐标和先前抽到的均匀数，$`y_j`$ 在长度 $`l_j`$ 的初始区间内均匀。已经替换的其他输入随 $`y_j`$ 非增，尚未替换的固定不动。把两个独立的 $`y_j`$ 样本交换配对，递减差分说明原配对的和不小于交换后的和。取平均即可。所有 $`l_j`$ 均在原始下集上计算。

**第三步，分摊。** 记 $`Z=\sum_j\lambda_j U_j^p`$，$`B_j=b(U)\lambda_j U_j^p/Z`$，在 $`Z=0`$ 时置零。由凹函数在零点取零，
```math
b(Ul)\ge\sum_j B_j l_j^p,\qquad
\sum_j B_j=b(U),\qquad \mathbb E B_j\le\xi q_j.
```
最后一步因为
```math
B_j=c\lambda_j U_j^p(1+Z)^{-\xi}
\frac{(1+Z)^\xi-1}{Z},\qquad (1+Z)^\xi-1\le\xi Z.
```
于是
```math
\int_S(\bar g-g)=|N|\,\mathbb E b(U)-\int_N b
\le \sum_j\mathbb E B_j\int l_j(1-l_j^p)\,dy_{\widehat j},
```
正是 (2)。当 $`1\le p\le2`$ 时，有更便于用熵支付的估计
```math
h_p(v)\le(p-1)(1-v)\le-\log v .
\qquad (3)
```

## 4. 沿立方体壳求导

对 §2 的 $`i`$ 向下图 $`H`$，写 $`H_t=H\cap(0,t)^n`$。目标是 $`\mathcal J_i(H_t)`$ 关于 $`t`$ 非减。令 $`y=x_{\widehat i}`$。每个固定 $`t\gt0`$ 的面都缩放到单位面。

**法向面 $`x_i=t`$。** 令 $`S=\{u\in(0,1)^m:f(tu)\gt t\}`$。$`\mathcal A_i(H_t)`$ 在这一面的导数贡献为 $`t^m\int_S g`$，体积项为 $`-t^m F |S|`$，$`\mathcal L_i`$ 的贡献为 $`t^m|S|(1+\log t)`$。对 $`j\ne i`$，$`\mathcal L_j`$ 在这张面上的贡献为 $`t^m(|S|\log t+\int v_j\log v_j)`$。所以 (1) 右侧定义的整个差值在此面贡献，除以 $`t^m`$ 后是
```math
\int_S (g-\bar g)-\sum_{j\ne i}q_j\int v_j\log v_j\ \ge0
```
（由 (2)、(H)；若 $`p\le2`$ 可以用 (3)）。

**切向面 $`x_k=t,\ k\ne i`$。** 用 $`u`$ 表示去掉 $`i,k`$ 后缩放的 $`n-2`$ 个坐标。在该面上记
```math
r(u)=\min\big(1,f(y_k=t,y_{\widehat k}=tu)/t\big),
\qquad B=\{(z,u):0\lt z\lt r(u)\}.
```
这里 $`z`$ 是缩放后的 $`i`$ 坐标，$`B`$ 视作 $`n-1`$ 维下图。此面 $`\mathcal A_i`$ 的导数贡献除以 $`t^m`$ 恰为 $`\int_{\{r\gt0\}}w(r,1,u)`$，坐标按 $`i,k,`$ 其余的顺序书写。对 $`j\ne k`$，$`\mathcal L_j`$ 的相应贡献为 $`|B|\log t+\mathcal L_j(B)`$。对 $`j=k`$，增长截线处的长度至多 $`t`$，故其熵导数贡献**至多** $`(1+\log t)|B|`$，乘以 $`-q_k`$ 后给出下界。体积项贡献 $`-F|B|`$。所有 $`\log t`$ 项抵消，故切向面的差值贡献除以 $`t^m`$ 后至少为
```math
\int_{\{r>0\}} w(r,1,u)\,du
-(F+q_k)|B|+Q\mathcal L_i(B)
-\sum_{j\ne i,k}q_j\mathcal L_j(B).
\qquad (4)
```

**这些导数为何可用？** 对任一截线，截断长度 $`l(t)=\int_0^t\mathbf1_H(\ldots,s,\ldots)\,ds`$ 绝对连续、非减，$`\psi(l)=l\log l`$ 的导数在 $`l\gt0`$ 时为 $`(1+\log l)l'`$，在 $`l=0`$ 时几乎处处为零。链式法则在零点可由截去对数奇性再取极限证明：在 $`[0,T]`$ 上导数绝对积分由 $`\int_0^T|1+\log v|\,dv`$ 控制。对外层积分 $`\int_{(0,t)^{n-1}}\psi(l(t))`$，每个底点自 $`t_0=\max x_{\widehat j}`$ 起参与，写成在 $`t_0`$ 的入口值加从 $`t_0`$ 到 $`t`$ 的导数积分，分别按最大坐标分片和用 Fubini，即得上述各面项。$`\mathcal A_i`$ 同理，对 $`f\gt0`$ 使用 $`w(\min(t,f),y)`$，其内导数有界；在 $`f=0`$ 处始终为零。由此各项局部绝对连续且在 $`t\downarrow0`$ 时趋于零，所有公式仅要求几乎处处的 $`t`$，不要求原集合在指定面上有经典迹。

## 5. 切向递归：把一行拆成合并行与投影项

这一步对所有有限 $`p\ge1`$ 都适用，指数限制只出现在法向估计。固定 §4 的第 $`k`$ 个切向面，记 $`D=\{u:r(u)\gt0\}`$。将第 $`k`$ 坐标并入第 $`i`$ 坐标：
```math
w'(z,u)=w(z,z,u),\qquad G(u)=w'(1,u),\qquad
\theta=\frac{a_k}{a_i+a_k}.
```
$`w'`$ 是低一维的同指数对角幂范数。其面平均和边际记为 $`F',q'_j`$，令 $`Q'=\sum_{j\ne i,k}q'_j`$。沿第 $`k`$ 坐标分部积分得
```math
F'=F+q_k,\qquad
q'_j=q_j-D_j,\qquad
D_j=-\mathbb E[U_k U_j\partial_{kj}w(U)]\ge0\quad(j\ne i,k).
\qquad (5)
```
最后一个符号由混合偏导非正得到。定义 $`K=Q-Q'=q_k+\sum_{j\ne i,k}D_j`$。在 $`x_i=x_k=1`$ 时，$`\partial_k w(1,1,u)=\theta\partial_z w'(1,u)`$，故
```math
\begin{aligned}
\theta(F'-Q')&=\mathbb E_u \partial_k w(1,1,u)\\
&=2q_k-\sum_{\ell\ne k}\mathbb E[U_k U_\ell \partial_{k\ell}w(U)]\\
&\ge K+q_k>K .
\end{aligned}\qquad (6)
```
第二行先积分 $`\partial_k(U_k^2\partial_k w)`$，再用 Euler 齐次公式对第 $`k`$ 坐标求导。所有公式在 $`p=1`$ 时按线性函数直接计算；$`p\gt1`$ 时在坐标正的区域积分再取端点极限，固定 $`x_i=1`$ 保证所需乘积可积。

### 5.1 投影项的下界

对 $`j\ne i,k`$，记 $`L_j=L_j(u_{\widehat j})`$ 为 $`D`$ 的第 $`j`$ 向截长。则
```math
\int_D G\,du
\ge F'|D|-\sum_{j\ne i,k}q'_j\int_D(1-L_j)\,du .
\qquad (7)
```

先把 $`D`$ 沿各轴压到底部。因为 $`G`$ 逐坐标非减，左侧下降；又因 $`\int_D L_j=\int L_j^2\,du_{\widehat j}`$，§2 表明每一项 $`\int_D(1-L_j)`$ 不增，故右侧上升。于是只需证明下集情形。

$`G`$ 的不同坐标混合偏导非正，有递减差分。沿用 §3 的逐坐标独立化论证，得
```math
\int_D G(u)\,du\ge \int_D\mathbb E\,G((U_j L_j)_j)\,du .
```
对每组固定的独立均匀数 $`U_j`$，在 $`U`$ 处用 $`G`$ 的凸支撑平面，
```math
G((U_j L_j)_j)\ge G(U)-\sum_j U_j\partial_jG(U)(1-L_j).
```
取平均即得 (7)。此处 $`U`$ 只表示合并后剩下的自由坐标。

### 5.2 用投影项支付归纳差额

有一个精确的混合恒等式：
```math
w(r,1,u)^p=(1-\theta)w'(r,u)^p+\theta G(u)^p .
```
取幂平均下界得 $`w(r,1,u)\ge(1-\theta)w'(r,u)+\theta G(u)`$。将 (4) 减去 $`(1-\theta)\mathcal J'_i(B)`$，其中 $`\mathcal J'_i`$ 按低一维的 $`w'`$ 定义，再除以 $`\theta`$，所得至少为
```math
\begin{aligned}
&\int_D G-F'|B|+(Q'+K/\theta)\mathcal L_i(B)
-\sum_{j\ne i,k}(q'_j+D_j/\theta)\mathcal L_j(B)\\
&\qquad\ge
\int_D G-F'\int_D r(1-\log r)\,du
+\sum_{j\ne i,k}q'_j\int_B-\log \ell_j(B).
\end{aligned}\qquad (8)
```
这里 $`\ell_j(B)`$ 表示在 $`B`$ 内过当前点的截长。由于 $`B`$ 在单位盒内，各 $`\mathcal L_j(B)\le0`$，故第二步可用 (6) 将 $`Q'+K/\theta`$ 换成 $`F'`$，并丢掉 $`D_j/\theta`$ 的非负贡献。

几乎处处 $`\ell_j(B)\le L_j`$。用 (7)，再沿 $`i`$ 方向积分，(8) 的末行不小于
```math
\begin{aligned}
&(F'-Q')\int_D (1-r+r\log r)\,du\\
&\qquad+\sum_{j\ne i,k}q'_j\int_D
\left(L_j-r+r\log\frac{r}{L_j}\right)\,du\ \ge0 .
\end{aligned}
```
因为 $`F'\ge Q'`$，两个括号分别为 $`\psi(r)`$ 和 $`L_j\psi(r/L_j)`$，其中 $`\psi(x)=1-x+x\log x\ge0`$。零截长只发生在 $`D`$ 内的零测集上。若合并后没有自由坐标，零维积分按单点质量 1 理解，空和为零。

由归纳假设 $`\mathcal J'_i(B)\ge0`$，切向贡献 (4) 非负。法向面由 (2) 和 (H) 已得非负，故 $`\mathcal J_i(H_t)`$ 非减。从 $`t=0`$ 积分到能包住 $`H`$ 的尺度，即证 (1)。

## 6. 证明范围

- 个别方向可以采用不同指数，有限正和按各自指数逐项检验 (H)。切向递归不需为每个维度再付一次指数损失。
- 对一般集合，压缩仅用于单行差值估计；没有假定一次压缩可以同时降低所有方向的原始费用。
- (H) 失败只表示本充分性证明的法向步骤不能直接沿用，不能凭此断言盒子不最优。实际反面仍要构造[严格胜过所有盒的竞争体](../norm-frontier/long-cycle.md)。

## 7. 有界集合的单行余量：端点也能保留一份线性成本

设 $`L(x)=\sum_\ell |x_\ell|`$，用上标表示 (1) 的单价。若 $`w`$ 的系数全正且满足 (H)，存在只依赖这一行的 $`\varepsilon_w\gt0`$，对每个有界可测 $`H\subset (0,\infty)^n`$ 有
```math
\boxed{\quad\mathcal J_i^w(H)\ge\varepsilon_w\mathcal J_i^L(H).\quad}
\qquad (9)
```
这是单行**差值**的比较，不需要 $`w-\varepsilon_w L`$ 仍为范数或在正象限逐坐标非减。对正和可按各项相加。证明仍对维数归纳，一维两侧恒为零，可取余量为 1。

**压缩。** 取 $`\varepsilon_w\le2\min_j q_j`$，则差值中的 $`j\ne i`$ 的熵系数是 $`-(q_j-\varepsilon_w/2)\le0`$。故按 §2，证明 (9) 时仍能先沿 $`i`$ 压到底。

**法向面。** 当 $`p\gt1`$，在 §3 中 $`\mathbb E B_j\lt\xi q_j`$ 严格成立，因为 $`0\lt\xi\lt1`$、$`Z\gt0`$ 且 $`U_j\gt0`$ 几乎处处，所用的 Bernoulli 不等式严格。故 (2) 中每个 $`q_j`$ 都能直接换成 $`\widehat q_j=\mathbb E B_j/\xi`$。若 $`p=1`$ 则 $`g`$ 恒定，直接取 $`\widehat q_j=0`$。法向贡献由 (H) 至少为
```math
\sum_{j\ne i}(q_j-\widehat q_j)\int -v_j\log v_j .
```
线性行的对应贡献恰为 $`\frac12\sum_{j\ne i}\int -v_j\log v_j`$，故只需 $`\varepsilon_w\le2\min_{j\ne i}(q_j-\widehat q_j)`$。

**切向面。** 记 (4) 为 $`T_w`$。§4 对第 $`k`$ 个坐标的增长熵用了上界；实际切向导数除以 $`t^m`$ 后为 $`T_w+q_k Z_k`$，其中 $`Z_k\ge0`$ 与单价无关。具体是新进入的截面 $`B`$ 上，积分原第 $`k`$ 向截线在 $`(0,t)`$ 内的长度除以 $`t`$ 后的负对数。沿该方向的截长几乎处处增长时为正，§4 的可积性说明该余量对几乎每个 $`t`$ 有限。线性行相应为 $`T_L+\frac12 Z_k`$。

回到 (8)，保留 $`Q'+K/\theta`$ 项，不把它放大到 $`F'`$。再用 (7)，丢掉非负的 $`D_j`$ 贡献和 $`L_j-r+r\log(r/L_j)`$ 项，得到
```math
T_w\ge (1-\theta)\mathcal J_i^{w'}(B)
+\int_D[A(1-r)+K r\log r]\,du ,
\qquad A=\theta(F'-Q').
```
由 (6)，$`A\ge K+q_k`$，而 $`K\ge q_k`$。因此方括号减去 $`2q_k[1-r+\tfrac12 r\log r]`$ 后至少为 $`(K-q_k)(1-r+r\log r)\ge0`$。线性行则直接代入 (4)，得
```math
T_L=\mathcal J_i^{L_{n-1}}(B)
+\int_D[1-r+\tfrac12 r\log r]\,du ,
```
其中 $`L_{n-1}`$ 是低一维的一范数。合并 $`k`$ 后，线性行会多一个 $`|x_i|`$，但它在 $`\mathcal J_i`$ 中恒相消。括号内非负，归纳后只须
$`\varepsilon_w\le\min(2q_k,(1-\theta_k)\varepsilon_{w'_k})`$，这里 $`w'_k`$ 为合并第 $`k`$ 坐标后的行，$`\theta_k=a_k/(a_i+a_k)`$。

综上，可以递归选取
```math
\varepsilon_w=\min_{k\ne i}
\big\{2(q_k-\widehat q_k),\ (1-\theta_k)\varepsilon_{w'_k}\big\}>0 .
```
对每个面逐项比较再积分，就得到 (9)。即便 (H) 在某个 $`0\lt v\lt1`$ 取等，严格的 Bernoulli 余量仍在。这里的系数依赖行参数和维数，不主张对所有矩阵一致。

### 7.1 从有界截长到原集合，先消掉熵再取极限

在最佳盒已归一化的坐标中，写 $`P_L`$ 为各方向全取位置权 $`L`$ 的周长，$`C_L=n(n+1)/2`$ 为单位盒对应的单位费用。对有限正和可把行内各项的余量相加。令
```math
\mu=\min_i\min_{L(x)=1} w_i(x)>0,\qquad
\varepsilon=\min\left\{\mu/2,\ \min_i\varepsilon_{w_i}\right\}.
```
由线性行的 (1)，将各行的余量减到共同的 $`\varepsilon`$ 不破坏 (9)。

假定 $`P(E)\lt\infty`$，则 $`P_L(E)\le P(E)/\mu\lt\infty`$。对 §1 中的各截断象限 $`H_{\sigma,R}`$，设
```math
B_w(R)=\sum_{\sigma,i}\mathcal A_i^{w_i}(H_{\sigma,R}),\qquad
B_L(R)=\sum_{\sigma,i}\mathcal A_i^L(H_{\sigma,R}),\qquad
V_R=|E\cap(-R,R)^n|.
```
在每个有限 $`R`$ 上先将 (9) 对所有行与象限求和。两边分别由各自的流量平衡消去全部熵项，得到
```math
B_w(R)-C V_R\ge\varepsilon[B_L(R)-C_L V_R].
```
沿每条射线，截断后的总长随 $`R`$ 非减，且趋向原射线的总长；各单价逐坐标非减。因此 $`B_w(R),B_L(R)`$ 分别单调趋向用**完整射线**截长计算的 $`B_w,B_L`$，且由 §1 分别不超过 $`P(E),P_L(E)`$。令 $`R\to\infty`$，便有
```math
B_w-C V\ge\varepsilon(B_L-C_L V),\qquad V=|E|.
\qquad (10)
```
不在这个极限中单独处理熵积分，也不向截断盒的人造端面收取任何费用。

### 7.2 补回完整射线上的所有端点

在一条原始的非空坐标射线上，固定其余坐标 $`y`$，取非负径向坐标。忽略零测集后，截面为有限个区间的并。令 $`v`$ 为最远端，$`s`$ 为**未截断的总长**，$`T`$ 为除 $`v`$ 以外的所有严格正的截面端点。则
```math
v-s\le\sum_{t\in T}t .
```
因为左侧是最初空段和中间各空隙的长度之和，每一段正长空隙都可由其右端坐标控制。于是该射线的线性实付费用减去截长费用为
```math
L(v,y)-L(s,y)+\sum_{t\in T}L(t,y)
=(v-s)+\sum_{t\in T}L(t,y)\le2\sum_{t\in T}L(t,y).
```
非线性行的对应差额则因 $`w_i(v,y)\ge w_i(s,y)`$，至少为 $`\mu\sum_{t\in T}L(t,y)`$。原点径向坐标 $`t=0`$ 若是整线上的真跳点，只另计一次，其非线性费用也至少是线性费用的 $`\mu`$ 倍；若两边都有相同内侧迹则不计费。逐线积分并求和即得
```math
P(E)-B_w\ge(\mu/2)[P_L(E)-B_L]\ge\varepsilon[P_L(E)-B_L].
```

与 (10) 相加，得到 $`P(E)-C V\ge\varepsilon[P_L(E)-C_L V]`$。对位置一范数使用[立方体定量稳定性](../research-next/cube-stability.md)，其中 $`L(1,\ldots,1)/n=1`$，再把对角换元还原。原坐标中，设 $`B_*`$ 是与 $`E`$ 等体积、居中且比例最优的轴平行盒，$`\alpha=|E\triangle B_*|/|E|`$。对角换元保持该比例和单位费用，故
```math
\boxed{\displaystyle
\frac{P(E)}{|E|}-C
\ \ge\ \frac{\varepsilon(n-1)}{4n(1+\alpha/2)^{1/n}}\,\alpha^2 .}
```
特别地，满足 (H) 时，包括其端点，等体积最优形状唯一到零测差异。这里 $`\varepsilon`$ 由归一化后的行参数确定，不主张它是最优系数。
