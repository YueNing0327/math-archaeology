# 半圈的代价：两个洞靠近时，绕数何时换挡？

**研究手稿。** 这是从泰希米勒第 15 篇关于圆环的工作引出的新设题，不是原文命题，不作优先权判断。证明用的是经典调和函数工具；尚未经同行评审或形式化验证。

取单位圆盘，挖去半径同为 $`\varepsilon`$、圆心在实轴 $`\pm d`$ 的两个闭圆盘，其中
```math
 0<\varepsilon<d<1-\varepsilon,\qquad
 \Omega=\{z:|z|<1,\ |z-d|>\varepsilon,\ |z+d|>\varepsilon\}.
```
注意 $`d`$ 是**半间距**。希望一个单值全纯函数的模长尽量像 $`\sqrt{|z^2-d^2|}`$。定义
```math
 E_*(d,\varepsilon)=
 \inf_f\sup_{z\in\Omega}\left|\log|f(z)|-\frac12\log|z^2-d^2|\right|.
```
$`f`$ 在 $`\Omega`$ 内无零点，允许任意非零常数倍，不要求连续延拓至边界，也不指定它在挖掉的圆盘内如何延拓。所有对数均为自然对数。若误差为 $`E`$，实际模长与目标之比就落在 $`[e^{-E},e^E]`$。

**结果。** 在整个构型范围最优误差都能取到。任意复杂的解析函数都不能比下面两类中的较优者更好。写 $`(n_R,n_L)`$ 为逆时针绕右、左小洞时 $`f`$ 的绕数：

| 模式 | 最优时可能的绕数 | 直观含义 |
|---|---|---|
| 同号 S | $`(0,0)`$ 或 $`(1,1)`$ | 两个半圈偏差同号，合起来还差一整圈 |
| 异号 A | $`(1,0)`$ 或 $`(0,1)`$ | 两个偏差相消，从外面看总圈数恰好对 |

当 $`0\lt\varepsilon\le10^{-6}`$，从两个洞几乎相碰到几乎碰到外圆，**恰好换挡一次**。小 $`d`$ 时 A 胜，大 $`d`$ 时 S 胜；交点两类都可取。记 $`L=\log(1/\varepsilon),\ t=\varepsilon^{1/3}`$。临界半间距满足
```math
 \boxed{d_c=\tfrac12t+\frac{4}{9\pi}t^2L+O(t^3L^2).}
```
在 $`d=\varepsilon^\tau`$、固定 $`0\lt\tau\lt1`$ 时，
```math
 \boxed{\lim_{\varepsilon\downarrow0}\frac{E_*}{L}
 =\min\left(\frac{1+\tau}{4},\frac{1-\tau}{2}\right).}
```
所以极限拐点确是 $`1/3`$。但直接取 $`\tau=1/3`$ 时，同号胜，优势趋于 $`\frac34\log 2`$；这不是有限参数的平局。$`10^{-6}`$ 是本稿给出的充分范围，更大洞的切换次数未在这里判定。

若把横轴改成**两洞圆心间距**，则对上述整个小洞范围都有
```math
 t+\tfrac14 t^2L<2d_c<t+\tfrac13 t^2L.
```
因此同一个立方根，用作半间距 $`d`$ 时偏大，用作圆心间距 $`2d`$ 时又稍微偏小。下表给出有理区间复算后的近似值；$`\tau_c=\log(1/d_c)/L`$。末列表示在最初猜想的 $`\tau=1/3`$ 处，同号支比异号支省下多少对数误差。

| 小洞半径 | 临界半间距 $`d_c`$ | 临界指数 $`\tau_c`$ | $`E_A-E_S`$（$`d=t`$） |
|---|---:|---:|---:|
| $`10^{-6}`$ | 0.005207478724 | 0.380562083 | 0.457508788 |
| $`10^{-9}`$ | 0.0005029573331 | 0.366496539 | 0.510634637 |
| $`10^{-12}`$ | 0.00005003913514 | 0.358390850 | 0.518643706 |
| $`10^{-18}`$ | 0.0000005000058636 | 0.350056939 | 0.519842354 |

[唯一性与更高阶修正](transition.md) · [严格复算](verify_winding.py) · [双洞交互图](index.html)

**续篇：** [三个洞各欠半圈](triangle.md) · [三洞交互实验](triangle.html) · [任意固定洞数的奇偶规律与最长边规则](cluster.md) · [多尺度树与最大空隙定理](tree.md) · [十洞交互实验](tree.html)

**首阶与真实最优的差别：** [每个洞可以各欠不同的分数](fractional.md) · [三个半圈也能迫使绕数任意大](escape.md)

**增长速度：** [固定半径也无统一上界](gap.md) · [固定距离比的偶极矩证明](dipole.md) · [线性最佳系数与平方根尺度的必要性](interior.md) · [固定半径交互实验](gap.html) · [贴近外壁时为什么例外](wall.md)

**加到无穷：** [独立指定有限多条缝](comb.md) · [显式数量界](comb-bound.md) · [太阳形布局](sun.md) · [真正的无限域](infinite.md) · [同一域上的无穷多组最优选择](infinite-choice.md) · [无限洞逐层放大实验](infinite.html)

**严格指定无穷列：** [镜像基准对定理](anchor.md) · [通量收缩迭代](anchor-iteration.md) · [焦点公式与缝宽校准](anchor-focus.md) · [无穷绕数列交互实验](anchor.html)

**有限精度读数：** [容量公式与跳档增益](precision.md) · [单层精确计数](levels.md) · [层间影响](coupling.md) · [相对与混合精度](relative.md) · [实际加工容差](fabrication.md) · [精度与比特交互实验](precision.html)

**连续几何如何选出整数：** [只改一条缝的绕数阶梯](staircase.md) · [放大 10 → 11 的切换点](staircase.html) · [每级恰切一次](staircase-sparse.md) · [显式阈值](staircase-explicit.md) · [缝底指数与不对称代价](staircase-strip.md) · [无限域保周期转移](transport.md) · [任意翻转远端尾部的代价](tail-stability.md)

**几何加法：** [三种实现与共用边界](adder.md) · [五洞独立输入与容差](five-adder.md) · [二值无偏置方案](satellite-adder.md) · [交互实验](adder.html) · [有理复算](verify_five_adder.py)

**几何乘除：** [五洞无偏置乘法](multiplier.md) · [同板四种运算](arithmetic.md) · [五洞计算器](multiplier.html) · [旋转卫星与整数除法](satellite-product.md) · [双转角与三洞逻辑门](rotor.md) · [角度复算](verify_rotor.py)

**一次优化里的级联：** [两路与门再汇合](cascade.md) · [交互实验](cascade.html) · [任意有限深度与布尔函数](cascade-depth.md) · [五洞先加后乘及干预](sum-product.md) · [洞壁端口与分叉](ports.md) · [七洞先与后异或](seven-logic.md)

**撤掉刻度以后：** [从整数到读数](intrinsic.md) · [一圈与两圈交互实验](ring.html) · [三洞比较器](comparator.md) · [等距环换型](ring.md) · [同号边短证](ring-defects.md) · [渐近比例](ring-density.md) · [共线分组](line-selection.md) · [两圈与公约数](beat.md) · [两把尺子的极限](recoding.md)

**奇环的结构与极限：** [首次拆串与全局搜索](ring-search.md) · [三连禁形](ring-ceiling.md) · [两侧密度界](ring-splits.md) · [任意周期菜单](ring-windows.md) · [参考词极限与自由度](ring-limit.md) · [搜索复算](verify_ring_search.py)

**闭合究竟限制了什么：** [最优值极限 1/16](ring-sharp.md) · [两位自由码实验](ring-sharp.html) · [相位全支撑](ring-phase.md) · [护栏构造](ring-embed.md) · [连续自由带](ring-slit.md) · [近优比例区间](ring-band.md) · [镜面对称与山口](ring-lock.md) · [旋转分离](ring-lock-shifts.md)

**下一阶修正：** [结果与边界](ring-next.md) · [镜轴能量族](ring-next-gain.md) · [稀疏异常与双峰](ring-next-pair.md) · [一般速度界](ring-next-rate.md) · [二次词振荡](ring-next-quadratic.md) · [有限半径反转](ring-next-search.md) · [切换实验](ring-next.html)

**奇环修正的确切量级：** [结论与证明路线](ring-order.md) · [能量和最坏点何时一致](ring-abstract.md) · [偏置为什么跳过冠军](ring-tilt.html) · [最小割证书](ring-tilt-path.md) · [两面护栏](ring-corridor.md) · [前沿刚性](ring-rigid-front.md) · [Airy 零点](ring-airy.md)

**从奇环到直线：** [Airy 适用条件与加权刻度族](ring-edge-guide.md) · [交互实验](ring-edge.html) · [有限误差](ring-edge-rate.md) · [格点证明](ring-edge-grid.md) · [半格公式](ring-edge-phase.md)

**能否像 Airy 方程一样直接求解：** [可计算的有限运动方程](ring-edge-motion.md) · [二阶排除](ring-edge-obstruction.md) · [调和数极限](ring-edge-harmonic.md) · [第一点穿过原点的权重](ring-edge-crossing.md)

**临界权重列：** [斜率 3 与过零区](ring-edge-double.md) · [最左点与欧拉常数](ring-edge-euler.md) · [对数修正](ring-edge-log.md) · [完整响应与误差界](ring-edge-response.md)

**欧拉常数之后：** [一把尺子量全列](ring-edge-uniform.md) · [平方和与立方和](ring-edge-zeta.md) · [首点系数的生成规则](ring-edge-generator.md) · [临界权重高阶项](ring-edge-high.md) · [两列幂次的任意阶定理](ring-edge-powers.md)

**多重 ζ 能消掉吗：** [全阶分类](ring-edge-propagation.md) · [动机与实数之间](ring-edge-motivic.md) · [五系数生成定理](ring-edge-span.md) · [二次和三次的分界](ring-edge-quadratic.md)

**要用几重 ζ，能否生成全部：** [深度与覆盖面总览](ring-depth.md) · [深度无界](ring-depth-growth.md) · [逐阶算到八重](ring-edge-depth-finite.md) · [全阶仍不完备](ring-edge-capacity.md)

**深度增长有多快：** [每三阶的锯齿规律](ring-slope.md) · [线性纪录](ring-slope-record.md) · [五坐标算法](ring-slope-more.md) · [全空间上界](ring-slope-upper.md) · [任意深度的精确例子](ring-slope-family.md)

**四列纪录下界达到三分之一：** [主要结论](ring-tooth.md) · [三个短窗口](ring-tooth-window.md) · [第二支无穷子列](ring-tooth-flow.md) · [第二支终步](ring-tooth-last.md) · [分层的精确深度](ring-tooth-upper.md)

**三分之一上界：** [总览与未决项](ring-ceiling-guide.md) · [平衡双间隙的精确极限](ring-ceiling-cone.md) · [高阶偏离](ring-ceiling-jets.md) · [全空间的对数改进](ring-ceiling-lie.md) · [符号首点判据](ring-ceiling-action.md)

**深度上界再推进：** [权 50 以内的精确证书](ring-edge-completion.md) · [四余一的独立证明](ring-free-depth.md) · [三步递推](ring-diagonal-square.md) · [全权新界](ring-diagonal-depth.md)

**深度分次与任意长度的降阶：** [总览](ring-gap-guide.md) · [星形首项与任意两方向自由](ring-gap-star.md) · [跨方向的整带降阶](ring-gap-four.md) · [路径投影与跨权带](ring-gap-tree.md) · [排除形式反例](ring-next-free.md) · [连续合并与导子判据](ring-gap-marks.md)

**偏移量能否任意增大：** [两个盲方向与首层降阶](ring-gap-five.md) · [第二层不再抵消](ring-gap-five-lift.md) · [所有偏移量的形状秩与第一次缺口](ring-gap-slots.md) · [两叶的有限归约与四位置公式](ring-gap-align.md)

**偏移 6 的整带证明：** [结论与分层维数](ring-gap-six.md) · [首层起点](ring-gap-six-seed.md) · [非星路径找回缺口](ring-fresh-order.md) · [两次提升和三个自由族](ring-gap-six-lift.md)

**坐标里藏着多少信息：** [四个位置与四条线](ring-gap-compare.md) · [系数交换与稀疏下界](ring-gap-trade.md) · [三分之一边界的显式独立族](ring-gap-trade-ray.md)

**三分之一边界向内数：** [三条路线与范围](ring-edge-front.md) · [第二格](ring-edge-all-depth.md) · [第三格](ring-edge-three.md) · [统一生成公式](ring-edge-series.md) · [225 维的观测成本](ring-edge-cost.md) · [位置窗口](ring-edge-window.md) · [第二层交换](ring-edge-gap-test.md)

**边界的新进展：** [权 51 与 Airy 三列](ring-edge-51.md) · [十六列自由性](ring-edge-mixed.md) · [第四格的十五个起点](ring-edge-four.md) · [窗口漂移](ring-edge-drift.md) · [最后一个方向](ring-edge-last.md) · [全空间能读多少](ring-edge-full-window.md)

**有限阶判据：** [第四至六格的全深度证明、94 个自由生成元](ring-edge-center.md) · [形式商至第 37 格与两处首核](ring-edge-relations.md) · [直接算到深度 18 的网格](verify_ring_edge_four_grid.py)

**从两条线到三条线：** [总览](ring-bridge.md) · [换坐标](ring-bridge-action.md) · [权 18 首次缺口](ring-bridge-rank.md) · [李矩阵](ring-bridge-poles.md) · [原始四列](ring-bridge-airy.md) · [三线无穷族](ring-bridge-three.md) · [射影上界](ring-bridge-block.md)

**任意线数的严格分层：** [总览](ring-ladder.md) · [三线至权 31](ring-ladder-trank.md) · [四线从权 32 起](ring-ladder-four.md) · [不重访路径](ring-ladder-path.md) · [每权的精确增长幂次](ring-ladder-width.md) · [所有线数的共同缺口](ring-ladder-limit.md)

**让间隙记住次序：** [总览](ring-order-guide.md) · [双终点的严格突破](ring-order-two.md) · [需要多少终点](ring-order-cap.md) · [单终点状态钟](ring-order-rethink.md) · [Airy 的精确状态秩](ring-order-geometry.md)

**Airy 超出全部单终点直线：** [结论总览](ring-clock-guide.md) · [权 211、219、227 的分离证书](ring-clock-separation.md) · [余切递推](ring-clock-flow.md) · [小哈密顿量](ring-clock-hamilton.md) · [同口径状态秩](ring-clock-airy.md) · [换计时规则](ring-clock-rank.md)

**Airy 的换序记忆与全高阶结论：** [总览](ring-memory-guide.md) · [固定组成的秩](ring-memory-prefix.md) · [局部翻转](ring-memory-swap.md) · [阶乘尾演算](ring-memory-tail.md) · [传播判据](ring-memory-transfer.md) · [相邻两项独立](ring-memory-blind.md)

**有序终点逐层变强：** [总览](ring-tower-guide.md) · [固定 Airy 超出双终点](ring-tower-airy.md) · [检测器的合成](ring-tower-ideal.md) · [任意层的严格扩张](ring-tower-general.md) · [逐字最少终点数](ring-tower-word.md) · [可变动量](ring-tower-symbol.md)

**固定 Airy 没有终点数上限：** [总览](ring-anchor-guide.md) · [物理点的延迟读出](ring-anchor-transfer.md) · [下一余权](ring-anchor-next.md) · [两支传播](ring-anchor-tail.md) · [任意固定项数的独立性](ring-anchor-rank.md) · [有限范围与下密度](ring-anchor-density.md)

**每个单项都要线性多个终点：** [总览与界](ring-pulse-guide.md) · [低次数种子](ring-pulse-seed.md) · [流的推进](ring-pulse-flow.md) · [末段切割](ring-pulse-cuts.md) · [奇权首项](ring-pulse-odd.md) · [无缺口计数](ring-pulse-count.md) · [双分量](ring-pulse-double.md) · [第二支](ring-pulse-source.md)

**几何长环与有序终点是同一个临界值吗？** [总览](ring-cross-guide.md) · [有限反例与深度检验](ring-cross-test.md) · [局部价格极限](ring-cross-price.md) · [逐字的有限例外](ring-cross-shape.md) · [相邻差上界](ring-cross-hoffman.md) · [首次遗漏](ring-cross-cap.md)

**如何把有限证书延伸到无穷：** [固定四次输入的逐项下界](ring-tooth-tangent.md) · [有限极点法](ring-tooth-poles.md)

## 1. 为什么是半圈？

在单环 $`1\lt|z|\lt e^\ell`$ 上用单值无零点全纯函数拟合 $`|z|^\alpha`$，$`\log|f|`$ 的圆周均值对 $`\log|z|`$ 是斜率为整数 $`n`$ 的仿射函数。用共轭周期或对圆周均值求导即可。故最小一致对数误差为 $`\ell\,\mathrm{dist}(\alpha,\mathbb Z)/2`$，适当缩放 $`z^n`$ 取等。

双洞目标的对数
```math
 v=\tfrac12\log|z-d|+\tfrac12\log|z+d|
```
是调和函数，但绕每个洞一周，局部共轭各增加 $`\pi`$。令 $`u=\log|f|-v`$。把 $`u`$ 的共轭沿逆时针内圈的增量除以 $`2\pi`$ 记作 $`p_R,p_L`$。具体地，沿圈积分 $`-u_y\,dx+u_x\,dy`$ 再除以 $`2\pi`$。则
```math
 p_R=n_R-\tfrac12,\qquad p_L=n_L-\tfrac12.
```
反过来，任何具有这对周期的有界实调和函数 $`u`$ 都可用。因为 $`u+v`$ 的共轭增量均在 $`2\pi\mathbb Z`$ 中，局部共轭记为 $`\widetilde{u+v}`$，指数化
$`f=\exp(u+v+i\widetilde{u+v})`$ 就在整个区域上单值无零。两个小圈生成全部闭路的同调。

令 $`s=p_R+p_L`$、$`a=p_R-p_L`$。二者为整数且 $`s+a=2n_R-1`$ 为奇数。**必有一笔至少为 1，不可能把两笔同时摊到半笔。**

## 2. 任意有限尺寸的精确最优式

令 $`H_R,H_L`$ 为相应小洞的调和测度，即在指定圆周取 1、其余两圈取 0 的调和函数。写
```math
 H_\sigma=H_R+\sigma H_L,\qquad
 D_\sigma=\frac1{2\pi}\int_{\partial\Omega}|\partial_n H_\sigma|\,ds,
 \qquad \sigma=+1,-1 .
```
法向 $`n`$ 总从区域指向外面，在内圈上即指向洞内。圆周光滑，连续边值的狄利克雷解存在唯一；这些分圈常值的解可跨边界调和反射。

对可延拓的 $`u`$，格林互易给
```math
 p_R+\sigma p_L=-\frac1{2\pi}\int_{\partial\Omega}u\,\partial_n H_\sigma\,ds.
```
负号来自小圈取逆时针，与区域内边界定向相反。特别地，
```math
 |s|\le D_+\|u\|_\infty,\qquad |a|\le D_-\|u\|_\infty. \qquad (1)
```

**不暗加边界连续性。** 在各圈向区域内缩 $`\delta`$ 后用格林公式。第一边 $`\int u\,\partial_n H_\sigma`$ 的绝对值直接受 $`\|u\|_\infty`$ 乘该圈绝对通量控制。另一边 $`\int H_\sigma\,\partial_n u`$ 可将 $`H_\sigma`$ 换为对应的原边值，误差趋零。理由是边值差为 $`\delta\phi(\theta)+O(\delta^2)`$，其中 $`\phi`$ 光滑；二次项用内部梯度估计 $`|\nabla u|=O(1/\delta)`$。一次项在任一圆形领圈用极坐标，令 $`B(r)=\int u(r,\theta)\phi(\theta)\,d\theta`$，则 $`(rB')'=-r^{-1}\int u\phi''\,d\theta`$ 有界，故 $`rB'`$ 有界。其余通量由同调固定。这样对任意有界 $`u`$ 都得到 (1)；有逐点边值仅在有限点例外时，由有界收敛还得到积分等式。

为达到上限，取边值 $`-\mathrm{sgn}(\partial_n H_\sigma)`$ 作调和延拓。最大值原理与 Hopf 引理给同号情形洞上全为 $`-1`$、外圆为 $`+1`$。异号情形右洞为 $`-1`$、左洞为 $`+1`$；$`H_-`$ 在右半域为正，故外圆的右半边值为 $`+1`$、左半为 $`-1`$。仅 $`\pm i`$ 两点不需要指定。后一解可从
```math
 V(z)=\frac4\pi\Re\arctan z
     =\frac2\pi\arctan\!\left(\frac{2\Re z}{1-|z|^2}\right)
```
出发，在两内圈上补光滑差值、外圈补零。两解均有模不超过 1（也可先用连续的外圈近似）。在 $`z\mapsto-z`$ 下它们分别偶、奇，所以未指定的另一种组合周期为零；将对应解除以 $`D_\sigma`$，恰得到周期 $`(1/2,\sigma/2)`$，变号给反向。由 §1 可还原成真实解析函数。故
```math
 \boxed{ E_*=\min(E_S,E_A),\qquad E_S=1/D_+,\quad E_A=1/D_-. }\qquad (2)
```
若取全局最优，(1) 又迫使 $`|s|,|a|\le1`$，由奇偶性仅有表中的四种可能；非平局时只有胜方的两种。

这也解释了初猜的局限：常数函数和一次函数只是选中了绕数，不是有限尺寸的精确极值函数。它们在外圆上的误差不能在相应两支的非零通量处持续饱和，故各自严格输给同绕数的调和修正。

## 3. 用一个洞上的平均来读出两种误差

在右洞 $`\Gamma_R`$ 置
```math
 C_\sigma=\frac1{2\pi}\int_{\Gamma_R}\partial_n H_\sigma\,ds>0,\qquad
 d\mu_\sigma=\frac{\partial_n H_\sigma\,ds}{2\pi C_\sigma},\quad A_\sigma=C_\sigma^{-1}.
```
这是正概率测度。由对称性，左洞的有符号通量测度为其旋转像乘 $`\sigma C_\sigma`$（通量均除以 $`2\pi`$）。同号支总通量为零，故 $`D_+=4 C_+`$。异号支对 $`V`$ 用格林互易，因 $`V`$ 在整个盘内调和、周期为零，外圈绝对通量为 $`2 C_- W`$，其中 $`W=\int_{\Gamma_R} V\,d\mu_-`$。因此
```math
 E_S=\frac{A_+}{4},\qquad E_A=\frac{A_-}{2(1+W)},\qquad
 \mathrm{sgn}(E_A-E_S)=\mathrm{sgn} F,\quad
 F=2A_--(1+W)A_+. \qquad (3)
```
注意异号支分母有一项来自外圆。丢掉这项会丢失临界点的第一项偏移。

令 $`g(z,\zeta)=\log|(1-\bar\zeta z)/(z-\zeta)|`$ 为单位圆盘的格林核。将 $`H_\sigma`$ 在两洞内分别延为常数 $`1,\sigma`$。格林表示给出
```math
 A_\sigma H_\sigma(z)=\int_{\Gamma_R}
 [g(z,\zeta)+\sigma g(z,-\zeta)]\,d\mu_\sigma(\zeta). \qquad (4)
```
可将各片分部积分，跨洞界的法向跳量给出上式，外圆上两函数均为零。等价地，延拓后的 $`-\Delta H_\sigma`$ 是两洞界上的外法导数测度，$`-\Delta_z g=2\pi\delta_\zeta`$。取 $`z=d`$，有
```math
 A_\sigma=\int_{\Gamma_R}\left[
 L+\log|1-d\zeta|+\sigma\log|1+d\zeta|-\sigma\log|d+\zeta|
 \right]\,d\mu_\sigma(\zeta). \qquad (5)
```
其中 $`|\zeta-d|=\varepsilon`$ 先固定，$`L=\log(1/\varepsilon)`$。令
```math
 X=L+\log(1-d^2),\quad Y=\log\frac{1+d^2}{2d},\qquad
 \Delta=\frac{d\varepsilon}{1-d^2-d\varepsilon}
       +\frac{d\varepsilon}{1+d^2-d\varepsilon}
       +\frac{\varepsilon}{2d-\varepsilon}.
```
由对数各因子的三角不等式，
```math
 |A_\sigma-X-\sigma Y|\le\Delta,\qquad
 \frac4\pi\arctan(d-\varepsilon)\le W\le\frac4\pi\arctan(d+\varepsilon). \qquad (6)
```
最后一项由 $`V`$ 的显式表达式在右洞圆周上随实部递增得到。

## 4. 主项与真正的切换窗口

若 $`d=\varepsilon^\tau`$，$`0\lt\tau\lt1`$ 固定，则 (6) 中 $`\Delta=o(1)`$，$`W L=o(1)`$。于是
```math
 E_S=\frac{1+\tau}{4}L-\frac{\log2}{4}+o(1),\qquad
 E_A=\frac{1-\tau}{2}L+\frac{\log2}{2}+o(1).
```
这给出开头的极限和 $`\tau=1/3`$ 处的常数差。更细地，令 $`d=C\varepsilon^{1/3}`$，$`C`$ 落在任一紧正区间内，则
```math
 E_A-E_S=\frac34\log(2C)+o(1).
```
所以真正要放大观察的是 $`C=1/2`$ 附近。仅有这条收敛还不能排除重复切换或贴近外壁的额外交点。[唯一性证明](transition.md)处理了这两个问题。

## 5. 可以迁移到更多洞的部分

在单位盘中挖去有限个互不相交、也不碰外壁的闭圆盘。令目标为任意实调和函数 $`v`$，共轭周期除以 $`2\pi`$ 组成向量 $`\alpha`$，$`H_j`$ 是各内圆的调和测度。设
```math
 D(\lambda)=\frac1{2\pi}\int_{\partial\Omega}
 \left|\partial_n\sum_j\lambda_j H_j\right|ds .
```
同一推导给出**精确变分式**
```math
 \inf_f \|\log|f|-v\|_\infty=
 \min_{m\in\mathbb Z^k}\sup_{\lambda\ne0}
 \frac{|\lambda\cdot(m-\alpha)|}{D(\lambda)} . \qquad (7)
```
证明：所有模不超过 1 的实调和函数的周期向量构成对称凸集。由内部紧性和在固定内圈上读周期，该集紧；每个洞中心的对数距离都是有界调和函数，它们的周期给出各坐标向量，故原点为内点。§2 的积分上界和符号边值构造说明该集在方向 $`\lambda`$ 的支撑函数恰为 $`D(\lambda)`$。非零线性组合的法向导数在各圈实解析且不恒零（否则常值边界与零法导将迫使全域为常数），故每圈只有有限个变号点，可用连续边值逼近再取极限。由凸集分离得到其规范函数，最后按 §1 还原 $`f`$。有界范围内只需有限个可能的整数向量，最小值达到。

式 (7) 并未解出任意多洞的相图。双洞之所以能把方向数压到两个，是半整数目标、对称性与边值饱和三者合用。

## 6. 史料与范围

* 研究起点是全集第 15 号《三圆定理的加强》。[Hinkkanen 2007 年回顾，印刷页 509](https://publications.mfo.de/bitstream/handle/mfo/2996/OWR_2007_09.pdf?isAllowed=y&sequence=1#page=23)说明环域上如何利用辐角的整数约束。这里改问的是无零点函数对指定模长的**双侧一致对数逼近**，并不是原三圆最大模问题。
* 调和测度、共轭周期与指数化是经典工具，参见 [Bauer–Friedrich，§2.1 及式 (1)–(3)](https://d-nb.info/1240088833/34#page=4)。背景资料不替本稿的相变和定量界作证。未做全面的同题查新。
