# 四列的纪录下界都达到三分之一

[锯齿问题的起点](ring-slope.md) · [固定输入的短窗口](ring-tooth-window.md) · [第二支的无穷子列](ring-tooth-flow.md)

讨论[原首点](ring-edge-generator.md)和[两列临界系数](ring-edge-powers.md)，不把固定几何输入和辅助模型混在一起。设 $`K_h`$ 为代数数和深度至多 $`h`$、任意权重的全部收敛多重 ζ 生成的域。设
```math
 \Delta(Y)=\min\{h:Y\text{ 代数于 }K_h\},\qquad
 M_A(N)=\max_{1\le n\le N}\Delta(A_n).
```
$`\Delta`$ 问一个系数最少要动用几重求和，$`M`$ 问**到现在出现过的最深一项**。例如 $`C_{23}`$ 到 $`C_{26}`$ 的深度是 $`8,7,8,9`$，纪录则是 $`8,8,8,9`$。

## 1. 原始 Airy 输入：不再受权重 96 的计算终点限制

| 目标 | 不限展开阶的结论 | 证明 |
|---|---|---|
| 首点 $`C`$ 和位置 $`s`$ | 对每个 $`d\ge2`$，在 $`3d+1`$ 到 $`3d+6`$ 之间至少一次达到深度 $`d`$ 或更高 | [六步复位](ring-tooth-window.md) |
| 第一临界列 $`a`$ | 对每个 $`d\ge2`$，在 $`3d+2`$、$`3d+4`$ 中至少一处达到深度 $`d`$ 或更高 | [两步复位](ring-tooth-window.md) |
| 第二临界列 $`b`$ | $`d=3^k`$ 或 $`2\cdot3^k`$，$`k\ge1`$ 时，$`b_{3d+2}`$ 至少需要 $`d`$ 重 | [Laurent 系数公式](ring-tooth-flow.md) |

**纪录定理。** 对原始四列的每一列都有
```math
 \boxed{\displaystyle \liminf_{N\to\infty}\frac{M_A(N)}{N}\ge\frac13
 \quad (A=C,s,a,b).}
```
前三列由表中短窗口得到 $`M_A(N)\ge N/3-O(1)`$。第二临界列先从四批共 4,321 个周期入口得到 $`50/151`$，再由[特殊余数类的两项消去](ring-tooth-last.md)得到 $`M_b(N)\ge N/3-O(\sqrt N)`$。因此四列各自的 $`\limsup\Delta(A_n)/n`$ 也都至少是 $`1/3`$。这些只是**单侧下界**；既未证明每一项都按这个比例增长，也没有排除纪录增长更快。

**一百重的实例。** 首点和位置在第 301、303 阶中至少一处同时达到；第一临界列在第 302、304 阶中至少一处达到；第二临界列明确是 $`b_{302}`$ 已达到。这里都只说“至少一百重”，没有排除更早出现。

## 2. 两个关键步骤

[模 3 变形](ring-tooth-residue.md)把原始形式展开中无穷多的泰勒系数压进一个参数 $`u`$。对实际的有理读数，$`u=1`$ 对应最早可能命中的展开阶；从 $`u=1`$ 起连续消失多少次，就决定了要往后找多远。最初只知道一阶变分在某些深度非零，靠整个多项式的次数已能给四列 $`1/5`$ 的纪录下界。

[短窗口证明](ring-tooth-window.md)再进一步：首点和第一支看起来次数随 $`d`$ 增长的两个多项式，实际在模 3 后都只剩 $`u(1-u)`$ 的倍数。这个倍数有时会是零，遇到这种深度就改用下一层检测器。第二支多出一种带权间隙，不能照搬同一个消去；[单变量 Laurent 商](ring-tooth-flow.md)转而证明了沿 3 的幂取样时，完整的分子状态每四步重复。

**最后的差距。** 对第二支改用 $`v=1/U-1`$，只保留指数模 3 余 2 的项。前两种坐标响应的干扰会全部消失。再选择 $`d=m(9q-1)`$，其中 $`q`$ 是 3 的幂、$`m`$ 是正奇数且 $`4m\lt q`$。目标读数的常数项只剩两项，合计模 3 等于 2，永不为零。取 $`q`$ 在 $`\sqrt N`$ 的量级，就能在不超过 $`N`$ 的位置找到离 $`N/3`$ 只差 $`O(\sqrt N)`$ 的深度。

## 3. 两种不同的辅助模型

* [固定四次输入](ring-tooth-tangent.md)：保留首点递推，将输入换为 $`1+t+35t^3+245t^4`$。从权重 10 起的**每一项**都至少需要锯齿公式给出的深度。证明用[有限极点法](ring-tooth-poles.md)，只需验证 72 维和 128 维两个线性系统的消去多项式。还能给出同样满足结论、任意逼近原最高权函数的一族输入，但不能据此对极限断言非零。
* [两条直线间隙的乘积](ring-tooth-upper.md)：按两条斜率的乘积将输出分层，在指定层及此前各层之和上，锯齿公式给出的是**恰好需要的深度**。把更高层全部放回来则尚无同样的普通多重 ζ 上界。

**后续进展：** [上界研究](ring-ceiling-guide.md)给出 $`100\le\Delta(b_{302})\le148`$，并在一个平衡双间隙模型中证明逐项极限为 $`1/3`$。原四列还未取得相配的上界。

## 4. 仍缺的证明和复算

原始四列在权重 $`8`$ 及 $`10\le w\le37`$ 的逐项深度已知；在 $`38\le w\le96`$ 有[逐项下界](ring-slope-teeth.md)。本页的无穷结果不将有限精确公式直接外推。要证明极限斜率等于 $`1/3`$，仍要排除更深的项；要证明逐项锯齿，还必须消除同一小窗口内不同位置之间的选择。

~~~text
python -B -O verify_ring_tooth_residue.py
python -B -O verify_ring_tooth_window.py
python -B -O verify_ring_tooth_flow.py
python -B -O verify_ring_tooth_last.py
python -B -O verify_ring_tooth_tangent.py
python -B -O verify_ring_tooth_upper.py
~~~

[参数读数](verify_ring_tooth_residue.py) · [六步符号证书](verify_ring_tooth_window.py) · [周期入口与完整切割](verify_ring_tooth_flow.py) · [有限极点](verify_ring_tooth_tangent.py) · [分层](verify_ring_tooth_upper.py) · [第二支终步](verify_ring_tooth_last.py)

不可表示性先对动机多重 ζ 证明，转为真实数值时采用[跨权重的数值 Hoffman 基输入](ring-edge-motivic.md)。不采用它时只保留相应的动机结论。上游的形式化核验不包括本项目的证明和脚本。
