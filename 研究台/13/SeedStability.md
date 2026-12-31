# 离双钟边界还差一点，整份条件律能差多远？

[双钟公式](Duality.md) · [名次换算](Rank.md) · [内部随机性的锐边界](Frontier.md)

[双钟公式](Duality.md)给出了最优值和达到它所需的条件律分布。本篇问反过来的定量问题：不用知道系统是怎么生成的，只看它离最优值还差多少，能不能断定各条记录上的**整份概率向量**已经接近指定的分布？

## 1. 两个稳定性估计

记录 $`C`$ 有限，概率为 $`w_c>0`$，给定它时输出 $`X`$ 服从 $`r_c`$，边际为 $`p`$。删去零质量标号后设有 $`k\ge2`$ 个；只有一个时结论平凡。写 $`H=H(p)`$，$`d=H(X\mid C)`$。$`H^*`$ 是让 $`X`$ 成为 $`C`$ 和独立种子 $`U`$ 的函数、保持给定联合律时 $`H(X\mid U)`$ 的最低值。所有对数取自然底。

令 $`G,G'`$ 是相互独立的两组钟，每组有 $`k`$ 个独立的 $`-\log\mathrm{Exp}(1)-\gamma`$ 读数。记

```math
 L(a)=\log\sum_i e^{a_i},\qquad
 \sigma_i(a)=e^{a_i-L(a)},\qquad
 F_p(s)=\min_z\{\mathbb E L(z+sG)-p\cdot z-H\}.
```

取任意 $`s>0`$，以 $`z`$ 表示上式极小点，整体加常数无影响。设

```math
 \varepsilon=F_p(s)-s d+H-H^*,\qquad
 \mu=\operatorname{law}(r_C),\qquad
 \mu_*=\operatorname{law}\big(\sigma((z+G')/s)\big).
```

在概率单纯形上用 $`\ell^1`$ 距离，记 $`W_1`$ 为对所有 Lipschitz 常数不超过一的测试函数，两个平均值之差的绝对值上确界。则存在**只依赖正质量标号数**的常数 $`C_k`$，使

```math
 \boxed{\quad
 W_1(\mu,\mu_*)\ \le\ C_k\min\left\{
          (\varepsilon/s)^{1/k},\quad
          \varepsilon^{\,1/[2(k-1)]}\right\} .
 \quad}\tag{1}
```

第一项在固定 $`s`$、$`k>2`$、余量很小时更强；第二项在 $`s`$ 很小时不必除以 $`s`$。两项都不要求 $`p`$ 的最小坐标有统一正下界，也不要求记录数有界于某个预先指定的数。选择 $`F_p'(s)=d`$ 时，$`\varepsilon`$ 正是 $`H-H^*`$ 超过给定 $`p,d`$ 下确界的部分。

这里比较的是按记录实际概率观察到的向量分布，不是要求在两个不同记录空间上逐行配对，也不是总变差逼近连续分布。

## 2. 把任意种子的优化换成一个非负函数

对每条记录选一组实数 $`b_i(c)`$。有限线性规划对偶给出

```math
 H^*=\max_b\mathbb E\,b_X(C),\qquad
 \sum_c w_c b_{f(c)}(c)\le H(f(C))\quad\text{对每个固定函数 }f.
```

事实上，将种子按所用的固定函数合并，原问题就是以概率权混合这些函数，逐行复现 $`r_c`$，使平均熵最小。逐行等式已保证权和为一，相应的乘子写成 $`w_c b_i(c)`$ 即得对偶。可保留全部函数：若某格条件概率为零，用到该格的函数不可能在原问题有正权。

取一份最优 $`b`$。对偶约束等价于

```math
 \Delta(a):=L(a)-\mathbb E_C\max_i(a_i+b_i(C))\ \ge\ 0
                  \qquad(a\in\mathbb R^k).
```

这是因为 $`H(f(C))=\inf_a[L(a)-\mathbb E\,a_{f(C)}]`$，再对每个 $`a`$ 逐记录取最大。$`\Delta`$ 对整体平移不变。

记 $`\widehat r_c=\sigma((z+b(c))/s)`$，$`\widehat\mu=\operatorname{law}(\widehat r_C)`$。这里的向量未必有原边际。直接分账有

```math
 \boxed{\qquad
 \varepsilon=\mathbb E_G\Delta(z+sG)
              +s\,\mathbb E_C D(r_C\Vert\widehat r_C).
 \qquad} \tag{2}
```

确实，固定 $`c`$，$`\mathbb E_G\max_i(z_i+b_i(c)+sG_i)=sL((z+b(c))/s)`$。用这一式展开右侧，两个含 $`sL`$ 的项相消，余下的正是左侧。于是

```math
 W_1(\mu,\widehat\mu)\le\mathbb E\|r_C-\widehat r_C\|_1
                         \le \sqrt{2\varepsilon/s}.
```

难点在第一笔：它测量的是一批最大值的误差，如何恢复整份向量？

## 3. 消去最大值，导数恰好补足概率密度

令 $`m=k-1`$，用末坐标作参照。对 $`a\in\mathbb R^m`$ 写

```math
 \rho(a)=\sigma\!\left(\frac{z-(a,0)}s\right),\qquad
 Y_j=b_k(C)-b_j(C),\qquad Y_j^*=G'_k-G'_j\quad(j\le m).
```

因此 $`\rho(Y)`$ 与 $`\rho(Y^*)`$ 的律分别是 $`\widehat\mu`$ 和 $`\mu_*`$。令

```math
 \mathcal T=\partial_1\cdots\partial_m
                  (\partial_1+\cdots+\partial_m).
```

给定在单纯形邻域 $`k`$ 次连续可微的实函数 $`f`$，置 $`B=f\circ\rho`$。有精确读数

```math
 \boxed{\quad
 \int f\,d(\mu_*-\widehat\mu)
 =\int_{\mathbb R^m}\Delta((a,0))\,\mathcal T B(a)\,da .
 \quad} \tag{3}
```

并且用 $`\|f\|_{[k]}`$ 表示单纯形上所有一至 $`k`$ 阶偏导绝对值的最大值，则

```math
 \boxed{\quad
 \left|\int f\,d(\mu_*-\widehat\mu)\right|
           \le \frac{C_k}{s}\,\varepsilon\,\|f\|_{[k]} .
 \quad}\tag{4}
```

这一步的常数不随测试函数支撑靠近单纯形的边界而变坏。

**先看导数。** 令

```math
 V_i=u_i\left(\partial_{u_i}-\sum_{\ell=1}^k u_\ell\partial_{u_\ell}\right).
```

对 $`f(\rho(a))`$ 求 $`\partial_j`$ 相当于对 $`f`$ 作 $`-V_j/s`$ 再代入 $`u=\rho(a)`$。把前 $`m`$ 个偏导相加则相当于 $`V_k/s`$，因为在单纯形上 $`\sum_i V_i=0`$。所以 $`\mathcal T`$ 恰用到每个指标一次。不同指标接续作用，每次都能多提出一份 $`u_i`$：若已有 $`\prod_{j\in J}u_j`$，而 $`i\notin J`$，则

```math
 V_i\left(\left(\prod_{j\in J}u_j\right)h\right)
 =\left(\prod_{j\in J}u_j\right)u_i
   \left(\partial_{u_i}h-\sum_\ell u_\ell\partial_{u_\ell}h-|J|h\right).
```

从而

```math
 |\mathcal T B(a)|\le C_k s^{-k}\|f\|_{[k]}\prod_{i=1}^k\rho_i(a).
```

另一方面，$`(z_j-z_k+s(G_j-G_k))_{j\le m}`$ 的联合密度恰为

```math
 w(a)=m!\,s^{-m}\prod_{i=1}^k\rho_i(a).
```

事实上，令 $`T_i`$ 为独立单位指数变量，$`G_i=-\log T_i-\gamma`$。比值 $`(T_j/T_k)_{j\le m}`$ 的密度是 $`m!/(1+\sum t_j)^k`$，由固定 $`T_k`$ 后积分即得。将这些比值换成 $`a_j=z_j-z_k-s\log t_j`$ 就是上式。故 $`\mathcal T B`$ 绝对可积，连乘 $`1+\|a\|_1`$ 也可积。由 (3) 和 $`\Delta\ge0`$ 可直接按 $`w`$ 比较，得 (4)。

**证明 (3)，包括无穷远的边界项。** 记 $`S=\sum_{j\le m}\partial_j`$，则 $`SB=(V_k f)\circ\rho/s`$。当任意一个坐标趋于负无穷，$`\rho_k\to0`$；当所有坐标同时趋于正无穷，$`\rho\to e_k`$。两种情况下 $`SB\to0`$。因此在下方矩形上对各坐标积分，得

```math
 \int_{\{a_j\le y_j\ \forall j\}}\mathcal T B(a)\,da=SB(y),
 \qquad \int_{\mathbb R^m}\mathcal T B(a)\,da=0.
```

第一式可先从共同下界 $`-R`$ 积起，含下界的各个角点都消失。令
$`M_y(a)=\max(0,\max_{j\le m}(a_j-y_j))`$。按高度分层并用上两式，

```math
 \int M_y(a)\mathcal T B(a)\,da
     =-\int_0^\infty SB(y+t\mathbf1)\,dt
     =B(y)-f(e_k).
```

绝对可积性由 $`M_y(a)\le\|a\|_1+\|y\|_1`$ 保证。最后

```math
 \max_i((a,0)_i+b_i(C))=b_k(C)+M_Y(a)
```

以及用 $`G'`$ 替换 $`b(C)`$ 时的相同公式，恰是 $`\Delta((a,0))`$ 中的两项（中心化使 $`\mathbb E\max_i((a,0)_i+G_i')=L((a,0))`$）。常数项积分为零，两份 $`Y`$ 都有有限一阶矩，取平均相减即得 (3)。

**推出 (1) 第一项。** 将任一 Lipschitz 常数不超过一的测试函数按同一个上界延拓至整个 $`\mathbb R^k`$，再用半径 $`h\le1`$ 的光滑概率核卷积。延拓可取 $`\inf_v\{f(v)+\|u-v\|_1\}`$，其中 $`v`$ 遍历单纯形。平滑误差为 $`O_k(h)`$，一至 $`k`$ 阶导数至多 $`C_k h^{1-k}`$，因为对核求导后可减去中心处的函数值。配合 (2)、(4)，

```math
 W_1(\mu,\mu_*)\le\sqrt{2\varepsilon/s}
             +C_k\left(h+(\varepsilon/s)h^{1-k}\right).
```

当 $`0<\varepsilon/s\le1`$ 时取 $`h=(\varepsilon/s)^{1/k}`$；余量为零时令 $`h\downarrow0`$，余量过大时用直径二。即得第一项。

## 4. 不除以参数 $`s`$ 的第二条路

这里不需要线性规划。用公共时钟在记录 $`c`$ 上选取使 $`\log r_c(i)+G_i`$ 最大的标号，跳过零概率项。记 $`q(G)`$ 为给定整组钟后的输出律。按[双钟分账](Duality.md)，

```math
 \mathbb E D(q(G)\Vert\sigma(z+sG))\le\varepsilon.
```

对每个 $`i`$，在 $`u_i>0`$ 处把向量 $`u`$ 换成 $`m`$ 个比值 $`t_j=u_j/u_i`$，$`j\ne i`$。记 $`\mu`$ 限制到这块后换坐标所得的次概率律为 $`\lambda_i`$，其下方矩形分布函数为 $`F_i`$；$`\mu_*`$ 给出的相应对象加星。给定时钟，$`i`$ 获胜的条件正好是所有比值都不超过 $`e^{G_i-G_j}`$。故在几乎处处的钟读数下，

```math
 q_i(G)=F_i((e^{G_i-G_j})_{j\ne i}),\qquad
 \sigma_i(z+sG)=F_i^*((e^{G_i-G_j})_{j\ne i}).
```

第二式来自把 $`\sigma((z+G')/s)`$ 代进同一竞赛，获胜者恰好最大化 $`z_j+sG_j+G'_j`$。这些门槛正是上一节的指数比值，故

```math
 \int_{[0,\infty)^m}|F_i(t)-F_i^*(t)|
                       \frac{m!\,dt}{(1+\sum_jt_j)^k}
    \le\sqrt{\varepsilon/2}. \tag{5}
```

要把这份控制换回整个单纯形，不能在某个固定的 $`i`$ 上忽略 $`u_i=0`$ 的部分。取

```math
 \chi_i(u)=\frac{(u_i-1/(2k))_+}{\sum_j(u_j-1/(2k))_+}.
```

分母至少为 $`1/2`$，各项之和为一。给 Lipschitz 常数不超过一的 $`f`$ 减去一个常数，使 $`|f|\le2`$。在第 $`i`$ 块上，把 $`\chi_i f`$ 写成比值的函数 $`f_i(t)`$，即取 $`u_i=1/(1+\sum t_j)`$、$`u_j=t_j u_i`$。它的 Lipschitz 常数不超过 $`C_k`$，而且在 $`\sum t_j\ge2k-1`$ 时为零。因此 (5) 在所需的有界区域上给出普通积分的 $`O_k(\sqrt\varepsilon)`$ 误差。

用 $`[0,h]^m`$ 上的均匀平移平均

```math
 f_{i,h}(t)=h^{-m}\int_{[0,h]^m} f_i(t+v)\,dv .
```

误差至多 $`C_k h`$，在 $`\sum t_j\ge2k-1`$ 时仍为零。其各坐标各求一次的混合导数是 $`2^m`$ 个角点的交错和除以 $`h^m`$；沿一个坐标把角点成对相减，得上界 $`C_k h^{1-m}`$。把函数值从各坐标正无穷处积分回来，再交换次序，

```math
 \int f_{i,h}\,d(\lambda_i-\lambda_i^*)
 =(-1)^m\int_{[0,\infty)^m}(F_i-F_i^*)
                          \partial_1\cdots\partial_m f_{i,h}\,dt .
```

直接从下限 $`t_j`$ 积到无穷即可，故也计入了坐标为零的原子。求和得

```math
 \left|\int f\,d(\mu-\mu_*)\right|
 \le C_k(h+h^{1-m}\sqrt\varepsilon).
```

取 $`h=\varepsilon^{1/(2m)}`$，零余量时取极限，证明 (1) 的第二项。

两条估计用到的是不同信息：一条用最优种子的对偶约束，在每个方向上都不能超过对数配分函数；另一条只读出公共时钟里谁获胜。

## 5. 固定参数下，什么会阻止指数提高？

这里给出一个和[有限记录问题](SeedRows.md)对接的推论，不参与 (1) 的证明。固定 $`k,p,s`$ 和 $`d=F_p'(s)`$。若有至多 $`N`$ 条记录的同预算系统使 $`\varepsilon=O_{k,p,s}(N^{-k/(k-1)})`$，则沿这样的系统，

```math
 W_1(\mu,\mu_*)\asymp_{k,p,s}N^{-1/(k-1)}
                 \asymp_{k,p,s}\varepsilon^{1/k}.
```

也就是说，有限记录篇的匹配上界一旦用上，(1) 第一项的指数便无法提高。

事实上，$`\mu_*`$ 在单纯形相对内部有正连续密度：钟差 $`Y^*`$ 有正连续密度，而 $`\rho`$ 是到相对内部的光滑可逆坐标变换，逆映射由对数比给出。取相对内部一块固定的小球。在其中，距 $`\mu`$ 的至多 $`N`$ 个支撑点不足 $`h`$ 的区域，体积至多 $`C_k N h^{k-1}`$。取 $`h`$ 为 $`N^{-1/(k-1)}`$ 乘充分小的正常数，剩余区域仍有固定正的 $`\mu_*`$ 质量。拿到这批支撑点的距离作 Lipschitz 测试函数，它在 $`\mu`$ 下为零，在 $`\mu_*`$ 下的均值至少是 $`h`$ 乘上述正质量。再与 (1) 第一项比较即得。这里没有把 $`p`$ 或 $`s`$ 也随 $`N`$ 变化时的最佳幂次一并断定。
