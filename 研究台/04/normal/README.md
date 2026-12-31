# 压缩要查几步？把矩阵问题变成谱点上的正求积

第二辑从「隐藏了几个维度」给出通用的 $`h+1`$ 步。这里换一个问题：**如果知道动作是可交换的正规矩阵，知道联合谱，却不知道将来会用哪一个正交投影呢？** 不要求测试字母包含伴随。最坏情形居然总能在一维可见空间上实现。

| 所知信息 | 一定足够的最长字长 | 还能读出什么 |
|---|---:|---|
| $`s\ge2`$ 个不同联合谱点 | $`s`$ | [何时必须查满、首差矩阵的形状与秩](Extremal.md) |
| 联合谱的复仿射维数为 $`e`$ | $`s-e+1`$ | [若窗口至少为 3，取等需要一条线上有足够多的谱点并且满足正权判据](Extremal.md) |
| $`d`$ 个动作，联合谱在复仿射一般位置 | $`\max(2,\lceil s/d\rceil)`$ | 每一对 $`s,d`$ 都能取等；下文有证明 |
| 一个动作，谱恰为三角形顶点 | 锐角 3，否则 2 | [中心就是垂心](Extremal.md) |
| 一个动作，谱恰为矩形顶点 | 正方形 4，否则 3 | [只看普通迹时两者都要 4；单个四次证书控制泄漏](Rectangle.md) |
| 一个动作另加它的第 $`2,\ldots,d`$ 次幂 | 原首差 $`r`$ 变为 $`\max(2,\lceil r/d\rceil)`$ | [同一条严格正、正规、双随机链即可取等](Markov.md) |

表中除明确写「迹」外，比较的都是**矩阵**；查到 $`r`$ 指查所有长度不超过 $`r`$ 的字，不是只查第 $`r`$ 层。给定投影还可与 $`h+1`$ 取小。这里给的是纸笔证明，不把新推论算成上游 Lean 已验或文献首创。

## 1. 起点与四处原站接口

设 $`N_1,\ldots,N_d`$ 是有限维复内积空间上两两可交换的正规算子，$`d\ge1`$；$`P`$ 正交投影，$`V=\operatorname{ran}P`$，$`Q=I-P`$，$`h=\dim\ker P`$。写 $`A_j=PN_j|_V`$。对字 $`w=j_1\cdots j_k`$ 记

```math
L_w=PN_{j_1}\cdots N_{j_k}|_V,\qquad D_w=L_w-A_{j_1}\cdots A_{j_k}.
```

空字在 $`V`$ 上是恒等。首差阶是最短的 $`D_w\ne0`$ 的长度，永不失效时记 $`\infty`$。

* [GeneralizedRamanujan/HeckeCompressionDefect.lean:3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/GeneralizedRamanujan/HeckeCompressionDefect.lean#L3) 直接给 $`D_{ij}=PN_iQN_j|_V`$。没有伴随字母时，这个量未必是平方，二步全过也不代表没有泄漏。
* [Liuxiv/NewtonSpectrumRigidity.lean:149](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Liuxiv/NewtonSpectrumRigidity.lean#L149) 给出如何确定输入：$`n`$ 维同时可对角化族，所有复线性组合的前 $`n`$ 个幂迹确定联合谱多重集。这里用的是**原算子**的迹，不是只看压缩的迹。下面证明最坏首差只依赖去重后的联合谱，因此这个已验的不变量足以决定它。
* [GeneralizedRamanujan/SpectralFilter.lean:3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/GeneralizedRamanujan/SpectralFilter.lean#L3) 的一次零点滤波器给出普遍终止界；下文把逐点滤波改为逐超平面滤波以压缩次数。
* [AiFoundations/PositiveQuadratureRecovery.lean:5](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/AiFoundations/PositiveQuadratureRecovery.lean#L5) 原来要求权重重现**全体求和**，这里需要的是**一个点值**。第 3 节用正负两份样本给出严格代入。

## 2. 最坏首差等于秩一最坏首差

可交换正规族有共同正交谱分解 $`N_j=\sum_{\lambda\in\Lambda}\lambda_j E_\lambda`$，其中 $`\Lambda\subset\mathbb C^d`$ 是不同联合谱点的集合，$`s=|\Lambda|`$。若 $`s=1`$ 所有动作均为标量，什么都不必查。以下设 $`s\ge2`$。

取 $`\Lambda`$ 上任意非点质量的概率权重 $`p`$，重心 $`z=\sum p_\lambda\lambda`$，定义

```math
r(p)=\min\{\deg f:\ \textstyle\sum p_\lambda f(\lambda)\ne f(z)\},
\qquad R(\Lambda)=\max_p r(p).
```

这里只许用复变量的普通多项式，**不许添共轭变量**；次数是总次数。等价地，在各次单项式中查第一个失配。常数和一次必过。删去支集上可能存在的原子 $`z`$ 再归一化，不改变重心或 $`r(p)`$。设剩下的支集为 $`D`$，取复线性泛函 $`\ell`$ 使 $`\ell(z)\ne\ell(\lambda)`$ 对所有 $`\lambda\in D`$ 成立（避开有限个真超平面）。上游滤波器在 $`\ell`$ 方向、重数取 1 的构造是

```math
F(x)=\prod_{\lambda\in D}\frac{\ell(x)-\ell(\lambda)}{\ell(z)-\ell(\lambda)}.
```

它在 $`D`$ 为零、在 $`z`$ 为 1。故 $`2\le r(p)\le |D|\le s`$，最大值确实存在。

**定理。** 对固定的原算子族，所有会失效的正交投影中，最迟首差阶恰为 $`R(\Lambda)`$。而永不失效当且仅当 $`P`$ 与每个 $`N_j`$ 交换。

**证明。** 每个谱块各取一单位向量 $`e_\lambda`$，投到单位向量 $`\sum\sqrt{p_\lambda}e_\lambda`$ 所张的直线上。逐步压缩乘的是 $`z_j`$，最后压缩给同一单项式在谱点上的加权和，故首差恰为 $`r(p)`$。

反过来，若所有字通过到 $`R(\Lambda)\ge2`$，则 $`A_iA_j=L_{ij}=L_{ji}=A_jA_i`$。可交换复矩阵在非零空间上有共同单位特征向量 $`v`$（依次取在其余算子下不变的特征空间），记 $`A_jv=z_jv`$。取 $`p_\lambda=\|E_\lambda v\|^2`$，将各字等式在 $`v`$ 上取内积，就得到直至 $`R(\Lambda)`$ 次的求积恒等式。故 $`p`$ 只能是点质量，$`v`$ 属于一个联合谱块。其直线同时约化 $`N_j`$、$`N_j^*`$ 及 $`P`$。从 $`V`$ 中去掉它继续；原有的字等式在余下可见空间仍成立。有限次后整个 $`V`$ 由联合特征向量张成，所以 $`P`$ 与每个 $`N_j`$ 交换。交换显然使所有字都通过。证毕。

**固定隐藏维数的补充。** 为方便单篇复核，第二辑的通用窗也可在此直接恢复。令 $`U_k`$ 为所有 $`QN_w V`$（字长 $`\le k`$）之和，$`U_0=0`$。有
$`U_{k+1}=U_1+\sum_j QN_j U_k`$：把 $`N_w V`$ 分可见、隐藏两项即得一边，反向用 $`QN_j QN_w=QN_j N_w-QN_j P N_w`$。一旦相邻相等即稳定，最迟 $`U_h`$ 稳定。若通过到 $`h+1`$，则 $`PN_j QN_w|_V=L_{jw}-A_jL_w=0`$ 对 $`|w|\le h`$ 成立，故 $`PN_j U_h=0`$。递推得所有字通过。这只给固定投影的上界 $`\min(h+1,R(\Lambda))`$，不主张每个固定秩都能取等。

## 3. 把固定支集的求积变成一个无权重的判据

给定 $`z\notin D\subseteq\Lambda`$，$`D`$ 非空。要判断是否有**每项严格为正**的权重在 $`D`$ 上重现所有次数 $`\le t`$ 的多项式在 $`z`$ 的值，等价于问：

> 是否不存在次数 $`\le t`$、$`f(z)=0`$ 的复多项式，使 $`\Re f`$ 在 $`D`$ 上非负且至少有一处为正？

这里「不存在」才表示有求积。为从上游正求积定理推出这一点，取 $`X=D\times\{+,-\}`$，实函数空间
$`W=\{h_f(\lambda,\pm)=\pm\Re f(\lambda): f(z)=0,\deg f\le t\}`$，基准函数 $`g=0`$，余量 $`u(+)=0,u(-)=1`$。每个 $`h_f`$ 的总和恒为零；在正份上全为零即在两份上全为零。于是上游左边唯一性等价于不存在非零的 $`-1\le\Re f|_D\le0`$，变号和缩放即上面的问题。右边权重恰在正份严格正，求和条件化为 $`\sum w_\lambda\Re f(\lambda)=0`$。再对 $`if`$ 使用，归一化，减去任意多项式的常数 $`f(z)`$，便得到所求。反向步骤可逆。

因此，$`R(\Lambda)>t`$ 等价于至少一个 $`D,z`$ 通过这个判据（$`t\ge1`$）。固定 $`D,z`$ 时这是有限实线性问题；**未知中心 $`z`$ 并未被这一步消去**。单算子的极迟情形可把中心也消去，见[满窗分类](Extremal.md)。

## 4. 联合谱一般位置：每个因子可以一次挡掉 d 个点

**定理。** 若 $`\Lambda\subset\mathbb C^d`$ 中任意至多 $`d+1`$ 个点都复仿射独立，则

```math
R(\Lambda)\le \max\bigl(2,\lceil s/d\rceil\bigr).
```

**证明。** 沿用第 2 节删去重心后的 $`D`$，记 $`k=|D|`$。若 $`k\le d+1`$，在 $`D`$ 上对某个点 $`\lambda`$ 取仿射坐标 $`\ell`$，使它在该点为 1、其余为 0。则 $`\ell(z)=p_\lambda`$，而 $`\sum p_\mu\ell(\mu)^2=p_\lambda\ne p_\lambda^2`$，二次足够。

设 $`k>d+1`$，写 $`k=(b-1)d+r`$，$`1\le r\le d`$，即 $`b=\lceil k/d\rceil`$。任选 $`\lambda\in D`$。因为 $`D`$ 张满仿射空间，非零向量 $`\lambda-z`$ 可在 $`\{\mu-z:\mu\in D\}`$ 中扩成 $`r`$ 个线性无关向量。取新选的 $`r-1`$ 个点同 $`z`$ 为第一组，其仿射包不含 $`\lambda`$。余下除 $`\lambda`$ 外恰有 $`(b-1)d`$ 个点，分成 $`b-1`$ 组，每组 $`d`$ 点，其仿射包也都不含 $`\lambda`$。每组取一个在组上为 0、在 $`\lambda`$ 为 1 的仿射线性函数，乘积次数至多 $`b`$，在 $`z`$ 为零、在 $`D`$ 上的期望为 $`p_\lambda>0`$。这就是失配证书。证毕。

**达到上界。** 当 $`s>d`$，取 $`s`$ 次单位根 $`\omega`$ 组成的点
$`(\omega,\omega^2,\ldots,\omega^d)`$。Vandermonde 行列式保证一般位置。均匀权重重心为零，正次单项式在次数 $`t<\lceil s/d\rceil`$ 时化为指数介于 1 和 $`dt<s`$ 的幂，平均为零。第 $`\lceil s/d\rceil`$ 次已有指数恰为 $`s`$ 的单项式（把 $`s`$ 拆成不超过 $`d`$ 的正整数之和，项数取最少）。当 $`2\le s\le d`$ 时上面的二次证明已给等号，仍可用同一组点。严格正实马尔可夫实现见[跳步链](Markov.md)。

**一般位置不能换成「仿射张满」。** 例如让 $`s-1\ge3`$ 个正多边形顶点躺在 $`\mathbb C^2`$ 的第一坐标轴，再加轴外一点。联合谱张满，但只给多边形分配均匀权重，就能把首差拖到 $`s-1`$。最坏投影会主动忽略「有利」谱点。


离线原件：[压缩恒等式](../sources/HeckeCompressionDefect.lean#L3) · [联合谱重建](../sources/NewtonSpectrumRigidity.lean#L149) · [单点滤波](../sources/SpectralFilter.lean#L3) · [正求积](../sources/PositiveQuadratureRecovery.lean#L5)。
