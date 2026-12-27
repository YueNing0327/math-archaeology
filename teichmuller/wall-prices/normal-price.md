# 法向报价：截长熵加上到初始区间的有向距离

**任务。** 在一个坐标固定为 1 的面上，估计任意可测面片带来的法向损失。只看截长会忽略同样长的一段是贴着零端还是悬在外侧。改用连续的错位代价：既允许删去一部分，也允许补上空隙，取两者合计最便宜的方式。以下证明还保留一份严格的系数余量。

本篇只负责法向估计及报价本身的性质；切向费用要另行结算。以下对数均为自然对数。

## 1. 一根截线上的价格

固定 $`c,d\gt0`$，主定理取[参数表](price-constants.md)中的数值，另在[结构筛选](gap-structure.md)中取 $`c=\log 2`$。设 $`A\subset[0,\infty)`$ 有限可测，$`\ell=|A|`$，$`I_t=[0,t]`$。置
```math
\begin{aligned}
\delta(A)&=\inf_{t\ge0}\{c|A\setminus I_t|+d|I_t\setminus A|\},\\
L^*(A)&=\ell\log\ell-\delta(A),\qquad 0\log0=0.
\end{aligned}
```
在区域上沿第 $`j`$ 方向逐线积分 $`L^*`$，记作 $`\mathcal L_j^*`$。在单位区间内，记 $`P(A)=-L^*(A)\ge0`$。若 $`A\subset[0,T]`$，取 $`0\le t\le T`$ 已足够。目标关于 $`t`$ 连续；有限测度时它在 $`t\to\infty`$ 时趋向无穷，因而极小点存在。

- **大小与缩放。** $`0\le\delta(A)\le c\ell`$。若 $`c,d\le1`$，则对任意 $`u`$ 有 $`\delta(A)\le |A\triangle I_u|`$。对 $`\lambda\gt0`$，
```math
  \delta(\lambda A)=\lambda\delta(A),\qquad
  L^*(\lambda A)=\lambda L^*(A)+\lambda\ell\log\lambda .
```
  初始区间的 $`\delta`$ 为零。对单位区间的末端区间 $`A=[1-v,1]`$，从 $`0`$ 到 $`1-v`$ 延伸 $`I_t`$ 只增加补空隙费用，从 $`1-v`$ 到 1 则只减少删去费用，故
```math
  \delta(A)=\min(cv,d(1-v)).
  \qquad (1)
```
- **连续性。** $`|\delta(A)-\delta(B)|\le\max(c,d)|A\triangle B|`$，因为对同一个 $`I_t`$ 比较两份费用时即有此界，再分别取下确界。
- **格上的超模性。** 对任意 $`A,B`$，
```math
  \delta(A\cup B)+\delta(A\cap B)\le\delta(A)+\delta(B).
```
  取两者的最优初始区间 $`I_s,I_t`$，用 $`I_{\max(s,t)},I_{\min(s,t)}`$ 分别试并、交。逐点将两个指示数和两个目标指示数按相同顺序配对，费用不会增加：唯一非平凡的改变是将两次错配变成两次吻合。另一方面 $`v\log v`$ 为凸函数，$`|A\cup B|,|A\cap B|`$ 与 $`|A|,|B|`$ 的和相等、前一对更分散。因此
```math
  L^*(A\cup B)+L^*(A\cap B)\ge L^*(A)+L^*(B).
  \qquad (2)
```
  逐线积分后 $`\mathcal L_j^*`$ 也超模。
- **前缀导数。** 令 $`A_t=A\cap[0,t]`$，$`\ell_t=|A_t|`$。当 $`s\lt t`$，将 $`A_t`$ 的最优区间也截到 $`[0,s]`$ 可行，反过来保留 $`A_s`$ 的最优区间只需多删新增部分。故
```math
  0\le\delta(A_t)-\delta(A_s)\le c(\ell_t-\ell_s).
```
  从而 $`\delta(A_t)`$ 绝对连续，几乎处处导数介于 0 与 $`c\mathbf1_A(t)`$ 之间。又 $`\ell_t`$ 绝对连续、非减，$`\ell_t\log\ell_t`$ 在有限区间内绝对连续，导数的绝对积分由 $`\int_0^{\ell_T}|1+\log v|\,dv`$ 控制。因此几乎处处
```math
  \frac{d}{dt}L^*(A_t)
  \le (1+\log\ell_t)\mathbf1_A(t)
  \le (1+\log t)\mathbf1_A(t).
  \qquad (3)
```
  $`\ell_t=0`$ 的零贡献按 0 理解。这个方向是**上界**；不能省略 $`\delta`$ 的导数后把它用作下界。

## 2. 法向定理及其严格余量

记 $`Q=(0,1)^m`$。把固定的法向编号写作 0，余下坐标为 $`y=(y_1,\ldots,y_m)`$。取
```math
w(t,y)=\left(a_0t^p+\sum_{j=1}^m a_jy_j^p\right)^{1/p},\quad
a_j>0,\quad 1\le p<\infty.
```
在此仅用非负坐标。记 $`g(y)=\partial_t w(1,y)`$，$`\bar g=\int_Q g`$，令 $`U`$ 在 $`Q`$ 内均匀，$`q_j=\mathbb E[U_j\partial_j w(1,U)]`$。定义
```math
\gamma=1-1/p,\qquad
h_p(v)=\gamma\frac{1-v}{v}\,[1-(1-v)^p],\qquad 0<v\le1.
```
本篇所需的一元条件是
```math
\boxed{\quad h_p(v)\le-\log v+\min\left(c,d\,\frac{1-v}{v}\right)
\quad(0<v\le1).\quad}
\qquad (4)
```
若 $`p=1`$ 令 $`\widehat q_j=0`$。若 $`p\gt1`$，令
```math
\begin{aligned}
Z&=\sum_j (a_j/a_0)U_j^p,\\
B_j&=a_0^{1/p}\big[1-(1+Z)^{-\gamma}\big]\frac{(a_j/a_0)U_j^p}{Z},
\qquad \widehat q_j=\frac{\mathbb E B_j}{\gamma}.
\end{aligned}
```
在 $`Z=0`$ 处取 $`B_j=0`$。这些量仅由单价决定，与面片无关。

**定理。** 若 (4) 成立，则每个可测 $`S\subset Q`$ 都满足
```math
\boxed{\displaystyle
\int_S(\bar g-g)\,dy
\ \le\ \sum_{j=1}^m\widehat q_j\,[-\mathcal L_j^*(S)],
\qquad 0\le\widehat q_j<q_j .}
\qquad (5)
```
例如在扣除这笔损失前有 $`\sum_j q_j[-\mathcal L_j^*(S)]`$ 可用，则仍可保留 $`\sum_j(q_j-\widehat q_j)[-\mathcal L_j^*(S)]`$，即使 (4) 碰到等号。以下分上集与一般集合两步证明。

## 3. 上集：从下集去相关保留原始系数

若 $`p=1`$，$`g`$ 恒定，结论已证。设 $`p\gt1`$。若 $`S`$ 逐坐标向上封闭，则 $`N=Q\setminus S`$ 是下集。记 $`N`$ 的第 $`j`$ 向截长为 $`l_j`$，相应的 $`S`$ 截长为 $`v_j=1-l_j`$。写
```math
b(y)=g(0)-g(y)
=a_0^{1/p}\left[1-\left(1+\sum_j (a_j/a_0)y_j^p\right)^{-\gamma}\right].
```
由外层函数非减且凹，$`b`$ 有递减差分，即某一个坐标增大时带来的增量，会随其他坐标的增大而减小。于是
```math
\int_N b(y)\,dy\ \ge\
\int_N\mathbb E\, b\big((U_j l_j(y_{\widehat j}))_{j=1}^m\big)\,dy.
```
理由是沿各坐标逐次将输入换成独立均匀数乘以原始截长。固定其他原始坐标和先前抽到的数，当前坐标在初始截线上均匀；其余输入为常数或关于它的非增函数。对两个独立样本，递减差分说明原配对的和不小于交换当前输入后的和。逐次取平均即得上式。详见[普通截长熵法 §3](../high-limit/row-entropy.md)。

固定 $`U`$，用外层凹函数在 0 和 $`Z`$ 之间的弦，有 $`b(Ul)\ge\sum_j B_j l_j^p`$，且 $`\sum_j B_j=b(U)`$。于是
```math
\begin{aligned}
\int_S(\bar g-g)
&=|N|\mathbb E b(U)-\int_N b\\
&\le\sum_j\mathbb E B_j \int l_j(1-l_j^p)\,dy_{\widehat j}\\
&=\sum_j\widehat q_j\int v_j h_p(v_j)\,dy_{\widehat j}.
\end{aligned}
\qquad (6)
```
零长处按连续延拓。现在用 (4) 与末端区间公式 (1) 得到 (5)。注意此时**尚未**把 $`\widehat q_j`$ 放宽到 $`q_j`$。严格性来自
```math
B_j=U_j\partial_j w(1,U)\frac{(1+Z)^\gamma-1}{Z}
<\gamma U_j\partial_j w(1,U)
```
几乎处处成立，因为 $`0\lt\gamma\lt1`$ 且 $`U_j,Z\gt0`$ 几乎处处。

## 4. 相邻违序块合并：让一般面片变成上集的平均

先取等分网格上分格常值的 $`0\le f\le1`$。沿任一坐标线，把相邻两个左高右低的常值块合并为按长度加权的平均，直至非减。记输出为 $`Tf`$。这是非减方向的相邻违序块合并算法（PAVA）。以下只用它的四个性质。

1. **保积分、保常数。** 每一步如此，最后仍然如此。
2. **左前缀质量不增加。** 每个最终块内，原数据在每个左前缀的平均值至少为块平均值。初始单格显然；合并时，若前缀停在左块，平均不小于左块均值；若跨入右块，用整个左块和右块的均值代入所得下界，随所含右块长度增加而减小，最低为合并均值。故对非减函数 $`v`$ 有 $`\int v Tf\ge\int v f`$。
3. **保序。** 对第 $`i`$ 格，输出恰为
```math
   (Tf)_i=\max_{a\le i}\min_{b\ge i}\frac{\sum_{j=a}^b f_j}{b-a+1}.
```
   取 $`a`$ 为当前块左端，前缀性质和后续块均值非减给出内部最小值等于该块均值。任取 $`a\le i`$，以当前块右端作 $`b`$，用块内右后缀均值不大于整块均值及前面块的均值更小，得反向不等式。因此 $`f\le h`$ 蕴含 $`Tf\le Th`$。
4. **定向收缩。** 对两条数据列，$`T\max(f,h)\ge\max(Tf,Th)`$，结合保积分得 $`\int(Tf-Th)_+\le\int(f-h)_+`$，反向同理。这里 $`x_+=\max(x,0)`$。

沿第 $`k`$ 轴施行此算子，写 $`T_k`$。由于保序，先前各轴上已经得到的非减性不会被破坏。因为 $`\bar g-g`$ 对每一轴非减，$`\int_Q(\bar g-g)f`$ 在每一步都不减。余下要证明：**每一步都不增加每一方向上超水平集的平均报价**。仅控制本方向或仅控制原始截长都不够。

## 5. 两个分量都收缩

对一条单位截线上的 $`0\le f\le1`$，令 $`A_s=\{x:f(x)\gt s\}`$。将集合报价延拓为超水平集平均值，称为 Lovász 延拓：
```math
\mathscr P(f)=\int_0^1 P(A_s)\,ds
=\mathscr H(f)+\mathscr D(f),
```
其中 $`\mathscr H`$ 对应 $`-|A_s|\log|A_s|`$，$`\mathscr D`$ 对应 $`\delta(A_s)`$。分别沿第 $`j`$ 向截线计算并对底变量积分，记 $`\mathscr H_j,\mathscr D_j,\mathscr P_j`$。

### 5.1 错位费是到非增函数锥的有向距离

对网格阶梯函数，
```math
\mathscr D(f)=\min_{\substack{0\le b\le1\\ b\ \text{非增}}}
\int_0^1 [c(f-b)_++d(b-f)_+]\,dx .
\qquad (7)
```
右侧任一候选 $`b`$ 的超水平集都是初始区间，逐层积分即得 $`\ge`$。反过来，每层取使
```math
c|A_s|+dt-(c+d)|A_s\cap I_t|
```
最小的**最小** $`t_s`$。当 $`s_1\lt s_2`$，前一个目标函数减去后一个是关于 $`t`$ 的非增函数，故 $`t_{s_1}\ge t_{s_2}`$：若相反，最优性迫使较短的那个长度对第二个目标也最优，违背取最小最优长度。对网格数据，最小最优长度在格点上，且只需有限多层。嵌套的 $`I_{t_s}`$ 就是非增网格函数 $`b(x)=\int_0^1\mathbf1_{I_{t_s}}(x)\,ds`$ 的超水平集，忽略端点及零测的层。由分层积分取等，证明 (7)。

对所有第 $`j`$ 向截线一起取上述最优 $`b`$。若 $`k\ne j`$，保序保证 $`T_k b`$ 仍沿 $`j`$ 非增；若 $`k=j`$，每条非增列被非减 PAVA 送为常数（非增列的各前缀平均不小于总平均，亦可直接代入极大极小式）。两种情形均仍是可行比较函数。用定向收缩得
```math
\mathscr D_j(T_k f)\le\mathscr D_j(f).
```

### 5.2 熵费由截线最大的部分控制

对 $`0\le v\le1`$ 有
```math
-v\log v=\int_0^1 [\min(v,a)-av]\,\frac{da}{a}.
```
令 $`\mathrm{Top}_a(f)`$ 表示截线中取长度 $`a`$ 的最大积分，即
```math
\int_0^1\min(|A_s|,a)\,ds
=\mathrm{Top}_a(f)
=\min_{0\le b\le1}\left[a b+\int_0^1(f-b)_+\,dx\right].
```
取最大值的若干格，最后一格允许只取部分长度，令 $`b`$ 为分界处的函数值，即得两个等号。故
```math
\mathscr H(f)=\int_0^1
\left[\mathrm{Top}_a(f)-a\int_0^1 f\right]\frac{da}{a}.
```
固定 $`a`$，沿第 $`j`$ 向逐线取最优分界值，得到一份不依赖 $`x_j`$ 的网格函数 $`b`$。则 $`T_k b`$ 仍不依赖 $`x_j`$，不论 $`k`$ 是否等于 $`j`$。用它试 $`T_k f`$ 的分界值，第一项 $`a\int_Q b`$ 不变，正部积分不增，故所有该方向截线的 $`\mathrm{Top}_a`$ 总和不增。再用保积分及上式中被积量非负，得到
```math
\mathscr H_j(T_k f)\le\mathscr H_j(f).
```

## 6. 回到任意面片与压缩

对网格函数 $`f`$，逐轴施行一次 $`T_k`$ 得到各方向均非减的 $`f_*`$。每个超水平集都是上集。对其逐层用 §3，再按高度积分：
```math
\int_Q(\bar g-g)f\le\int_Q(\bar g-g)f_*
\le\sum_j\widehat q_j\mathscr P_j(f_*)
\le\sum_j\widehat q_j\mathscr P_j(f).
```
对任意可测 $`S`$，取 $`f`$ 为其指示函数在逐次细化二进网格上的格平均。这些函数在 $`L^1`$ 中趋于 $`\mathbf1_S`$，故左边收敛。对 $`\mathscr D_j`$，用 §1 的连续性和
$`\int_0^1|\mathbf1_{\{f\gt s\}}-\mathbf1_S|\,ds=|f-\mathbf1_S|`$。
对 $`\mathscr H_j`$，各截长在底变量与高度的乘积空间中 $`L^1`$ 收敛，因 $`-v\log v`$ 在 $`[0,1]`$ 上有界且一致连续，积分亦收敛。这就证明了 (5)。

**压缩时的另一个用法。** 对有界集合沿第 $`k`$ 轴将每条截线换成等长初始区间，则对任一 $`j\ne k`$，$`\mathcal L_j^*`$ 不减。证明：在网格上将每条第 $`k`$ 向列降序排列。排序同样保序、保积分、定向收缩；对 $`j\ne k`$，§5 的比较函数在排序后仍可用，故 $`-\mathcal L_j^*`$ 不增。一般集合由网格集合在 $`L^1`$ 中逼近即可，因这种压缩使集合对称差不增，报价依 §1 和熵的连续性收敛。单位盒以外可先整体等比例缩放；§1 的额外体积项两边相同。注意压到底会把本轴的错位费抹掉，因此不能由此断言原始形状的各方向实付成本都不增。
