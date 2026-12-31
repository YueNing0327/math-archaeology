# 当名单和信息预算同步增长

[调和包络](Harmonic.md) · [固定预算的有限规模误差](Finite.md) · [总论](README.md)

给定 $`n`$ 个标号，固定分配最多比随机分配多花多少？二者都不会超过 $`\log n`$，但这个粗界看不出它们能拉开多大距离。

下文仍写 $`F`$ 为最小互信息、$`M`$ 为最小确定输出熵，$`\mathcal C_n(t)`$ 为限定 $`F=t`$ 后 $`M`$ 的上确界。置 $`L=\log n`$。则

```math
 \boxed{\quad \sup(M-F)=\log L-\gamma+O(1/L).\quad} \tag{1}
```

这里上确界取遍至多 $`n`$ 个标号的有限名单系统。与这个最优差额只差 $`o(1)`$ 的系统有一条可观测的必要条件：按记录的实际概率看，**名单大小取对数后，除以 $`\log n`$，将趋于 $`[0,1]`$ 上的均匀分布**，不是名单大小本身均匀。且 $`F`$ 必须是 $`\log n`$ 的一半加上 $`o(\log n)`$。

更一般地，若 $`F=\theta L`$，$`0<\theta<1`$，记

```math
 I(u)=\int_0^1 e^{-u x}\,dx,\qquad
 \theta=\frac{\int_0^1 x e^{-u x}\,dx}{I(u)},\qquad
 B(\theta)=\log I(u)+u\theta .
```

给定 $`\theta`$ 时，实参数 $`u`$ 唯一，因为上式中间的比值从一严格降到零，导数为负方差。则在 $`0<\theta<1`$ 的任意闭内区间上一致有

```math
 \boxed{\quad
 \mathcal C_n(\theta L)-\theta L
   =\log L-\gamma+B(\theta)+O(1/L).\quad} \tag{2}
```

$`B`$ 是密度 $`e^{-ux}/I(u)`$ 的微分熵，关于 $`\theta=1/2`$ 对称，仅在正中间等于零，在其他地方严格为负。下文还给出 $`1/L`$ 这笔费用的双边界，以及由差额反推分布的结论。

## 1. 先给一份准确可写的对称例子

令 $`h_n=\sum_{i=1}^n1/i`$，给名单大小 $`K`$ 的概率为 $`1/(k h_n)`$，给定大小时名单均匀。此时最早名次 $`J`$ 与 $`K`$ **同分布**。因为[名次变换](Rank.md)满足细致平衡

```math
 \frac1k B^{(n)}_{k,j}
 =\frac{(n-k)!(n-j)!}{(n-k-j+1)!n!}
 =\frac1j B^{(n)}_{j,k}
```

（不相容时两边都取零）。由对称性，

```math
 M-F=\log h_n+\frac{2}{h_n}\sum_{k\le n}\frac{\log k}{k}-\log n
       =\log L-\gamma+O(1/L).
```

最后一步用 $`h_n=L+\gamma+O(1/n)`$ 及 $`\sum_{k\le n}(\log k)/k=L^2/2+O(1)`$，后式由与积分作差得出。因此 (1) 的下界不依赖后文的精细构造。

## 2. 透过临界窗口看配分函数

仍用[调和篇](Harmonic.md)的
$`A=\sum_{j\ge1}(e^{\gamma-h_{j-1}}-1/j)`$。写

```math
 \lambda=1+u/L,\qquad
 Z_{\mathrm{截}}=\sum_{j=1}^n e^{-\lambda h_{j-1}},\qquad
 Z_{\mathrm{重}}=\sum_{j\ge1}(1-1/n)^{j-1}e^{-\lambda h_{j-1}} .
```

后者计入重复标号不再能首达的影响。对有界 $`u`$，有一致展开

```math
 \begin{aligned}
 e^\gamma Z_{\mathrm{截}}&=L I(u)+A+\gamma e^{-u}+O(1/L),\\
 e^\gamma Z_{\mathrm{重}}&=L I(u)+A+O(1/L).
 \end{aligned} \tag{3}
```

为证 (3)，先把 $`e^{-\lambda h_{j-1}}`$ 换成 $`e^{-\gamma\lambda}j^{-\lambda}`$。二者之差绝对值为 $`O(j^{-1-\lambda})`$，对 $`\lambda`$ 微分至多再多 $`O(1+\log j)`$ 因子，所以在乘以 $`e^\gamma`$ 后，两式中的差额均为 $`A+O(1/L)`$；截尾或加重复权引起的变化也在误差内。又

```math
 \sum_{j\le n} j^{-1-u/L}=L I(u)+\gamma+O(1/L),
```

由与从 1 到 $`n`$ 的积分作差即得，差的参数导数在 $`\lambda`$ 接近 1 时有界（此处对 $`\lambda`$ 而非 $`u`$ 求导）。乘以 $`e^{-\gamma u/L}`$ 就给出第一式，因为 $`uI(u)=1-e^{-u}`$。

对第二式，多出的修正为

```math
 \sum_{j\ge1}\big[(1-1/n)^{j-1}-\mathbf1_{j\le n}\big]j^{-1-u/L}
      =-\gamma e^{-u}+O(1/L).
```

事实上，将 $`j^{-u/L}`$ 换成 $`e^{-u}`$，误差可用
$`C L^{-1}|\log(j/n)|[(j/n)^{1/2}+(n/j)^{1/2}]`$ 控制，再乘方括号的绝对值除以 $`j`$ 求和。$`j\le n`$ 时方括号至多 $`j/n`$，其后指数衰减，故总误差为 $`O(1/L)`$。换完后只剩 $`e^{-u}[L/(1-1/n)-h_n]`$。这证明 (3)。

由[有限标号式 (1)](Finite.md)，立刻有

```math
 M-F\le u F/L+\log L-\gamma+\log I(u)+\frac{A}{L I(u)}
        +O(L^{-2}). \tag{4}
```

取 $`u=0`$ 证明 (1) 上界；取预算对应的 $`u`$ 给出 (2) 上界。

## 3. 截断后的最优名次，仍有真实的名单

令 $`\lambda=1+u/L>0`$，$`u`$ 有界。设 $`\xi_\lambda`$ 为[调和篇](Harmonic.md)中变量 $`1-e^{-Y}`$ 的**未加权**分布。它对一切 $`\lambda>0`$ 都存在，且

```math
 \int(1-s)^i\,d\xi_\lambda(s)=e^{-\lambda h_i}.
```

对每个非空子集 $`S\subseteq[n]`$，赋予作为名单的概率

```math
 \frac{1}{Z_{\mathrm{截}}}
 \int s^{|S|-1}(1-s)^{n-|S|}\,d\xi_\lambda(s).
```

全体质量为 1，因为被积式在非空子集上的和为 $`[1-(1-s)^n]/s`$。最早出现的标号位置为 $`j`$ 时，前 $`j-1`$ 个没有入选，第 $`j`$ 个入选，后面任意。因此名次律恰是

```math
 v_j=e^{-\lambda h_{j-1}}/Z_{\mathrm{截}},\qquad j\le n .
```

这是正的分布构造，不用求逆后再猜所得权重是否全为非负。

记 $`K`$ 为名单大小，$`a_k=h_k-\log k`$。沿用[有限规模篇式 (8)](Finite.md)，

```math
 F_n(u)=\mathbb E_v h_{J-1}+B_n,\qquad
 B_n=\mathbb E(a_K-a_n),\qquad M_n(u)=H(v).
```

先只求 (2)：由于 $`a_k-\gamma=O(1/k)`$，

```math
 0\le B_n\ll\mathbb E\frac1{K+1}
  =\frac{\mathbb E_v J}{n+1}=O(1/L).
```

中间等号仍是空隙均分，最后一步用 (3) 和 $`j e^{-\lambda h_{j-1}}=O(1)`$。

同 §2 作积分比较，$`F_n(u)=-L I'(u)/I(u)+O(1)`$。具体地，给 $`j^{-1-u/L}`$ 多乘 $`\log j`$ 后的主积分是 $`-L^2 I'(u)`$，和积分之差一致有界；把调和数换成对数至多在均值里花常数。$`F_n`$ 随 $`u`$ 连续，而 $`-(\log I)''`$ 在紧集上严格负且远离零。故能在 $`u_n=u+O(1/L)`$ 处使 $`F_n(u_n)=\theta L`$。此时

```math
 M_n(u_n)-F_n(u_n)
   =u_n\theta+\log Z_{\mathrm{截}}-(1+u_n/L)B_n.
```

$`z\theta+\log I(z)`$ 在 $`z=u`$ 处驻定；代回 (3)，与 (4) 合并得到 (2)。

### 多保留一阶时，能夹到哪里？

置 $`D=\sum_{k\ge1}(a_k-\gamma)/k`$。令

```math
 E_n(\theta)=\mathcal C_n(\theta L)-\theta L-\log L+\gamma-B(\theta).
```

则对每个固定 $`\theta\in(0,1)`$，

```math
 \boxed{\quad A-(D-\gamma)e^{-u}
 \le\liminf L I(u) E_n(\theta)
 \le\limsup L I(u)E_n(\theta)\le A .\quad} \tag{5}
```

右侧已经得证。左侧要从 $`B_n`$ 中读出小名单的贡献。我们证明

```math
 L I(u)\Pr(K=k)\longrightarrow e^{-u}/k
 \quad(k\text{ 固定}),\qquad
 L I(u) B_n\longrightarrow e^{-u}D .
```

下文的计算对 $`u_n\to u`$ 也成立。

将 $`h_i`$ 延拓为 $`h(z)=\sum_{m\ge1}(1/m-1/(m+z))`$，令 $`T_\lambda(z)=e^{-\lambda h(z)}`$。对 $`z`$ 趋无穷和任意固定 $`r\ge1`$，由积分比较

```math
 h(z)=\log z+\gamma+O(1/z),\qquad
 (-1)^{r-1}h^{(r)}(z)=r!\sum_{m\ge1}(m+z)^{-r-1}
 =(r-1)! z^{-r}(1+O_r(1/z)).
```

把这些导数代入指数的复合求导公式，首项与 $`e^{-\lambda\gamma}z^{-\lambda}`$ 的相同阶导数一致。因此对 $`r\ge0`$，

```math
 (-1)^r T_\lambda^{(r)}(z)
 = e^{-\lambda\gamma}\lambda(\lambda+1)\cdots(\lambda+r-1)
    z^{-r-\lambda}(1+O_r(1/z)).
```

将 $`\Pr(K=k)`$ 的积分中 $`s^{k-1}=[1-(1-s)]^{k-1}`$ 展开，它就是 $`T_\lambda`$ 在 $`n-k`$ 处的 $`k-1`$ 阶前向差分乘 $`(-1)^{k-1}\binom nk/Z_{\mathrm{截}}`$。每一阶差分改成导数在单位区间上的积分，代入上式即得第一条极限。

又 $`L I(u)\mathbb E[1/(K+1)]\to e^{-u}`$，因为在 $`j/n`$ 远离零时 $`j e^{-\lambda h_{j-1}}\to e^{-\gamma-u}`$ 一致，且整体有界。等式 $`\sum_{k\ge1}1/(k(k+1))=1`$ 表明固定 $`k`$ 的这些极限已用尽这笔质量。故可对任何由 $`C/(k+1)`$ 控制的函数取相同极限。用于 $`a_k-\gamma`$，再用 $`L(a_n-\gamma)\to0`$ 即得第二条。这就证明 (5)，没有把夹逼区间说成精确的第二项。

## 4. 反推极值系统：不能把比例都堆在一个尺度上

设一列模型满足 $`F/L\to\theta\in(0,1)`$ 且

```math
 M-F=\log L-\gamma+B(\theta)+o(1).
```

取任一最优标号律 $`q`$，令 $`s_C=q(A_C)`$，$`J`$ 为按 $`q`$ 独立抽取时的首达名次。则

```math
 \boxed{\quad
 \frac{H(q)}{L}\to1,\qquad
 \frac{\log J}{L},\quad \frac{-\log s_C}{L},\quad
 \frac{\log(n/|A_C|)}{L}
 \quad\text{均依分布趋于}\quad
 \frac{e^{-u x}}{I(u)}\,dx\quad(0<x<1).\quad} \tag{6}
```

在同一首达构造下，三个变量两两之差还都在平均绝对值意义下趋零。

**标号不能只集中在少数尺度。** 写 $`y_i=-\log q_i`$，只计正质量标号。由[首次出现位置的证明](Finite.md)，可在 (4) 之前保留依赖 $`q`$ 的配分和

```math
 Z_q=\sum_i q_i\sum_{j\ge1}(1-q_i)^{j-1}e^{-\lambda h_{j-1}},
 \qquad M\le\lambda F+\log Z_q .
```

内和把 $`e^{-\lambda h_{j-1}}`$ 换成 $`e^{-\lambda\gamma}j^{-\lambda}`$，代价一致有界。截于 $`1/q_i`$，再将幂和换成积分，得

```math
 Z_q=e^{-\lambda\gamma}\sum_i q_i
                 \int_0^{y_i}e^{-u z/L}\,dz+O(1).
```

截断误差对每个 $`i`$ 不超过 $`C(1+q_i^{u/L})`$：截点前用 $`j q_i`$ 估计所去权重，截点后用指数尾。按 $`q_i`$ 平均后有界，因为 $`\sum_i q_i^{1+u/L}\le\max(1,e^{-u})`$。又在 $`i\sim q`$ 下，$`\Pr(y_i>L+t)\le e^{-t}`$。积分中超过 $`L`$ 的部分平均为 $`O(1)`$，低于 $`L`$ 的损失至少是 $`c_u\mathbb E(L-y_i)_+`$，$`c_u>0`$。近取等要求 $`Z_q\ge e^{-\gamma}L I(u)(1-o(1))`$，从而 $`\mathbb E|y_i-L|=o(L)`$，证得第一式。

**首达名次的形状。** 将最优 $`q`$ 沿单个标号 $`i`$ 的点质量方向扰动，由[调和篇式 (3)](Harmonic.md)的一阶必要条件，

```math
 \mathbb E\frac{\mathbf1_{\{i\in A_C\}}}{s_C}\le1,\qquad
 \mathbb E J=\mathbb E(1/s_C)\le\mathbb E(|A_C|/s_C)\le n .\tag{7}
```

给整数名次一份处处正的参考律

```math
 v^\circ_j\propto \exp(-\lambda h_{j-1}-j/(nL)).
```

其归一化和为 $`e^{-\gamma}L I(u)(1+o(1))`$：与 (3) 的截断和相比，前 $`n`$ 项的改变量 $`O(1)`$，从 $`n`$ 到 $`nL`$ 增加 $`O(\log L)`$，更远为 $`O(1)`$。同样在 $`j\le n^x`$ 处截断，对 $`0<x<1`$，得到参考律的 $`\log j/L`$ 分布趋于式 (6) 的密度。

由 $`\mathbb E h_{J-1}=F`$、$`H(J)\ge M`$ 和 (7)，

```math
 D(P_J\Vert v^\circ)
 =\lambda F+\mathbb E J/(nL)+\log\sum_{j\ge1}e^{-\lambda h_{j-1}-j/(nL)}
 -H(J)=o(1).
```

故真实名次的结论成立。给定 $`s_C`$ 后，$`\Pr(s_CJ>e^r)\le e^{-r}`$，而前 $`\lfloor e^{-r}/s_C\rfloor`$ 次命中的概率也不超过 $`e^{-r}`$，所以 $`\mathbb E|\log(s_CJ)|\le2`$。

最后令 $`T=|A_C|/(ns_C)`$，由 (7) 知 $`\mathbb E T\le1`$。最优条件律 $`q(\cdot\mid A_C)`$ 的平均条件熵为 $`H(q)-F\le\mathbb E\log|A_C|`$，所以

```math
 \mathbb E\log T\ge H(q)-L,\qquad
 \mathbb E|\log T|\le2\mathbb E T+L-H(q)=o(L).
```

这就把结论从抽象的分数分配转回了真名单大小。

若只知 $`M-F=\log L-\gamma+o(1)`$，在 $`F/L`$ 的任一收敛子列上取极限 $`\theta`$，由 (4) 对每个固定实数 $`u`$ 都有 $`u\theta+\log I(u)\ge0`$。该函数在零点取零，求导得 $`\theta=1/2`$。再用 (6)，就得到开篇所说的对数均匀律。
