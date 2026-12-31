# 一枚单次分数解不用的标号，能省下多少？

[投影判据](Projection.md) · [一般正态公式](Gaussian.md) · [不允许平移时的显式解](Normal.md)

一条记录要么留白，要么指定 $`A`$ 或 $`B`$，三者概率依次为 $`1/2,1/4,1/4`$。留白时可以交 $`A,B`$ 中任一个。现在让两个指定位都可以改交 $`D`$，但留白时不许交 $`D`$。这枚新标号在单次最低互信息方案里永远不会被选中。

沿用整批价格 $`P_N(\theta)=\min\{I(\mathbf C;\mathbf X)+\theta H(\mathbf X\mid\mathbf C)\}`$，记

```math
 \theta_N\sqrt N\to\tau>0,\qquad \lambda=\tfrac12\tau\log 2 .
```

以下用自然对数。记 $`\mathcal U(\lambda)`$ 为加入 $`D`$ 后 $`P_N(\theta_N)-N(\log 2)/2`$ 的极限，$`\mathcal D(\lambda)`$ 为原极限，即[均衡曲线](Normal.md)中取 $`v=\lambda`$。则

```math
 \boxed{\quad
 0<\mathcal D(\lambda)-\mathcal U(\lambda)<\tfrac14,\qquad
 \mathcal D(\lambda)-\mathcal U(\lambda)
 =\frac14-\frac1{4\lambda^2}+o(\lambda^{-2})\quad(\lambda\to\infty).
 \quad} \tag{1}
```

这里的四分之一是整个数据块节省的自然熵单位，不是每个位置的节省。两端之间也有一个精确的一元函数变分式。它有唯一解；相应的最优预算与平移并非独立：投影后的 $`(b,t)`$ 必沿一条单调曲线分布。

## 1. 平移为什么只允许往一边？

以 $`\varphi,\Phi`$ 表示标准正态密度和分布函数。按[一般正态篇](Gaussian.md)的记号，唯一单次最优标号律是 $`(1/2,1/2,0)`$，价格向量为 $`(0,\log2,\log2)`$，三个紧标号对应的记录律为

```math
 T_A=(1/2,1/2,0),\qquad
 T_B=(1/2,0,1/2),\qquad
 T_D=(0,1/2,1/2).
```

在记录频率偏移平面 $`u_0+u_A+u_B=0`$ 上，用坐标
$`x=-2u_0,\ y=u_A-u_B`$。原正态律和单个核在截断前的协方差分别为

```math
 \Sigma=\operatorname{diag}(1,1/2),\qquad
 S=\operatorname{diag}(1,1/4).
```

允许的平移由 $`(0,1/2),(0,-1/2),(1,0)`$ 生成，故为 $`[0,\infty)\times\mathbb R`$。价格偏移只看 $`x`$，等于 $`x(\log2)/2`$。先投影到 $`x`$ 不增加相对熵；反向，只需在 $`y`$ 上另加独立的 $`\mathcal N(0,1/4)`$ 平移，就完全补回原来的第二坐标。所以投影在这里无损。

将预算也除以 $`(\log2)/2`$，记作 $`b`$，第一坐标的平移记作 $`t\ge0`$。置

```math
 k_\lambda(b-x)=\mathbf1_{\{x\le b\}}e^{-\lambda(b-x)},\qquad
 g_\mu(x)=\int k_\lambda(b-x)e^{tx-t^2/2}\,\mu(dt,db).
```

这里 $`\mu`$ 是 $`(t,b)`$ 上的概率律。由于 $`\varphi(x-t)/\varphi(x)=e^{tx-t^2/2}`$，一般公式恰好化成

```math
 \mathcal U(\lambda)=\min_\mu\int_{\mathbb R}-\log g_\mu(x)\,\varphi(x)\,dx . \tag{2}
```

禁止平移即 $`t=0`$，得到 $`\mathcal D(\lambda)`$。极小者的存在由[投影篇 §2](Projection.md)的紧化论证及上述双向投影得到。

## 2. 只用一条实轴上的函数

定义正函数 $`f`$ 的前缀积分

```math
 K_f(t,b)=e^{-\lambda b-t^2/2}
      \int_{-\infty}^b e^{(\lambda+t)x}f(x)\varphi(x)\,dx .
```

整条曲线有下列等价表示：

```math
 \boxed{\quad
 \mathcal U(\lambda)=
 \max_{f>0}\int \log f(x)\,\varphi(x)\,dx,\qquad
 \max_{0\le t\le b_+} K_f(t,b)\le1\quad (b\in\mathbb R).
 \quad} \tag{3}
```

这里 $`b_+=\max(b,0)`$，只需取连续正函数，要求 $`\log f`$ 对标准正态绝对可积。式 (3) 是在凸集上最大化严格凹泛函；没有未知的二维混合律。它也是检验证书：任意满足约束的 $`f`$ 给下界，(2) 中任意混合给上界。

**证明。** 在 $`x\le b`$ 上，$`t>b_+`$ 时标号因子 $`e^{tx-t^2/2}`$ 随 $`t`$ 递减，所以只检查给定的区间即够。若 $`f`$ 合法，则 $`\int f g_\mu \varphi\le1`$，取对数再用 Jensen 即得下界。

取 (2) 的极小者，简写 $`g=g_\mu`$。其预算 $`b`$ 必向上无界，否则右边一整段上 $`g=0`$。故 $`g`$ 处处为正，在每个紧区间都有正下界：只取预算高于区间、两参数都在某个有界集内的一份正质量即可。又 $`g(x)\le e^{x^2/2}`$，且在充分负的 $`x`$ 上 $`g(x)\ge c e^{C x}`$，后者只须固定一份有界参数的正质量。

将任一单核按小比例混进最优律，沿这个方向求右导数，得到

```math
 K_{1/g}(t,b)\le1,\qquad
 K_{1/g}(t,b)=1\quad\text{在 }\mu\text{ 的支撑上}. \tag{4}
```

具体说，将单核相对于 $`g`$ 的比值记作 $`r(x)`$，则
$`\int\log(1+\eta(r-1))\varphi\le0`$。除以 $`\eta`$ 再令 $`\eta\downarrow0`$，正部用单调收敛，负部一致有界。按 $`\mu`$ 平均后不等式成为等号。前面的尾界保证 $`K_{1/g}`$ 及其对 $`t`$ 的偏导连续，所以等号延伸到支撑。

由最优值有限及 $`\log g(x)\le x^2/2`$，$`\log g`$ 对标准正态绝对可积。还需排除 $`g`$ 的跳跃。它左连续；若预算在 $`b`$ 有原子，则 $`g(b+)<g(b)`$。取支撑中该预算对应的一点 $`(t,b)`$。函数 $`K_{1/g}(t,\cdot)`$ 此处取最大值 1，两侧导数依次为

```math
 \frac{\varphi(b-t)}{g(b)}-\lambda,\qquad
 \frac{\varphi(b-t)}{g(b+)}-\lambda .
```

右导数严格大于左导数，不可能是极大点。因此预算无原子，$`g`$ 连续，$`f=1/g`$ 即达到 (3)。严格凹性及正态满支撑给出 $`f`$ 的唯一性。

### 最优混合也唯一

称 (4) 中的等号点为接触点。对每个这样的点，关于 $`b`$ 的导数为零，所以

```math
 g(b)=\varphi(b-t)/\lambda . \tag{5}
```

若 $`t>0`$，对 $`t`$ 的导数也为零：把
$`\mathbf1_{\{x\le b\}}e^{(\lambda+t)x}\varphi(x)/g(x)`$ 归一化，所得分布均值恰为 $`t`$。故 $`t<b`$；固定 $`t>0`$ 时，均值随截点 $`b`$ 严格增加，接触预算至多一个。反过来，固定 $`b\le0`$ 只能取 $`t=0`$；固定 $`b>0`$ 时，(5) 在 $`0\le t<b`$ 上也至多一解。

若 $`t_2>t_1`$，则 $`K_{1/g}(t_2,b)/K_{1/g}(t_1,b)`$ 随 $`b`$ 严格增加，因为除常数外它是递增函数 $`e^{(t_2-t_1)x}`$ 在 $`x\le b`$ 下的加权平均。于是接触点按预算从小到大排列时，平移不可能下降。**支撑落在一条单调曲线上，而且在平移为正的部分严格递增。**

为说明这条曲线上的质量也被唯一确定，先注意接触预算有统一下界。对 $`b<0`$，$`K_{1/g}(t,b)\le K_{1/g}(0,b)`$，后者在 $`b\to-\infty`$ 时趋零，因为 $`\varphi/g`$ 在左尾可积。若两份最优混合之差为有符号测度 $`\Delta`$，它们给出同一个 $`g`$。在全部预算左边，约去 $`e^{\lambda x}`$ 得

```math
 \int e^{tx}e^{-t^2/2-\lambda b}\,\Delta(dt,db)=0.
```

取 $`x=-L-j`$，$`L`$ 固定且充分大，$`j`$ 取非负整数。于是以 $`e^{-Lt-t^2/2-\lambda b}`$ 加权后的差测度，在坐标 $`e^{-t}`$ 上所有矩为零。由多项式在 $`[0,1]`$ 上稠密，其投影为零。正平移处 $`t`$ 已唯一确定 $`b`$，且对应关系单调可测，故两混合在该处相同。余下 $`t=0`$ 部分由 $`\int_{b\ge x} e^{-\lambda b}\Delta(\{0\},db)=0`$ 对所有 $`x`$ 成立而唯一确定。

**这条曲线从哪里开始？** 支撑中有最低预算 $`b_0`$，因为有下界且 $`0\le t\le b_+`$。设其平移为 $`t_0`$。在 $`x\le b_0`$ 上，$`e^{-(\lambda+t_0)x}g(x)`$ 不减：所有预算都仍在积分内，所有平移都至少为 $`t_0`$。于是求 $`K_{1/g}(t_0,b_0)`$ 时的被积函数是 $`\varphi(x)`$ 乘一个不增的正函数。它的归一化均值至多为标准正态截在 $`b_0`$ 以下的均值，严格为负。因此对 $`t`$ 的偏导严格负，只能有 $`t_0=0`$。由偏导连续和每个预算至多一个接触平移，支撑在 $`b_0`$ 的某个右邻域中仍只有零平移，故最优混合给零平移正质量。

另一方面，平移也不能有有限上界 $`T`$。否则沿支撑令 $`b\to\infty`$，(5) 迫使 $`g(b)\to0`$；对 $`b\le x\le b+1`$，又有 $`g(x)\le e^{\lambda+T}g(b)`$。只积这一段就得到 $`K_{1/g}(b+1,b+1)\to\infty`$，违背 (4)。所以零平移与任意大的平移在同一份解中都不可省。

## 3. 每个有限正价格都省不到四分之一

写 $`x_+=\max(x,0)`$，定义

```math
 c(x,t)=\tfrac12t^2-tx+\tfrac12x_+^2\ge0,\qquad
 R_\mu(x)=\int \lambda k_\lambda(b-x)e^{-c(x,t)}\,\mu(dt,db).
```

不乘 $`e^{-c}`$ 时，单个核是 $`b-E/\lambda`$ 的概率密度，其中 $`E`$ 为单位指数变量。故 $`R_\mu`$ 总质量至多为一。由于 $`g_\mu=e^{x_+^2/2}R_\mu/\lambda`$，有精确分解

```math
 \mathcal U(\lambda)
 =\log(\lambda\sqrt{2\pi})+\tfrac14+
     \min_\mu D(\varphi\Vert R_\mu),\qquad
 D(\varphi\Vert R)=\int\varphi\log(\varphi/R). \tag{6}
```

四分之一来自 $`\mathbb E[Z_+^2]/2=1/4`$，其中 $`Z`$ 为标准正态。

取最优混合的预算边际 $`\rho`$，记 $`h_\rho(x)=\int k_\lambda(b-x)\rho(db)`$。逐点有 $`R_\mu\le\lambda h_\rho`$，且在几乎所有 $`x>0`$ 严格：要在正半轴取等，所有贡献都得用恰好为 $`x`$ 的平移，但平移边际至多只有可数个原子，且 $`h_\rho(x)>0`$。由 $`0\le-\log h_\rho\le-\log g_\mu+x_+^2/2`$，以下积分均有限。因此

```math
 \mathcal U(\lambda)>\int-\log h_\rho\,\varphi-\tfrac14
 \ge\mathcal D(\lambda)-\tfrac14 .
```

另一侧 $`\mathcal U<\mathcal D`$ 也已证明：不平移的最优混合由[均衡篇式 (5)](Normal.md)给出，而这里的最优混合不能只有零平移。

当 $`\lambda\downarrow0`$，两条曲线首项相同。事实上，令 $`a`$ 满足 $`\varphi(a)/\Phi(a)=\lambda`$。单核的总质量只依赖 $`b-t`$，其最大值为

```math
 \max_y e^{-\lambda y+\lambda^2/2}\Phi(y-\lambda)
    =e^{-\lambda a-\lambda^2/2}\Phi(a),
```

因为最大点是 $`y=a+\lambda`$。相对熵不小于第二份测度总质量的负对数，再用均衡篇的上界，得到

```math
 \lambda a+\lambda^2/2-\log\Phi(a)
 \le\mathcal U(\lambda)\le\mathcal D(\lambda)
 \sim\lambda\sqrt{2\log(1/\lambda)} .
```

左端也与最右端等价。这里总质量指 (2) 中的 $`\varphi g_\mu`$，并非 (6) 中的 $`R_\mu`$。

## 4. 为什么极限正好省下四分之一？

证明更细的余项：

```math
 \min_\mu D(\varphi\Vert R_\mu)
       =\frac1{4\lambda^2}+o(\lambda^{-2}).
 \tag{7}
```

记 $`R_{t,b}`$ 为单核的密度。先给下界。固定 $`\epsilon,L>0`$，取 $`\lambda\epsilon>L`$。若 $`b\ge\epsilon`$，在 $`0\le E\le L`$ 上有 $`x=b-E/\lambda>0`$，从而

```math
 1-\int R_{t,b}\ \ge
 \int_0^L\left[1-\exp\left(-\frac{(y-\lambda(b-t))^2}{2\lambda^2}\right)\right]e^{-y}\,dy
 \ \ge\ \frac{c_L}{\lambda^2}-O_L(\lambda^{-4}),
```

其中 $`c_L=\tfrac12\min_{z\in\mathbb R}\int_0^L(y-z)^2e^{-y}\,dy\to1/2`$。第二步先把 $`\lambda(b-t)`$ 截到 $`[0,L]`$，只会减小被积函数，然后在有界区间作 Taylor 展开。这个下界不依赖平移如何选择。

任取 $`0<c<c_L`$，令 $`f(x)=1+c\lambda^{-2}\mathbf1_{\{x\ge\epsilon\}}`$。对全部充分大的 $`\lambda`$，有 $`\int f R_{t,b}\le1`$：在 $`b\ge\epsilon`$ 时用上面的质量缺口，$`b<\epsilon`$ 时只用总质量。于是 Jensen 给

```math
 D(\varphi\Vert R_\mu)\ge\int\varphi\log f
 =(1-\Phi(\epsilon))\log(1+c/\lambda^2).
```

先令 $`\lambda\to\infty`$，再令 $`c\uparrow c_L,\ L\to\infty,\ \epsilon\downarrow0`$，得到 (7) 下界。

**上界构造：平移向后退一步。** 取 $`a`$ 满足 $`\varphi(a)/\Phi(a)=\lambda`$，使用[均衡篇](Normal.md)的最优预算

```math
 \rho(db)=(1+b/\lambda)\varphi(b)\mathbf1_{\{b\ge a\}}\,db,
 \qquad t=(b-1/\lambda)_+ .
```

为计算混合，给定 $`x`$ 后让 $`B`$ 依 $`k_\lambda(b-x)\rho(db)/h_\rho(x)`$ 分布。记 $`y=\max(x,a)`$，则

```math
 \Pr(B-y\ge u\mid x)
 =e^{-\lambda u}\frac{\varphi(y+u)}{\varphi(y)}
 =e^{-(\lambda+y)u-u^2/2}\quad(u\ge0).
```

在 $`X\sim\varphi`$ 下平均，由 Jensen 得

```math
 D(\varphi\Vert R_\mu)
 \le D(\varphi\Vert\lambda h_\rho)
      +\mathbb E\,c(X,(B-1/\lambda)_+).
```

首项由[均衡篇式 (14)](Normal.md)为 $`o(\lambda^{-2})`$。次项中处处有

```math
 c(x,(B-1/\lambda)_+)\le\tfrac12(B-x-1/\lambda)^2 .
```

对 $`x\ge0`$ 这是投到非负半轴不增距离；对 $`x<0`$，平移为零时左边为零，平移为正时右边比左边多出 $`x^2/2`$。

当 $`\lambda\to\infty`$，$`a\sim-\lambda`$ 且 $`\lambda+a>0`$。在 $`x\ge-\lambda/2`$ 上，充分大时 $`y=x`$，$`\lambda(B-x)`$ 的条件尾概率不超过 $`e^{-u/2}`$，而对任一固定 $`x`$ 它趋向单位指数律。对固定 $`x>0`$，$`\lambda^2 c`$ 的条件期望因而趋于 $`1/2`$；对固定 $`x<0`$，平移为正需要 $`\lambda(B-x)>1-\lambda x`$，故该条件期望趋于零。这些条件期望一致有界。在 $`x<-\lambda/2`$ 上，$`B-y`$ 的尾概率不超过 $`e^{-u^2/2}`$，而 $`0\le y-x\le |x|`$，故这一段乘 $`\lambda^2`$ 后的总贡献仍趋零。于是次项乘 $`\lambda^2`$ 后趋于 $`1/4`$，证明 (7)。

最后，$`\mathcal D(\lambda)=\log(\lambda\sqrt{2\pi e})+o(\lambda^{-2})`$。将它与 (6)、(7) 相减即得 (1)。这里取的是先有临界曲线、再让 $`\lambda`$ 增大的极限，不把这一余项直接用于随 $`N`$ 增长的参数。
