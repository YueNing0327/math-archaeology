# 短区间筛：必有足够多的大素数

[接回方差证明](Variance.md)

设 $`\gamma=1/3-1/1000`$，$`m=\lfloor n^\gamma\rfloor`$，$`Y=4\sqrt{n/m}`$，$`W=n(n-1)\cdots(n-m+1)`$。证明

```math
 \sum_{\substack{p\mid W\\p>Y}}\log p\gg m\log n.
```

难点是排除大量 $`m<p\le Y`$ 同时整除 $`W`$。这些素数必须满足 $`\{n/p\}<m/p`$，这里花括号表示小数部分。

## 1. 倍数上的振荡界

记 $`e(x)=\exp(2\pi\mathrm i x)`$。对 $`m\le D\le Y`$、$`1\le r\le n^{0.02}`$、$`1\le h\le H=\lfloor n^{0.05}\rfloor`$，一致有

```math
 \left|\sum_{D/r<l\le2D/r}e(hn/(rl))\right|\ll n^{0.29} . \tag{1}
```

写 $`L=D/r`$，相位 $`f(x)=hn/(rx)`$，则三阶导数在 $`[L,2L]`$ 上同号，绝对值与 $`\lambda=hnr^3/D^4`$ 可比。大 $`n`$ 时 $`n^{0.332}\le D\le n^{0.335}`$，故 $`n^{-0.34}\le\lambda\le n^{-0.218}`$。取 $`Q=\lfloor\lambda^{-1/3}\rfloor`$，有 $`1\ll Q<L`$。

给出差分估计的细节。若长度不超过 $`L`$ 的区间上 $`g''`$ 同号且绝对值与 $`\nu`$ 可比，$`0<\nu\ll1`$，则

```math
 \left|\sum_l e(g(l))\right|\ll L\sqrt\nu+\nu^{-1/2}.
```

当 $`\nu`$ 不小时直接计数。否则按 $`g'`$ 是否距整数小于 $`\sqrt\nu`$ 切开。其值域长 $`O(L\nu)`$，故共 $`O(1+L\nu)`$ 段。每个靠近整数的区间长 $`O(1/\sqrt\nu)`$。其余区间内，去掉边缘至多两个整数点，差 $`d_l=g(l+1)-g(l)`$ 单调且处在同一 $`[j+\sqrt\nu,j+1-\sqrt\nu]`$。在此区间 $`(e(u)-1)^{-1}`$ 的上界及总变差均为 $`O(1/\sqrt\nu)`$，后者由积分其导数绝对值 $`O(1/\sin^2(\pi u))`$ 得出。将 $`e(g(l))`$ 写成相邻两项之差除以 $`e(d_l)-1`$，分部求和即可。

把原和各项在区间外置零，平移 $`0,\ldots,Q-1`$ 次取平均，对外层至多 $`O(L)`$ 个位置用柯西不等式并展开平方。对平移差 $`1\le u<Q`$，相位差 $`f(x+u)-f(x)`$ 的二阶导数绝对值与 $`u\lambda`$ 可比且同号，故

```math
 |S|^2\ll L^2/Q+\frac LQ\sum_{u=1}^{Q-1}
 \left(L\sqrt{u\lambda}+(u\lambda)^{-1/2}\right).
```

代入 $`Q`$ 后，$`|S|\ll L\lambda^{1/6}+\sqrt L\lambda^{-1/6}`$。两项依次不超过
$`D^{1/3}(hn)^{1/6}`$、$`D^{7/6}/n^{1/6}`$，均为 $`O(n^{0.29})`$，得 (1)。

## 2. 先平滑，再筛

对弧 $`[0,m/D]`$ 作一周期非负上包络 $`w`$，只含频率 $`|h|<H`$，使常数项 $`c_0\le(20/19)(m/D+20/H)`$，其他系数 $`|c_h|\ll 1/|h|`$。具体将弧向两侧各扩 $`10/H`$，与核

```math
 H^{-1}\left|\sum_{j=0}^{H-1}e(jx)\right|^2
```

作圆周卷积后乘 $`20/19`$；扩满时取常函数 1。该核积分为 1，在 $`0<|x|\le1/2`$ 时至多为 $`1/(4Hx^2)`$，故距零超过 $`10/H`$ 的总质量至多 $`1/20`$。系数界由弧的指数积分直接得到。由 (1)，对 $`r\le n^{0.02}`$ 有**双向误差**公式

```math
 \sum_{\substack{D<d\le2D\\r\mid d}} w(n/d)
 =c_0D/r+O(n^{0.29}\log n).
```

取 $`z=\lfloor n^{0.01}\rfloor`$，$`\mu,\varphi`$ 分别是莫比乌斯函数、欧拉函数。令

```math
 G=\sum_{j\le z}\frac{\mu(j)^2}{\varphi(j)},\qquad
 y_j=\frac{\mu(j)}{G\varphi(j)},\qquad
 \frac{\ell_d}{d}=\sum_{\substack{j\le z\\d\mid j}}\mu(j/d)y_j
 \quad(1\le d\le z).
```

有 $`\ell_1=1`$，$`|\ell_d|\le d/\varphi(d)`$：非零项中 $`j`$ 必为无平方因子的 $`d`$ 与互素余因子的乘积。故 $`\sum|\ell_d|\ll z\log z`$，因为 $`d/\varphi(d)`$ 不超过约数个数。并且 $`G\ge\sum_{a\le z}1/a\ge\log z`$，这是将正整数按不同素因子之积 $`j`$ 分组，每组全部倒数之和为 $`1/\varphi(j)`$。由莫比乌斯反演及 $`\gcd(d,l)=\sum_{j\mid d,\ j\mid l}\varphi(j)`$，

```math
 \sum_{d,l\le z}\frac{\ell_d\ell_l}{\operatorname{lcm}(d,l)}
 =\sum_{j\le z}\varphi(j)
  \left(\sum_{\substack{d\le z\\j\mid d}}\ell_d/d\right)^2
 =\sum_{j\le z}\varphi(j)y_j^2=1/G.
```

故 $`(D,2D]`$ 中整除 $`W`$ 的素数个数至多为

```math
 \sum_{D<a\le2D}w(n/a)\left(\sum_{\substack{d\mid a\\d\le z}}\ell_d\right)^2
 \le c_0 D/G+O(n^{0.31}(\log n)^3)
 \le 110\,m/\log n
```

（充分大 $`n`$）。第一步因目标素数超过 $`z`$，筛权平方为 1。最后一步用 $`D/H=o(m)`$ 及 $`100\cdot20/19<110`$。

## 3. 对照总质量

$`\log W=(1+o(1))m\log n`$。如基础证明第 1 节，$`p\le m`$ 对它的贡献至多为 $`(\gamma+o(1))m\log n`$。覆盖 $`m<p\le Y`$ 所需的二倍区间个数至多

```math
 \frac{\log(Y/m)}{\log2}+1
 =\left(\frac{0.0015}{\log2}+o(1)\right)\log n .
```

每个这样的素数只整除一项，连同重数的贡献至多 $`\log n`$。由上节，故该段的总贡献至多 $`(110\cdot0.0015/\log2+o(1))m\log n`$。用 $`\log2>1/2`$，这两段的系数之和严格小于 1。剩余 $`p>Y`$ 的指数至多 4，故去掉重数后仍有 $`\gg m\log n`$ 的对数质量，证毕。
