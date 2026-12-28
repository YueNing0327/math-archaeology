# 不先假设平方根密度：幂次外场的 Airy 边缘

把 $`N\ge2`$ 个点放在实线上，给定**固定实数** $`p\gt1`$，在 $`\eta_1\lt\dots\lt\eta_N`$ 中最小化
```math
 \mathcal H_p(\eta)=\frac1p\sum_i|\eta_i|^p-\sum_{i<j}\log(\eta_j-\eta_i).
```
这里外场项没有额外的 $`N`$ 倍。记 $`a_1\gt a_2\gt\dots`$ 为 $`\mathrm{Ai}`$ 的负零点，$`g=|a_2|-|a_1|`$。最左点和首个间隙分别记为 $`-A=\eta_1`$、$`\delta=\eta_2-\eta_1`$。

**第一条结论：先用首隙作尺子。** 每个固定编号 $`i`$ 都有
```math
 \boxed{\displaystyle
 \frac{\eta_i-\eta_1}{\delta}
 =\frac{|a_i|-|a_1|}{g}+O_{p,i}(N^{-1/3}).} \qquad (1)
```
包括 $`1\lt p\lt2`$ 在内。证明不输入连续密度，也不要求外场在原点有二阶导数。

**第二条结论：四次势连原点和尺子也能算出来。** 若 $`p=4`$，设
```math
 h=\sqrt{2N/3},\qquad A_0=\sqrt{2h}=(8N/3)^{1/4},
 \qquad \ell=(18A_0h^2)^{-1/3}=(12NA_0)^{-1/3}.
```
则
```math
 \boxed{\displaystyle
 \eta_i=-A_0+|a_i|\ell+O_i(\ell N^{-1/3}),\qquad
 \delta=g\ell+O(\ell N^{-1/3}).} \qquad (2)
```
宏观长度为 $`N^{1/4}`$ 量级，边缘刻度为 $`N^{-5/12}`$ 量级，两者之比 $`\ell/A_0`$ 正是 $`N^{-2/3}`$ 量级。这一步不再拿前两粒子的实际位置来定标。

## 1. 让有限力矩控制误差

固定 $`N`$，任一点逃向无穷时幂次外场压过所有对数项，在有界区域里碰撞则能量趋于正无穷。故最小值在内部取到。外场严格凸，负对数项凸，所以解唯一，反射对称给 $`\eta_{N+1-i}=-\eta_i`$。一阶条件与乘以 $`\eta_i`$ 后的两两求和给
```math
 \sum_{j\ne i}\frac1{\eta_i-\eta_j}=f(\eta_i),\qquad
 f(t)=\mathrm{sgn}(t)|t|^{p-1},\qquad
 \sum_i|\eta_i|^p=\frac{N(N-1)}2.
```
特别地 $`A^p\ge(N-1)/2`$。

引用[有限力差的定量定理](ring-edge-rate.md)，先归一为 $`x_i=(\eta_i+A)/\delta`$，故 $`x_1=0,x_2=1`$。令
```math
 F_i=\sum_{j\ne i}\frac1{x_i-x_j},\quad
 e_i=F_i-F_1,\qquad
 S_r=\sum_{j=2}^N x_j^{-r},\quad E=\sum_{j=2}^N |e_j|/x_j^3.
```
下文用的有限恒等式为
```math
 \begin{aligned}
 S_1&=-F_1=\delta A^{p-1},\\
 \sum_{j=2}^N e_j/x_j^2&=2S_3,\qquad
 2\sum_{j=2}^N e_j/x_j=3S_2+S_1^2.
 \end{aligned} \qquad (3)
```
后两式也可直接由 $`e_j=2/x_j+\sum_{l\ge2,\ l\ne j} x_j/[x_l(x_j-x_l)]`$ 配对得到。外力递增，$`e_j\ge0`$；于是 $`e_2=2-\sum_{j\ge3}1/[x_j(x_j-1)]\ge0`$ 给出 $`1\le S_3\le S_2\le3`$。

观察整个区间上从**左端**引出的割线斜率，而不是各点的导数：
```math
 \frac{e_j}{x_j}=\delta^2 A^{p-2}q_p(\eta_j/A),\qquad
 q_p(t)=\frac{1+\mathrm{sgn}(t)|t|^{p-1}}{1+t}.
```
于 $`t=-1`$ 补值 $`p-1`$ 后，$`q_p`$ 在 $`[-1,1]`$ 上连续且处处正，故上下界只依赖 $`p`$。由 (3)，
```math
 1\asymp 2S_3\asymp_p \delta^2 A^{p-2} S_1
 =\delta^3 A^{2p-3},\qquad
 E\asymp_p \delta^2 A^{p-2} S_2\asymp_p A^{-p/3}
 \lesssim_p N^{-1/3}. \qquad (4)
```
这里 $`\asymp_p`$ 表示上下夹住的正常数只依赖固定的 $`p`$。特别地 $`\delta/A\lesssim_p N^{-2/3}`$。定量定理给 (1)，也给后面用的两个系数：
```math
 a=3S_2=|a_1|g^2+O_p(N^{-1/3}),\qquad
 b=4S_3=g^3+O_p(N^{-1/3}). \qquad (5)
```
至此得到的是精确最小点的相对位置；没有断言任意近似最小点同样满足 (1)。关于二次外场下的近似最优，另见[总能量误差的转移](ring-edge-example.md)。

## 2. 四次势：在虚轴上夹住二阶矩

以下固定 $`p=4`$。设 $`M_2=\sum_i\eta_i^2`$，$`P(z)=\prod_i(z-\eta_i)`$。在任一根处有 $`P''(\eta_i)=2\eta_i^3P'(\eta_i)`$，故 $`(P''-2z^3P')/P`$ 为多项式。将 $`P'/P=N/z+M_2/z^3+O(z^{-5})`$ 代入无穷远展开即得
```math
 P''-2z^3P'+2(Nz^2+M_2)P=0. \qquad (6)
```
这一步**没有**预先知道系数 $`M_2`$。关键是可用两次不同的代入夹住它。对 $`y\gt0`$ 记
```math
 B(y)=\sum_i\frac{y}{y^2+\eta_i^2},\qquad
 \frac{P'(\mathrm i y)}{P(\mathrm i y)}=-\mathrm i B(y),\qquad
 |B'(y)|\le N/y^2 .
```
对称性保证中式。把 (6) 除以 $`P`$，用 $`P''/P=(P'/P)'+(P'/P)^2`$，在虚轴得
```math
 2M_2=B'(y)+(B(y)-y^3)^2+2Ny^2-y^6. \qquad (7)
```

* 取 $`y^2=h`$。最后两项达到最大值 $`2h^3`$，中间平方项非负，得 $`2M_2\ge2h^3-N/h`$。
* 另取 $`B(y)=y^3`$。令 $`s=y^2`$，即求 $`s=\sum_i1/(s+\eta_i^2)`$ 的唯一正解，存在唯一性由两端的极限与单调性得到。由柯西不等式及 $`\sum_i\eta_i^4=N(N-1)/2`$，
  ```math
   s\ge\frac{N}{s+M_2/N},\qquad
   M_2/N\le\sqrt{(N-1)/2}.
  ```
  于是 $`s\gtrsim\sqrt N`$。此时平方项消失，故 $`2M_2\le2h^3+O(\sqrt N)`$。

两式合并，
```math
 M_2=h^3+O(\sqrt N). \qquad (8)
```
这里只用有限多项式和实变量不等式，没有假设一条极限密度曲线。

## 3. 从矩恢复绝对位置

四次势给出精确等式
```math
 e_j/x_j=\delta^2(\eta_j^2-A\eta_j+A^2)
        =\delta^2(3A^2-3A\delta x_j+\delta^2 x_j^2).
```
对第一种写法用 (3) 的最后一式，注意求和不含 $`\eta_1=-A`$。对第二种写法先除以 $`x_j`$，再用 (3) 及 $`\sum x_j=NA/\delta`$，得到
```math
 \begin{aligned}
 a&=\delta^2\left[2M_2+2(N-3)A^2-A^6\right],\\
 b&=2\delta^3 A(3A^4-2N+3).
 \end{aligned} \qquad (9)
```
由 $`a\gt0`$、(8) 和 $`A^4\ge(N-1)/2`$，先有 $`A\asymp N^{1/4}`$：上界只须将 $`A^6\le2M_2+2NA^2`$ 除以 $`A^2`$。再由 (4)，$`\delta\asymp A^{-5/3}\asymp\ell`$。

式 (9) 的第一行现在可以因式分解：
```math
 \begin{aligned}
 a/\delta^2
 &=2h^3+2NA^2-A^6+O(\sqrt N)\\
 &=(A_0^2-A^2)(A^2+h)^2+O(\sqrt N).
 \end{aligned}
```
所以 $`A_0-A=O(\ell)`$：左端是 $`O(N^{5/6})`$，右端乘在 $`A_0-A`$ 上的因子与 $`N^{5/4}`$ 同阶。特别地 $`A/A_0=1+O(N^{-2/3})`$。这使
```math
 (A_0+A)(A^2+h)^2=\ell^{-3}(1+O(N^{-2/3})),\qquad
 2A(3A^4-2N+3)=\ell^{-3}(1+O(N^{-2/3})).
```
两处的同一主系数都是 $`18A_0h^2`$。因此
```math
 b=(\delta/\ell)^3(1+O(N^{-2/3})),\qquad
 a=(\delta/\ell)^2\frac{A_0-A}{\ell}+O(N^{-1/3}).
```
后式的误差包括 $`\delta^2 O(\sqrt N)=O(N^{-1/3})`$。用 (5) 先解出 $`\delta/\ell=g+O(N^{-1/3})`$，再得 $`(A_0-A)/\ell=|a_1|+O(N^{-1/3})`$。结合 (1) 和 $`\eta_i=-A+\delta x_i`$，即得 (2)。

## 4. 独立复算有限四次势

[有理区间脚本](verify_ring_edge_power.py)没有用外部零点表，也不靠浮点优化器返回的驻点。令 $`m=\lfloor N/2\rfloor`$，将 $`P(z)=\sum_{j=0}^m c_j z^{N-2j}`$，$`c_0=1`$，代入 (6)。写 $`Q_j(M)=(-1)^j 2^j j!\,c_j`$，从 $`Q_0=1,\ Q_1=M`$ 递推
```math
 Q_{j+1}=M Q_j-j(N-2j+2)(N-2j+1)Q_{j-1}
 \qquad(1\le j\le m).
```
终止条件为 $`Q_{m+1}(M)=0`$。脚本先用异号端点夹住一个这样的实数 $`M`$，再在整个参数区间上一致确认 $`P(z)/z^{N\bmod 2}`$ 有 $`m`$ 个互不重合的正根。反射并补上可能的中心零点，已凑足 $`N`$ 个不同实根。由 (6) 它们满足全部平衡条件，严格凸性保证正是所求最小点。这也说明不必假定递推找到的参数是哪一个特征值。

在本目录运行：

~~~text
python -B verify_ring_edge_power.py
python -B -O verify_ring_edge_power.py
~~~

脚本复核 $`N=2,3,5,8,16,31,32,64`$，另查二阶矩、四阶矩、$`S_1`$ 和 (9) 的两个等式。例：

| $`N`$ | $`(A_0-A)/\ell`$ | $`\delta/\ell`$ |
|---:|---:|---:|
| 16 | $`[2.18945019,2.18945020]`$ | $`[2.15967379,2.15967380]`$ |
| 32 | $`[2.19929923,2.19929924]`$ | $`[1.98906848,1.98906849]`$ |
| 64 | $`[2.21440239,2.21440240]`$ | $`[1.89447093,1.89447094]`$ |

这些尺寸还远没有到可以把首隙当成极限值的程度。渐近速率来自证明，不由此表拟合。
