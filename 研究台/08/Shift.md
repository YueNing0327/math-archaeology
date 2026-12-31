# 再向前半步：有限修正有确定的方向

[有限多项式精确解](FiniteCurve.md) · [半轴精确解](kappa/README.md) · [总论](README.md)

下面仍取 $`a=(d-2)/\sqrt R\in[0,1/4]`$。以 $`r,k`$ 表示**半轴**方程的解，均为 $`a`$ 的函数。令

```math
 B(a)=\frac{k}{2}+\frac{a(r+2)}6 .
```

本篇把[有限精确解](FiniteCurve.md)中未写开的修正系数直接读出来：

```math
 \boxed{ M_d(R)=\lambda(a)+\frac{\lambda'(a)B(a)}R+O(R^{-2}). } \tag{1}
```

误差在上述整段一致，且 $`\lambda'(a)<0`$，$`B(a)>0`$。所以当 $`R`$ 充分大，有限问题的最坏差距严格小于把 $`d-2`$ 直接代入极限曲线的结果。差值在整个区间都与 $`1/R`$ 同阶。

## 1. 对固定容差，比较两个双曲角

把 $`q=r-k^2`$ 而非 $`r`$ 作为坐标，$`l=1/(3+2q)`$。先取 $`a>0`$，于是半轴解有 $`q>0`$。记 $`v_i=k^2+q+i`$，$`i=0,1`$，特别地 $`v_0=r,\ v_1=r+1`$。把有限篇里的 $`h=1/R`$ 看成独立连续变量。写

```math
 t_i=\operatorname{artanh}\sqrt{\frac{h v_i}{1-(1-i)h}} .
```

这与有限篇的 $`\operatorname{arsinh}\sqrt{v_i/D}`$ 相同，因为 $`D=R-r-1`$。记

```math
 \psi_i=\operatorname{arsinh}\frac{k\cosh t_i}{\sqrt{q+i}}
                +\frac a{\sqrt h}\,t_i.
```

在 $`h=0`$ 取解析延拓。有限篇的两个方程等价于

```math
 \sqrt q\,\sinh\psi_0=\sqrt2,\qquad
 \sqrt{q+1}\,\sinh\psi_1=\sqrt{2+q}.
```

理由是 $`(D+k^2)\sinh^2t_i-k^2\cosh^2t_i=q+i`$，直接用双曲加法公式即可。

暂时固定 $`q`$，用第一式调节 $`k`$。先看 $`h=0`$，未调节时

```math
 \psi_i=\operatorname{arsinh}(k/\sqrt{q+i})+a\sqrt{v_i},\qquad
 \partial_k\psi_i=\frac{1+ak}{\sqrt{v_i}},\qquad
 \partial_a\psi_i=\sqrt{v_i}.
```

所以调节后 $`dk/da=-r/(1+ak)`$，而

```math
 \left.\frac{d\psi_1}{da}\right|_{q,\psi_0}
 =\sqrt{r+1}-\frac r{\sqrt{r+1}}
 =\frac1{\sqrt{r+1}}>0. \tag{2}
```

另一方面，先消去第一式后的第二个残差 $`F(v_1)^2-2-q`$ 对 $`q`$ 的偏导严格为负。确实，[半轴解第 2 节](kappa/README.md)已证按第一式将 $`k`$ 看成 $`r`$ 的函数时，残差随 $`r`$ 严格递减且导数严格负；$`q=r-k^2`$ 的导数至少为 1。结合 (2) 可知解上的 $`dq/da>0`$，因而 $`\lambda'(a)<0`$。$`a=0`$ 用半轴篇求得的右导数 $`-4\sqrt2/9`$。这里比严格单调多出一层信息：导数没有孤立的零点。

## 2. 先保持 q 不动，再让有限尺度介入

在 $`h=0`$ 处固定 $`q,k,a`$ 对 $`\psi_i`$ 求导。用 $`\cosh t_i=1+hv_i/2+O(h^2)`$ 以及 $`\operatorname{artanh}x=x+x^3/3+O(x^5)`$，得

```math
 \partial_h\psi_i
 =\sqrt{v_i}\left[\frac k2+a\left(\frac{1-i}2+\frac{v_i}3\right)\right].
```

用同一第一式消掉 $`k`$ 的变化，第二角的剩余变化为

```math
 \begin{aligned}
 \left.\frac{d\psi_1}{dh}\right|_{q,\psi_0,a}
 &=\partial_h\psi_1-\sqrt{\frac r{r+1}}\,\partial_h\psi_0\\
 &=\frac1{\sqrt{r+1}}
    \left[\frac k2+\frac{a(r+2)}6\right].
 \end{aligned}
```

与 (2) 相比，两种变化相差恰好 $`B(a)`$ 倍。对第二式再作隐函数求导，两者除以同一个非零的残差导数，因此

```math
 \partial_h\Lambda(a,0)=B(a)\partial_a\Lambda(a,0)=B(a)\lambda'(a).
```

由有限篇的联合解析性，这个等式连续延拓到 $`a=0`$，且沿 $`h`$ 的二阶 Taylor 余项在紧区间上一致有界，得到 (1)。在零端 $`B(0)=1/\sqrt2`$，故修正恰为 $`-4/(9R)`$，与二次配平的精确式相符。

## 3. 给定目标时，怎样取整？

固定 $`\lambda(1/4)<\theta<1/3`$，令 $`a_\theta`$ 是 $`\lambda(a_\theta)=\theta`$ 的解。令 $`a_\theta(h)`$ 为解析方程 $`\Lambda(a,h)=\theta`$ 经过该点的分支。由上文

```math
 a_\theta(h)=a_\theta-h B(a_\theta)+O_\theta(h^2).
```

对充分大 $`R`$，所需最低配平阶数**精确地**是

```math
 \boxed{d_\theta(R)=2+\left\lceil \sqrt R\,a_\theta(1/R)\right\rceil .}
```

因为 $`\partial_a\Lambda`$ 在整段对充分小的正 $`h`$ 仍为负，而这次交点严格在区间内部。取整号里的数为

```math
 \sqrt R\, a_\theta-\frac{B(a_\theta)}{\sqrt R}+O_\theta(R^{-3/2}).
```

当它非常靠近整数时不能把余项擅自删掉；精确取整使用的是解析分支，不是截断式。

特别地，若 $`\sqrt R\,a_\theta`$ 恰为整数且 $`R`$ 充分大，就知道真交点在它的左侧不到一个单位，所以所需阶数恰为这个整数加 2。这里没有用任何一批数值样本去判断取整方向。
