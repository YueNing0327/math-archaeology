# 无偏移也能张满：任意多条直线的本征值与全部转移

[间隙的李矩阵](ring-bridge-poles.md) · [有理和模素数复核](verify_ring_ladder_plain.py)

令 $`m\ge2,\ n=m-1`$。所有偏移取零，故 $`P(x)=x^m,\ B(x)=\prod_{i=1}^m(x-s_i)`$。取 $`E=\partial_3,\ F=\partial_5`$，对 $`M=E,F`$ 沿用
```math
 \mathscr R_m(M)=\begin{pmatrix}0&b_M\\0&K_M\end{pmatrix}
```
的记号。**真正的间隙和用的是固定分子 $`N=1`$，不是任意挑选的向量。**

**定理。** 可选互异正有理斜率，使以下性质同时成立，并在这些点附近保持：

1. $`K_E`$ 和 $`K_F`$ 各有 $`n`$ 个互异正本征值，特别地两者可逆。对 $`K_E`$ 的本征值 $`\lambda_i`$ 加上 $`\lambda_0=0`$ 后，所有有向差 $`\lambda_i-\lambda_j`$（$`i\ne j`$）互不相同。固定 $`s_1=1`$，$`\lambda_1,\ldots,\lambda_n`$ 对 $`s_2,\ldots,s_m`$ 的雅可比非奇异，故实参数下的谱包含开集。
2. 用上三角剪切将 $`E`$ 上行消去，再在下块的本征基中表示。此时 $`\mathscr R_m(E)`$ 是对角矩阵；$`\mathscr R_m(F)`$ 除第一列以外的**每一个非对角位置**都非零。分子 $`N=1`$ 在下块本征基中的全部坐标也非零。
3. 两个矩阵生成全部第一列为零的矩阵李代数。交换子代数的下块是 $`\mathfrak{sl}_n`$，上行任意。

取 $`(1,7)`$ 起步，每次加一条充分小的正有理斜率即可。小量门槛可依赖已选斜率，**不要求一组固定公比对所有维数通用**。相似变换只用于辨认矩阵；若计算原始读数，首行泛函也要按逆变换带回去。

## 1. 留数坐标和同一个双线性型

记
```math
 r_i=\frac{s_i^m}{B'(s_i)},\qquad u_i=\frac{N(s_i)}{B'(s_i)},\qquad
 a=\sum s_i=\sum r_i,\qquad c=\sum s_i^2 .
```
$`R=x^m/B,\ T=N/B`$ 在 $`s_i`$ 处的留数就是 $`r_i,u_i`$。故 $`\deg N\le m-2`$ 的空间等同于 $`V=\{u\mid \sum u_i=0\}`$。在 $`V`$ 上取
```math
 \langle u,v\rangle=\sum_i u_i v_i/r_i .
```
这个型不要求正定。它非退化，因为在整个坐标空间里 $`V^\perp`$ 由 $`r`$ 张成，且 $`\sum r_i=a\ne0`$。

令 $`R_j=[x^{-j}]R`$。将 $`M`$ 的每个含 1 的字 $`0^{i_0}1\,0^{i_1}\cdots1\,0^{i_\ell}`$ 的系数乘以
```math
 x^{i_0}y^{i_\ell}\prod_{0<k<\ell} R_{i_k+1}
```
再相加得 $`H_M(x,y)`$。权 3、5 的反序对称性给 $`H_M(x,y)=H_M(y,x)`$。记
```math
 S_M(x)=\sum_j r_j H_M(x,s_j),\quad d_M=S_M(0),\quad
 \phi_M(x)=d_M-S_M(x),\quad c_M=\phi'_M(0).
```
对[切割公式](ring-bridge-poles.md)逐极点取留数，得到
```math
 \begin{aligned}
 b_M u&=\sum_j H_M(0,s_j)u_j,\\
 (K_Mu)_i&=\phi_M(s_i)u_i+r_i\sum_j H_M(s_i,s_j)u_j .
 \end{aligned}\qquad (1)
```
因而两下块对同一型自伴。$`b_M`$ 的度量对偶列和一个待用的标量为
```math
 (b_M^\sharp)_i=r_i\left(H_M(0,s_i)-d_M/a\right),\qquad
 \eta_M=H_M(0,0)-d_M/a .
```
特别地，$`H_E(x,y)=(x-y)^2+a(x+y)-2R_2`$，故
```math
 \phi_E(x)=cx-ax^2,\qquad c_E=c>0 . \qquad (2)
```
权 5 同样有一个正的幂和公式。按基本字表提取 $`S_F`$ 的一次项，再用 $`R=\prod_i(1-s_i/x)^{-1}`$，得到
```math
 c_F=4R_4-4aR_3-2R_2^2+4a^2R_2-a^4
     =4[x^{-4}]\log R=\sum_i s_i^4>0 .
```

## 2. 加一条线，旧上行变成新列

把新斜率记为 $`t\gt0`$，加线后的量用上标 $`+`$ 表示。留数为
```math
 r_i^+=\frac{s_i}{s_i-t}r_i,\qquad r_*^+=\tau=\frac{t^{m+1}}{B(t)} .
```
在新空间取固定的坐标 $`(u,h)\longmapsto(u-hr/a,h)`$，其中 $`u\in V`$。由 (1) 有
```math
 K_M^+=
 \begin{pmatrix}
 K_M+O(t)& b_M^\sharp+O(t)\\
 O(\tau)&c_M t+O(t^2)
 \end{pmatrix},\qquad
 b_M^+=(b_M+O(t),\,\eta_M+O(t)). \qquad (3)
```
具体说，在 $`t=0`$ 代入新方向 $`(-r/a,1)`$，旧分量的第 $`i`$ 项变为
```math
 r_i\left(-\phi_M(s_i)/a-S_M(s_i)/a+H_M(s_i,0)\right)
   =(b_M^\sharp)_i .
```
新分量由 $`\phi_M^+(t)h`$ 加上 $`\tau`$ 倍的有界线性式组成。这里展开的是矩阵而不是退化的度量；所有条目都可解析延至 $`t=0`$。

假设 $`K_M`$ 本征值正且互异，$`c_M\gt0`$。新矩阵沿旧谱和 0 各有一条实解析单根。由 (3) 第一行块解出新本征向量的旧坐标，代入末行得新根 $`c_M t+O(t^2)`$。这同时适用于 $`K_E`$ 和 $`K_F`$，故二者的单正谱与可逆性均可保持；$`c_F^+\to c_F\gt0`$ 也可继续递归。

对 $`K_E^+`$ 的新根和右本征向量，具体为
```math
 \lambda_*(t)=ct+O(t^2),\qquad
 v_*(t)=(-z+O(t),1),\qquad z=K_E^{-1}b_E^\sharp .
```
旧根的右本征向量可取为 $`(v_i+O(t),O(\tau))`$。在 $`t=0`$，新谱雅可比最后一行为 $`(0,\ldots,0,c)`$，旧子式不变，因而满秩递推。关于有向差，极限中唯一可能新增的碰撞来自把新指标和 0 互换；非零 $`\lambda_*(t)`$ 恰好将每一对拆开。两条新出现的近零差也互为相反数而不为零。

## 3. 保证所有转移都存在

以 $`U=\begin{pmatrix}1&-b_E K_E^{-1}\\0&I_n\end{pmatrix}`$ 作 $`U\mathscr R_m(M)U^{-1}`$，剪切后的 $`F`$ 上行是
```math
 \beta=b_F-b_E K_E^{-1}K_F .
```
若 $`\beta`$ 在每个旧本征向量上都非零，则新本征向量到旧空间的 $`F`$ 转移在极限中为
```math
 b_F^\sharp-K_F z=\beta^\sharp .
```
旧本征向量构成正交基且各自模方非零，所以这个向量所有坐标非零。反向转移在 $`t\gt0`$ 时由同一非退化型下的自伴性保证。旧本征向量之间的非对角转移由连续性保持。

还要保证新的上行也不丢坐标。定义
```math
 \Gamma_M=\eta_M-2 b_M z+\langle K_M z,z\rangle,\qquad
 I=\Gamma_F-\frac{c_F}{c}\Gamma_E .
```
由 (3) 的分块求逆，
```math
 b_E^+(K_E^+)^{-1}
  =\left(b_E K_E^{-1}+O(t),\
       \frac{\eta_E-b_E z}{ct}+O(1)\right).
```
虽然最末一格可能发散，但乘 $`K_F^+`$ 时末行前段为 $`O(\tau)`$。所以
```math
 \beta^+
 =\left(\beta+O(t),\
    \eta_F-b_E K_E^{-1}b_F^\sharp
            -\frac{c_F}{c}(\eta_E-b_Ez)+O(t)\right).
```
它在旧方向上的值趋于 $`\beta v_i`$；在新方向 $`(-z,1)`$ 上的极限恰为 $`I`$，用到 $`b_E K_E^{-1}b_F^\sharp=b_F z`$ 及 $`\Gamma_E=\eta_E-b_E z`$。

**同一个 $`I`$ 可以不断传下去。** 新对偶列在固定坐标中为 $`(b_E^\sharp+O(t),O(\tau))`$，故
```math
 z^+=(z+O(t),O(\tau/t)),\qquad
 K_M^+z^+=(K_M z+O(t),O(\tau)).
```
写回留数坐标，新极点给内积的贡献是 $`O(\tau/t)`$，旧极点部分连续。因此 $`\Gamma_M^+\to\Gamma_M`$，$`I^+\to I`$。只要初值非零，递归每一步都能同时保住 $`I`$ 及 $`\beta`$ 的全部坐标。这一步不能只用矩阵的普通连续性代替，因为 $`K_E^+`$ 在极限奇异。

## 4. 固定分子也能读到所有方向

设 $`N`$ 是 $`K_E`$ 的一个本征多项式，本征值为 $`\lambda`$。由 (1) 和 (2)，有次数至多为一的多项式 $`q=q_0+q_1 x`$ 满足
```math
 (\lambda-cx+ax^2)N=x^m p(x)+B(x)q(x),\qquad
 p(x)=\sum_i H_E(x,s_i)u_i . \qquad (4)
```
在每个极点代入即知整除，而 $`\sum u_i=0`$ 使 $`p`$ 至多一次，故 $`q`$ 也至多一次。令 $`u(1)`$ 表示**分子恒为 1** 的向量。部分分式给
```math
 \langle u(1),u\rangle
 =\sum_i\frac{u_i}{s_i^m}
 =-[x^{m-1}]\frac{N(x)}{B(x)}
 =-[x^{m-1}]\frac{q_0+q_1 x}{\lambda-cx+ax^2} .
```
最后一步由 $`B(0)\ne0`$ 和 (4) 得到。

递归时保持两个严格条件：
```math
 c^2>4a\lambda,\qquad |q_0|>|q_1|\rho,\qquad
 \rho=\frac{c-\sqrt{c^2-4a\lambda}}{2a}.
 \qquad (5)
```
分母的两个根为 $`0\lt\rho\lt\rho'`$。倒数展开系数 $`A_j`$ 全正，且 $`A_{j-1}\le\rho A_j`$，这从两个几何级数相乘立刻看出。因此 (5) 保证上述内积非零，亦即固定分子在每个本征方向的坐标非零。

旧方向的分子在极限趋于 $`xN`$，分母趋于 $`xB`$，所以 (4) 中的 $`q`$ 趋于原来的 $`q`$（按首一多项式作除法）。对于新方向，以新留数为 1 归一化，则 $`N^+(0)\to B(0)`$，从而
```math
 q_0^+=\frac{\lambda_*(t)N^+(0)}{-tB(0)}\longrightarrow -c .
```
与此同时 $`q_1^+`$ 有界，$`\rho^+\to0`$。故 (5) 对新旧方向都能成立。

## 5. 起点和李代数

在 $`(1,7)`$ 处取分子基 1，$`\langle u(1),u(1)\rangle=-8/49`$。直接由基本切割表得到

| $`M`$ | $`b_M`$ | $`K_M`$ | $`H_M(0,0)`$ | $`d_M`$ | $`c_M`$ | $`\Gamma_M`$ |
|---|---:|---:|---:|---:|---:|---:|
| $`E`$ | 16 | 56 | −114 | −56 | 50 | −79 |
| $`F`$ | 1684 | 3192 | −12401 | −3192 | 2402 | −7704 |

所以 $`z=-7/4,\ \beta=772,\ I=-97721/25`$。固定第一条为 1 时，第二条取 $`s`$ 给 $`\lambda=s(1+s)`$，在 7 处导数 15。式 (4) 为 $`q=8+2x`$，$`50^2\gt4\cdot8\cdot56`$ 且 $`\rho\lt50/16\lt4`$。全部归纳条件成立。若不要求每个本征方向都读到分子 1，前面 §§1–3 还可用 $`(1,2)`$ 起步，此时 $`\beta=27,\ I=-52/5`$。

在定理的对角坐标中，反复取 $`\mathrm{ad}_{\mathscr R_m(E)}`$，从一次开始即可去掉 $`F`$ 的对角线。非对角各格的乘子是互异的非零有向差，故用范德蒙德消元得到全部 $`e_{ij}`$（$`j\ne0,\ i\ne j`$）。再取括号得到下块所有无迹对角线。$`K_E`$ 迹为正，补足最后一维。证明先在实本征基进行，选有理斜率后，由秩在扩域前后不变，同样得到原坐标下有理李代数的张满。这里说的是**允许合并不同权重的矩阵张成**；若要分权重读出常数，还要单独处理齐次性。

## 6. 复核

~~~text
python -B verify_ring_ladder_plain.py
python -B -O verify_ring_ladder_plain.py
~~~

[脚本](verify_ring_ladder_plain.py)复算两组起点，对 $`2\le m\le8`$ 用斜率 $`1,7,1/2,1/4,\ldots`$ 核对留数公式和添零斜率的极限矩阵。另在模 $`1000003`$ 下分别得到前 $`n^2`$ 次伴随交换、分子 1 的循环向量组及谱幂和雅可比的秩 $`n^2,n,n`$。雅可比使用 $`\mathrm{tr}(K_E^j)/j`$，通过 $`K_E`$ 各格的次数界 $`3+i-j\le m+1`$ 对单参数精确插值求导。这些是有限核对，不声称固定公比的例子都满足 (5)，也不从模秩推断实根性。
