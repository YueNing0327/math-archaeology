# 奇数环的局部禁形：足够大的环不允许三连

[同号边的密度下界](ring-density.md)说明，大奇数环的最优词不能只留零星几条同号边。这里证明另一个方向：**虽然同号边必须很多，却不能挨在一起。**

设 $`k=2m+1`$ 为奇数，$`A`$ 为少数颜色 1 的位置，$`B`$ 为多数颜色 0 的位置。记 $`\sigma_i=-1`$ 于 $`A`$，$`\sigma_i=1`$ 于 $`B`$，下标按模 $`k`$ 循环。沿用[圆域主稿](ring.md)的两种赢家：

* 在 $`|A|=m,\ |B|=m+1`$ 的词中使同组最小弦长积 $`D_A D_B`$ 最大的任意词；
* 单位盘内的真实等距圆洞问题，轨道半径 $`d=e^{-t}`$，洞半径 $`\varepsilon=e^{-3t}`$，$`t\ge8k`$。将任意最优绕数按需要整体取补，转成上述定重词。

**定理。** 对奇数 $`k\ge2^{18}`$，两种赢家中都没有循环子词 $`000`$ 或 $`111`$，包括跨接缝的三连。因而长度大于 1 的同色段只能长 2；若 $`F`$ 为同号边数，则
```math
 \boxed{F\le\lfloor k/2\rfloor.}
```
阈值很保守，不是说要到这个规模才成立。证明不枚举这些词，而是给出一条可复核的三点不等式：一旦存在三连，哪怕其余位置任意安排，对数势的振幅也会超过赢家的预算。

## 1. 最坏点恰好就是全局两端

写
```math
 g_0=\log\sin(\pi/k),\qquad
 g_l=\log(2\sin(\pi l/k))\quad(1\le l<k),\qquad
 u_i=\sum_{j=0}^{k-1}g_{i-j}\sigma_j .
```
由[密度稿 §2](ring-density.md)，$`w_l=2g_l-g_{l-1}-g_{l+1}`$ 在 $`1\le l\le m`$ 时全正，且 $`\sum w_l=\log 2`$。因此
```math
 u_{i+1}+u_{i-1}-2u_i
 =\sum_{l=1}^m w_l(2\sigma_i-\sigma_{i-l}-\sigma_{i+l}).
```
若 $`i\in B`$，右边严格正，因为总有另一种颜色；若 $`i\in A`$ 则严格负。于是最小值只在 $`B`$ 取到，最大值只在 $`A`$ 取到。由全弦积等于 $`k`$，得到精确关系
```math
 \boxed{\displaystyle
 \tfrac12\mathrm{osc}u
 =\log\frac{k}{\sin(\pi/k)}-\log(D_A D_B),\qquad
 \mathrm{osc}u=\max_i u_i-\min_i u_i.} \qquad (1)
```

**参考词的三段估计。** 仍用[密度稿 §§1–2](ring-density.md)的未居中二次取整参考词。沿用那里的 $`B_j,\theta_j,V_i`$，记 $`Z_l(i)=V_{i+l}+V_{i-l}-2V_i`$。为降低环长阈值，分别处理短、中、长偏移。当 $`k\ge2^{18}`$ 时，
```math
 |Z_l(i)|\le
 \begin{cases}
 2+\mathbf1_{l\ {\mathrm{odd}}}+l^2/k,&1\le l\le31,\\
 4+\mathbf1_{l\ {\mathrm{odd}}}+1017/k,&32\le l\le509,\\
 20/3,&509<l\le m.
 \end{cases}
```
具体地，密度稿 §1.1 中 $`|C_p(j)|\le1`$ 的证明只需 $`5p^4+p^2\lt k`$，故适用于 $`p\le15`$，给出第一段。§1.2 的接缝公式则可以独立取到 $`p=254`$，因为所需的取整等式只用 $`(254+1)^2+2(254+1)\lt k/4`$。故 §1.3 的奇偶偏移恒等式对 $`l\le509`$ 仍然成立。中段不再要求 $`|C_p(j)|\le1`$：只用 $`|B_j-\theta_j|\le1/2`$，即有
```math
 |2C_p(j)-4p^2/k|\le4 .
```
偶偏移 $`l=2p`$ 直接得到上界 4；奇偏移 $`l=2p+1`$ 另有一个符号项和 $`(4p+1)/k\le1017/k`$。最后一段用 $`|V_i|\le5/3`$。

由密度稿 §2，参考词满足 $`u_i-\bar u=-\sum_{l=1}^m w_l Z_l(i)`$，其中 $`\bar u`$ 为圆周离散均值。各段共用的 $`2+\mathbf1_{l\ {\mathrm{odd}}}`$ 在加权和中至多贡献 $`\log(16/\pi)+1/m`$。把短段二次项用 $`\sum_{l\le31}l^2w_l\le93`$ 控制；用 $`\sum_{l\gt j}w_l\le1/j`$，对所有 $`l\gt31`$ 多计 $`2+1017/k`$，再对 $`l\gt509`$ 多计 $`8/3`$，即够覆盖三段。由 (1) 及[主稿式 (5)](ring.md)的真实误差余量，两类赢家均满足
```math
 \tfrac12\mathrm{osc}u
 \le\log(16/\pi)+\frac1m+\frac{93}k+\frac{2+1017/k}{31}
       +\frac8{3\cdot509}+\frac1{100k^2}.
```
当 $`k\ge2^{18}`$ 时，$`\log(16/\pi)\lt1.628`$，其余项之和小于 $`.0703`$。后面只需
```math
 \tfrac12\mathrm{osc}u<1.6983. \qquad (2)
```

## 2. 反过来：能否从势恢复三个相邻符号？

把对角项再减去 $`1/4`$，令
```math
 v_i=u_i-\sigma_i/4,\qquad
 y_i=\frac{19\sigma_{i-1}+40\sigma_i+19\sigma_{i+1}}{78}.
```
只要三连，必有 $`|y_i|=1`$。减去对角项、再取三点加权平均，是为了使接下来的逆算子范数足够小；不改变原问题的评分。我们要证明对任意定重词有
```math
 \boxed{\displaystyle
 \left|y_i-\frac1k\right|
 \le\left(.513+\frac{19}{k}\right)
     \left(\tfrac12\mathrm{osc}u+\tfrac14\right).} \qquad (3)
```
由 (2)，$`k\ge2^{18}`$ 时右端小于 $`(.513+19/k)\,1.9483\lt1-1/k`$。有三连时左端至少为 $`1-1/k`$，矛盾。因而同号边两两不共享顶点，定理得证。剩下只证明 (3)。

### 2.1. 精确的离散乘子

对长度 $`k`$ 的数组取归一化变换
$`\widehat z(r)=k^{-1}\sum_j z_j e^{-2\pi\mathrm i rj/k}`$。
令 $`x=r/k`$，$`1\le r\lt k`$。以下函数只用于 $`0\lt x\lt1`$：
```math
 \begin{aligned}
 B(x)&=\sum_{\ell=0}^{\infty}
 \left[\frac{1}{2(\ell+x)}+\frac{1}{2(\ell+1-x)}
                 -\frac{1}{\ell+1/2}\right],\\
 A_k&=\tfrac14+\log\frac4{k\sin(\pi/k)},\qquad
 A_\infty=\tfrac14+\log(4/\pi).
 \end{aligned}
```
每个方括号非负，级数收敛。直接有
```math
 \widehat v(r)=-[A_k+B(x)]\widehat\sigma(r). \qquad (4)
```
为核对常数，先取 $`0\lt\rho\lt1`$，把对数核换成 $`\log|1-\rho e^{2\pi\mathrm i j/k}|`$。将其第 $`r`$ 个乘子减去零频乘子，用对数级数和单位根求和，得
```math
 -\sum_{\ell\ge0}\left[
  \frac{\rho^{k\ell+r}}{2(\ell+x)}
 +\frac{\rho^{k\ell+k-r}}{2(\ell+1-x)}
 -\frac{\rho^{k\ell+k}}{\ell+1}\right].
```
方括号从零单调增加（对 $`\rho`$ 求导即可）。让 $`\rho\uparrow1`$，对角奇性在相减时已经消掉。利用
$`\sum_{\ell\ge0}(1/(\ell+1/2)-1/(\ell+1))=2\log2`$，极限为 $`-B(x)-2\log2`$。再加回 $`v`$ 所用卷积核的零频乘子 $`\log k+g_0-1/4`$，即为 (4)。这里卷积是普通求和，乘子是核的**未除以 $`k`$** 的变换。

### 2.2. 一个与环长无关的函数

取三点平均的乘子 $`P(x)=(20+19\cos(2\pi x))/39`$，并定义两个周期 1 的连续函数
```math
 h_k(x)=\frac{P(x)}{A_k+B(x)},\qquad
 h(x)=\frac{P(x)}{A_\infty+B(x)},\qquad h_k(0)=h(0)=0.
```
两者在 1 也取零。由 $`\sin x\ge x(1-x^2/6)`$ 和 $`-\log(1-v)\le v/(1-v)`$，$`0\le A_k-A_\infty\le3/k^2`$（$`k\ge3`$）。因 $`B(x)\ge0,\ A_k\ge A_\infty\gt2/5`$，有
```math
 \|h_k-h\|_\infty\le \frac{3/k^2}{(2/5)^2}<19/k^2.
```
定义循环核 $`K_j=k^{-1}\sum_{r=0}^{k-1}h_k(r/k)e^{2\pi\mathrm i rj/k}`$，其和为零。由 (4)，
```math
 y_i-1/k=-\sum_j K_{i-j}v_j .
```
这里 $`1/k`$ 恰为 $`\sigma`$ 的平均。若 $`h`$ 的通常傅里叶系数满足
```math
 \boxed{\displaystyle
 \sum_{n\in\mathbb Z}|\widehat h(n)|<.513,\qquad
 \widehat h(n)=\int_0^1 h(x)e^{-2\pi\mathrm i nx}\,dx,} \qquad (5)
```
则把绝对收敛的级数代入离散采样，得到
```math
 \sum_{j=0}^{k-1}|K_j|
 \le \sum_{j=0}^{k-1}\left|\sum_{n\equiv-j\pmod k}\widehat h(n)\right|
          +k\|h_k-h\|_\infty
 <.513+19/k .
```
因此可在卷积前把 $`v`$ 减去其最大最小值的中点，再用 $`\mathrm{osc}v/2\le\mathrm{osc}u/2+1/4`$，即得 (3)。

## 3. 控制整个傅里叶级数，不能只查有限个频率

把 $`B`$ 的第零项单独取出，记 $`z=1/2-x`$，$`s=2x(1-x)`$。于是
```math
 R(x)=\sum_{\ell\ge1}
 \frac{z^2}{(\ell+1/2)((\ell+1/2)^2-z^2)},\qquad
 h(x)=\frac{sP(x)}{D(x)},\quad D(x)=1+s(A_\infty-2+R(x)).
```
这个表达式在整个闭区间 $`[0,1]`$ 都正则；周期延拓的导数在接缝处可以有跳跃。

**二阶导数界。** $`R`$ 的级数及前两阶导数一致收敛。由 $`(\ell+1/2)^2-z^2\ge\ell(\ell+1)`$ 得 $`0\le R\le1/6`$。对 §2.1 的级数从 $`\ell=1`$ 起逐项求导：
```math
 R''(x)=\sum_{\ell\ge1}\left[(\ell+x)^{-3}+(\ell+1-x)^{-3}\right].
```
各项关于 $`1/2`$ 对称且凸，最大值在端点，故 $`0\lt R''\le1+2\sum_{\ell\ge2}\ell^{-3}\le2`$。由 $`R'(0)=-1/2,\ R'(1)=1/2`$ 得 $`|R'|\le1/2`$。于是
```math
 D\ge1/5,\quad |D'|\le4,\quad |D''|\le10,\qquad
 |sP|\le1/2,\quad |(sP)'|\le4,\quad |(sP)''|\le30 .
```
这里用了 $`2/5\lt A_\infty\lt1`$、$`|P'|\le4,\ |P''|\le20`$。在分母最小的中心附近还可同步缩小分子与导数。由 $`s=1/2-2z^2`$、$`|R'|\le2|z|`$（$`R'(1/2)=0`$）和 $`1-\cos(2\pi z)\le2\pi^2z^2`$，
```math
 D\ge\frac15+\frac{16}5 z^2,\qquad |D'|\le8|z|,\qquad
 0\le sP\le\frac1{78}+5z^2\le\frac85D .
```
因此 $`|z|/D\le5/8`$、$`z^2/D\le5/16`$。令 $`q=sP`$，对商求两次导数，得到
```math
 |h''|\le\frac1D\left(
 |q''|+2|q'|\frac{|D'|}D+\frac qD|D''|
            +2\frac qD\frac{|D'|^2}D\right)
 \le5(30+40+16+64)=750=:M .
```

**线性插值的全频误差。** 令 $`N=4096`$，$`I_Nh`$ 为网格 $`j/N`$ 上的周期分段线性插值，$`e=h-I_Nh`$。每段插值误差至多 $`M/(8N^2)`$，插值斜率是导数在该段的平均，所以 $`|e'|\le M/(2N)`$ 几乎处处。$`e`$ 连续且分段光滑，可以分部积分，接缝没有函数值跳跃。对 $`|n|\le N`$ 与 $`|n|\gt N`$ 分别用柯西不等式和 Parseval 恒等式：
```math
 \begin{aligned}
 \sum_n|\widehat e(n)|
 &\le \sqrt{2N+1}\,\|e\|_2
       +\frac{\sqrt{2/N}}{2\pi}\|e'\|_2\\
 &\le\left(\frac3{16}+\frac3{8\pi}\right)\frac{M}{N^{3/2}}<.001 .
 \end{aligned} \qquad (6)
```
这里高频用了 $`\sum_{|n|\gt N}n^{-2}\le2/N`$。

**插值函数的全频绝对和恰是有限和。** 写
```math
 b_r=\frac1N\sum_{j=0}^{N-1}h(j/N)e^{-2\pi\mathrm i rj/N}.
```
分段线性插值是三角形帽函数的平移加权和，逐段积分给
```math
 \widehat{I_Nh}(n)=
 b_{n\bmod N}\left(\frac{\sin(\pi n/N)}{\pi n/N}\right)^2 ,
```
其中 $`n=0`$ 处括号取 1。此级数绝对收敛，每个剩余类中的系数都指向相同方向。在插值点重新采样时，该类系数相加恰为 $`b_r`$，故
```math
 \sum_n|\widehat{I_Nh}(n)|=\sum_{r=0}^{N-1}|b_r|. \qquad (7)
```
由下一节的有限证书，(7) 右端小于 $`.512`$；与 (6) 相加即证明 (5)。这个步骤控制了任意环长的采样，包括不是 $`N`$ 的倍数的环。

## 4. 唯一需要有限计算的常数

[verify_ring_ceiling.py](verify_ring_ceiling.py) 使用 Python 3.11 及以上的标准库和 [verify_winding.py](verify_winding.py) 的有理 $`\pi`$、对数包围。在本目录运行：

~~~text
python -B verify_ring_ceiling.py
~~~

脚本给出
```math
 0.511614729596\le \sum_{r=0}^{4095}|b_r|\le0.511629231834.
```
这是对固定网格上**精确函数值**的傅里叶和的向外包围。用以下步骤即可复核：

1. 计算 $`R(j/N)`$ 时取前 512 项。第 $`\ell`$ 项不超过 $`1/(4\ell^3)`$，所以从第 $`M_0+1`$ 项开始的尾部不超过 $`1/(8M_0^2)`$。保留项均为有理数，用整数向下取整再加回逐项舍入界。
2. 将余弦约化到第一象限，用 30 次、32 次泰勒和向两侧包围。全部定点数的单位是 $`10^{-18}`$。分母 $`D`$ 始终严格正，故直接用区间端点就能得到样本区间。
3. 令样本与余弦的区间中点分别为 $`v_j,c_j`$（落到定点格上），最大绝对误差为 $`\epsilon_v,\epsilon_c`$。两张表都实偶，变换只需余弦。对定点中值直接做整数求和，除数最后统一处理，不用浮点快速变换。两步误差之和至多为
   ```math
     \sqrt N\,\epsilon_v+N\max_j|v_j|\,\epsilon_c .
   ```
   第一项是保持精确余弦时，由归一化离散 Parseval 和柯西不等式得到的样本误差；第二项是在精确中值样本上替换余弦的总误差。
4. 另核对三段估计的截断条件、(6) 的余项及 (2)、(3) 合用的严格间隙。这不是在 $`2^{18}`$ 个顶点上求最优解，也不是对某张图的外推。

**结论的边界。** 此处排除了三连，没有排除任意长的 $`0011`$ 重复片段，也没有证明同号边比例有极限。局部禁形只是进一步讨论整体密度与分区结构的起点。
