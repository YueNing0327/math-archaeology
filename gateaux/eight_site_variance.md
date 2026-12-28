# 八点平方增量：精确消去质量，再用带矩的谱窗

[加托研究入口](README.md) · [数学考古首页](../README.md)

例如八处带符号观测合成后的长度为 $`0.003`$。要把它拆成若干份、每份至多七处，[仿射内切半径法](small_projection.md)给出的总费用不超过 $`\sqrt{0.003^2+1/431^2}`$。这次可以把 431 换成 **470**。关键是直接优化**长度的平方差**，不再用拆出来的各份长度平方的平均值代替它。

[标准库验证](eight_site_variance.py) · [矩窗整数提案](variance_moments.json) · [输出](eight_site_variance.txt)

## 1　一般单删的精确平方公式

取 $`n\ge2`$ 个线性无关的实 Hilbert 空间向量 $`u_i`$（符号已吸收到向量），$`Up=\sum_i p_i u_i`$。$`C_{n-1}`$ 是将非负质量分为每组至多 $`n-1`$ 项后，最小的各组像的长度和。记

```math
 H=U^*U,\quad Q=H^{-1},\quad w_i=UQe_i,\quad d_i=\|w_i\|,\quad
 R=\sum d_i,\quad a=\sum w_i,\quad C=\|a\|^2,\quad D^2=R^2-C .
```

$`D>0`$ 由三角不等式严格成立。这些符号只在本篇使用。则

```math
 \boxed{\max_{p\ge0,\ \mathbf1^\top p=1}
   (C_{n-1}(p)^2-\|Up\|^2)=D^{-2},\qquad
 p_*=\frac{R d-Q\mathbf1}{D^2}\quad\text{达到最大值}.} \tag{1}
```

证明。若有正增量，则 $`p`$ 全正。在 $`p`$ 处取分组费用支撑泛函 $`\beta`$，有 $`\beta^\top p=C_{n-1}(p)`$。由[单删公式 §2.1](one-deletion.md)，

```math
 \beta=H\ell/b,\qquad \ell_i\ge d_i,\quad L=\mathbf1^\top\ell,\quad
 b=\sqrt{\ell^\top H\ell-1}>0.
```

反过来，任意这样的 $`\ell`$ 都给出分组费用的线性下界。设 $`M=\beta\beta^\top-H`$，直接相乘有

```math
 M^{-1}=\ell\ell^\top-Q,\qquad \mathbf1^\top M^{-1}\mathbf1=L^2-C>0.
```

$`M`$ 是负定矩阵加秩一，只有一个正方向。$`\mathbf1^\perp`$ 是 $`M^{-1}\mathbf1`$ 在此二次型下的正交补，其上严格负定。因此固定 $`\ell`$ 后，$`p^\top M p`$ 在质量平面上的最大值为 $`1/(L^2-C)`$，在

```math
 p_\ell=\frac{L\ell-Q\mathbf1}{L^2-C}
```

取到。每个分量都正，因为 $`|(Q\mathbf1)_i|\le d_i\sqrt C<L\ell_i`$，且 $`\beta^\top p_\ell=bL/(L^2-C)>0`$，所以平方后的下界可用。再取最小 $`L=R`$ 即证 (1)。这里精确最大化的是平方差；它的最坏质量不必与普通差相同。

## 2　单位模型中的统一界

在[原单位模型](arbitrary-eight.md)，$`0\le t_1<\cdots<t_8\le128`$，$`u_i=s_i V(t_i)`$，$`V(t)=v_{1+t/128}`$，$`s_i=\pm1`$。本篇证明

```math
 D\ge470,\qquad
 \boxed{C_7(p)^2-\|Up\|^2\le \|p\|_1^2/470^2\quad(p\ge0).} \tag{2}
```

允许少于八处（这时左侧为零）。相对 $`1/431^2`$，上界减少约 $`15.9\%`$。这里只扣真长度，未扣投影长度；本篇推演不属于加托原文。

### 2.1　两种谱量与一个乘子

以 $`q_i=d_i/R`$ 为辅助概率，与题设质量 $`p`$ 无关。只在八列张成的空间中令

```math
 K=\sum q_i u_i u_i^*,\qquad B=K^{-1}-aa^*,\qquad X=\lambda_{\max}(B).
```

$`K^{-1}=\sum w_iw_i^*/q_i`$，故 $`B`$ 是随机向量 $`w_i/q_i`$ 的协方差，秩七，迹为 $`D^2`$。将 $`K`$ 的特征值升序记作 $`\lambda_1,\ldots,\lambda_8`$。由秩一交错，

```math
 F_7^2=\sum_{i=2}^8\lambda_i^{-1}\le D^2,\quad
 \lambda_1\ge\frac1{R^2-431^2},\quad
 \lambda_2\ge1/X,\quad
 \sum_{i=3}^8\lambda_i^{-1}\le D^2-X. \tag{3}
```

第二式用 $`\mathrm{tr}K^{-1}=R^2`$ 及[全段 $`F_7\ge431`$](spectral-sleeves.md)。

以下反设 $`D<470`$。用[十袖验证](verify_sleeves.py)复核三张新窗，$`[4,128]`$、$`[0,124]`$、$`[0,24]\cup[51,128]`$ 都给 $`F_7\ge470.040`$。故实际点中必有三锚

```math
 t_{j_1}\in[0,4],\quad t_{j_2}\in[24,51],\quad t_{j_3}\in[124,128].
```

这一次允许锚点就是首尾点。取[上轮第二个乘子](rank_nine_operators.json) $`Y,A`$，仍有 $`|Y|\le1`$。本次使用的是不先投影的残差及带惩罚的算子界：

```math
 \sup_t\|Y(t)V(t)-AV(t)\|\le\epsilon=96\cdot10^{-6},\qquad
 AA^*\preceq \nu^2 I+\eta^2\sum_{j\in J}u_ju_j^*,\quad
 \nu=1.245,\quad \eta=30,\quad J=\{j_1,j_2,j_3\}. \tag{4}
```

令 $`Y_i=Y(t_i)`$，$`m=\sum q_i Y_i`$，$`v=\sum q_i(Y_i-m)^2`$，$`z=\sum(Y_i-m)w_i`$。按协方差的 Cauchy 不等式，$`\|z\|\le\sqrt{Xv}`$。取 $`h=a/\sqrt C`$，$`x_i=\langle w_i,h\rangle`$，则 $`\sum x_i u_i=h`$，$`\sum x_i=\sqrt C`$，$`|x_i|\le d_i`$。配对后得到

```math
 \left\langle z,\sum_iY_i x_i u_i\right\rangle
 =Rv-\sum_i Y_i(Y_i-m)(d_i-x_i)\ge Rv-(1+|m|)(R-\sqrt C).
```

另一方面，和式可用 $`Ah`$ 代替，误差至多 $`\epsilon R`$。又 $`|\langle z,u_j\rangle|=|Y_j-m|`$，由程序核验的单调性和端值，三锚上的 $`Y`$ 分别落在 $`[-1,-0.9],[-0.8,0.8],[0.9,1]`$，故 $`|\sum_{j\in J}Y_j|\le1`$，三项平方和不超过 $`3+2|m|+3m^2`$。所以

```math
 Rv\le (1+|m|)(R-\sqrt C)+
 \sqrt{\nu^2 Xv+\eta^2(3+2|m|+3m^2)}+\epsilon R\sqrt{Xv}. \tag{5}
```

### 2.2　把方差放进谱窗

沿用[连续谱窗](spectral.md)中的正算子 $`0\preceq T\preceq I`$，其在任意八维压缩上的降序特征值至少为 $`1=w_1\ge w_2\ge\cdots\ge w_8>0`$（此段 $`w_i`$ 为数，非对偶向量）。不同之处是右端不再必须恒定，改验

```math
 \langle TV(t),V(t)\rangle\le H^2[1+k(Y(t)-c)^2],\qquad k=0\text{ 或 }1.
```

按 $`q`$ 加权，左边的均值为 $`\mathrm{tr}(TK)\ge\sum w_i\lambda_i`$。代入 (3)，对后三至八项用一次 Cauchy，得

```math
 \boxed{\frac1{R^2-431^2}+\frac{w_2}X+
 \frac{(\sum_{i=3}^8\sqrt{w_i})^2}{470^2-X}
 \le H^2[1+k(v+(m-c)^2)].} \tag{6}
```

一行取 $`(c,k)=(0,0)`$，九行取 $`c=-0.8,-0.6,\ldots,0.8`$、$`k=1`$。各行可以用不同的 $`T,H`$，但 $`R,X,m,v`$ 必须相同。式 (6) 迫使 $`v`$ 大，式 (5) 则不允许 $`v`$ 太大。

## 3　连续核验的细节

**算子与惩罚。** 采用[十八维嵌入和四点插值](arbitrary-eight.md)。程序 angular 重验 $`Y`$ 单调、$`|Y|\le1`$，矩阵 Frobenius 范数小于 30。它原来只计入 $`3\delta`$ 的投影插值损失，$`\delta=126\cdot10^{-9}`$。去掉投影后用 $`31\delta`$，故上界不超过 $`91600\cdot10^{-9}+28\delta<\epsilon`$。

令 $`D_\nu=\nu^2I-AA^*`$，$`J_0`$ 为无符号三锚响应的合成算子。由 inverse 核验 $`D_\nu`$ 可逆，负惯性指数为二。为证 (4)，只须证

```math
 \nu^2 J_0^*D_\nu^{-1}J_0+(\nu/\eta)^2 I_3
```

在某个二维子空间上严格负定。确实，对块矩阵
$`\left(\begin{smallmatrix}D_\nu&J_0\\J_0^*&-\eta^{-2}I_3\end{smallmatrix}\right)`$
先对 $`D_\nu`$ 消元，负惯性指数至多 $`2+1=3`$；先对右下角消元，则 $`D_\nu+\eta^2J_0J_0^*`$ 没有负方向。有限秩外的正方向可略去。程序用原有标量核的格点表，每个锚的对角再加 $`(\nu/\eta)^2`$ 向上取到 $`10^{-12}`$，割线误差不变。用[公共平面法](eight_sites_rank_nine.md)逐盒核实 432 个连续三锚盒。

**矩窗。** 变换 Gram 和七轴正交性误差、十二格点十一阶插值的控制行与余项 $`\delta_s`$ 均取自[原谱窗程序](spectral.py)。$`Y`$ 本身是每格用四点插出的三次式，故 $`1+k(Y-c)^2`$ 是至多六次式。其十一阶 Bernstein 控制数在 multipliers 中用两个三阶多项式与常数五阶多项式的乘积公式精确得到。对每一控制行 $`v_i`$、同序控制数 $`h_i`$，检验

```math
 \|T^{1/2}v_i\|^2\le (H-\delta_s)^2 h_i .
```

由平方范数的凸性，这给出整格插值向量的同型界；真实向量在范数层补回 $`\delta_s`$，因 $`1+k(Y-c)^2\ge1`$，故可把 $`H-\delta_s`$ 换成 $`H`$。所有根号在 (6) 的分子中向下取。表中整数来自离散权重设计提案，核验与搜索过程无关。

**三维标量盒。** 令 $`s=1/R,\ t=X/470^2`$，由 (3) 只须看 $`s\in(0,1/431)`$、$`t\in(0,1)`$、$`m\in[-1,1]`$。式 (6) 的左端第一项在 $`s`$ 下端取值；后两项合并，在 $`t`$ 盒上取最小值。具体地，$`w/t+u/(1-t)`$ 在 $`\sqrt w/(\sqrt w+\sqrt u)`$ 处取最小值，若该点不在盒中则用邻近端点。用 $`k=0`$ 的行直接排除，再用另外九行减去盒上最大的 $`(m-c)^2`$，对 $`v`$ 得公共下界 $`v_0`$。若 $`v_0>1`$ 则排除。

否则当 $`v_0>0`$，由 (5) 除以 $`Rv`$，得到右侧关于 $`v`$ 递减的必要条件

```math
 1\le\frac{(1+|m|)(1-\sqrt{1-D^2s^2})}{v}
 +s\sqrt{\nu^2X/v+\eta^2(3+2|m|+3m^2)/v^2}
 +\epsilon\sqrt{X/v}.
```

用 $`v_0`$ 和 $`|m|,s,t`$ 各自上端，首个根号以 $`\sqrt{\max(0,1-470^2s^2)}`$ 下界代替。右侧若小于 1 则排除。程序将唯一需直接与左边比较的中项根号移项后平方，其余根号用有理数夹到 $`10^{-12}`$。还未排除则轮流二分 $`s,m,t`$。含父盒共 1,681 个盒，最深 22 层，全部排除，证明 (2)。

## 4　复算

在本目录运行（Python 3.10+ 标准库）：

~~~powershell
python -I -B -OO -X utf8 ./verify_sleeves.py
python -I -B -OO -X utf8 ./eight_site_variance.py
~~~

第一条复核全段 $`F_7\ge431`$；第二条直接用上轮乘子表、十八维坐标和本轮矩窗，复核算子与全部新不等式。其余旧结论不作数值前提。
