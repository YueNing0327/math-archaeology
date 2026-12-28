# 一个无穷小三次项：把多重 ζ 系数装进一条超几何级数

[形式生成器](ring-edge-jets.md) · [二次输入](ring-edge-quadratic.md) · [三行矩阵读数](ring-depth-matrix.md) · [向固定 Airy 输入的特化](ring-depth-specialize.md) · [有理核验](verify_ring_depth_cubic.py)

以下只研究形式递推，不把三次扰动当成几何问题的新参数。沿用严格降序指标；全部取值也可直接换成对应的动机版本。**级数取 $`u^{N-1}`$，不是 $`u^N`$，才读到权重 $`N`$。**

## 1. 一个带参数的词和

令 $`N\ge2`$。对收敛指标 $`\mathbf k=(k_1,\ldots,k_d)`$，$`|\mathbf k|=\sum_i k_i=N`$，设
```math
 H_v(k)=[z^{k-2}]\frac1{(1-z)(1-(1-v)z)},\qquad
 R_v(k)=[z^k]\frac{1+vz}{(1-z)(1-(1-v)z)}.
```
定义
```math
 G_N(v)=\sum_{|\mathbf k|=N,\ k_1\ge2}
   H_v(k_1)\prod_{i>1}R_v(k_i)\,\zeta(\mathbf k),\qquad
 G(u,v)=\sum_{N\ge2}G_N(v)u^N .
```
这里首项系数与后续系数**不一样**。先固定和式最大整数 $`l`$，其余整数各自可选或不选，得到
```math
 G(u,v)=\sum_{l\ge1}
 \frac{u^2}{(l-u)(l-(1-v)u)}
 \prod_{j<l}\frac{1+vu/j}{(1-u/j)(1-(1-v)u/j)}. \qquad (1)
```
对普通实数 ζ，令 $`m=l-1`$ 并合并升阶乘，便是
```math
 \boxed{\displaystyle
 G(u,v)=\frac{u^2}{(1-u)(1-(1-v)u)}
 {}_3F_2\left(\begin{matrix}1,1,1+vu\\2-u,2-(1-v)u\end{matrix};1\right).} \qquad (2)
```
这里按 $`u=0`$ 展开；$`u,v`$ 足够小时正则，因为相邻项比为 $`(m+1)(m+1+vu)/[(m+2-u)(m+2-(1-v)u)]`$，展开为 $`1-(2-2u)/m+O(m^{-2})`$，在小闭邻域中给一致绝对收敛。动机版本则以第一条有限词和定义每一系数，不必给超几何函数赋予动机含义。

## 2. 三次扰动的精确恒等式

取 $`\epsilon^2=0`$，
```math
 f(q)=1+u q+\epsilon(1+u q)^3,\qquad
 T_N=[\epsilon u^{N-1}]\sum_{j\ge1}(I_j-1/j).
```
递推与[二次稿](ring-edge-quadratic.md)一样：
```math
 q_1=0,\quad P_1=1-f'(0),\quad d_j=f(q_j)/P_j,\quad q_{j+1}=q_j+d_j,
 \quad P_{j+1}=P_j+1+\frac{f(q_{j+1})-f(q_j)}{d_j}-f'(q_{j+1}),
 \quad I_j=\int_{q_j}^{q_{j+1}}\frac{dq}{f(q)}.
```
其中 $`f'`$ 表示对位置求导。用点表示取 $`\epsilon`$ 的一次项，以下 $`Z_j`$ 只取零阶：
```math
 P_j|_0=j-u,\qquad Z_j=(1+u q_j)|_0=\prod_{l<j}(1-u/l)^{-1},\qquad
 d_j|_0=\frac{Z_j}{j-u}.
```

**结论是没有省略乘积的逐权重等式**
```math
 \boxed{\displaystyle
 2T_N=3\zeta(N)+\sum_{k=2}^{N-2}\zeta(k)\,G_{N-k}(0)+G_N'(0).} \qquad (3)
```
此处 $`G_N'`$ 对 $`v`$ 求导。故对消去同权普通 ζ 和所有正权乘积的线性检验，$`T_N`$ 可以直接替换成 $`G_N'(0)/2`$。

令 $`W_j=P_j+f'(q_j)/2`$。割线斜率减两端导数平均，对三次项正好给 $`-\epsilon u^3d_j^2/2`$，于是
```math
 \dot W_j=-3u/2-\frac{u^3}{2}\sum_{l<j}\frac{Z_l^2}{(l-u)^2},
 \qquad
 \dot P_j=\dot W_j-\tfrac32uZ_j^2 .
```
积分原函数是 $`u^{-1}\log(1+u q)-\epsilon(1+u q)^2/(2u)`$。对数差中用
$`d_j/(1+u q_j)=[1+\epsilon(1+u q_j)^2]/P_j`$，无需另算 $`\dot q_j`$。化简得
```math
 \dot I_j=\frac{3u}{2j(j-u)}
       +\frac{u^3}{2j(j-u)}\sum_{l<j}\frac{Z_l^2}{(l-u)^2}
       -\frac{u^2 Z_j^2}{2j(j-u)^2}. \qquad (4)
```

记 $`A_j=1/[j(j-u)]`$，$`B_j=Z_j^2/(j-u)^2`$，不带下标的 $`A,B`$ 表示各自的总和。由 (1)
```math
 G(u,0)=u^2B,\qquad
 \partial_vG(u,0)=-u^3\sum_l\frac{B_l}{l-u}-u^4\sum_l B_l\sum_{j<l}A_j .
```
在 (4) 中，用 $`AB`$ 减去 $`j\lt l`$ 与 $`j=l`$ 两部分来代替 $`\sum_{j\gt l}A_jB_l`$。等号部分要和末项合并，因为 $`u A_l+1/l=1/(l-u)`$。从而
```math
 \boxed{\displaystyle 2u\sum_{j\ge1}\dot I_j
        =3u^2A+u^4AB+\partial_vG(u,0).} \qquad (5)
```
这一步把全部总和同时截到同一个上限仍成立。用 $`u^2A=\sum_{k\ge2}u^k\zeta(k)`$ 读回 (3)。

## 3. 归一化和动机提升

因 $`f(0)=1+\epsilon`$，令 $`q=(1+\epsilon)Q`$，同步将所有间隙除以 $`1+\epsilon`$，输入换成 $`f((1+\epsilon)Q)/(1+\epsilon)`$。$`P_j`$ 与每个 $`I_j`$ 都不变。新输入为
```math
 1+(1+3\epsilon)uQ+3\epsilon u^2 Q^2+\epsilon u^3Q^3 .
```
本题只取一次变分，没有两个无穷小方向的交叉项。由[二次稿 §1](ring-edge-quadratic.md)，只保留前两阶扰动时，$`u^{N-1}`$ 的变化量是 $`3\zeta(N)/N`$：二次稿递推初值为 $`1,1+3\epsilon`$，以后每项都是 $`1+3\epsilon`$。因此若用[特化稿](ring-depth-specialize.md)需要的纯三次方向，确切地有
```math
 [\epsilon]\widetilde C_{N-1}(1,0,\epsilon,0,\ldots)
 =T_N-\frac3N\zeta(N). \qquad (6)
```
特别地，任何上述线性检验在这两个变分上的读数完全相同。

为什么这不需要假定周期映射单射？(4)–(5) 给出的操作在严格和词代数中逐项成立。更具体地，把前缀乘积 $`Z_j`$ 按各位置的几何级数展开，就是在每个正权指标前取严格前缀和；前进一步的公式 $`Z_{j+1}=Z_j/(1-u/j)`$ 正是拆出使用第 $`j`$ 个位置的那些词。$`Z_j^2`$ 的乘法先按同位指标相加，再合并两边不同的位置，所以每个选中位置的指数为 $`k`$ 时有 $`k+1`$ 种拆法。$`AB`$ 的三分法也是严格和的交错乘法，包括与 $`B_l`$ 内部前缀的所有合位。因此 (3) 是这些词乘积展开后的恒等式，不是先判定两个实数相等再把等号搬回去。每个外层指标至少为 2，所用的收敛动机乘积关系见[动机稿 §1](ring-edge-motivic.md)。

## 4. 不做无穷求和的交叉核对

$`H_0(k)=k-1,\ H'_0(k)=-(k-1)(k-2)/2`$；$`R_0(k)=k+1,\ R'_0(k)=-k(k-1)/2`$。这就可逐词算 (3) 的右侧。另一条独立路线不使用居中量或总和相乘：直接对 $`P`$ 递推取扰动，令 $`y=j/(j-u)`$，得到
```math
 \dot P_{j+1}-\dot P_j=u Z_j^2(1+y-2y^2),\qquad
 \dot I_j=-\frac{\dot P_j}{j(j-u)}+\frac{Z_j^2}{j}
                  -\frac{Z_j^2}{2u}(y^2-1).
```
因为 $`1+y-2y^2=-\sum_{k\ge1}(2k+1)(u/j)^k`$，$`2T_N`$ 在任意收敛字上的直接系数是
```math
 -(k_1+1)\prod_{i>1}(k_i+1)
 +\begin{cases}
 6,&d=1,\\
 2(2k_2+1)\prod_{i>2}(k_i+1),&d\ge2.
 \end{cases}
```

[复算脚本](verify_ring_depth_cubic.py)逐项比较至权重 14，共 8191 个收敛字；又对三个有理 $`u`$、24 个截断位置比较有理项和及超几何相邻项比。权重 8 的[双洗牌证书](ring-edge-shuffle.md)给 $`-29/10`$，与二次稿的三次变分一致。有限核验不代替 (5) 的一般证明，也不判定实数的独立性。

~~~text
python -B verify_ring_depth_cubic.py
python -B -O verify_ring_depth_cubic.py
~~~
