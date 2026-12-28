# 把权 227 的切割压成小向量场与余切递推

[结论与秩表](ring-clock-separation.md) · [小哈密顿量](ring-clock-hamilton.md) · [计算内核](verify_ring_clock_flow.cs) · [复核入口](verify_ring_clock_flow.py)

目标是计算固定 Airy 输入的最高权读数，不枚举长二进制字。设
```math
 E=\partial_3,\quad F=\partial_5,\quad A=[E,F],\qquad
 E_i=(\mathrm{ad}_A)^iE,\quad F_k=(\mathrm{ad}_A)^kF,
 \qquad L_{ijk}=[E_i,[E_j,F_k]] .
```
采用[双终点稿](ring-order-two.md)的方向，$`\mathrm{ad}_A X=[A,X]`$。取 $`i+j+k=l`$，降权 $`N=8l+11`$。本页算法一次算出同一个 $`l`$ 的全部三元组。权 211 对应 $`l=25`$，只需 351 个最终条目；直接枚举收敛词有 $`2^{209}`$ 个。以下所有级数均逐次截断。

## 1. 一次计算的状态

取 $`\tau=3/2,\ V(y)=(1-\tau y)^{-1},\ q(y)=1-V(y)^{-2/3}`$。一步生成函数为
```math
 K(y,y+h)=\log\frac{q(y+h)-q(y)}{\sqrt{q'(y)q'(y+h)}}
 =\log h+\sum_{j\ge2}k_j(y)h^j .
```
先将各 $`k_j`$ 看成函数而不是某个点的数值。基底动量记作 $`b`$，原来的 $`p=b-V/4`$，初值 $`y=0,b=-1/4`$。程序将移动取值点存为 $`U=V(y)^{1/3}`$，初值为 1。$`K`$ 的变化是在**固定**的两个空间位置计算；$`U,b`$ 的变化则跟着点移动。不能把这两种导数混用。

对 $`X=E,F,A`$，令 $`D_X`$ 和 $`S_X`$ 为[小哈密顿量稿 (1)–(5)](ring-clock-hamilton.md)的向量场和多项式。补一个坐标 $`z`$，使整个向量场 $`f_X`$ 为
```math
 \begin{aligned}
 \dot K(y,y')&=S_X(y,K_y)+S_X(y',K_{y'}),\\
 \dot U&=-\tfrac12 U^4 S_{X,b},\quad
 \dot b=S_{X,y},\quad
 \dot z=S_X-b S_{X,b}.
 \end{aligned} \qquad (1)
```
点上的 $`S_X`$ 在当前 $`U,b`$ 处取值。最后一格用来读出 $`S_X`$ 本身。它保留反表示 $`D_{[X,Y]}=[D_Y,D_X]`$：对任意两个哈密顿量，$`\{S,T-bT_b\}-\{T,S-bS_b\}=\{S,T\}-b\partial_b\{S,T\}`$，系数变分也与 $`1-b\partial_b`$ 交换。因此 (1) 可一直取括号。$`z`$ 不进入右侧，不必存其轨迹。

### 三个输出

以 $`L=L_{ijk}`$ 记本次切割，取如下三个标量：

| 程序标记 | 初始线性泛函（作用于 $`f_L`$） | 额外操作 |
|---|---|---|
| C | $`2\dot U`$ | 无 |
| a | $`\dot b+3\dot U/4`$ | 无 |
| Z | $`\dot z+\dot U/2`$ | 在下述方向取一次变分 |

第一格是 $`P_L y`$，第二格是 $`P_L(b/V-1/4)`$，第三格在变分前恰好是 $`S_L`$；这些等式在初值处成立。变分方向取
```math
 K\longmapsto K+\epsilon V^{4/3}
           \left((1-\tau hV)^{-2/3}-1\right)^2,\qquad \epsilon^2=0 .\qquad (2)
```
因 $`1/(1-q)=V^{2/3}`$，这是[间隙变分 (11)](ring-ceiling-action.md)中 $`t=1`$ 的 $`-2G`$，没有改变初始 $`U,b`$。若程序三个读数为 $`c,r,z_*`$，置 $`\lambda=2/3`$，则[两列校正式 (7)](ring-ceiling-action.md)给出
```math
 \boxed{(LC_{N-1},Ls_{N-1},La_N,Lb_N)
   =(c,c,2\lambda^N r,\lambda^N(z_*-2c)).} \qquad (3)
```
$`b_N`$ 是归一化的第二临界列，勿与坐标 $`b`$ 混同。这里降权恰为最高权，所有较低权部分都被消去。

## 2. 由三重括号转成一只余切向量

为避免把整个函数族的二阶、三阶导数展开，将状态暂记为 $`q_0`$，在其上再带一个行向量 $`\alpha`$。对向量场 $`X`$ 作余切提升
```math
 \widehat X(q_0,\alpha)=\big(f_X(q_0),-\alpha f_X'(q_0)\big).
```
这里 $`f_X'`$ 是对整个状态的微分，包括 $`K`$ 的变化。对任意向量场 $`Y`$，写 $`\ell_Y=\alpha f_Y`$，直接求导有
```math
 \widehat X\,\ell_Y=\alpha(f_Y'f_X-f_X'f_Y)=-\ell_{[X,Y]} .
```
右端方括号为**切割**括号；负号来自反表示。余切提升对通常向量场括号保号（展开时二阶混合偏导相消），因而同样保留切割的反表示。

令 $`T=\widehat A,\ B=\widehat E,\ B_i=(\mathrm{ad}_T)^iB`$，此处用通常算子交换子。于是 $`B_i=(-1)^i\widehat{E_i}`$，故
```math
 \boxed{\ell_{L_{ijk}}=(-1)^{i+j+k}B_iB_jT^k\,\ell_F.} \qquad (4)
```
初始 $`\alpha`$ 取 §1 表的行，对 $`K`$ 的初始分量全为零。Z 的变分作在整个 (4) 上，初始行不随 $`\epsilon`$ 变。这就是为什么不必显式生成高权 $`S_L`$，也不必对每个三元组单独求解。

## 3. 换序递推

对任一状态函数 $`g`$，保存其有序导数 $`g_w=(wg)_{\mathrm{initial}}`$，所需算子只有
```math
 T^r,\quad B_i T^r,\quad B_iB_j T^r ,
 \qquad r+\sum i\le l
```
（末式的和指所有出现的下标）。Z 另有一份最左端加初始方向导数的表。不把 $`B_i,B_j`$ 按大小排序。这里是 PBW 型有序计算，不要求这些单项式构成无关系的基。

* 每个 $`B_i`$ 都是导子。计算 $`(fg)_w`$ 时将每个 $`B_i`$ 分给左或右，分到同一侧的次序不变；把 $`r`$ 个 $`T`$ 分成 $`a,r-a`$ 个，乘 $`\binom ra`$。若有初始变分也分到其中一侧。以下以 $`u\sqcup v=w`$ 简记这种含重数的分法。
* 若最后还有 $`T`$，去掉一个 $`T`$，在较短前缀上计算 $`\widehat A`$ 的右侧即可。若末尾为 $`B_j`$，利用
  ```math
     T^j B=\sum_{a=0}^j\binom ja B_a T^{j-a}
  ```
  解出 $`B_j`$。左边只需要已有前缀作用到 $`\widehat E`$ 的右侧；右边 $`a\lt j`$ 的项都有正的尾幂，可以先算。按基本字母总数增序，同层先算正尾幂就不会循环。
* 最后用同一乘积规则求 $`\ell_F`$。$`l=25`$ 时只有 $`\binom{28}{3}+\binom{27}{2}+26=3653`$ 个有序前缀，Z 再翻倍。这里数的是前缀种类，每种仍带有系数数组。

## 4. 为什么每个空间函数只需一个数

前缀的整数权记为 $`m(w)=8(r+\sum i)+3\#B`$。令 $`\omega(w)=m(w)`$，若有初始方向则再加 $`4/3`$。在固定空间位置，
```math
 (k_j)_w(y)=\kappa_{j,w} V(y)^{j+\omega(w)},\qquad
 (\partial_y^s k_j)_w(0)=\kappa_{j,w}\tau^s(j+\omega(w))_s,
 \qquad (5)
```
其中下标 $`s`$ 表示升阶乘。初态由 $`q`$ 直接缩放可见，(2) 也具有所写的额外次数。归纳时各项相乘次数相加，每次空间求导增加 1。对于权 $`d`$ 的小场 $`X`$，令 $`s_k=[b^k]S_X`$。在前缀 $`u`$ 下它是 $`V^{d-k+\omega(u)}`$ 乘一个数，见[三个小场公式](ring-clock-hamilton.md)。**在移动点取值时**，要把此幂换成 $`U^{3(d-k+\omega(u))}`$，然后让分配给另一侧的算子作用到这个 $`U`$ 幂与 $`b`$ 幂，不能先将 $`U`$ 置为 1。

更具体地，固定空间位置下设
```math
 H=-hK_y=1+\sum_{j\ge2}(jk_j-\partial_y k_{j-1})h^j,\quad
 J=\sum_{k=0}^5(-1)^k s_k H^k h^{-k},\qquad k_1=0 .
```
$`J`$ 是第一端的贡献。写 $`J_i=[h^i]J`$，把第二端的 $`h`$ 换成 $`-h`$ 并向前平移 $`h`$，(1) 给出
```math
 \dot k_j=J_j+
 \sum_{i=-5}^j\frac{(-1)^i}{(j-i)!}\partial_y^{j-i}J_i .\qquad (6)
```
在前缀 $`w`$ 下，$`J_i`$ 的空间次数为 $`d+i+\omega(w)`$。故 (6) 保持 (5)。程序的初始 $`\kappa`$ 由
```math
 \log\frac{1-(1-\tau h)^{2/3}}{h}+\tfrac16\log(1-\tau h)
```
取系数，初始变分则由 (2) 取系数。所有取对数操作只用 $`f'=f(\log f)'`$ 的有理递推。

## 5. 反向计算的补权和截断

只需要余切向量对一种次数的扰动的值。设整次计算的目标次数为 $`\Phi=N`$，Z 则为 $`N+4/3`$。在前缀 $`w`$ 处，保存 $`\alpha_w`$ 对 $`K`$ 的分量时，**只让它作用于**
```math
 \delta k_j(y)=x_j V^{j+\Phi-\omega(w)}.
```
这是因为在最终的 $`\alpha f_F`$ 中，前缀的一部分给 $`\alpha`$，剩余算子的次数加上 5 正好是补权。还要检查反向递推不需要别的次数。对于 $`D_X`$，$`d=\mathrm{wt}X`$，按乘积法则
```math
 (\dot\alpha)_w(\delta q_0)
   =-\sum_{u\sqcup v=w}
       \alpha_u\big((f_X')_v\delta q_0\big).
 \qquad (7)
```
左边需要的扰动次数为 $`e=\Phi-\omega(w)-d`$；右边送入 $`\alpha_u`$ 的扰动次数为 $`e+d+\omega(v)=\Phi-\omega(u)`$，恰在表内。对 $`U,b,z`$ 的扰动是普通点坐标，不要求它们是函数。$`K`$ 的演化又完全不依赖点坐标，故 (7) 的限制闭合。

[计算内核](verify_ring_clock_flow.cs)的正向部分是 (1)、(5)、(6)，反向部分是同一电路的转置。具体规则如下：

1. 空间求导 $`\partial_y^r k_j`$ 的变分乘 $`\tau^r(j+e)_r`$，而不是使用正向前缀次数。转置 (6) 时，配对行 $`\alpha_u`$ 对应的 $`J_i`$ 扰动次数为 $`i+\Phi-\omega(u)`$。导数乘数同样按这个次数取升阶乘。
2. 若 $`J`$ 的转置系数为 $`\bar J`$，则 $`H`$ 的第 $`a`$ 格接收
   ```math
   \sum_{u\sqcup v=w}\sum_i
   \bar J_{i,u}\big([h^{i-a}]\partial_H J\big)_v .
   ```
   $`s_k`$ 的转置则把第二因子改为 $`(-1)^k([h^{i+k}]H^k)_v`$。对 $`H`$ 的定义求导，把两项送回 $`k_j`$ 与 $`k_{j-1}`$。其余多项式乘法一律用相同分配规则。
3. 对点坐标，若 $`\delta s_k`$ 的次数是 $`l=d-k+e`$，它给 $`(\dot U,\dot b,\dot z)`$ 的增量是其在零处的值乘
   ```math
   \left(-\tfrac k2 U^{3l+4}b^{k-1},\
    \tfrac{3l}2 U^{3l+3}b^k,\
    (1-k)U^{3l}b^k\right).
   ```
   $`k=0`$ 时第一格取零。将此列与余切配对，再加上从 $`J`$ 得来的项。对点坐标自身直接求这三式中各项对 $`U,b`$ 的导数，按正向项各自的次数处理。最后按 (7) 取负号。

无须对称性约束的拉格朗日乘子：可以在自由的左端系数中按 (6) 只取 $`j\ge2`$ 的部分作多项式延拓，偶次及奇次暂时都作坐标。初态、(2) 及真实向量场的流留在对称子空间，沿它们取括号和方向导数不受延拓选择影响。

**截断。** 正向 $`k_j`$ 只保留 $`j\le N-m(w)`$。因为小场权 $`d`$ 的第 $`j`$ 格最多用到 $`k_{j+d}`$，而端点多项式也只用到 $`k_d`$ 以内。反向只须 $`j\le m(w)`$：起始行在 $`K`$ 上为零，右加一个权 $`d`$ 的场至多将最大下标增加 $`d`$，直接由 (7) 归纳。故在最终配对中，前缀余切需要的所有格恰被另一边的正向截断保留。初始变分不额外消耗整数截断长度。所有数组按 $`N`$ 多项式增长，未枚举 $`2^{N-2}`$ 个词。

## 6. 复算

~~~text
python -B verify_ring_clock_hamilton.py
python -B verify_ring_clock_flow.py
python -B -O verify_ring_clock_flow.py --prime 1013
~~~

需要 Python 3 和 PowerShell 7（命令名 pwsh）。内核由 PowerShell 以优化及溢出检查模式编译，三个泛函默认并行，内存受限时可加 --jobs 1。取素数 1009、1013；有理系数的固定分母、Taylor 阶乘以及变换权重所需的分母均为模素数单位。每个非零剩余类只用于证明有理数非零。

[偶权分支](ring-memory-blind.md)还允许最高权参数为 $`8l+14`$，对应在 (4) 之前再施加一次 $`\widehat E`$。原来的 $`8l+11`$ 调用不变。

[复核脚本](verify_ring_clock_flow.py)对照权 11、19 的二进制逐字切割，检查各表的覆盖和 Jacobi 恒等式
```math
 \sum_{j=0}^r\binom rj L_{i,j,r-j}
   =[E_i,(\mathrm{ad}_A)^r A]=0\qquad(r\ge1),
```
再将同一高权检测多项式分别送入此内核和[双终点九维矩阵](ring-order-two.md)，给出[分离表](ring-clock-separation.md)。低权逐字对照是算法的交叉检查，不是把低权结果外推到 211。
