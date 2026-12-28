# 两条对角线和一次合并：齐次布尔点重数的新递推

[原射影重数稿](ring-bridge-block.md) · [应用到深度上界](ring-diagonal-depth.md) · [有理复核](verify_ring_diagonal.py)

设 $`F`$ 是 $`k`$ 元非零齐次多项式，次数 $`N`$，系数在有理数域（证明对特征零域同样成立）。假设它在每个布尔点 $`\{0,1\}^k`$ 的消失阶都至少为 $`(N-\sigma)/2`$。消失阶是平移到该点后最低非零项的总次数。齐次性保证原点自动满足所需条件。这里 $`\sigma`$ 称为缺额；条件是关于**全部**点的，不只是平均重数。

**定理。** 置
```math
 \alpha=\frac13+\sqrt[3]{\frac5{108}}=0.69240578\ldots .
```
则 $`\sigma\ge0`$，且
```math
 \boxed{N\le \left(\frac{27}4\,\alpha^{-k}-19\right)\sigma\qquad(k\ge6).} \qquad (1)
```
此前[维数拼接](ring-bridge-block.md)的指数底约为 $`1.813`$，这里降到 $`\alpha^{-1}=1.44424\ldots`$。小维数可取新旧两个上界的较小者。要点是每次只删一个变量，却用另两个变量的信息限制接下来能删掉的次数。

## 1. 两个基本操作

**取首系数不增加缺额。** 非零多项式在布尔点的平均消失阶不超过总次数的一半，见[立方体重数界](ring-ceiling-lie.md)。特别地 $`\sigma\ge0`$。若 $`x`$ 的次数为 $`t`$，写 $`H=[x^t]F`$，则 $`H`$ 齐次、次数 $`N-t`$，且在每个剩余布尔点 $`z`$ 的消失阶至少为 $`(N-t-\sigma)/2`$。的确，取阶为 $`\mathrm{ord}_z H`$ 的偏导使该首系数在 $`z`$ 非零。对 $`F`$ 作同一偏导后固定其余坐标，关于 $`x`$ 的多项式仍有次数 $`t`$。在 0、1 的重数之和至多 $`t`$ 即得结论。若重数下界非正，这个说法仍有效。

**沿布尔方向的次数也受限。** 写 $`\deg_v F=\deg_T F(X+Tv)`$。由齐次性，
```math
 \deg_v F=N-\mathrm{ord}_v F\le (N+\sigma)/2
 \qquad(v\in\{0,1\}^k).
```
特别地，这同时控制单变量次数和任意两变量一起沿正对角线平移的次数。

## 2. 平面引理：另一条对角线不能任意少

对不必齐次的二元非零多项式 $`P(y,z)`$，总次数 $`A`$，设它在单位正方形的四个角都至少有 $`(A-\sigma)/2`$ 阶零。定义
```math
 p_+=A-\deg_{(1,1)}P,\qquad p_-=A-\deg_{(1,-1)}P .
```
这里是对**整个**多项式沿方向平移的次数损失，不是只数最高齐次部分含几个线性因子。则
```math
 \boxed{|p_+-p_-|\le3\sigma.} \qquad (2)
```

在完整的 $`P`$ 中提出两种仿射对角线因子
```math
 P=(y-z)^u(y+z-1)^v Q
```
直到 $`Q`$ 在两条线上都不恒为零。沿 $`(1,1)`$ 平移，第一种因子固定，第二种每个恰好增加一次。因此
```math
 A-\sigma-2u\le\deg Q(t,t)
 \le \deg_{(1,1)}Q=A-p_+-v.
```
左边来自线上 0、1 两点的重数。对 $`Q(t,1-t)`$ 同理。于是
```math
 2u-v\ge p_+-\sigma,\qquad 2v-u\ge p_- -\sigma .
```
又 $`p_+\ge u,\ p_-\ge v`$，所以 $`|u-v|\le\sigma`$。代回得 $`p_+\le v+3\sigma\le p_-+3\sigma`$，反向相同。这证明 (2)。

若 $`t_y,t_z`$ 是两个变量各自次数的上界，最高齐次部分一定被
```math
 y^{A-t_z} z^{A-t_y}(y-z)^{p_+}(y+z)^{p_-}
```
整除（负指数用 0 代替）。前两项只需看总次数，后两项来自对应的平移次数：例如在坐标 $`(y,z-y)`$ 中，$`y`$ 次数至多 $`A-p_+`$。四条线互异，故
```math
 \boxed{2p_+\le t_y+t_z-A+3\sigma .} \qquad (3)
```
这里只用了最高部分的因子数**至少**达到方向损失；反过来一般不对。

## 3. 从任意多元取出一个可用的正方形

记 $`A`$ 为 $`F`$ 对指定的 $`y,z`$ 两变量的最高联合次数，$`p=A-\deg_{e_y+e_z}F`$。选一个非零的 $`(y,z)`$ 总次数 $`A`$ 单项式的系数，它对其余变量齐次于 $`N-A`$。用平均重数界选一个剩余布尔点及某个阶数 $`l\le(N-A)/2`$ 的偏导，使此系数在该点求导后非零。没有其他变量时取零阶。

对 $`F`$ 作同一处理得到二元 $`P`$。总次数仍为 $`A`$，四角重数至少 $`(N-\sigma)/2-l\ge(A-\sigma)/2`$。各方向平移次数不会增加，故 $`p_+(P)\ge p`$。由 (3) 和 §1，
```math
 2p\le t_y+t_z-A+3\sigma,\qquad
 p\ge A-(N+\sigma)/2 .
```
即得两条以后要用的不等式：
```math
 \boxed{2p\le t_y+t_z-A+3\sigma,\qquad
        3A\le N+t_y+t_z+4\sigma .} \qquad (4)
```

## 4. 三个变量：合并之前先求导

每一步选当前单变量次数最大的一个，取它的首系数并删去这个变量。由 §1，剩余多项式仍齐次，缺额上界仍为同一个 $`\sigma`$。连续三步选到 $`x,y,z`$，取出的次数为 $`t,u,v`$，起始次数 $`N`$。记 $`H=[x^t]F`$，其次数为 $`N-t`$。

先看 $`x,y`$，在 $`F`$ 中两者的联合次数至少 $`t+u`$，各自次数至多 $`t`$。由 (4)，
```math
 t\le(N+\sigma)/2,\qquad
 u\le (N-t+4\sigma)/3. \qquad (5)
```
只用这一步就已能改进指数底，但还可以继续。

在 $`H`$ 中，令 $`A`$ 为 $`y,z`$ 的联合次数，$`p=A-\deg_{e_y+e_z}H`$。这两个变量在 $`H`$ 中的次数都至多 $`u`$，故
```math
 u+v\le A,\qquad 2p\le2u-A+3\sigma . \qquad (6)
```
把 $`H`$ 改写成 $`H(y,y+s,\ldots)`$，$`y^{A-p}`$ 的系数是非零的 $`s`$ 多项式（系数还可含其他变量），关于 $`s`$ 次数至多 $`p`$。取其中任一系数非零的项，即存在 $`0\le j\le p`$ 使
```math
 \left.\partial_z^j H\right|_{z=y}
 \quad\text{关于 }y\text{ 的次数恰为 }A-p .
```
$`j`$ 可以是 0，不能预设为 $`p`$。这一步防止直接合并 $`z=y`$ 把整行抹掉。

对上一层作同样处理，令 $`\widetilde F=(\partial_z^jF)|_{z=y}`$。它齐次于 $`N-j`$，在每个剩余布尔点的重数至少 $`(N-\sigma)/2-j`$，所以缺额上界为 $`\sigma+j`$。它在 $`x`$ 的次数仍为 $`t`$，在合并变量 $`y`$ 的次数至多 $`(N+\sigma)/2`$，因为取导和限制都不会增加原来沿 $`e_y+e_z`$ 的平移次数。其 $`x,y`$ 联合次数至少为 $`t+A-p`$。再用 (4)：
```math
 \begin{aligned}
 3(t+A-p)
 &\le N-j+t+(N+\sigma)/2+4(\sigma+j),\\
 3A&\le\tfrac32N-2t+\tfrac92\sigma+6p.
 \end{aligned}
```
最后用 (6) 消去 $`p,A`$，得到
```math
 \boxed{\displaystyle v\le\frac N4-\frac t3+\frac94\sigma .} \qquad (7)
```
这个估计跨过了中间次数 $`u`$，因为合并之后回到的是取 $`x`$ 首系数**以前**的多项式。

## 5. 从三步不等式得到指数底

令 $`N_i`$ 是删去 $`i`$ 个变量后的总次数，$`N_0=N,\ N_k=0`$，若提前得到非零常数则继续补零。将 (7) 的 $`t=N_i-N_{i+1},\ v=N_{i+2}-N_{i+3}`$ 代入：
```math
 N_{i+3}\ge N_{i+2}-\tfrac13 N_{i+1}+\tfrac1{12}N_i-\tfrac94\sigma .
```
取 $`\alpha`$ 如 (1)，令 $`\beta=\alpha^2-\alpha+1/3=1/(12\alpha)`$；这利用了
$`\alpha^3-\alpha^2+\alpha/3-1/12=0`$。定义
```math
 Z_i=N_{i+2}-(1-\alpha)N_{i+1}+\beta N_i,\qquad
 H_*=\frac{9}{4(1-\alpha)} .
```
直接整理得 $`Z_{i+1}+H_*\sigma\ge\alpha(Z_i+H_*\sigma)`$。

第一端由 (5) 有 $`N_1\ge(N-\sigma)/2,\ N_2\ge2N_1/3-4\sigma/3`$，故
```math
 Z_0\ge cN-b\sigma,\qquad
 c=\beta+\tfrac12(\alpha-1/3),\quad b=\tfrac43+\tfrac12(\alpha-1/3).
```
另一端停在六个变量。由[四变量与六变量界](ring-bridge-block.md) $`R_4=54/5,\ R_6=36`$，该稿的记号给 $`N_{k-4}\le(49/5)\sigma,\ N_{k-6}\le35\sigma`$。又 $`N_{k-5}\ge N_{k-4}`$，故
```math
 Z_{k-6}\le \alpha N_{k-4}+\beta N_{k-6}
        \le (49\alpha/5+35\beta)\sigma .
```
从而
```math
 cN\le
 \left[(49\alpha/5+35\beta+H_*)\alpha^6\alpha^{-k}
       -(H_*-b)\right]\sigma .
```
在有理区间 $`0.69240578\lt\alpha\lt0.69240579`$ 上，
```math
 (49\alpha/5+35\beta+H_*)\alpha^6/c < 27/4,\qquad
 (H_*-b)/c > 19 .
```
即得 (1)。保留六变量界只为优化前面的常数，指数底来自 (7)。

## 6. 如何检查

[脚本](verify_ring_diagonal.py)检查平面引理的线性组合、取导合并与递推的有理算术，另以具体多项式逐点计算布尔重数、联合次数、方向次数与逐层首系数。无穷维数的结论依靠以上归纳，不是把有限样本拟合成递推。

~~~text
python -B verify_ring_diagonal.py
python -B -O verify_ring_diagonal.py
~~~
