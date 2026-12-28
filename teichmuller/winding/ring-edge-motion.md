# 只给权重，不给答案：用有限微分方程逼近整把刻度

[加权刻度族](ring-edge-family.md) · [半格相位](ring-edge-phase.md) · [强权重极限](ring-edge-harmonic.md)

原来的困惑是：知道 $`\eta`$ 后，有没有办法像解 Airy 方程那样，直接生成新刻度，而不是先求解一整排极大的加权点列？

这里区分三种方程。**有一条统一但非局部的标量方程；有一套完全闭合的有限维常微分方程，误差随截断消失；这两件事都不等于找到了固定阶、只用同一点导数的标量方程。** 另可证明每个点随权重连续、严格向左移动。

## 1. 标量方程里缺了什么？

在[刻度族稿 (14)](ring-edge-family.md)的绝对坐标下，写 $`U_i=U_i(\eta)`$，$`\alpha_i=U_i(0)=|a_i|`$，$`a_i`$ 是标准 Airy 零点。把该稿 (4)、(5) 中的场和多项式按同一尺度变换，记新场为 $`L`$，此时 $`Q(z)=-z`$。取 $`Y_\eta`$ 满足 $`Y_\eta'/Y_\eta=L`$，例如
```math
 Y_\eta(z)=(z-U_1)\exp\!\left(\frac{\eta(z-U_1)}{U_2-U_1}\right)
 \prod_{j>1}\left(1-\frac{z-U_1}{U_j-U_1}\right)
                \exp\!\left(\frac{z-U_1}{U_j-U_1}\right).
```
该乘积由平方倒数可和而收敛，且 $`Y_\eta'(U_1)=1`$。直接代回得
```math
 \boxed{\displaystyle
 Y_\eta''(z)+zY_\eta(z)+
 2\eta\sum_{j\ge1}\frac{Y_\eta(z)}{(z-U_j)(z-U_{j+1})}=0.} \qquad (1)
```
每项都能延拓过两个简单零点，尾部在紧集上一致收敛。$`\eta=0`$ 时就是反向 Airy 方程。$`\eta\gt0`$ 时，最后一项要知道相邻零点在哪里，不能只输入 $`Y_\eta(0),Y_\eta'(0)`$ 就按普通二阶方程往前积分。下文把未知零点换成**运动中的变量**，远端只用已知的 Airy 数据。

## 2. 一个在统一坐标中可比较的力

记 $`b_i(v)=1/(v_{i+1}-v_i)`$，$`b_0=0`$。对满足 $`v_i-\alpha_i\to0`$ 的严格递增列，定义
```math
 G_i(v)=\sum_{j\ne i}\left(\frac1{v_i-v_j}-\frac1{\alpha_i-\alpha_j}\right)
       +\eta[b_{i-1}(v)-b_i(v)]. \qquad (2)
```
远端各项是 $`O_i(j^{-4/3})`$。我们有 $`G_i(U)=0`$：由[刻度族稿 §§3–4](ring-edge-family.md)，两列的位移趋零，两场在负无穷都为 $`\sqrt{-z}+o(1)`$，因而作差时没有遗留常数。比较各自第 $`i`$ 处的有限部，Airy 列是 0，加权列是 $`\eta(b_i-b_{i-1})`$，即得 (2)。

**比较原理。** 若 $`v_i-w_i\to0`$ 且 $`G_i(v)\ge G_i(w)`$ 对所有 $`i`$ 成立，则 $`v_i\le w_i`$。否则 $`\Delta_i=v_i-w_i`$ 在某个固定 $`i`$ 取正最大值，此时
```math
 G_i(v)-G_i(w)=\sum_{j\ne i}
 \frac{(1+\eta{\bf1}_{|i-j|=1})(\Delta_j-\Delta_i)}
 {(v_i-v_j)(w_i-w_j)}<0 .
```
同一论证适用于只有前 $`m`$ 个位置自由、其余位置已按所需方向排序的两列。

## 3. 先证每条刻度越往里越密

考虑二次外场、实数点的有限模型。固定 $`\eta`$，以等距且关于零对称的排列为初值，走负梯度流
```math
 \dot x_i=-Nx_i+\sum_{j\ne i}(x_i-x_j)^{-1}
                        +\eta(b_{i-1}-b_i),\qquad b_0=b_N=0 .
```
能量在碰撞和无穷远发散，故流一直存在；二次项使能量强凸，流收敛到唯一最优解。对称性保持。令 $`d_i=x_{i+1}-x_i`$，只看 $`1\le i\le\lfloor N/2\rfloor`$。该半边的条件 $`d_1\ge d_2\ge\cdots`$ 在流中保持。

事实上在边界 $`d_i=d_{i+1}=d`$ 取 $`k=i+1`$。考察 $`\dot d_i-\dot d_{i+1}=2\dot x_k-\dot x_{k-1}-\dot x_{k+1}`$。外场和三点之间的普通作用抵消。左边与中心相距 $`r\gt d`$ 的点贡献
```math
 -\frac{2d^2}{r(r^2-d^2)},
```
右边取相反号。对相同的编号距离，右点到中心比左点近或一样远：逐段比较 $`d_{k+l-1}\le d_{k-l}`$，越过中线时用 $`d_j=d_{N-j}`$ 及 $`2k\le N`$。右侧还至少多一个点，故合计严格为正。附加近邻项为 $`\eta(b_{i+2}-b_{i-1})\ge0`$。因此在每一面边界速度严格朝内；从等距初值立刻进入，不能首次向外穿过。

先让流收敛，再按刻度族稿 (14) 取极限，得 $`U_i`$ 的间距非增。其实严格递减：若两相邻间距相等，仍对相应三处取上述组合，用 $`G_i(U)=0`$。普通参考力的同一组合为零，因为标准 Airy 列的正则化有限部全为零；具体地，这三处所用的普通力按同一前缀 $`1,\ldots,J`$ 截断后，各加上同一个 $`\sum_{j=2}^J(\alpha_j-\alpha_1)^{-1}`$ 都趋零；在系数 $`2,-1,-1`$ 的组合里这个公共项恰好抵消。右边多出的正项仍严格为正，且尾部按 $`O(r^{-3})`$ 可和，矛盾。

所以 $`b_i(U)\gt b_{i-1}(U)`$。把权重从 $`\eta_1`$ 改成更大的 $`\eta_2`$，原列在新场中每个 $`G_i`$ 均严格为负。由比较原理和接触点处的严格不等式，
```math
 \boxed{U_i(\eta_2)<U_i(\eta_1)\quad\text{对每个固定 }i.} \qquad (3)
```
连续性也适用于绝对坐标：在[刻度族稿 §5](ring-edge-family.md)的对角选择中改用 (14) 的有限量即可，因为该式也允许 $`\eta_N\to\eta`$。注意此结论不直接适用于令首隙等于 1 后的位置。

## 4. 一个显式的全列误差界

下面证明
```math
 \boxed{\displaystyle
 0\le\alpha_i-U_i(\eta)\le\frac{6\pi\eta}{\sqrt{\alpha_i}}\quad(i\ge1).} \qquad (4)
```
左侧已知。右侧用 $`f(x)=x-c/\sqrt x,\ c=6\pi\eta`$ 构造比较列 $`v_i=f(\alpha_i)`$。只需证明 $`G_i(v)\ge0`$。

### 4.1. 直接排斥的收益

固定 $`x=\alpha_i`$，记 $`p(x)=x^{-1/2},\ H=1/(2x^{3/2})`$。对 $`y=\alpha_j`$ 置 $`h=(p(y)-p(x))/(x-y)\gt0`$。$`p`$ 递减凸，故 $`y\gt x`$ 时 $`h\le H`$，$`y\lt x`$ 时反向。这样
```math
 \frac1{f(x)-f(y)}-\frac1{x-y}
 =\frac{c[p(x)-p(y)]}{(x-y)^2(1+ch)}
 \ \ge\ \frac{c[p(x)-p(y)]}{(x-y)^2(1+cH)} .
```
注意负项的分母比较必须反过来。关键恒等式是
```math
 \begin{aligned}
 \sum_{j\ne i}\frac{p(x)-p(\alpha_j)}{(x-\alpha_j)^2}
 &=\frac1\pi\int_0^\infty
 \frac{t^{-1/2}}{(x+t)^2}
 \left(-\frac{\mathrm{Ai}'(t)}{\mathrm{Ai}(t)}
       +\frac1{x+t}\right)\,dt\\
 &\ge \frac1{\pi x}.
 \end{aligned} \qquad (5)
```
证明：用 $`p(x)=\pi^{-1}\int_0^\infty t^{-1/2}/(x+t)\,dt`$。对每个 $`j`$ 被积差不变号，远端绝对和由平方倒数可和控制。固定 $`t`$ 把分式拆开，利用 $`L_0(z)=-\mathrm{Ai}'(-z)/\mathrm{Ai}(-z)`$ 在 $`x`$ 处有限部为零，就有
```math
 \sum_{j\ne i}\left(\frac1{x-\alpha_j}+\frac1{\alpha_j+t}\right)
 =-L_0(-t)-\frac1{x+t}.
```
这给 (5) 的等号。又由 $`\big(\mathrm{Ai}'(t)^2-t\mathrm{Ai}(t)^2\big)'=-\mathrm{Ai}(t)^2`$ 积到无穷，得 $`L_0(-t)\gt\sqrt t`$，给不等号。这里用正轴上的[衰减解](https://dlmf.nist.gov/9.7#E5)。

### 4.2. 额外近邻项的代价

标准 Airy 间距满足
```math
 \pi/\sqrt{\alpha_{i+1}}<\alpha_{i+1}-\alpha_i<\pi/\sqrt{\alpha_i}.
```
这是将 $`Y''+zY=0`$ 在两相邻零点间与端点频率的正弦解比较；也可在该段取解为正，用任一端点起始的正半波作朗斯基比较。由[前两根的有理区间](verify_ring_airy.py)，$`\alpha_1^{3/2}\gt\pi`$，所以 $`\alpha_{i+1}\lt2\alpha_i`$。

用 $`f'`$ 递减及上述间距界，$`b_i(v)`$ 夹在 $`r(\alpha_i)`$ 和 $`r(\alpha_{i+1})`$ 之间，其中
```math
 r(t)=\frac{\sqrt t}{\pi(1+c/(2t^{3/2}))}
     =\frac{t^2}{\pi(t^{3/2}+c/2)} .
```
于是对 $`i\ge2`$，用中间分母代替两端分母，得
```math
 b_i(v)-b_{i-1}(v)
 \le\frac{\alpha_{i+1}^2-\alpha_{i-1}^2}{\pi(x^{3/2}+c/2)}
 \le\frac6{x(1+cH)}.
```
最后一步对相邻两段分别用 $`\alpha_{j+1}^2-\alpha_j^2\le3\pi\sqrt{\alpha_j}`$。$`i=1`$ 时把分子换成 $`\alpha_2^2`$，由 $`\alpha_2^2\lt6\pi\sqrt{\alpha_1}`$ 也成立。结合 (5)，
```math
 G_i(v)\ge\frac{c/\pi-6\eta}{x(1+cH)}=0.
```
位移在无穷远趋零，比较原理给出 (4)。常数 6 不追求最优。

## 5. 把无穷尾变成一个已知函数

现在选 $`m\ge1`$，只让前 $`m`$ 个点运动，所有 $`j\gt m`$ 的点固定在 $`\alpha_j`$。**固定不等于删除。** 令
```math
 D_m(z)=\frac{d}{dz}\log\frac{\mathrm{Ai}(-z)}
                                      {\prod_{j=1}^m(z-\alpha_j)}
       =L_0(z)-\sum_{j=1}^m\frac1{z-\alpha_j}.
```
这里取对数导数，前 $`m`$ 个零点都按可去奇点延拓。由 (2) 在标准点的有限部，前 $`m`$ 个方程恰为
```math
 \boxed{\displaystyle
 \frac{dv_i}{dt}=D_m(v_i)+
 \sum_{\substack{j\le m\\j\ne i}}\frac1{v_i-v_j}+
 \eta(b_{i-1}(v)-b_i(v)),\qquad v_i(0)=\alpha_i.} \qquad (6)
```
这里 $`v_{m+1}=\alpha_{m+1}`$，$`b_0=0`$。这是只依赖 $`\eta,m`$ 和标准 Airy 函数的闭合方程组，$`t`$ 是松弛时间，不是空间坐标。

在 $`v_1\lt\cdots\lt v_m\lt\alpha_{m+1}`$ 中，写 $`r_{ij}=(v_j-v_i)/(\alpha_j-\alpha_i)`$，则 (6) 是下列能量的负梯度流：
```math
 E_m=\sum_{i\le m,\ j>i}(r_{ij}-1-\log r_{ij})
     -\eta\sum_{i=1}^m\log r_{i,i+1}.
```
无穷尾及前两阶导数在紧集上一致收敛，每个尾项均为 $`O_m(\alpha_j^{-2})`$（常数也依赖紧集）。邻边合并后每项 $`r-1-(1+\eta)\log r`$ 在两端发散、下方有界；最后一条邻边固定平移。因此子水平集紧，Hessian 正定，有唯一极小点 $`V^{(m)}`$。流一直存在并收敛到该点：能量导数是负的梯度模平方；紧子水平集保证梯度沿流一致连续，故梯度趋零。

**截断证书。** $`U`$ 是真平衡，固定尾的 $`V^{(m)}`$ 在前 $`m`$ 点也是同一力的平衡。外部各点的位移差夹在 0 和 $`6\pi\eta/\sqrt{\alpha_{m+1}}`$ 之间，内部的正权比较将同一界传递进来：
```math
 \boxed{\displaystyle
 V_i^{(m)}-\frac{6\pi\eta}{\sqrt{\alpha_{m+1}}}
 \le U_i(\eta)\le V_i^{(m)}\le\alpha_i\qquad(i\le m).} \qquad (7)
```
最后一个不等号用 $`G_i(\alpha)\le0`$。同理 $`V_i^{(m)}`$ 随 $`m`$ 增大不增。该显式误差为 $`O_\eta(m^{-1/3})`$，只保证趋零，不暗示小 $`m`$ 就很准。

**有限求解的残差另算。** 设 $`v`$ 是任一有序的试算向量，外尾按同样方式固定，$`\rho=\max_{i\le m}|G_i(v)|`$。取
```math
 \mu=\frac{m}{(\alpha_{2m}-v_1)(\alpha_{2m}-f(\alpha_1))}.
```
在 $`v-V^{(m)}`$ 的绝对值最大点，仅取外尾 $`m+1,\ldots,2m`$，比较原理中的系数总和已至少为 $`\mu`$，因为 $`V_1^{(m)}\ge U_1\ge f(\alpha_1)`$。因此
```math
 v_i-\rho/\mu-6\pi\eta/\sqrt{\alpha_{m+1}}\le U_i(\eta)
 \le v_i+\rho/\mu .
```
若用浮点数计算，须另包住函数求值、零点与舍入误差后才能称为数值证书。

## 6. 方程能告诉我们什么？

* 只用已知的 Airy 函数就能定义一套收敛的有限求解过程；(1) 的非局部项不是输入数据。这里没有让有限维数 $`m`$ 与目标精度无关。
* [大权重极限](ring-edge-harmonic.md)和 (3) 合起来，使每个固定编号恰好穿过绝对原点一次。这里说的不是首隙归一化后恒为 0 的第一点。 [第一点的临界额外权重](ring-edge-crossing.md)在 1.89 和 1.91 之间。
* [有限流核验](verify_ring_edge_motion.py)检查恒等式、方向和小截断的平衡区间；它不替代上述无穷尾比较证明。

### 一个可以复算的小例子

取 $`\eta=1`$，只放开最左边少数几个点，其他点固定在原 Airy 位置。上面的脚本用有理幂级数夹住 Airy 函数和导数，并用 (6) 在试算向量整体下移、上移 $`10^{-6}`$ 后的严格正、负号夹住有限平衡点。结果为：

| 放开的点数 $`m`$ | 第一点有限平衡位置 $`V_1^{(m)}`$ 的包围区间 |
|---:|---:|
| 1 | $`[1.7004810,1.7004831]`$ |
| 2 | $`[1.5604167,1.5604188]`$ |
| 3 | $`[1.4935444,1.4935465]`$ |

可见第二、第三个点也允许移动时，第一个点还在往左走。三行都给 $`U_1(1)`$ 的严格上界，**区间宽度不等于无限截断误差**。脚本还检查另外两种权重及 945 个有限对称流的等间距边界。

~~~text
python -B verify_ring_edge_motion.py
~~~

**能不能只改 Airy 方程的系数？** [二阶排除稿](ring-edge-obstruction.md)对 (1) 的这个规范整函数排除了有理系数齐次线性二阶常微分方程。它不排除非线性或一般高阶方程。
