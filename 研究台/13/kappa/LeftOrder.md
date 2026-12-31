# 临界左侧：真实亏损阶由一个有限多项式问题决定

> 本篇记录不调用局部强形状估计时的条件路线。后续[形状定理](Shape.md)已证明本题实际 $`p=1`$，不必求解这里的全平切后备模型。弧段平均还原离散矩及相邻双极补偿可独立阅读。

[临界余量与左右接触阶](Stability.md) · [左侧切向修正](Tangent.md) · [固定局部对偶问题](Intrinsic.md)

[Stability](Stability.md) 已知固定泛函的左右阶、原问题右侧的真实阶，以及左侧存在横穿见证时的线性阶。困难在于：若**全部**临界见证都平切，各自左侧虽为二次，换动见证后却不能直接把上界做成一致二次。即使在已求得一阶修正后，有限段也可能有高阶退化。

这里处理的是**实际同时可行的余量**，不是只测试一个或有限个预先选定的见证。结论是：不论有无高阶退化，左侧真实亏损都有一个有理幂阶，且它就是下文一个有限半代数问题的首阶。所需输入只有临界势及其一张临界证书的有限数据。没有借用“有限段内所有接触均非退化”的假设，也没有令离散尾节点随意连续化。

## 1. 主结论和约定

取 $`a=\kappa`$，沿用 [Stability §6](Stability.md) 的 $`\sigma`$：七个数据必须精确，局部每条归一余量至少为 $`\varepsilon`$，整条尾带压至 $`(1-\varepsilon)B`$；$`\sigma`$ 是最大允许的 $`\varepsilon`$。记

```math
             e_*(\delta)=-\sigma(a-\delta)\qquad(\delta>0).
```

**定理。** 存在有理数 $`p`$，使

```math
                     e_*(\delta)\asymp\delta^p
                       \qquad(\delta\downarrow0).
```

若临界局部证书中有一张额外消矩数为零，则 $`p=1`$。否则 $`1<p\le2`$，且 $`p`$ 是 §3–4 所给有限多项式优化值 $`E(s)`$ 在 $`s\downarrow0`$ 的首个 Puiseux 指数。等价地，存在正常数使

```math
       E(c_1\delta)\le C_1 e_*(\delta),\qquad
       e_*(c_2 s)\le C_2 E(s).                                      \tag{1}
```

这个刻画不等于已经求出临界谱系数或 $`p`$ 的具体数值。特别是这里只证明实际余量的量级与有限模型等价，**没有**声称真实余量本身是半代数函数或有收敛 Puiseux 展开。

只需处理全平切情形。固定一张临界局部见证 $`\Lambda`$，其额外消矩数为 $`k\ge1`$。令 $`F=p_\kappa-25/2`$ 为临界尾势，$`B(u)=u-7/2,\ g=F/B`$。沿用 [Stability §1–2](Stability.md)：

```math
 \begin{aligned}
  &N=BF'-F=WJ,\quad B^2-F^2=RJ^2,\quad
     \deg W=c+2,\quad\deg R=2c+3,\\
  &L=F'+PJ,\quad Z=N+PJ/2=W_*J,\qquad W_*=W+P/2.
 \end{aligned}
```

其中 $`\deg P\le c+1`$，$`W_*`$ 首项系数为 $`a`$，$`J`$ 的全部零点是开尾部不同接触 $`\xi_i>4`$，各一重。$`\epsilon_i=g(\xi_i)=\pm1`$，对应尾权 $`\nu_i\ge0`$，有

```math
 \xi_i\asymp i^2,\qquad \nu_i\asymp \xi_i^{-k-2}\quad(i\ \text{充分大}).
```

又设

```math
 \mathcal U=\{JH:H\text{ 是次数至多 }c+1\text{ 的实多项式}\},\qquad
 H_i(u)=-\epsilon_i J(u)/[(u-\xi_i)J'(\xi_i)] .
```

所有出现的商在可去点均取延拓值。记 $`\mathcal H_b`$ 为 $`z\mapsto G(z^2)`$ 有增长界 $`C(1+|z|^2)e^{2b|\operatorname{Im}z|}`$ 的实整函数空间，$`\mathcal K_b`$ 另加实尾部 $`|G|\le B`$。

### 1.1 只截出有限例外，不选接触形状

取固定 $`D>4`$，使 $`D`$ 不是接触点，超过 $`W_*,W,R`$ 及 [Intrinsic (8)](Intrinsic.md) 所给有理尾权分子的所有实零极点。因而 $`u>D`$ 的接触均普通、权严格正，且

```math
         b_i=-\epsilon_i\xi_i Z'(\xi_i)
             =\xi_i W_*(\xi_i) W(\xi_i)/R(\xi_i)>0,\qquad
         b_i\asymp\xi_i^2 .                                         \tag{2}
```

这段上的 $`H_i`$ 可以换成

```math
     V_i(u)=-\frac{Z(u)}{1-u/\xi_i}=\frac{\xi_i Z(u)}{u-\xi_i},
               \qquad V_i(\xi_i)=-\epsilon_i b_i .                   \tag{3}
```

它们在其他开尾接触为零。注意 $`V_i`$ 是整函数，属于 $`\mathcal H_a`$。固定紧区间 $`[0,D]`$ 及其一个小复邻域，使每个 $`u`$ 在该邻域中都有 $`|u|/\xi_i\le q_0<1`$ 对全部 $`\xi_i>D`$ 成立。记

```math
       I=\{i:4<\xi_i<D,\ \nu_i=0\}.
```

这是有理尾权分子所限定的有限集合。以下模型不需要给每个远端接触单独配变量。

## 2. 降型迫使一部分尾损失出现在足够远处

令 $`0<\delta<a`$ 充分小，$`G\in\mathcal K_{a-\delta}`$，$`d_i=B(\xi_i)-\epsilon_iG(\xi_i)\ge0`$。有与 $`G,\delta`$ 无关的常数 $`0<A_0<A_1`$ 和 $`c_0>0`$ 使

```math
     \sum_{A_0/\delta\le i\le A_1/\delta} d_i/b_i\ge c_0\delta .       \tag{4}
```

**证明。** 取 $`x_j=j\pi/(2a)`$，$`w(x)=\operatorname{sinc}^4(\delta x/4)`$。在半格大正方形上对
$`w(z)G(z^2)/\sin(2az)`$ 作留数积分。分子总型至多 $`2a-\delta`$，sinc 的衰减使边界积分趋零（这里先固定 $`\delta`$）。故

```math
                    \sum_{j\in\mathbb Z}(-1)^j w(x_j)G(x_j^2)=0.
```

这是整条等距列的解析恒等式，不是采样近似。由[第七辑相位](../../07/kappa/README.md)，充分远处 $`\sqrt{\xi_i}=x_{i+c}+O(i^{-1})`$、$`\epsilon_i=\omega(-1)^{i+c}`$。由 [Intrinsic (3)](Intrinsic.md) 移回原点及单位圆 Cauchy 估计，实轴 $`|(G(z^2))'|\le C(1+z^2)`$ 一致成立。故把正半轴的点换到真正接触位置，在上式丢掉固定有限个首项后总误差至多

```math
     C\sum_{i\ge1}i\min(1,(\delta i)^{-4})=O(\delta^{-2}).
```

另一方面 $`\sum w(x_{i+c})B(\xi_i)\gg\delta^{-3}`$，只需用 $`\delta x_{i+c}\in[1,2]`$。所以 $`\sum w(x_{i+c})d_i\gg\delta^{-3}`$。由 $`d_i\le2B(\xi_i)`$，去掉 $`i<A_0/\delta`$ 与 $`i>A_1/\delta`$ 的代价至多 $`C(A_0^3+A_1^{-1})\delta^{-3}`$。先取 $`A_0`$ 足够小、$`A_1`$ 足够大，保留固定正比例，再用这段上 $`b_i\asymp\delta^{-4}`$ 即得 (4)。∎

## 3. 有限模型与第一条比较

### 3.1 模型变量

输入 $`s>0`$，最小化误差 $`e\in[0,1]`$。先列出一个仅含紧区间要求的模型，§4 将其中的全部函数约束换成多项式。取

* $`U\in\mathcal U`$，$`U/J`$ 的每个系数绝对值至多 $`\sqrt e`$；
* $`0\le t_i\le\sqrt e`$，$`i\in I`$；另取 $`s\le r\le\sqrt e`$；
* 至多 $`k+1`$ 对 $`0\le b_\ell^*\le\sqrt e,\ 0\le v_\ell\le1`$，记
  ```math
        \beta_j=\sum_{\ell=1}^{k+1} b_\ell^* v_\ell^j
                 \quad(0\le j\le k),\qquad \beta_k\le e.
  ```
  这里零次幂为 1，允许零权。$`v_\ell`$ 是抽象倒节点，**不是**假定真实尾节点可以连续移动。

由它们形成

```math
     V=U+\sum_{i\in I}t_i H_i-rZ-Z\sum_{j=0}^{k-1}\beta_j u^j .        \tag{5}
```

这些基函数都已固定。在每个固定复紧集，其导数均为 $`O(\sqrt e)`$（指组合 $`V`$）。用 [Intrinsic §4](Intrinsic.md) 的七数据映射 $`\mathcal D`$、投影 $`\Pi`$、局部行 $`S_\pm`$ 和归一分母 $`M_\pm`$，要求

```math
 \begin{split}
   &\|\mathcal DV\|_\infty\le e,\\
   &S_\pm(p_\kappa+V-\Pi V;x,y)\ge-e M_\pm(x,y)
                              \quad(0\le y\le x\le4),\\
   &|F+V|\le B+e\qquad (4\le u\le D).
 \end{split}                                                        \tag{6}
```

记最小值为 $`E_0(s)`$。所有误差阈值均写成 1 倍只是统一记法；若已得到的候选满足相应固定倍数的界，放大 $`e`$ 一个固定倍数即满足 (6) 和各变量上界。

### 3.2 从原问题到模型

令 $`e=e_*(\delta)`$，取真实降型势，先除 $`1+e`$，得 $`G\in\mathcal K_{a-\delta}`$，记 $`H=G-F`$。由 [Stability §7](Stability.md) 及所用见证的非负性，

```math
    \|H\|_{C^j(K)}=O_K(\sqrt e),\qquad
    \sum_i\nu_i d_i\le h_\Lambda(a)-\Lambda(G)=O(e)                 \tag{7}
```

对每个固定复紧集 $`K`$ 和固定阶 $`j`$ 成立。缩幅只改变紧集各阶导数 $`O(e)`$，故以 $`H`$ 代 $`V`$ 的 (6) 也在固定倍误差下成立。定义 $`\alpha_i=d_i/b_i`$（只对 $`\xi_i>D`$）。有

```math
     \sum_{\xi_i>D}\alpha_i=O(\sqrt e),\qquad
     \sum_{\xi_i>D}\alpha_i\,\xi_i^{-k}=O(e).                        \tag{8}
```

第二式由尾权的阶和 (7) 得到。第一式更强，用 [Stability §5.1](Stability.md) 的辅助泛函 $`\Gamma(H)=\Lambda^\circ(u^kH)`$：它在同一张 $`F`$ 上取到最大，权是 $`\xi_i^k\nu_i`$，所以 $`\sum_i\xi_i^k\nu_i d_i=-\Gamma(H)=O(\sqrt e)`$。由 (2) 及截口外无零权点，第一式得证。

**单节点插值。** 在 $`[0,D]`$ 的上述小复邻域有

```math
    H=U+\sum_{\xi_i<D}d_i H_i+\sum_{\xi_i>D}\alpha_i V_i ,
                             \qquad U\in\mathcal U .                 \tag{9}
```

具体地，对
$`H(v)/[J(v)v^{c+2}(v-u)]`$ 令 $`v=z^2`$，在 [Terminal §5](Terminal.md) 的半格正方形作留数积分。边界上 $`H(v)/J(v)=O(|v|^{c+3/2})`$，所以连同 $`dv`$ 的积分趋零。原点项乘回 $`u^{c+2}`$ 后为次数至多 $`c+1`$ 的多项式；尾项给 $`H/J`$ 的每个极点贡献

```math
    \frac{H(\xi_i)}{J'(\xi_i)}
              \frac{u^{c+2}}{\xi_i^{c+2}(u-\xi_i)} .
```

可先避开原点和节点取 $`u`$，最后乘回 $`J`$ 延拓。每项换成 (9) 中对应项除以 $`J`$，只相差次数至多 $`c+1`$ 的多项式：留数一致，且远处两种写法在固定小圆盘上均为 $`O(\alpha_i)`$。故差的多项式系数绝对可和，归入 $`U`$。这也给出所需的局部一致收敛。由 (7)、(8) 及 (9)，$`U/J`$ 的系数均为 $`O(\sqrt e)`$，有限个 $`d_i`$ 也是 $`O(\sqrt e)`$；其中正权点的 $`d_i=O(e)`$，可直接删掉。

由 (4)，指定区间 $`A_0/\delta\le i\le A_1/\delta`$ 的 $`\alpha_i`$ 总和 $`r\ge c_0\delta`$。这段的 $`V_i=-Z+O(\delta^2)`$ 在小复邻域一致成立，故可用 $`-rZ`$ 代替，误差 $`O(\sqrt e\,\delta^2)=O(e)`$，这里用了 [Stability (13)](Stability.md) 的 $`e\gg\delta^2`$。其余远端项的几何展开截到 $`k-1`$ 次，误差由 (8) 第二式控制在 $`O(e)`$。留下的倒节点矩为 $`\beta_j=\sum\alpha_i\xi_i^{-j}`$，包括误差控制用的 $`j=k`$。归一到总质量后是紧曲线 $`(v,\ldots,v^k)`$，$`0\le v\le1`$ 的凸包中的点，故由 Carathéodory 定理可用至多 $`k+1`$ 个原子表示；总质量为零时直接全取零。至此所得 (5) 与 $`H`$ 相差 $`O(e)`$，连同紧区间的固定阶导数也是如此。投影后的归一余量对 $`C^2`$ 扰动一致有界，故

```math
                     E_0(c_0\delta)\le C e_*(\delta).                \tag{10}
```

## 4. 只用有限 Taylor 数据的半代数问题

这里给出 $`E(s)`$ 的具体定义。保留 §3.1 的所有变量、系数界、倒节点矩和七数据误差，仅把 (6) 中两个紧集上的不等式按下述规则替换。

**普通取等行及紧段尾接触。** 对每个局部普通取等点取小闭方框并按正反向及折线两侧分片；对每个 $`4\le u\le D`$ 的真实尾接触取小闭区间，端点只取允许的一侧。周围没有别的取等点，局部普通行的 $`M_\pm`$ 有正下界。普通行直接用 $`S_\pm`$，尾部用对应的 $`B\mp(F+V)`$。各个基准余量在中心的距离 $`d_0`$ 上都有下界 $`c\,d_0^{m_0}`$，统一可用整数 $`m_0=54`$。局部依据 [Tangent §2.2](Tangent.md) 的逐坐标极小化及计重数界；尾部由 $`W=N/J`$ 的次数界。这里即使某个接触将来能严格推开，也仍计其真实阶。

事实上**普通二次开尾接触都可不放入模型**。因为 (5) 使 $`\epsilon_iV(\xi_i)\le0`$，且紧区间内 $`V'=O(\sqrt e)`$，对应侧余量至少为 $`c|u-\xi_i|^2-C\sqrt e|u-\xi_i|\ge-C'e`$。因此除了端点 4，尾部只需 $`W`$ 根处的退化接触条件；本段其余普通点即使很多也不必逐个引入约束。

**被迫点。** 由于 $`V-\Pi V`$ 不改数据，正向三个被迫点横向斜率严格向内，在充分小的固定邻域内一致保持。只需在折线取邻近 $`v=j`$ 的一维条件，以 $`(v-j)^{b_j}`$ 归一，其中 $`(b_0,b_1,b_2)=(1,2,2)`$；在 0 处只用右侧。反向被迫点按 $`9+x-p(x)`$ 和 $`y+p(y)`$ 两个单变量条件，分别除以 $`(x-3)^2`$ 和 $`y`$，这里 $`p=p_\kappa+V-\Pi V`$。这些解析商在中心按可去值取。由 [Tangent §2.2](Tangent.md)，与原条件只差固定误差倍数。若基准商在中心为正就不用约束，否则仍有相同的距离幂下界。

以上各处取足够小的固定区间或方框、边界可取有理端点，保留中心在其相对内部（原域端点照旧）。有限邻域之外有严格间隙，小扰动不可能破坏。每片归结为一个基准函数加对 $`V`$ 线性的项

```math
                 f_0(z)+f_V(z)\ge -e ,
```

误差允许固定倍数。将两项都换成在中心的 **$`2m_0-1`$ 阶 Taylor 多项式**，在所选小闭片上要求和至少为 $`-e`$。以这些约束定义 $`E(s)`$。$`f_V`$ 是固定有限个解析函数的线性组合，系数为 $`O(\sqrt e)`$；因此原式和截断式都有同一性质：在 $`d_0\ge A e^{1/(2m_0)}`$ 时，只要方框足够小且 $`A`$ 固定充分大，基准项就控制扰动。在内侧余项一致为 $`O(d_0^{2m_0})=O(e)`$。所以两个模型双向可传，只需把误差阈值增大固定倍数。特别地，

```math
        s^2\le E(s)\asymp E_0(s)\le C e_*(s/c_0)
                           \qquad(s\downarrow0).                    \tag{11}
```

这里 $`E(s)\ge s^2`$ 来自 $`r\ge s`$。这些 Taylor 系数只用有限局部导数，包括消去被迫因子时多需的导数。解析问题求出的中心与系数作为固定实参数，不声称它们是代数数。

所有变量有界，约束闭，片上全称多项式不等式可按实闭域量词消去理解。故在充分小的 $`s>0`$ 上，$`E(s)`$ 为正的半代数函数，达到最小值；可在各最优纤维上依固定坐标次序取字典序最小点，得到半代数选择。由一元半代数函数的 Puiseux 性质，每个选择坐标在一侧小区间上或恒零、或有非零首项 $`C s^b`$，$`b`$ 有理。这里用到的经典事实也可由量词消去后图像落在有限条代数曲线上、再对曲线分支用 Newton–Puiseux 定理得到。特别地

```math
                     E(s)\sim C_*s^p,\qquad C_*>0,\quad p\in\mathbb Q.
                                                                         \tag{12}
```

**到此只有一个方向。** 直接把模型中的 $`v_\ell`$ 四舍五入到 $`1/\xi_i`$，误差未必小到 $`O(E(s))`$；即使还原了矩，随意将无穷远的 $`V_i`$ 加到势上，也可能把相邻接触推出尾带。以下分别解决这两个问题。

## 5. 弧段平均：把连续倒节点矩还原到真实尾列

固定 §4 的一条最优半代数选择。记 $`e=E(s)`$，对 $`1\le y\le2`$ 使用参数 $`sy`$ 的最优选择。由 (12)，$`E(sy)\asymp e`$ 一致成立。把这些选择所给的 $`V(sy)`$ 按 $`dy`$ 平均。由于 (6) 对势是仿射约束，平均势 $`\overline V`$ 满足 (6) 的固定倍误差，系数仍为 $`O(\sqrt e)`$；$`r`$ 平均后至少为 $`s`$。这里平均的是**势和已形成的矩**，不是把原子位置分别取平均。

对每一对原子函数写 $`b(s),v(s)`$，分别代表 $`b_\ell^*,v_\ell`$。若 $`b`$ 恒零则略去。$`v`$ 有正极限时，由 $`bv^k\le E`$，其整项仅 $`O(e)`$，可以删去。若 $`v=O(\sqrt{E})`$，包括恒零情形，把它的平均质量并入 $`r`$，因为省去的正次矩均为 $`O(\sqrt e\,\sqrt e)=O(e)`$。

只剩下 $`v\to0,\ v/\sqrt E\to\infty`$。有

```math
        b(s)\sim b_0s^\lambda,\qquad v(s)\sim v_0s^\gamma,
        \qquad b_0,v_0>0,\quad \gamma>0 .
```

令 $`\bar b=\int_1^2 b(sy)\,dy`$，考虑平均后的缩放矩向量

```math
  M_s=\frac1{\bar b}\int_1^2 b(sy)\,
       \mathcal C\left(\frac{v(sy)}{v(s)}\right)dy,\qquad
       \mathcal C(t)=(t,t^2,\ldots,t^k).
```

比值在此固定 $`y`$ 区间上一致趋于幂函数，所以

```math
    M_s\longrightarrow
       \frac{\int_1^2 y^\lambda\,\mathcal C(y^\gamma)\,dy}
            {\int_1^2 y^\lambda\,dy}.
```

极限在 $`\mathcal C([1,2^\gamma])`$ 的凸包**内部**。否则一条支撑超平面给出一个非零的至多 $`k`$ 次多项式，区间上同号而按处处正的密度积分为零，不可能。这个凸包满维也由同一多项式论证得到。

因 $`\xi_{i+1}/\xi_i\to1`$，实际倒节点的比值 $`1/(\xi_i v(s))`$ 在 $`[1,2^\gamma]`$ 中的最大空隙趋零（含两端到最近点的距离）。故这些点经 $`\mathcal C`$ 映射后的凸包，对充分小的 $`s`$ 必含 $`M_s`$。严格说，若不含，取单位法向量分离，选收敛子列，在极限得到过上述内点或把它排除的支撑不等式，矛盾。因此可用至多 $`k+1`$ 个真实倒节点、总权恰 $`\bar b`$，**精确匹配**从零阶到 $`k`$ 阶的平均矩。所用节点均满足

```math
              \xi_i\to\infty,\qquad \sqrt e\,\xi_i\to0 .
```

全部原子处理完后，由 (3) 的几何展开，得到

```math
    \overline V=U+\sum_{i\in I}t_iH_i-rZ+\sum_{i\in J_s}\alpha_i V_i
                      +O(e)                                        \tag{13}
```

在 $`[0,D]`$ 的固定小复邻域上成立。这里 $`U,t_i,r`$ 是平均及上述并项后的系数，均为 $`O(\sqrt e)`$，$`r\ge s`$；$`J_s`$ 是有限远端指标集，$`\alpha_i\ge0,\ T=\sum_{i\in J_s}\alpha_i=O(\sqrt e)`$，$`T\max_{i\in J_s}\xi_i=o(1)`$（空集则无此项）。尾项的展开误差一致为 $`O(\sum\alpha_i\xi_i^{-k})=O(e)`$，这是保留第 $`k`$ 个矩的原因。所有这些处理对紧区间任意固定阶导数也有效。

## 6. 相邻两点的二阶补偿

只在足够大的 $`u\ge D`$ 上要求本节的尾带结论。若需把 $`D`$ 向左微移一点，仍可取到同样结论，因为这些估计只要求相关有理函数在该段无额外零极点且符号稳定。

**引理。** 对任一充分远的接触 $`\xi=\xi_i`$，记下一点 $`\xi'=\xi_{i+1}`$，$`\epsilon=\epsilon_i`$，则 $`\epsilon_{i+1}=-\epsilon`$。存在与 $`i`$ 无关的正常数 $`\rho_0,\rho_1,\eta`$，当 $`0\le \tau\xi\le\eta`$ 时，整函数

```math
 \begin{aligned}
   G_{i,\tau}&=F+\tau V_i+A_{i,\tau},\\
   A_{i,\tau}(u)&=\tau^2\xi^2 u\left[
      \rho_0\,\frac{\epsilon B(u)-F(u)}{(u-\xi)^2}
      +\rho_1\,\frac{-\epsilon B(u)-F(u)}{(u-\xi')^2}\right]
 \end{aligned}                                                       \tag{14}
```

属于 $`\mathcal H_a`$，且在 $`u\ge D`$ 满足 $`|G_{i,\tau}|\le B`$。在固定紧集上 $`A_{i,\tau}=O(\tau^2)`$，包括任意固定阶导数，常数与充分远的节点无关。

**证明。** 两个表面双极均由相应带的二次接触消掉，增长界由 (3) 及 (14) 直接得到。紧集上两个分母均与 $`\xi^2`$ 同阶，所以只需证尾带。

写

```math
 r_0=u-\xi,\quad r_1=u-\xi',\quad
 d_+=1-\epsilon g(u),\quad d_-=1+\epsilon g(u),\quad
 U_*=\tau^2\xi^2 u,\quad v=\tau\epsilon V_i/B .
```

由 [Stability (6)](Stability.md)，

```math
             |v|\le C\frac{\sqrt{U_*}}{|r_0|}\sqrt{d_+d_-}.
                                                                         \tag{15}
```

两个待证非负的余量分别为

```math
 \begin{aligned}
   1-\epsilon G_{i,\tau}/B
      &=(1-\rho_0 U_*/r_0^2)d_+ +
                   \rho_1 U_* d_-/r_1^2-v,\\
   1+\epsilon G_{i,\tau}/B
      &=(1-\rho_1 U_*/r_1^2)d_- +
                   \rho_0 U_* d_+/r_0^2+v .
 \end{aligned}                                                       \tag{16}
```

以下估计先避开两节点，最后取连续极限。无穷端相位 $`\phi'=\sqrt A\sim a/\sqrt u`$，故 $`\xi'-\xi\asymp\sqrt\xi`$。取固定充分小的 $`b_0>0`$，使 $`|r_j|\le b_0\sqrt\xi`$ 的两邻域不交。在第一个邻域，

```math
            d_+\le C r_0^2/\xi,\qquad v\le-c\tau\xi .
```

第一式由相位差给出；第二式用 $`Z=(W_*/W)N,\ N/B=Bg'`$ 及 $`W_*/W\to1`$。具体地，$`\epsilon g=\cos(\phi(u)-\phi(\xi))`$，相位差除以 $`r_0`$ 与 $`\xi^{-1/2}`$ 同阶，且小相位差的 sinc 有一致正下界，所以 $`\epsilon Bg'/r_0\le-c`$。在第二个邻域相应有 $`d_-\le C r_1^2/\xi,\ d_+\ge1`$。

在各自邻域外，$`U_*/r_j^2\le C(\tau\xi)^2`$。下面先定 $`\rho_1`$，再定更大的 $`\rho_0`$，最后把 $`\eta`$ 取小。

* 第一行：在第一个邻域外，$`|r_1|\le C|r_0|`$，保留至少 $`d_+/2`$ 后，由 (15) 及平方配方，固定充分大的 $`\rho_1`$ 即可吸收 $`|v|`$。在第一个邻域内，可能的负项 $`\rho_0 U_*d_+/r_0^2\le C\rho_0(\tau\xi)^2`$，由 $`-v\ge c\tau\xi`$ 吸收。
* 第二行：在第二个邻域外，保留至少 $`d_-/2`$ 后，(15) 由 $`\rho_0 U_* d_+/r_0^2`$ 配平。在第二个邻域内，$`|r_0|\asymp\sqrt\xi`$、$`d_+\ge1`$，故 $`\rho_1U_*d_-/r_1^2\le C\rho_1U_*d_+/r_0^2`$，取 $`\rho_0`$ 足够大，先吸收此项再配平 (15)。

两行同时成立。第二个节点的作用不是另选一处活跃形状，而是用相反侧的缺口压住第一项可能造成的外推；只在一个节点作二阶补偿并不能从上述配方得到两侧结论。∎

## 7. 从模型回到降型的真势

仍取 §5 的 $`e=E(s)`$ 和 (13)。若 $`T>0`$，在引理中对所有所用远端节点取同一个 $`\tau=4T`$，这是允许的，因为 $`T\max\xi_i=o(1)`$。置

```math
      P_s=\sum_{i\in J_s}\frac{\alpha_i}{T}G_{i,4T}.
```

若 $`T=0`$ 则置 $`P_s=F`$。于是 $`P_s\in\mathcal H_a`$，在 $`u\ge D`$ 有 $`|P_s|\le B`$，在固定紧集上则有

```math
      (P_s-F)/4=\sum_{i\in J_s}\alpha_i V_i+O(T^2).
```

令 $`t=1-r,\ y=4+t(u-4)`$，取

```math
       \widetilde G(u)=\frac1t\left[
        F(y)-\frac r2 L(y)
         +U(y)+\sum_{i\in I}t_i H_i(y)+\frac{P_s(y)-F(y)}4\right].
                                                                         \tag{17}
```

它的型参数至多 $`a\sqrt t\le a-as/2`$，因为 $`r\ge s`$。先看紧区间。由 $`r=O(\sqrt e)`$ 及
$`F-(u-4)F'-L/2=-Z`$，首两项连同外因子 $`1/t`$ 展开为 $`F-rZ+O(e)`$。其余小项在固定紧集及其邻域一致 $`O(\sqrt e)`$，固定阶导数同样，所以替换自变量和外因子只另付 $`O(e)`$。于是

```math
                  \widetilde G=F+\overline V+O(e)
                             \quad(0\le u\le D) .                    \tag{18}
```

这也成立于局部 $`C^2`$ 范数。由平均势的 (6)，可在付出 $`O(e)`$ 的局部和紧尾误差后得到正确七数据：取固定小频率、与 $`s`$ 无关的 sinc 十六次幂，乘次数至多 6 的 Hermite 多项式校正。型参数小于 $`a/2`$，正轴上一致 $`O(e)`$；在紧集上各固定阶导数也一致 $`O(e)`$。校正后的局部势与 (6) 中 $`p_\kappa+\overline V-\Pi\overline V`$ 数据相同、$`C^2`$ 相差 $`O(e)`$，所以归一余量仍至少为 $`-C e`$。

最后必须控制 (17) 的整个无穷尾部。对 $`u\ge D`$，有 $`y\ge D-r(D-4)`$，可在 §6 的估计中使用稍向左微移的截口；固定的短区间不含任何接触或有理例外点。由 $`B(y)=t B(u)+r/2`$，写成

```math
  \frac{\widetilde G(u)}{B(u)}
     =(1-\lambda)g(y)+\lambda\frac{P_s(y)}{B(y)}+E_1,\qquad
  \lambda=\frac{B(y)}{4t B(u)},\qquad
  E_1=\frac{U(y)+\sum_{i\in I}t_i H_i(y)-r(L(y)-g(y))/2}{tB(u)} .
```

对小 $`s`$，$`0<\lambda\le1/2`$。且

```math
               |E_1|\le C\sqrt e\,\sqrt{1-g(y)^2}.
```

因为 $`U`$、固定的有限 $`H_i`$ 除以 $`B\sqrt{1-g^2}`$ 后沿远端均有界：只需比较各自的 $`J`$ 乘子与 $`\sqrt R`$，极点都在截口之前；$`L-g`$ 用 [Stability (6)](Stability.md)。故 $`|g(y)+E_1/(1-\lambda)|\le\sqrt{1+C'e}`$。再与 $`P_s(y)/B(y)`$ 凸组合，得到 (17) 的模至多 $`(1+C''e)B(u)`$。七数据校正不改误差阶，因为 $`B\ge1/2`$。

综上，真实势在型参数 $`a-as/2`$ 即可做到误差 $`O(E(s))`$，即

```math
                         e_*(as/2)\le C E(s).
```

与 (10)–(12) 合用得到 (1)，因而真实左阶就是模型首阶。由 [Stability 定理二](Stability.md) 全平切时 $`e_*(\delta)=o(\delta)`$ 且 $`e_*(\delta)\gg\delta^2`$，故 $`1<p\le2`$。证明完毕。

---

## 8. 同一左阶传给有限外层：需要另一次分离

直接用原分母 $`M_\pm`$ 的扰动去数极值会遇到一个问题：同一导数水平在不同分片上可能分裂成不同的水平。下面通过一个等价局部误差尺度，让所有非折线极值仍只用四种水平，从而证明

```math
       \Delta_{54}(a-\delta)\asymp\Delta(a-\delta)
                        \asymp e_*(\delta).                          \tag{19}
```

这不是把某个固定见证的阶与取最大运算交换。$`\Delta,\Delta_{54}`$ 指 [Intrinsic §4、§6](Intrinsic.md) 的两个外层函数。

### 8.1 共用导数水平的局部误差尺度

记 $`P_0(u)=6u-u^2`$。以 $`m_\pm`$ 暂时代替 $`M_\pm`$：

* 在三个正向被迫点的小邻域内令 $`m_+=M_+`$。
* 在反向被迫点 $`(3,0)`$ 的小邻域内令
  $`m_-=9+P_0(y)-P_0(x)=(x-3)^2+y(6-y)`$。
* 在稍大邻域之外令
  $`m_\pm=12\pm(P_0(x)-P_0(y))`$，在两层之间用光滑截断凸组合。

取邻域足够小，使过渡闭环带没有临界取等点，且正向折线上的过渡段不含
$`G_*(v)=2+p_\kappa'(v+1)-p_\kappa'(v)`$ 的零点。这是可能的，因为零点孤立。比值 $`\gamma=m_\pm/M_\pm`$ 在 [Intrinsic §4](Intrinsic.md) 的两个图闭包上连续且一致上下正有界：在反向被迫点极限为 $`1+5\theta_-`$，其余被迫点附近为 1。

将真实问题中的 $`S_\pm\ge-e M_\pm`$ 换成 $`S_\pm\ge-e m_\pm`$，其余不变。记最小所需误差为 $`\widehat e`$，则 $`\widehat e\asymp e_*(\delta)`$。取一张修正问题的最优势 $`p_\delta`$（此处含常数 $`25/2`$）。由正规族紧性和临界唯一性，$`p_\delta\to p_\kappa`$ 连同各阶局部导数，故过渡闭环带上不可能有修正取等行。

### 8.2 在低型处仍只需要 47 个正乘子

考察 $`S_\pm(p_\delta)+\widehat e m_\pm`$ 的取等行。被迫点外、过渡带外、正向三个小邻域外，非折线取等的各自由坐标必是

```math
           \widetilde p_\delta(u)-d u,\qquad
           \widetilde p_\delta=p_\delta+\widehat e P_0
```

的局部极小（$`d=-1,7`$）或局部极大（$`d=1,9`$）。反向小邻域内同样成立，因为那里的差别也只是常数。正向小邻域内横向斜率严格向内，故只在折线上取等。反向折线的向下导数跳跃不变，对角线仍严格。

对每个 $`d`$，$`\widetilde p_\delta'-d`$ 在 $`[0,4]`$ 的计重根数至多 14：在 $`p_\kappa'-d`$ 的各实根周围取互不相交的小复圆盘，用 Rouché 定理传回 [Terminal §4](Terminal.md) 的计重上界，区间剩余部分一致离零。故每个水平仍至多 7 个同类极值。正向折线修正余量的导数在原 $`G_*`$ 的每个实根附近都是局部解析扰动（过渡段避开了这些根），在其余部分一致收敛且无根。同理仍至多 18 个驻点，至多 9 个内极小。$`v=1,2`$ 是被迫极小，且 $`u=3`$ 仍是 $`\widetilde p_\delta(u)-u`$ 的极大点，由反向被迫点附近取 $`y=0`$ 即知。于是和 [Terminal §4](Terminal.md) 一样，全部相关局部点及导数的维数至多

```math
                 2+4\cdot7+2\cdot9-1+7=54 .
```

在图闭包边界的取等方向只用原有的 5 个导数条件：反向 $`\gamma=1+5\theta_-`$ 是两端值的仿射组合，正向 $`\gamma=1`$，横向极限系数仍严格正。故此处的取等方向可拆成取等纯方向，分拆时保留原始的线性及常数作用。

### 8.3 转回原分母的对偶缺口

在 [Stability §6.1](Stability.md) 的分离式中，仅把分母 $`h_\theta+\mu(X)`$ 换成 $`h_\theta+\int\gamma\,d\mu`$，原来的 $`L_z,b_z,\Lambda_\theta,C_\theta`$ 定义**不变**。取到最小比值的一对权 $`(\mu,\lambda)`$ 必须支撑于上述修正取等处，且 $`p_\delta-25/2`$ 在 $`(1+\widehat e)\mathcal K_{a-\delta}`$ 上最大化相应线性泛函。这两条分别由修正原势代入分离不等式时的两个等号得到。

此时 $`C_\theta-h_\theta(a-\delta)>0`$，所以 $`\Lambda_\theta`$ 不为零：否则代入临界真势会得 $`0=\Lambda_\theta(F)\ge C_\theta>0`$。按上节的 54 维预算，模去七数据后将非负乘子压到 47 个，调整七数据乘子使 $`\Lambda_\theta`$ 不变，再整体正比例归一。新权仍只用修正取等行，故即使 $`\int\gamma\,d\mu`$ 改变，新权也仍有

```math
     C_\theta-h_\theta(a-\delta)
         =\widehat e\left[h_\theta(a-\delta)+\int\gamma\,d\mu\right].
```

右边括号在归一紧集上一致正有界：若积分为零则 $`\mu=0`$，此时七个自由乘子组成非零泛函。新权因此在 $`\Delta_{54}`$ 中给出 $`\gg\widehat e`$ 的正缺口。反向由 [Stability (14)](Stability.md) 即有 $`\Delta_{54}\le\Delta\ll e_*(\delta)`$。得到 (19)。

---

综上，原问题和两种有限外层的左右量级都能从临界数据刻画。右侧由额外消矩数决定，左侧由横穿与否及有限半代数模型决定。对本题，后续[形状定理](Shape.md)直接锁定了横穿，因此这里只需用到线性分支；这与第一步就预设横穿不同。
