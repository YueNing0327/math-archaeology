# 一个单终点检测器怎样变成多终点检测器

[有序终点的定义](ring-order-cap.md) · [权 211 检测器](ring-order-two.md) · [切割更新式](ring-slope-more.md) · [有限检查](verify_ring_tower_ideal.py)

用 $`\mathcal B_r`$ 表示在代数数上加入普通 ζ 和至多 $`r`$ 个有序终点的全部系数生成的域。每一段允许任意有限条直线和任意代数参数，展开阶数不设上限。这里的终点指一次严格向后的状态跳转，不包括[能循环的状态钟](ring-order-rethink.md)。

**结论。** 设 $`I`$ 是由[双终点稿 (2)](ring-order-two.md)中的检测器生成的李理想。允许每把检测器使用原来的 25 因子多项式 $`P`$ 乘任意单项式，特别包括权 211 的 $`L(E,E,F)`$。令 $`I_1=I,\ I_{r+1}=[I_r,I]`$。则
```math
 \boxed{[I_r,I_s]\subset I_{r+s},\qquad I_r\,\mathcal B_r=0.}
```
也就是说，任选 $`r`$ 把这样的检测器，可以先各自与其他切割取任意多次括号，再按任意二叉括号次序合并。所得导子消去至多 $`r`$ 个终点的**所有权重**。特别是两把检测器的括号消去整个双终点域。这里没有说所得导子一定非零，更没有说它一定能读出下一层的某个系数；那些需要另找见证。

## 1. 单终点需要什么条件？

记 $`\mathfrak g`$ 为这里使用的动机切割李代数，$`\mathfrak g'=[\mathfrak g,\mathfrak g]`$。先取齐次的 $`L\in\mathfrak g'`$。记
```math
 H(x)=1+\sum_{i\ge1}U_i x^{-i},\qquad
 P_L[H](x),\quad Q_L[H](x)
```
为[首尾分块公式 (2)](ring-slope-more.md)中的两个多项式；代入矩阵时 1 表示单位矩阵。$`P_L[H](0)`$ 指分块多项式的常数项，不在零点取 $`H`$ 的值。

本页的充分条件是
```math
 \left(P_L\left[\begin{pmatrix}R&T\\0&1\end{pmatrix}\right](0)\right)_{12}=0
 \quad\text{对所有 }R=1+O(x^{-1}),\quad T=O(x^{-2}). \qquad (1)
```
这里 $`R,T`$ 的各阶系数是任意交换标量，不能把一组固定斜率上的读数零当成 (1)。

**为什么指定的检测器满足 (1)？** 给[双终点稿 (2)](ring-order-two.md) 的三叶检测多项式乘一个单项式，只是在三个叶子上各多取若干次 $`\mathrm{ad}_{[E,F]}`$。原来每条谱路径都有一个零因子，乘单项式仍是零。因此[五种谱值的证明](ring-order-two.md)仍给出整个单终点李矩阵为零。该矩阵在[分子空间](ring-bridge-poles.md)上处理所有 $`\deg N\le m-2`$，不是只测试最后的分子 1。所用基本切割可取该稿中的 $`E,F,G`$；相同结论适用于满足该有限极点表示的其他三个叶子。

给定需要的任何有限截断阶 $`M`$，取 $`m\ge\max(M,6)`$，令分母为 $`x^m`$，内部分子为 $`x^mR`$ 的多项式部分，终点分子 $`N`$ 为 $`x^mT`$ 的多项式部分。正好实现前 $`M`$ 阶，重极点已由原矩阵恒等式的多项式延拓覆盖。$`P_L[H](0)`$ 只用有限阶，因此得到 (1)。[内部对称化为零](ring-ladder-limit.md)也是 (1) 的另一个充分条件。

## 2. 解除第二条对角线和一阶跳转的限制

对标量步进，任何切割的变分都为零，而任意 $`L\in\mathfrak g'`$ 满足 $`P_L=Q_L=0`$。事实上，奇权基本元反序不变，标量上首尾分块相等，故变分为零。两个切割取括号时，标量上的变分项和交换子均为零。这个结论也适用于上三角矩阵的对角格。

下面对任意
```math
 H=\begin{pmatrix}R&T\\0&S\end{pmatrix},
 \qquad R,S=1+O(x^{-1}),\quad T=O(x^{-1})
```
证明 $`P_L[H](x)=Q_L[H](x)=0`$。

**先设 $`T=O(x^{-2})`$。** 非平凡括号的 $`P_L(0)`$ 对余乘法 $`\Delta U_i=\sum_{j=0}^i U_j\otimes U_{i-j}`$ 是本原的，见[正则化交错乘积](ring-slope-integral.md)及[首点归约 §1](ring-ceiling-action.md)。这里没有纯 1 词修正。将
```math
 H=(S\,1)\begin{pmatrix}R/S&T/S\\0&1\end{pmatrix}
```
代入。两个因子的系数彼此交换，系数卷积正好实现 $`\Delta`$，故 $`P_L[H](0)`$ 是两个因子分别代入所得之和。标量因子读零；第二个因子由 (1) 和对角格结论也读零。不能对两个任意矩阵因子使用这一步。

**再去掉 $`T`$ 的限制。** 以 $`C=\begin{pmatrix}1&u\\0&1\end{pmatrix}`$ 共轭，$`CHC^{-1}`$ 的右上角变成 $`T+u(S-R)`$。当 $`[x^{-1}](S-R)\ne0`$ 时可选 $`u`$ 消去一阶项。分块多项式对同时共轭等变，因此原矩阵上的 $`P_L(0)`$ 也为零。它关于有限多个系数是多项式，故两个对角的一阶系数相等时同样成立。

**恢复分块变量和另一端。** 由[平移和反序](ring-ceiling-action.md)，若 $`J`$ 为交换两个基向量的矩阵，$`w`$ 为 $`L`$ 的权重，则
```math
 \begin{aligned}
 P_L[H](x)&=P_L[H(\,\cdot+x)](0),\\
 Q_L[H](x)&=(-1)^{w+1}J\,P_L[JH^{\mathsf T}J](x)^{\mathsf T}J .
 \end{aligned}
```
平移保持形式步进的常数项，转置后交换基序仍是上三角。于是两端都为零。这里先扩大到**任意两个对角**再反序，不能在只允许第二对角为 1 的模型中直接交换两端。

## 3. 按跳转次数过滤，不能只数离对角线有几格

固定任意矩阵阶数，让 $`U_i`$ 的所有上三角格都是彼此独立的交换变量。取系数多项式环中的理想 $`\mathfrak m`$，由所有严格上三角格生成。一个单项式属于 $`\mathfrak m^j`$，正是它至少含 $`j`$ 个非对角因子，重复因子也计入。即使直接从第 1 格跳到第 4 格，也**只算一次**。

对 $`r\ge0`$ 定义 $`\mathfrak a_r\subseteq\mathfrak g'`$，要求对任意矩阵阶数，$`P_L,Q_L`$ 所有系数的每一格都在 $`\mathfrak m^{r+1}`$ 内。非齐次组合按权重分开处理。由 §2 的标量结论 $`\mathfrak a_0=\mathfrak g'`$。满足 (1) 的 $`L`$ 属于 $`\mathfrak a_1`$：矩阵乘积中恰跳一次的路径只能经过起点和终点两种状态，相应单项式的总系数就是只保留这两种状态时的系数。§2 的通用二阶矩阵已经把它们全部消去。

对切割 $`X`$，以
```math
 \mathcal V_XH=(HP_X-Q_XH)_{<0}
```
定义变量的变化，按乘法法则延拓。矩阵乘法保持上三角；变分固定每个对角变量，还固定整个 $`U_1`$，后者由首尾添 1 的两种分块相同得到。若末行除 $`H`$ 的常数 1 外全零，变分也保持此条件。不要求只保留紧邻对角的形状，因为变分一般会填入更远的上三角格。

任意 $`X\in\mathfrak g`$ 都有 $`\mathcal V_X\mathfrak m^j\subseteq\mathfrak m^j`$。若 $`X\in\mathfrak a_r`$，则每个非对角变量的变化属于 $`\mathfrak m^{r+1}`$，所以
```math
 \mathcal V_X\mathfrak m^j\subseteq\mathfrak m^{j+r}\quad(j\ge1),
 \qquad \mathcal V_X(\text{整个系数环})\subseteq\mathfrak m^{r+1}. \qquad (2)
```
事实上，每次只替换一个非对角因子，至少增加 $`r`$ 个因子；纯对角项的变化是零。

用[括号更新式 (3)](ring-slope-more.md)，
```math
 P_{[X,Y]}=\mathcal V_Y P_X-\mathcal V_X P_Y+[P_Y,P_X],
```
$`Q`$ 同式。若 $`X\in\mathfrak a_r,Y\in\mathfrak a_s`$，前两项属于 $`\mathfrak m^{r+s+1}`$，后一项甚至在 $`\mathfrak m^{r+s+2}`$。若只要求 $`Y\in\mathfrak g`$，三项仍都在 $`\mathfrak m^{r+1}`$。这证明
```math
 [\mathfrak a_r,\mathfrak a_s]\subseteq\mathfrak a_{r+s},
 \qquad [\mathfrak a_r,\mathfrak g]\subseteq\mathfrak a_r . \qquad (3)
```
所以 $`I\subseteq\mathfrak a_1`$，逐次取括号得 $`I_r\subseteq\mathfrak a_r`$。$`[I_r,I_s]\subseteq I_{r+s}`$ 是下中心列的 Jacobi 归纳：$`s=1`$ 为定义，展开 $`[I_r,[I_s,I]]`$，分别使用 $`[I_r,I_s]`$ 与 $`[I_{r+1},I_s]`$ 的归纳假设即可。

## 4. 为什么还能消去全部更高权？

取 $`L\in\mathfrak a_r`$ 和任意 $`s\le r`$。在 $`s+1`$ 阶上三角矩阵的乘积中，每条路径至多跳 $`s`$ 次。因此 $`P_L=Q_L=0`$，$`\mathcal V_LH=0`$。这里用的是**矩阵路径的次数上限**，不是说系数环的 $`\mathfrak m^{s+1}`$ 为零。

原来的 $`s`$ 个终点模型取对角 $`R_1,\ldots,R_s,1`$，紧邻上对角取终点因子 $`T_1,\ldots,T_s`$，其余上对角为零。将 $`H(j/u)`$ 按位置递增连乘，右上格就是[有序终点和](ring-order-cap.md)。每个 $`U_i`$ 的末行全零，且 $`U_1`$ 的末列全零。故任一非零原词以 1 开始，末指标至少是 2，确为收敛多重 ζ。内部的 $`x^{-1}`$ 跳转不影响这个条件；若最后也允许 $`x^{-1}`$，矩阵恒等式仍成立，但不能据此宣称原始无穷和收敛。

固定切割后留下的任意二进制字 $`X`$。按[标记字插入规则](ring-bridge-poles.md)，所有切割原像的带符号转移和是
```math
 P_{XL+\delta_L X}(0)
 =\mathcal V_L P_X(0)+P_L(0)P_X(0)=0.
```
此处 $`\delta_L(0)=0,\ \delta_L(1)=L1-1L`$，按乘积延拓，右边的 0、1 在这条规则中是字母。空剩余字给本权，非空剩余字逐个给更高权；非空纯零剩余字的正则化积分本身为零。以 0 开头的原像被分块常数项过滤，以 1 结尾的原像由 $`U_1`$ 的末列过滤，因而没有借用发散的求和值。

$`L`$ 为非平凡括号，同时消去全部普通 ζ。由乘法和商法则，它消去 $`\mathcal B_r`$，并由特征零的可分性消去在该域上代数的元素。这里先在动机多重 ζ 及其分式域中论证；将不可表示性转到实际数值时采用[跨权重 Hoffman 输入](ring-edge-motivic.md)。

## 5. 可复核的有限检查

[复核脚本](verify_ring_tower_ideal.py)用权 8 的原始字表检查标量相消、剪切共轭和 31 个剩余字的插入公式。另对 $`P,xP`$ 两把三叶检测器，模 61 检查重极点单终点例子及两种顺序的[九维双终点表示](ring-order-two.md)。在后者的行作用约定下，矩阵只可能把常数和直接跨两格的线性项送入双线性项；脚本也检查继续与 $`E`$ 取括号的情形。这些有限检查不替代 (1)–(3) 的一般证明。

~~~text
python -B verify_ring_tower_ideal.py
python -B -O verify_ring_tower_ideal.py
~~~
