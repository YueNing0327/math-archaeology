# 第二临界列也有逐项线性下界：同时推送核和间隙源

[低次数种子](ring-pulse-seed.md) · [同权符号次数](ring-pulse-odd.md) · [单核传播](ring-pulse-flow.md) · [两种末段读出](ring-pulse-source.md) · [整数与双分量复核](verify_ring_pulse_double.py)

本页直接在 $`b_W`$ 的**最高权**上工作。从第一支作线性替换只能传播非零性，不能保证刚好命中指定的 $`W`$。这里把第二支携带的间隙源也一起推进。先给出粗窗口下的充分界（[总览 §2](ring-pulse-guide.md)再用细窗口收紧）：
```math
 W\ge1400r+8000\quad\Longrightarrow\quad
 b_W\ \text{超越于 }\mathcal B_r\qquad(r\ge1).
```
沿用[动机和数值接口](ring-edge-motivic.md)，$`b_W`$ 不含外部常数。下面的两个种子**用途不同**，一个负责制造很多同权选择，另一个负责传递两种变化。

## 1. 一对对称函数就是一次带参数的核

给物理核 $`K`$ 添一个对称源
```math
 L(y,y+h)=V^{4/3}\big((1-\tau hV)^{-2/3}-1\big)^2,
 \quad V=(1-\tau y)^{-1},\quad \tau=3/2 ,
```
在一步代换 $`H`$ 中加 $`HZ=Z+L(y,Hy)`$。用 $`\eta^2=0`$ 标记源，写 $`\widehat K=K+\eta L`$，$`\widehat S_T=S_T[\widehat K]=S_T+\eta S_T^L`$。对非平凡括号 $`T`$，除了原有的点与核变化，新增两式为
```math
 P_T(0)Z=S_T^L,\qquad
 \mathcal V_T L=[\eta]\left(
 \widehat S_T(y,\widehat K_y)+\widehat S_T(y',\widehat K_{y'})
 \right). \qquad (1)
```

第一式是[间隙源的哈密顿公式 (11)](ring-ceiling-action.md)。它的证明只用两端对称、源从二阶开始，以及对称核的代换公式，故沿变形仍适用。第二式须检查代回终点时的链式项。记 $`Y_*=Hy`$，$`S_-=S_T(y,-x-b)`$，$`S_+=S_T(Y_*,K_{y'})`$，以下右端均在 $`y'=Y_*`$ 代值。由 $`HP_T-Q_TH`$ 在 $`Z`$ 上的作用，得
```math
 (\mathcal V_T H)Z=S_T^L(y,-x-b)+S_T^L(Y_*,K_{y'})
                      +\{S_-,L(y,Y_*)\}.
```
另一方面 $`(\mathcal V_T H)Z=(\mathcal V_T L)(y,Y_*)+L_{y'}\,\mathcal V_T Y_*`$。用 $`\mathcal V_T Y_*=\{S_-+S_+,Y_*\}`$ 和 $`\{Y_*,K_{y'}\}=1`$，可见
```math
 \{S_-,L(y,Y_*)\}-L_{y'}\mathcal V_T Y_*
 =S_{T,b}(y,-x-b)L_y+S_{T,b}(Y_*,K_{y'})L_{y'} .
```
这正是 (1)。因此核的方程可以直接在含 $`\eta`$ 的环中运行，位置和动量仍按不带 $`\eta`$ 的部分移动，$`Z`$ 的速度是 $`S_T^L`$。

## 2. 先构造足够多的同权方向

给定 $`W\ge1400r+8000`$，取
```math
 R_0=\left\lfloor\frac{W-319r-1}{2}\right\rfloor,\qquad
 R=\begin{cases} R_0-1&49\mid211r+R_0,\\ R_0&\text{其余情况},\end{cases}
 \qquad w=211r+R .
```
因此 $`49\nmid w`$，$`108r+R+1\le W-w\le108r+R+4`$。本节的构造实际上只需 $`R\ge122`$，下节计数时再要求空间维数足够大。用权 49、物理次数 15、一般上界 27 的种子 $`Y_0`$。令
```math
 0\le k\le k_*=\left\lfloor(R-122)/49\right\rfloor,
 \qquad T=R-8-49k\ge114 .
```
从[原始符号链](ring-tower-symbol.md)的 $`X_{r,1}`$ 开始，先向右加 $`j`$ 个奇权生成元，权重和 $`T`$。只要 $`1\le j\le\lfloor T/3\rfloor,\ j\equiv T\bmod 2`$，就可把前 $`j-1`$ 个取 3，最后一个取剩下的奇权。再向右加 $`k`$ 次 $`Y_0`$。所得仍在 $`r`$ 层盲理想内，降权为 $`w`$，物理动量次数恰为
```math
 d_{k,j}=108r+5+14k+T-j=108r+R-3-35k-j .
```
这是[低次数括号引理](ring-pulse-odd.md)的直接应用。迭代前的次数大于 27，迭代前降权模 49 等于 $`w`$，故首项永不失效。

每个 $`k`$ 的 $`35k+j`$ 都是与 $`R`$ 同奇偶、步长 2 的一段。最大可取的 $`j`$ 至少 37，而下一段从相对本段原点的 36 或 37 开始，因此段间没有缺口。首段从 1 或 2 开始。记末段的 $`T_*=R-8-49k_*\in[114,162]`$，写 $`j_*=(T_*-e)/3`$，其中 $`e\in\{0,2,4\}`$ 取使 $`j_*`$ 为整数的唯一值。这是末段最大的 $`j`$。不同次数的个数 $`P`$ 满足
```math
 P\ge (35k_*+j_*)/2
 =5R/14-\left(20/7+4T_*/21+e/6\right)\ge 5R/14-34 .
```
最后一步在 $`T_*\le160`$ 时直接用 $`e\le4`$；$`T_*=161,162`$ 时分别用 $`e=2,0`$。每个不同次数取一个，物理动量多项式就线性无关。

## 3. 同时压掉两串低阶项

在上述 $`P`$ 维空间选取非零有理组合 $`X`$，以下只需 $`P\ge6`$。先要求物理点上 $`P_X(0)`$ 使 $`y,b,Z`$ 都不动，再要求
```math
 J_0=\mathcal V_X K,\qquad I_0=\mathcal V_X L
```
在所有小于 $`P-3`$ 的正偶数阶都为零。两串都从 $`h^2`$ 开始，两端对称。每阶只要在 $`y=0`$ 取一个条件：第 $`j`$ 阶系数分别是常数乘 $`V^{w+j}`$ 和 $`V^{w+j+4/3}`$，由 (1) 的齐次性直接得到。条件总数至多 $`3+2\lfloor(P-4)/2\rfloor\lt P`$，故存在这样的非零组合。其物理多项式仍非零，且次数小于 $`w`$，所以[原核的单射与重数界](ring-anchor-transfer.md)保证 $`J_0`$ 非零，首阶至多 $`\max d_{k,j}-3`$。取两串中较早的首阶 $`m`$，由对称性为偶数，满足
```math
 5R/14-37\le m\le108r+R . \qquad (2)
```
这里没有假定两串恰好从同一阶开始。

## 4. 把首次变化推到目标权重附近

这一步换用[双分量证书](ring-pulse-seed.md)给出的 $`Y`$，权 $`B=89`$，一般次数上界 $`D=47`$，$`\delta=26,\ d=27`$。关键是 $`S_Y`$ 和 $`S_Y^L`$ 在初始点的整个动量多项式次数都不超过 $`d`$，前者次数恰为 $`d`$。由空间齐次性对全部 $`y`$ 也成立。故在带 $`\eta`$ 的物理核上，最高系数为
```math
 \widehat s=uV^{B-d}+\eta vV^{B-d+4/3},\qquad u\ne0 .
```
沿 $`Y`$ 的核流推送 $`X`$ 的变化 $`J_0+\eta I_0`$。若 $`M=m-k\delta\gt B`$，按[流稿 (2)–(4)](ring-pulse-flow.md)原样归纳到第 $`k`$ 阶：另用独立的平方零参数记录初态微分，保留其与 $`\eta`$ 的乘积。三点坐标的微分均为零，因为核与源的低阶系数变化都未触及 $`B`$，故 (1) 中的 $`Z`$ 速度的变化也为零。

具体地，在第 $`j`$ 步，写 $`a=m-j\delta,\ e=w+jB+a,\ \nu=4/3`$，此时 $`h^a`$ 的系数为 $`\widehat g=\alpha V^e+\eta\beta V^{e+\nu}`$。新首项为 $`d\widehat s\,\widehat g'+a\,\widehat s'\widehat g`$，故标量更新为
```math
 \binom{\alpha'}{\beta'}=\tau
 \begin{pmatrix}
 u(de+a(B-d))&0\\
 v(de+a(B-d+\nu))&u(d(e+\nu)+a(B-d))
 \end{pmatrix}
 \binom{\alpha}{\beta}.
```
此处撇号在标量对上表示下一步。对角都非零，首项对永远不会一起消失。流中后来出现的高动量项只用一般次数 $`47\lt2\cdot26`$ 即可控制。不必要求沿整条流始终有物理次数 27。

最后取 $`n=W-w`$。由 $`R\ge540r+3998`$，有
```math
 \begin{aligned}
 n&\ge m+1,\\
 89(m-182)-26n
 &\ge (81/14)R-2808r-19595>0 .
 \end{aligned}
```
于是[单核流稿 §5](ring-pulse-flow.md)的充分区间适用。唯一写成 $`n=m+k(89-26)+l`$、$`1\le l\le63`$，此时 $`M=m-26k\ge182`$。所有更早的时间导数至少从 $`h^{M+26}`$ 开始。对第 $`k`$ 阶的两分量应用[第二支末段切割](ring-pulse-source.md)，该稿中的 $`m,d`$ 对应此处的 $`M,l`$：

* 若 $`\beta\ne0`$，由间隙源留下非零的权 2 读数；
* 若 $`\beta=0`$，则 $`\alpha\ne0`$，源的最高两层深度都消失，恰由换元中的首点项给出非零的读尽结果。

两种情况的低权乘积与早阶交叉项都已由该稿 §4 直接排除。因此 $`X[b_W]_W\ne0`$。这推出 $`Xb_W\ne0`$，而 $`X`$ 消去整个 $`\mathcal B_r`$，由可分性得到开头结论。

~~~text
python -B verify_ring_pulse_double.py
python -B -O verify_ring_pulse_double.py
~~~
