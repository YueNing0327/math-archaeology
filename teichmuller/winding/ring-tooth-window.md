# 原始 Airy 的三列：深度 d 在第 3d 阶附近必定出现

[模 3 的参数](ring-tooth-residue.md) · [五坐标切割](ring-slope-more.md) · [第二支的特征 3 流](ring-tooth-flow.md) · [逐词与符号证书](verify_ring_tooth_window.py)

这里不改变几何输入。上一条[模 3 的证明](ring-tooth-residue.md)已经把问题压缩成关于一个参数 $`u`$ 的多项式，只是用它在 $`u=0`$ 的一次项证非零。真正要控制的却是它在 $`u=1`$ 的消失阶。本页证明：**对首点和第一临界支，整条多项式其实至多二次**。从而可把原来约 $`5d`$ 的出现期限缩到 $`3d+O(1)`$。

记 $`\Delta(Y)`$ 为使 $`Y`$ 代数于深度至多 $`h`$、权重不限的全部收敛多重 ζ 在代数数上所生成域的最小 $`h`$。记 $`M_A(N)=\max_{1\le n\le N}\Delta(A_n)`$。先在动机层证明，下界传至真实数值时沿用[数值 Hoffman 输入](ring-edge-motivic.md)，未采用该输入时只作动机结论。

**定理。** 给定 $`d\ge2`$：

* $`a_{3d+2},a_{3d+4}`$ 中至少一个满足 $`\Delta\ge d`$。
* 若 $`d\not\equiv2\pmod3`$，则 $`C_{3d+1},C_{3d+3}`$ 中至少一个满足 $`\Delta\ge d`$，而且 $`s`$ 列在同一个下标满足同一下界。
* 若 $`d\equiv2\pmod3`$，上条对 $`d+1`$ 适用，即 $`C_{3d+4}, C_{3d+6}`$ 中至少一个满足 $`\Delta\ge d+1`$。

因此 $`N\ge12`$ 时，
```math
 \boxed{\displaystyle
 M_C(N)=M_s(N)\ge\left\lfloor\frac{N-6}{3}\right\rfloor,\qquad
 M_a(N)\ge\left\lfloor\frac{N-4}{3}\right\rfloor .} \qquad (1)
```
三列各有 $`\liminf M_A(N)/N\ge1/3`$，也有 $`\limsup\Delta(A_n)/n\ge1/3`$。例如取 $`d=100`$，首点和位置可在第 301、303 阶中保证一次，第一临界支在第 302、304 阶中保证一次。这是两点择一，不指定哪一项，更没有声称是首次或恰好达到一百重。第二临界列不能直接套用本页的消项。

## 1. 想知道的两个多项式

取 $`j=d-2,\ w=3d+2`$，置 $`E=\partial_3`$，$`L_0=2[\partial_5,\partial_3]`$，$`L_{j+1}=[L_j,E]`$。按[参数稿 §§1–2](ring-tooth-residue.md)取标量读数 $`D=\varepsilon L_j/2`$。它先降权 $`w`$ 再取权重零。投影前的导子消去所有深度小于 $`d`$ 的值，故读数非零足以证明下界。权 5 的表乘 2 后是整数。积分项通过[原函数消项](ring-slope-integral.md)避开分母，以下模 3 的都是有理读数。

重述参数稿的结论：$`z=e^2,\ A=(1+z)^{-1/2},\ u=(1+z)^{-1}`$。抽出单位因子后，输入变为
```math
 f(q)=\sum_i x_i(u)q^i=(1-q)(1-uq^3)^{-1/2}.
```
在 $`\mathbb F_3[u]`$ 中记
```math
 F=F_w(x),\qquad P=\tfrac12\sum_{r=0}^{w-2}x_{r+3}G_{w,r}(x)
```
（符号 $`F_w,G_{w,r}`$ 是采用 $`D`$ 的[齐次多项式](ring-edge-jets.md)）。换元前控制 $`C,a`$ 的两个有理级数模 3 分别为 $`A^{w-1}F,A^{w+1}P`$。其在 $`z=0`$ 的消失阶分别决定最早检测到的 $`C,a`$ 下标：$`w-1`$ 或 $`w`$ 加上消失阶的两倍。这个位置公式在**有理数上**成立，随后才用模 3 界住消失阶，不能直接把隐式换元中的 $`2/3`$ 取模。

本页的核心公式是
```math
 \boxed{\displaystyle P=(-1)^j u(1-u),\qquad
 F=-j(-1)^j u(1-u)\quad\text{于 }\mathbb F_3[u].} \qquad (2)
```
由于 $`1-u=z/(1+z)`$，非零时模 3 的消失阶恰为 1，原有理级数的消失阶只能是 0 或 1。$`j\equiv0\bmod3`$ 时 $`F`$ 模 3 为零，不代表有理读数为零。式 (2) 即推出定理。

## 2. 改坐标，把两条输出都变成端点

以下所有原步分式都按编号的逆幂展开；不会把编号当作有限域数值。记 $`x`$ 为编号的形式变量（区别于 $`x_i`$），$`p`$ 为偏移，设
```math
 Y=1-q,\quad V=(1-u q^3)^{-1/2},\quad U=1-(1-u)V^2,\quad
 W=x+p,\quad X=W/V,\quad s=X^{-1}.
```
初值为 $`p=V=Y=1,\ U=u`$。间隙为 $`Ys`$。由 $`f'=-V`$ 及[参数稿 §4](ring-tooth-residue.md)，一步代换 $`H=1+\sum_{k\ge1}x^{-k}U_k`$ 满足
```math
 H(W,V,Y)=(Wg,Vg,Y(1-s)),\quad
 g=(1-Us^3)^{-1/2},\qquad HU=1-(1-U)g^2 . \qquad (3)
```
这里 $`U`$ 是坐标多项式，$`U_k`$ 是代换系数算子。验证 $`HV`$ 时用 $`U=uY^3V^2`$；代换后可把 $`p,V,Y`$ 看成独立变量，保留 $`U=1-(1-u)V^2`$，只在最后取初值。

按[五坐标稿 §§1–2](ring-slope-more.md)，令 $`P_L(x),Q_L(x)`$ 为从正反两端分块的算子。$`P_L(0)`$ 只留时间顺序以 1 开头的字，将每个 $`10^{k-1}`$ 替换为 $`U_k`$。因此对坐标 $`B`$，$`P_L(0)B`$ 读的是逐步增量 $`HB-B`$ 的和，包括按洗牌正则化的词。确实，对有限前缀的代换作有序乘积，非空词对应的末步正是增量，未选位置取恒等；[原函数消项](ring-slope-integral.md)允许在取读数后使用这样的终点。

首点在模 3 下读 $`q=1-Y`$。第一支的源则为
```math
 \tfrac12\left(f'(q)+f'(q')-2\frac{f(q')-f(q)}{q'-q}\right)
 =\tfrac12(HV-V)-(Hp-p).
```
左边正是 $`\sum x_{r+3}`$ 乘间隙源除以 2：对每个单项式作三阶差商，见[有限稿 (4)](ring-edge-depth-finite.md)。右边由偏移递推得到。于是用 $`L=L_j`$，在初值处
```math
 F=-\tfrac12 P_L(0)Y,\qquad
 P=\tfrac12 P_L(0)(V/2-p). \qquad (4)
```

## 3. 为什么不需要追踪越来越长的尾项

在自由算子代数上写 $`\mathcal V_L H=(HP_L-Q_L H)_{\lt0}`$。迭代规则为
```math
 P_{[L,E]}=\mathcal V_E P_L-\mathcal V_L P_E+[P_E,P_L] \qquad (5)
```
以及 $`Q`$ 的同式。取负幂后第 $`k`$ 个系数就是 $`\mathcal V_L U_k`$。预先在整数上得到平移和本原性，细节同[第二支稿 §2](ring-tooth-flow.md)。本页使用未经除以 3 修正的
```math
 P_E=Q_E=U_3+U_1U_2+U_2U_1+x(U_2+U_1^2)+x^2U_1.
```
$`P_{L_j},Q_{L_j}`$ 是导子。$`P_E`$ 虽然不一定是导子，但其乘积法则误差只涉及两侧各含一个以上 $`U_1`$ 的项。因 $`U_1`$ 消去 $`p,V`$ 的函数，在这两个变量的函数以及它们乘 $`Y`$ 的模上，可一直按向量场计算。

**保留一族代换，而非只算 (3) 的取值。** 允许
```math
 H(W,V,Y)=(W\widehat g,V\widehat g,Y\widehat m),\quad
 \widehat g=g+O(s^9)\text{ 只含 }s^3\text{ 的幂},\qquad
 \widehat m=1-s+O(s^7).
```
尾项系数可取 $`V,u`$ 的 Laurent 多项式，但不另依赖 $`p,Y`$。这组条件对系数环的任意特征 3 扩张也使用，特别允许对偶数环。$`P_E`$ 只用前三步系数，直接展开得到 对偶数变化用坐标像定义真正的代换，只要求它与 $`H+\epsilon\mathcal V_E H`$ 在上述一次模上一致；不主张它们在全部 $`Y`$ 多项式上都相同。
```math
 P_E(W,V,Y)=V^3(-UW,-UV,Y Z),\qquad Z=X-X^2 .
```
所以 $`P_E X=0,\ P_E U=-UV^3(1-U)`$。$`\mathcal V_E H=HP_E-P_EH`$ 在上述模上是代换的一次变化。将它乘一个平方为零的参数加回 $`H`$，仍属于这族代换。具体地，对帽子量的变化分别是
```math
 V^3\widehat g\big(U-(HU)\widehat g^3\big)-P_E\widehat g,\qquad
 V^3(\widehat g^3-1)Z\widehat m-P_E\widehat m .
```
第二式为 $`O(s^7)`$。第一式只含 $`s^3`$ 的幂，且可将 $`\widehat g`$ 换成 $`g`$ 检查 $`s^9`$ 以前的项。由 $`\partial_U g=-s^3g^3`$ 及 $`U-HU=U(1-U)s^3g^2`$，只剩 $`O(s^9)`$。代换的一次变化在每个底函数和 $`Y`$ 的一次模上都由上述坐标变化确定，因两侧乘法法则在这里成立。

因此，只要归纳命题对这整族 $`H`$ 的每个成员都给出**与尾项无关**的 $`P_L,Q_L`$ 坐标作用，则它们在 (5) 的第一项中对 $`\mathcal V_E`$ 的变化就是零。这不是说一个在固定点取零的表达式求导后仍为零，而是直接把变化后的代换作为归纳命题的输入。

## 4. 两步、六步，整张表都回到原处

设
```math
 \mathcal T f=U f-U(1-U)\partial_U f .
```
归纳目标为 $`P_L V=Q_L V=0`$，且
```math
 \begin{aligned}
 (P_L W,Q_L W)&=V^{w+1}(\psi_j,\bar\psi_j),\\
 (P_L Y,Q_L Y)&=Y V^w(\rho_j,\bar\rho_j).
 \end{aligned}
```
四个多项式的初值是
```math
 \psi_0=U^2+(U+U^2)X^3,\qquad \bar\psi_0=\psi_0-U,\qquad
 \rho_0=\bar\rho_0=-U(X^2+X^3+X^4).
```
初值由权 8 的整数切割表给出。[证书](verify_ring_tooth_window.py)的 check_seed 逐字计算这六个坐标，保留 $`U`$ 为符号，不是只代入有限域的三个点。每个有贡献的块长度至多 6，所以起点与帽子量中的尾项无关。可令 $`p=0`$ 算关于 $`x/V`$ 的多项式，再用平移恒等式将其换成 $`X`$。

候选更新是
```math
 \boxed{\psi_{j+1}=\mathcal T\psi_j,\qquad
 \rho_{j+1}=\mathcal T\rho_j-(1+X)\psi_j,} \qquad (6)
```
有横线者取同式。$`\mathcal T U=-U-U^2,\ \mathcal T U^2=U^2`$，故 $`\mathcal T^2`$ 在它们张成的空间上为恒等。奇数步有 $`\psi_j=U^2-UX^3,\ \bar\psi_j=\psi_j+U+U^2`$，偶数步回到初值。又
```math
 \rho_j=\mathcal T^j\rho_0-j(1+X)\mathcal T^{j-1}\psi_0
 \qquad(j\ge1),
```
带横线者同理。故整个候选表六步后复位。$`\rho,\bar\rho`$ 的 $`X`$ 次数最多为 4，而两者之差至多一次。

**验证从 (5) 到 (6)。** 第一项已由 §3 消掉。第二项只要证明 $`\mathcal V_L U_k`$ 在 $`k\le3`$ 的坐标作用为零即可，因为 $`\mathcal V_LH`$ 是代换的一次变化。$`V`$ 上它为零，因为 $`\widehat g`$ 只含 $`s^3`$ 的幂，且两端都消去 $`V`$。在 $`W,Y`$ 上，去掉各自的 $`V^{w+1},Y V^w`$，需要检查以下两式的 $`s,s^2,s^3`$ 系数：
```math
 \begin{aligned}
 &\widehat g^{w+1}\psi_j(X,HU)-\widehat g\bar\psi_j(X,U),\\
 &\widehat m\big(\widehat g^w\rho_j(X,HU)-\bar\rho_j(X,U)\big)
      -(\partial_X\widehat m)\bar\psi_j(X,U).
 \end{aligned} \qquad (7)
```
这两式就是 $`HP_L-Q_LH`$。由于 $`s=V/(x+p)`$，消去这三次正幂后 $`x^{-1},x^{-2},x^{-3}`$ 也都消失。计算时有以下严格截断：

* $`\widehat g`$ 可换为 $`g_0=1-Us^3`$，$`HU`$ 可换为 $`1-(1-U)g_0^2`$，因为误差从 $`s^9`$ 开始，乘至多 $`X^4`$ 后仍晚于 $`s^3`$。同理 $`\widehat g^{w+1}`$ 可换为 1，$`\widehat g^w`$ 可换为 $`g_0^2`$，因 $`w=3d+2`$。
* 第二行括号中两端的 $`X^4`$ 项抵消，故 $`\widehat m`$ 的 $`O(s^7)`$ 误差最多乘到 $`X^3`$，不影响结果。$`\partial_X\widehat m`$ 与 $`s^2`$ 之差更是 $`O(s^8)`$。

这样只剩六行有限 Laurent 多项式。将 (6) 的候选依次代入 (7)，每行两式的 $`s^1,s^2,s^3`$ 系数都是零多项式，见脚本 cycle 中按 $`(X,U)`$ 指数对的运算。脚本还核对非正幂也消失，以及**第六次更新后的四个完整多项式**等于最初四个。故第二项的坐标作用全为零。最后一项只剩向量场交换子。代入 $`P_E`$，用 $`w\equiv2\bmod3`$ 及 $`\partial_X Z=1+X`$，恰得 (6)。归纳闭合。

## 5. 在初始点读回

在 $`x=0,p=V=Y=1`$ 处 $`X=1,\ U=u`$，有
```math
 \psi_j(1,u)=(-1)^j u(1-u),\qquad
 \rho_j(1,u)=-j(-1)^j u(1-u).
```
因为 $`-1/2=1`$ 在特征 3 成立，(4) 正好给出 (2)。这就完成了三列的证明。第一临界列读的是 $`p`$ 的变化；若把 $`Q_L`$ 的奇数步少写一个 $`U^2`$，两端的消去会失效。

~~~text
python -B verify_ring_tooth_window.py
python -B -O verify_ring_tooth_window.py
~~~

除去有限表证书，脚本还按时间顺序直接累加权 8、11、14、17 的全部有贡献字，含正则化词，使用未截成 $`1-Us^3`$ 的二项系数；最后与原有理符号积分和间隙源在权 8、11 的整个 $`u`$ 多项式交叉核对。这些额外样本不承担无限外推。
