# 第二支也达到三分之一纪录下界

[参数与窗口](ring-tooth-window.md) · [特征三的流](ring-tooth-flow.md) · [有限复算](verify_ring_tooth_last.py)

设 $`q=3^k,\ m`$ 为正奇数，$`4m\lt q`$，置 $`d=m(9q-1)`$。在原始第二支中，$`3d+2`$ 到 $`3(9m+1)q`$ 之间至少一个系数必须达到深度 $`d`$。因此
```math
 \liminf_{N\to\infty} M_b(N)/N\ge1/3 .
```
更具体地，对 $`N\ge1200`$，选满足 $`27q^2\ge4N`$ 的最小的 3 的正整数次幂，再选满足 $`3(9m+1)q\le N`$ 的最大正奇数 $`m`$。因为 $`q\lt2\sqrt{N/3}`$，有 $`30q\le N`$，所以存在这样的 $`m`$。又有
```math
 m< N/(27q)\le q/4,\qquad
 d=m(9q-1)>N/3-19q-m>N/3-23\sqrt N .
```
第二式用到 $`m+2`$ 已不再可取。故 $`M_b(N)\gt N/3-23\sqrt N`$。常数未优化；[前一条更密的周期表](ring-tooth-flow.md)在不少有限尺度可以给出更好界。这里与两份前稿一样先证动机结论，数值传递需[外部 Hoffman 输入](ring-edge-motivic.md)。

## 1. 加一个源

沿用窗口稿记号 $`j=d-2,\ w=3d+2,\ L=L_j`$，$`s=1/X`$。添 $`R=Y^{-2}`$ 及累加坐标 $`Z`$，代换
```math
 HR=RM,\quad HZ=Z+RN,\qquad M=(1-s)^{-2},\quad N=s^2 M .
```
这就是[参数稿](ring-tooth-residue.md)第二支的间隙源。设 $`P_L Z=R V^w f(X,U),\ (P_L-Q_L)Z=RV^w D_j(X,U)`$。在初值 $`X=1,U=u`$，参数稿的 $`2(Q+F)`$ 就是 $`f(1,u)-\rho_j(1,u)`$，因 $`P_L R/R=P_LY/Y`$。只要该差在 $`u=1`$ 消失阶不超过 $`h`$，即保证下标不超过 $`w+2h`$。

关键是 $`D_j`$ 对 $`U`$ 至多二次，常数项为 $`t^d`$，其中 $`t=-(1+X)^2`$。要在迭代中使用这一事实，不能只写 $`\widehat M=M+O(s^7),\ \widehat N=cN+O(s^8)`$ 就声称尾项封闭：乘上 $`X`$ 和 $`X^2`$ 会分别损失一阶和两阶。以下保留两尾之间的精确关系。

**封闭族。** 记 $`T=V^3,\ n=1+X,\ z=X-X^2,\ m_0=1+z,\ L_*=2X-1`$。注意 $`L_*n=1+m_0`$，$`L_*N=M-1`$。在迭代中把 $`R`$ 视为独立坐标，用以 $`p,V`$ 为底、对 $`R,Z`$ 至多一次的模。沿[窗口稿 §3](ring-tooth-window.md)保留 $`\widehat g`$ 及其条件，记 $`J=\widehat g^3`$。取任意 $`\widehat M=M+O(s^7)`$，设 $`c=c(T)`$ 为多项式，具体取
```math
 HR=R\widehat M,\qquad HZ=Z+R\widehat N,\qquad
 \widehat N=\frac{\widehat M\,Hc-c}{L_*},\qquad Hc=c(TJ).
```
初态 $`c=1,\widehat M=M`$ 正好还原原步。由于 $`J=1+O(s^9)`$ 且 $`1/L_*=O(s)`$，有 $`\widehat N=cN+O(s^8)`$。对于这族中的**每一个**代换，若要计算 $`P_LR,Q_LR`$，可另引入辅助 $`Y`$，令 $`HY=Y\widehat M^{-1/2}`$。该平方根取常数项 1，属于窗口稿的允许尾项族。代入 $`R=Y^{-2}`$ 后两种代换逐步一致；$`P_L,Q_L`$ 是导子且 $`-2=1`$，所以 $`P_LR=RV^w\rho_j`$，另一端同理。不要求未修正的 $`P_E`$ 在整个 $`Y`$ 多项式环满足导子规则。

由前三个代换系数，未修正的 $`P_E=Q_E`$ 在 $`R,Z`$ 上分别为 $`TRm_0,TRcn`$。它在以上一次模中可用乘法法则，因为 $`U_1`$ 消去底函数。记 $`\delta H=\mathcal V_EH=HP_E-P_EH`$。底坐标的变化已由窗口稿给出，且 $`P_E`$ 消去 $`T,X`$。因此
```math
 \begin{aligned}
 \delta\widehat M&=T(J-1)m_0\widehat M-P_E\widehat M,\\
 \delta\widehat N&=T\big(J\widehat M (Hc)n-cn-m_0\widehat N\big)
                         -P_E\widehat N .
 \end{aligned}
```
第一行仍是 $`O(s^7)`$，因为 $`P_E M=0`$。现在令 $`\delta c=Tc`$。在对偶数环上，代换的变化不改变 $`H T=(HV)^3`$，因此 $`Hc`$ 的总变化是 $`TJ Hc`$，而 $`P_E(Hc)=0`$。把第二行乘 $`L_*`$，用 $`L_*n=1+m_0`$ 和 $`L_*\widehat N=\widehat M Hc-c`$，正好得到
```math
 L_*\delta\widehat N=(\delta\widehat M)Hc+\widehat M\,TJ Hc-Tc .
```
这就证明两尾的关系在变化下保持，避免了靠次数不足的截断来推断封闭。

归纳时在带帽族上取 $`(P_L-Q_L)Z=RV^w cD_j`$，因 $`P_L,Q_L`$ 均消去 $`T`$。权八种子各块至多 6，直接算得 $`D_0=(1+X)^4`$（不含 $`U`$，见脚本）。将窗口稿 (5) 两端相减，$`\mathcal V_LP_E`$ 项消失，时间增量贡献 $`D_j`$。普通交换子按坐标求导，得到
```math
 D_{j+1}=(t+\mathcal T)D_j-(\psi_j-\bar\psi_j)-n(\rho_j-\bar\rho_j),
 \quad \mathcal T=U-U(1-U)\partial_U .
```
$`\mathcal T`$ 保持二次以内且无常数项，窗口稿的四个多项式都在 $`U,U^2`$ 的张成内。由此即得结论。

## 2. 只取一个余数类

现在回到无帽子的实际代换，$`c=1`$。设 $`v=U^{-1}-1,\ B=(1-s)^{-3/2}`$。则 $`Hv=v B^2`$，$`g^2=(HU/U)B^2`$。由于 $`L`$ 非平凡，$`\mathcal V_L U_1=0`$；式中 $`f`$ 是 $`X,U`$ 的多项式，这来自有限次代换、齐次性和平移。在 $`Z`$ 上应用 $`HP_L-Q_LH=O(s^2)`$，除去 $`RV^w`$，得
```math
 M g^w f(X,HU)-f(X,U)+D_j-N\bar\rho_j-N'\bar\psi_j=O(s^2)
```
其中撇号是对 $`X`$ 求导。乘 $`U^{w/2}`$ 再取 $`v^h,\ h=3l+2`$。因 $`U^{w/2}=(1+v)^2(1+v^3)^{-d/2-1}`$，凡是乘 $`U,U^2`$ 的项全被筛掉。令 $`f_h=[v^h]U^{w/2}f`$，则
```math
 (MB^{w+2h}-1)f_h=-\binom{-d/2-1}{l}t^d+O(s^2).
```
左侧第一因子从一次开始，$`f_h`$ 是 $`X`$ 的多项式，故它等于大分式的非正幂部分。初值处取系数和即
```math
 f_h(1)=-\binom{-d/2-1}{l}[s^0]\frac{t^d}{(1-s)((1-s)^{-11-9d/2-9l}-1)}.
```
这里 $`\rho_j`$ 也被筛掉。因为 $`u=1/(1+e^2)`$，在初值处 $`v=e^2`$。乘以 $`U^{w/2}`$ 是乘单位级数。因此这一系数非零，就推出原读数的消失阶至多为 $`h`$。

## 3. 只剩两项

取 $`l=(q+m-2)/2`$。因 $`-d/2-1=l-(9m+1)q/2,\ 0\le l\lt q`$，上式二项式模三为 1。指数绝对值为 $`2+9q(9m+1)/2`$。记 $`y=s^q,\ \delta=(1-y^9)^{-(9m+1)/2}-1=-y^9+O(y^{27})`$。分母有 $`1+\delta-(1-s)^2=\delta-s-s^2`$，因此 $`f_h(1)`$ 等于下式的常数项：
```math
 y^{-18m}(1+y)^{18m}\sum_{i\ge0}\delta^i
 s^{2m-1-i}\frac{1-s}{(1+s)^{2m+1+i}}.
```
$`i\gt2m`$ 时最低次为 $`(9q-1)(i-2m)-1\gt0`$。$`i\lt2m-1`$ 时把末分母补到 $`(1+s)^q=1+y`$，分子最低次为正、最高次 $`q-2i-1\lt q`$，没有 $`q`$ 的倍数次。$`i=2m-1`$ 时同样补齐，分子只留常数 1，贡献 $`-[y^9](1+y)^{18m-1}=-(2m-1)`$，这里用 $`(1+y)^{18m-1}=(1+y^9)^{2m-1}(1+y)^8`$。$`i=2m`$ 时只取 $`[s^1](1-s)/(1+s)^{4m+1}=-(4m+2)`$。合计 $`-6m-1=2`$ 模三，永不为零。最后 $`w+2h=3(9m+1)q`$。

## 4. 有限复核

[精确核验](verify_ring_tooth_last.py)重建权 8 两端的多项式，并对 $`(q,m)=(9,1),(27,1),(27,3),(27,5)`$ 直接计算 Laurent 商，目标深度为 80、242、726、1210，四次余数均为 2。脚本不以最后两项的化简作输入。无穷结论来自尾项约束、余数类筛选与 §3 的消项，而不是四个例子的外推。

~~~text
python -B verify_ring_tooth_last.py
python -B -O verify_ring_tooth_last.py
~~~
