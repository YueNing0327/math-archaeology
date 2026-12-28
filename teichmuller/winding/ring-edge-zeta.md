# 欧拉常数之后：下一项是平方倒数和，再下一项是立方倒数和

[上一轮欧拉定标](ring-edge-euler.md) · [任意固定阶的生成规则](ring-edge-generator.md) · [精确复算](verify_ring_edge_zeta.py) · [回到过零权重](ring-edge-high.md)

取[加权刻度族](ring-edge-family.md)的无限前沿，先固定编号的读法，再让相邻额外排斥权重 $`\eta\to\infty`$。沿用[双尺度稿](ring-edge-double.md)的坐标
```math
 x_i=U_i(\eta)/\eta^{2/3},\qquad A=-x_1,\qquad
 a=A^{3/2},\quad e=1/a,\quad c=2-1/\eta .
```
这里 $`e`$ 是小参数，不表示自然对数的底。由[欧拉稿](ring-edge-euler.md)知 $`\tfrac23a=\log(\eta/\pi)+\gamma_{\mathrm{E}}+O(1/\log\eta)`$。下文给出前三个修正：
```math
 \boxed{\begin{aligned}
 \frac23a={}&\log(\eta/\pi)+\gamma_{\mathrm{E}}
 +\frac{\pi^2-10}{24}e-\frac{\zeta(3)}{24}e^2\\
 &+\left[\frac{35}{32}\zeta(2)-\frac{13}{128}\zeta(4)
                 -\frac{1105}{576}\right]e^3+O(e^4).
 \end{aligned}} \qquad (1)
```
这是用真实首点距离写的**隐式**展开。三项系数约为 $`-0.00543315,-0.05008570,-0.22917960`$。如果只希望输入权重，令 $`\lambda=\log(\eta/\pi)+\gamma_{\mathrm{E}}`$，则显式前两项是
```math
 \frac23a=\lambda+\frac{\pi^2-10}{36\lambda}
                -\frac{\zeta(3)}{54\lambda^2}+O(\lambda^{-3}). \qquad (2)
```
首项很小，不是因为每一部分都很小，而是几乎相等的 $`\pi^2/24`$ 和 $`10/24`$ 相减。$`\zeta(3)=\sum_{j\ge1}j^{-3}`$ 是 [Apéry 常数](https://mathworld.wolfram.com/AperysConstant.html)。它来自**间距**的误差，连续 Airy 密度的对数中反而没有这一阶。

## 1. 先把原来的无限相互作用化成稀疏递推

令 $`m=\lfloor\eta^{1/10}\rfloor`$，$`s_j=-x_j`$，$`d_j=x_{j+1}-x_j`$，$`b_j=1/d_j`$，$`b_0=0`$。记 $`H,F_c,\rho_c,M_c`$ 如双尺度稿，$`g_c(x)=\Re F_c(x)`$。下文的场是 $`H(z)`$，调和数另记 $`\mathcal H_j=\sum_{l=1}^j1/l`$。令
```math
 \tau(x)=\frac{M_c(x)}{\rho_c(x)},\qquad
 P_j=b_j\tau(x_j),\qquad I_j=\log\frac{M_c(x_{j+1})}{M_c(x_j)}
                     =\int_{x_j}^{x_{j+1}}\frac{dx}{\tau(x)} .
```
这样 $`\tau`$ 就是连续累计量长到原来若干倍所需距离的局部尺度。有 $`\tau'=1-(2/c)g_c\tau`$，见[欧拉稿 (5)](ring-edge-euler.md)。

以下估计对 $`1\le j\le m+1`$ 一致。首先 $`s_j\asymp A`$：在 $`-A/2`$ 左边，由[双尺度稿 (3)、(6)、(7)](ring-edge-double.md)已有 $`\eta^{1-2^{-3/2}+o(1)}`$ 个点。于是欧拉稿 (10) 给 $`b_j\asymp j\sqrt A`$，及 $`A-s_j\lesssim\log(2j)/\sqrt A`$。取高度 $`y=\eta^{-1/2}\le1/b_j`$，利用相邻间距递减，所有其他点到 $`x_j`$ 的距离都至少 $`1/b_j`$。按欧拉稿 (8) 逐项有
```math
 |b_j-b_{j-1}-\Re H(x_j+\mathrm i y)|
 \le y b_j[-\Im H(x_j+\mathrm i y)] .
```
因 $`|H-F_c|\lesssim1/(\eta y)`$，且这里 $`|F_c|\lesssim\sqrt A,\ |F_c'|\lesssim1/\sqrt A`$，得到
```math
 \boxed{\displaystyle b_j-b_{j-1}=g_c(x_j)+O(\eta^{-3/10}).} \qquad (3)
```
这和单纯在距离 $`d_j`$ 的高度读数不同。低得多的高度使累计误差小于任何固定的对数负幂。

在靠里的 $`x_{m+1}`$，普通计数误差 $`O(\log\eta)`$ 只产生 $`O(\log\eta/m)`$ 的相对误差。故
```math
 -\log(\eta M_c(x_1))=\gamma_{\mathrm{E}}
       +\sum_{j=1}^{m}(I_j-1/j)+O(\log\eta/m). \qquad (4)
```
这是直接用 $`\mathcal H_m-\log(m+1)=\gamma_{\mathrm{E}}+O(1/m)`$ 和望远镜相加。到这里为止没有把第一点当作连续分布的某个固定分位数。

## 2. 一个有用的居中量

写 $`t_j=\tau(x_j)`$，$`u_j=\tau'(x_j)`$，$`v_j=t_j\tau''(x_j)`$，$`w_j=t_j^2\tau'''(x_j)`$，以及 $`u=u_1,v=v_1,w=w_1`$。由旋转关系和实轴朗斯基公式，取 $`s=-x\gt0,\ r=s/c^{2/3},\ f=\mathrm{Ai}(r),g=\mathrm{Bi}(r)`$，则
```math
 \tau(-s)=\pi c^{2/3}(f^2+g^2)\arctan(f/g)
         =\pi c^{2/3}f g\,[1+O((f/g)^2)].
```
在本区间 $`f/g`$ 是 $`\eta`$ 的负幂量级或更小。由 [NIST 的 Ai 展开](https://dlmf.nist.gov/9.7#E5)和 [Bi 展开](https://dlmf.nist.gov/9.7#E7)，可用 $`c=2`$ 替换真参数直到任意固定代数阶，得到
```math
 \tau(-s)=s^{-1/2}\left(1+\tfrac58s^{-3}+O(s^{-6})\right).
```
展开可逐项求任意固定阶导数：在正半轴附近取足够窄的扇区，$`f/g`$ 一致指数小，乘积展开的余项用柯西估计即可。下文从而有 $`\tau^{(r)}\tau^{r-1}=O_r(e^r)`$（$`r\ge1`$），以及
```math
 u=\tfrac12e+\tfrac{35}{16}e^3+O(e^5),\quad
 v=\tfrac34e^2+O(e^4),\quad w=\tfrac{15}8e^3+O(e^5). \qquad (5)
```

设 $`W_j=P_j+u_j/2`$。由 (3) 及 $`\tau'`$ 的公式，$`P_1=1-u+O(\eta^{-3/10})`$，并有
```math
 P_{j+1}-P_j
 =1+\frac1{d_j}\int_{x_j}^{x_{j+1}}\tau'(x)\,dx-u_{j+1}
       +O(\eta^{-3/10}).
```
加回半个导数差，恰好变成区间平均减去端点平均。用 $`d_j=t_j/P_j`$ 与 $`P_j\asymp j`$ 展开，
```math
 W_{j+1}-W_j=1-\frac{w_j}{12P_j^2}
                   +O(e^4/j^3+\eta^{-3/10}). \qquad (6)
```
一阶、二阶的增量都消失了。先相加得 $`P_j=j+O(e)`$。再用 $`w_j-w=O(e^4\log(2j))`$（由导数界沿每段累加），得到
```math
 W_j=j-u/2-\frac{w}{12}\mathcal H_{j-1}^{(2)}+O(e^4),
 \qquad \mathcal H_j^{(2)}=\sum_{l=1}^j l^{-2}. \qquad (7)
```
这里 $`m\eta^{-3/10}=O(\eta^{-1/5})`$，可吸收。公式不要求 $`j`$ 固定。

沿同一条链还可读回原始位移。设 $`y_j=\sqrt A(A+x_j)`$，则 $`y_1=0`$，$`y_{j+1}-y_j=\sqrt A\,t_j/P_j`$。由 $`y_j\lesssim\log(2j)`$，$`\sqrt A\,t_j=1+O(e\log(2j))`$，逐段相加有
```math
 y_j=\mathcal H_{j-1}+O(e\log^2(2j)),\qquad
 \frac{b_j}{j\sqrt A}=1-\frac e2\mathcal H_j+O(e^2\log^2(2j)). \qquad (8)
```
第二式用 $`P_j=j-e/2+O(e^2\log(2j))`$ 和 $`\sqrt A\,t_j=1+e y_j/2+O(e^2\log^2(2j))`$。这些展开在 $`e\log j`$ 不趋零时仍是有界误差不等式，因为 $`1-e y_j=s_j/A`$ 一致远离零。

## 3. 每一道间隙各自贡献多少？

对 $`I_j`$ 在左端展开到四次：
```math
 I_j=\frac1{P_j}-\frac{u_j}{2P_j^2}
  +\frac{2u_j^2-v_j}{6P_j^3}
  +\frac{-u_j^3+u_jv_j-w_j/6}{4P_j^4}+O(e^4/j^5).
```
改用居中量后变成
```math
 I_j=\frac1{W_j}+\frac{u_j^2-2v_j}{12W_j^3}
                    -\frac{w_j}{24W_j^4}+O(e^4/j^5).
```
若把 $`u,v,w`$ 看作随 $`x`$ 变化的函数，则 $`(u^2-2v)'=-2w/\tau`$。逐段积分，先用 $`I_l=1/l+O(e/l^2)`$（由上式及 (7)），再用 $`w(x)-w=O(e^4\log(2j))`$，得
```math
 u_j^2-2v_j=u^2-2v-2w\mathcal H_{j-1}+O(e^4\log^2(2j)).
```
代入 (5)、(7)，展开 $`1/W_j`$，得
```math
 \boxed{\begin{aligned}
 I_j-\frac1j
 &=\frac{e}{4j^2}-\frac{e^2}{24j^3}
 +e^3\left[\frac{35}{32j^2}-\frac9{64j^4}
   +\frac5{32}\frac{\mathcal H_{j-1}^{(2)}}{j^2}
   -\frac5{16}\frac{\mathcal H_{j-1}}{j^3}\right]
 +O(e^4/j^2).
 \end{aligned}} \qquad (9)
```
例如 $`e^2`$ 项来自 $`u^2/3-v/6`$，其系数是 $`1/12-1/8`$。误差可求和，因为 (7) 的 $`O(e^4)`$ 乘 $`j^{-2}`$，而 $`O(e^4\log^2(2j))`$ 乘 $`j^{-3}`$。

这也是一条关于整段稀疏位置的公式：在 (4) 中从 $`j=i`$ 开始相加，把左端换为 $`-\log(\eta M_c(x_i))`$，并把右边的 $`\gamma_{\mathrm{E}}`$ 换成 $`\gamma_{\mathrm{E}}-\mathcal H_{i-1}`$ 即可。若希望端点对齐误差也小于 $`O(e^4/i)`$，取 $`i\le\eta^{1/20}`$ 即够。此时 (9) 中的显式部分可以直接加到无穷。

## 4. 从离散误差到首点常数

写 $`\zeta(p,q)=\sum_{j\gt l\ge1}j^{-p}l^{-q}`$，较大编号在前。最后两个和分别是 $`\zeta(2,2)`$、$`\zeta(3,1)`$。这里无需假设一般的多重和化简规律。先将 $`\zeta(2)^2`$ 拆成两半加对角线，再对
```math
 \frac1{m^2n^2}
 =\frac{m^{-2}+n^{-2}}{(m+n)^2}
  +\frac{2(m^{-1}+n^{-1})}{(m+n)^3}
```
求双重和，得到 $`\zeta(2)^2=2\zeta(2,2)+\zeta(4)=2\zeta(2,2)+4\zeta(3,1)`$。用[标准偶数值](https://dlmf.nist.gov/25.6#i)，故 $`\zeta(2,2)=3\zeta(4)/4,\ \zeta(3,1)=\zeta(4)/4`$。

于是 (4)、(9) 给出
```math
 \begin{aligned}
 -\log(\eta M_c(-A))={}&\gamma_{\mathrm{E}}+\tfrac14\zeta(2)e-\tfrac1{24}\zeta(3)e^2\\
 &+\left[\tfrac{35}{32}\zeta(2)-\tfrac{13}{128}\zeta(4)\right]e^3+O(e^4).
 \end{aligned} \qquad (10)
```
现在才把累计量换回坐标。用[双尺度稿 (3)](ring-edge-double.md)的反正切公式，$`f/g`$ 指数小。提出指数后的 Airy 两个级数前三个系数的绝对值为
```math
 p_1=5/48,\qquad p_2=385/4608,\qquad p_3=85085/663552,
```
变量是 $`ce`$，一个级数逐项交替，另一个为正。因此取对数再相减，偶次幂消失，三阶系数是 $`-16(p_3-p_1p_2+p_1^3/3)=-1105/576`$。即
```math
 \log M_c(-A)=-\log\pi-\tfrac23a-\tfrac5{12}e-\tfrac{1105}{576}e^3+O(e^4).
```
与 (10) 对照便是 (1)。

[有理复核](verify_ring_edge_zeta.py)用有限形式级数独立对照直接递推和居中公式。一般误差界来自本稿，不由有限项猜出。更高阶可由[生成器证明](ring-edge-generator.md)及[脚本](generate_ring_edge_zeta.py)逐阶计算。这里和下文只主张每个固定截断阶的渐近展开，不主张无穷级数收敛。
