# 回到有限表：两阶移位和取整线的首个修正

[原问题与归一化](Guide.md) · [临界附近的真实解析势](Analytic.md)

沿用连续归一化，不加同熵条件。由[第四辑](../../04/threshold/README.md)，$`d_*(R)-1`$ 是在 $`[0,R]`$ 上满足

```math
     8\operatorname{clip}(x-y,-1,1)\le x+y+1+p(x)-p(y),\qquad p(0)=0
```

的最低多项式次数。第四辑上下界的误差都还随 $`R`$ 增长；[第七辑反查](../../07/kappa/Inverse.md)给出更一般标准的首项一致收敛。这里直接对 $`1/8`$ 的精确封顶作双向比较，不假定有限区间有解析延拓公式。

## 1. 取整窗

令 $`b=7/2,\ m=25/2,\ B(u)=u-b`$。以下常数只用半轴临界数据：

```math
 \begin{aligned}
 F&=p_\kappa-m,\quad BF'-F=WJ,\quad W(u)=\kappa u^7+w_6u^6+\cdots,\\
 g(z^2)&=F(z^2)/B(z^2)=-\cos\Phi(z),\qquad
       \Phi(z)=2\kappa z+c_1/z+O(z^{-3}),\\
 P_7(u)&=u(u-1)^2(u-2)^2(u-3)^2 .
 \end{aligned}
```

$`J`$ 为 [Terminal](Terminal.md) 的首项归一核。记 $`y_*\in(0,1)`$ 为[唯一额外折线取等位置](Location.md)，

```math
 \ell(H)=\frac{H(y_*+1)-H(y_*)}{y_*(y_*-1)^2(y_*-2)^2},\qquad
 \beta=2\ell(JP_7)>0 .
```

定义

```math
 \begin{split}
  H(u)&=J(u)P_7(u)
          \left(\frac{\kappa u+w_6-c_1}{3}+4\kappa\right),\\
  \gamma&=\frac{\kappa b}{6}+\frac{\ell(H)}{\beta},\qquad
  X_R=\kappa\sqrt R-\frac{\gamma}{\sqrt R}.
 \end{split}                                                         \tag{1}
```

**定理。** 存在常数 $`C`$，对充分大的实数 $`R`$ 有

```math
    2+\left\lceil X_R-C/R\right\rceil
        \ \le\ d_*(R)\ \le\
    2+\left\lceil X_R+C/R\right\rceil .                               \tag{2}
```

因此，除取整线距整数 $`O(1/R)`$ 的窗口外，答案恰为 $`2+\lceil X_R\rceil`$。这里的 2 一次来自幂次与势次数的转换，一次来自将归一化尾带乘回线性因子 $`B`$。不能把括号内的小误差直接移到取整符号外。

## 2. 固定尾带交点的角坐标

目标次数为 $`N=n+1`$，令

```math
 \rho=\frac{\sqrt b}{\arcsin\sqrt{b/R}},\quad
 \lambda=\rho^{-2},\qquad a=n/\rho,\qquad
 u=\theta(w)=R\sin^2(w/\rho),\quad 0\le w\le\pi\rho/2 .
```

只需处理 $`|n-\kappa\rho|\le2`$。注意 $`\theta(\sqrt b)=b`$，且在固定复紧集，写 $`v=w^2`$，则

```math
     \theta(w)=v-\lambda v B(v)/3+O(\lambda^2),\qquad
     \rho=\sqrt R-b/(6\sqrt R)+O(R^{-3/2}).                          \tag{3}
```

对 $`r`$ 在 0 附近，取 [Analytic (6)](Analytic.md) 的势
$`p_{a,r}=m+(1-r)F_{a,r}`$，使七数据精确，$`F_{a,r}`$ 的尾带为 $`|F_{a,r}|\le B`$。以下构造中 $`F,g,\Phi,W,J,c_1,w_6`$ 暂用 **$`(a,r)`$ 处**的同名对象，其中 $`g=F/B,\ BF'-F=WJ`$；谱型仍是偏移 5、首下交替。最后代回临界常数。

所需无穷端展开对邻近参数一致。理由是 [Analytic §2](Analytic.md) 已给出每张 $`F`$ 的尾带最大化证书，故 [Intrinsic §3](Intrinsic.md) 给出七次 $`W`$、十三次尾多项式 $`R_0=(B^2-F^2)/J^2`$ 和奇 Laurent 相位。用原点取值 1 的移动积代替 $`J`$ 时，两商的系数由原点 Taylor 系数读出，随参数解析；首项在基点非零，归一化也解析。因此在统一的大圆外对 $`W^2/(B^2R_0)`$ 开方积分即可得到一致相位展开。特别地，写 $`\omega=-1,\ K=2a`$，

```math
 G(w):=g(w^2)=\omega\cos(Kw)+b_1\frac{\sin(Kw)}w+
           b_2\frac{\cos(Kw)}{w^2}+O(e^{K|\operatorname{Im}w|}|w|^{-3}),
 \quad b_1=-\omega c_1,\quad b_2=-\omega c_1^2/2 .                    \tag{4}
```

## 3. 周期化及唯一需要的补偿项

对具有 (4) 形式的偶亚纯函数 $`f`$（首项系数记 $`f_0`$，有限极点只容许 $`\pm\sqrt b`$ 两个单极），定义

```math
  \mathscr P f(w)= f_0\cos(Kw)+
     \sum_{j\in\mathbb Z}^{\rm sym}
             \big[f(w+j\pi\rho)-f_0\cos(Kw)\big].
```

$`K\pi\rho=2n\pi`$，故主波只留一份。一次分母项按余切部分分式对称求和，其余绝对收敛。周期为 $`\pi\rho`$。若

```math
    D=\rho^{-1}\cot(w/\rho)-1/w,\qquad
    E=\rho^{-2}\csc^2(w/\rho)-1/w^2,
```

则在实主段及任意固定复紧集上（差式中的公共极点消去后）

```math
         \mathscr P G=G+b_1 D\sin(Kw)+b_2 E\cos(Kw)+O(\rho^{-3}).
                                                                         \tag{5}
```

这是把所有 $`j\ne0`$ 项用 (4) 展开，三次尾之和即为余项。对一般 $`f`$ 同样成立，换成它自己的展开系数。

令 $`\eta=-c_1/(3a)`$，取唯一的次数至多 6 的多项式 $`Q`$ 使

```math
      H_{a,r}=J[(u/3+\eta)W+Q]
```

七数据全零。因 $`J`$ 局部无零，比较最高两项就得到 (1) 中 $`H`$ 的同一公式（$`\kappa`$ 换为 $`a`$）。置

```math
  X(w)=\frac{J(v)(\eta W(v)+Q(v))}{B(v)},\qquad
  Y(w)= -\frac{b_1}3 w\sin(Kw)+\frac{b_2}3\cos(Kw),\qquad Z=X-Y .
```

在无穷端，$`X=\omega q(w)\sin\Phi(w)`$，其中

```math
     q(w)=-\frac{B(v)\Phi'(w)}{2w}
             \left(\eta+\frac{Q(v)}{W(v)}\right)
            =c_1 w/3+O(w^{-1}).
```

所以 $`Z`$ 的线性增长项正好抵消，首项为 $`\omega c_1^2\cos(Kw)/2`$，余下依次是 $`\sin(Kw)/w,\ \cos(Kw)/w^2`$ 乘常数及三次余项；可用同一个周期化算子。

取

```math
   \overline P(\theta(w))=m+(1-r) B(\theta(w))
                       [\mathscr P G(w)+\lambda\mathscr P Z(w)] .    \tag{6}
```

右边是偶周期整函数：$`B(\theta)`$ 消去全部平移后的单极。它在竖向的增长至多 $`O_R(e^{(K+2/\rho)|\operatorname{Im}w|})`$，因为余切项在远离实轴处有界，其余二次以上的平移分母绝对和有界。将 Fourier 积分上下平移即知只保留至多 $`n+1`$ 次谐波；偶性使其成为 $`\cos(2w/\rho)=1-2u/R`$ 的多项式。因此 (6) 是真正的次数 $`\le N`$ 多项式。

## 4. 同一个多项式的局部值与尾部相位

### 4.1 局部修正

固定复紧集上 $`D=-\lambda w/3+O(\lambda^2)`$、$`E=\lambda/3+O(\lambda^2)`$。所以 (6) 中的方括号为 $`G+\lambda X+O(\rho^{-3})`$。按 (3) 换回 $`u`$，有

```math
     \overline P(u)=p_{a,r}(u)+(1-r)\lambda H_{a,r}(u)+O(\rho^{-3}).
                                                                         \tag{7}
```

其中由 $`v=u+\lambda uB(u)/3+O(\lambda^2)`$ 引入的一阶项正是 $`uB(u)^2g'(u)/3=uW(u)J(u)/3`$。可先在避开 $`b`$ 的固定大圆上展开，再由整性传回内部，故包括 $`b`$ 和各固定阶导数也一致成立。

由于 $`H_{a,r}`$ 的七数据为零，校正到真实七数据只需 $`O(\rho^{-3})`$。具体地，取 $`l=\lfloor n/100\rfloor`$，以

```math
    S_R(u)=\left[
     \frac{\sin((2l+1)\arcsin\sqrt{u/R})}{(2l+1)\sqrt{u/R}}
           \right]^{16}
```

乘六次 Hermite 校正多项式。它是次数 $`16l`$ 的多项式，局部趋于 $`\operatorname{sinc}^{16}(\kappa\sqrt u/50)`$，因 $`0<\kappa<\pi`$，在四节点非零；在 $`[0,R]`$ 上 $`|S_R|\le C(1+u)^{-8}`$。校正多项式各系数为 $`O(\rho^{-3})`$，所以修正沿整个实段一致为 $`O(\rho^{-3})`$，且 $`16l+6\le N`$。记校正后的多项式为 $`P_r`$，仍有 (7)。

### 4.2 尾部的二次误差必须消掉

记 $`V=\mathscr P G+\lambda\mathscr P Z`$。在 $`4\le u\le R`$，主段对应 $`w\ge2`$，因为 $`\arcsin x/x`$ 递增且 $`u\ge4>b`$。写

```math
       D_0=D+\lambda w/3,\qquad E_0=E-\lambda/3 .
```

在 $`2\le w\le\pi\rho/2`$，有

```math
 \begin{aligned}
 V&=G+\lambda X+b_1D_0\sin(Kw)+b_2E_0\cos(Kw)+O(\rho^{-3}),\\
 |D|&\le C\lambda w,\qquad
 |D_0|\le C\lambda^2w^3,\qquad |E_0|\le C\lambda^2w^2 .
 \end{aligned}                                                       \tag{8}
```

第一式用 (5) 和 $`\mathscr P Z-Z=O(\rho^{-1})`$，后面各界由余切在 $`[0,\pi/2]`$ 去主部后的展开得到。取固定大数 $`w_0`$ 在临界势两枚远端接触的平方根之间，与二者保持正距离；附近参数仍如此。

在 $`[2,w_0]`$，$`|X|\le C\sqrt{1-G^2}`$。这由 $`B^2-F^2=R_0 J^2`$ 及 $`R_0`$ 在该段无零得到（4 严格，开尾接触全二次）。故 $`|G+\lambda X|\le1+C\lambda^2`$，而原接触处 $`X=0`$。于是 $`|V|\le1+O(\rho^{-3})`$，且在上述有限初段的每枚原接触上 $`V=\epsilon_i+O(\rho^{-3})`$。

在 $`w\ge w_0`$ 的主段有更强的相位表达：

```math
 \begin{split}
        V(w)&=\omega\cos(\Phi(w)+\Delta(w))+O(\rho^{-3}),\\
        \Delta&=c_1D_0-\lambda q(w)=c_1D+O(\lambda/w).
 \end{split}                                                        \tag{9}
```

核对如下。把 (8) 中两处 $`Kw`$ 换成 $`\Phi`$。正弦要保留 $`-c_1\cos\Phi/w`$ 一项，余弦只需首项，所丢误差为 $`O(|D_0|/w^2+|E_0|/w)=O(\rho^{-3})`$。一次正弦项合并为 $`-\omega\Delta\sin\Phi`$，二次余弦项则为

```math
   \omega c_1^2(D_0/w-E_0/2)\cos\Phi
     =-\tfrac12\omega c_1^2D^2\cos\Phi .
```

这里用的关键恒等式是 $`D^2+2D/w-E=-\lambda`$。又 $`\Delta^2=c_1^2D^2+O(\lambda^2)`$，$`|\Delta|=O(1/\rho)`$，故恰好组成 (9)。若只对一次正弦项用绝对值，达不到所需误差。

### 4.3 接触点数必须正好

在远段 $`\Phi+\Delta`$ 严格递增：$`\Phi'=2a+O(w^{-2})`$，$`\Delta'=O(\lambda)`$。右端点 $`w_e=\pi\rho/2`$ 上，$`D(w_e)=-1/w_e`$，抵消相位中的 $`c_1/w_e`$，故

```math
                   (\Phi+\Delta)(w_e)=n\pi+O(\rho^{-3}).
```

在 $`w_0`$ 左边保留整势原节点；右边按原编号解 $`\Phi+\Delta=(i+5)\pi`$ 至 $`(i+5)=n-1`$，最后一枚直接取 $`w_e`$。由 $`w_0`$ 与邻居的间隙及统一相位展开，接续处不多不少。首枚原开尾接触严格大于 4，故映到 $`u`$ 后全部仍在 $`(4,R]`$。这样共有

```math
                 n-5=N-6
```

枚不同点 $`u_1<\cdots<u_{N-6}=R`$。原初段从下开始交替；在远段 $`\omega=-1`$，故 $`\omega(-1)^{i+5}=(-1)^i`$。连同 (7) 的校正量，得到

```math
 \begin{aligned}
     \left|\frac{P_r(u)-m}{B(u)}\right|
          &\le1-r+C_0\rho^{-3}\qquad(4\le u\le R),\\
     (-1)^i\frac{P_r(u_i)-m}{B(u_i)}
          &\ge1-r-C_0\rho^{-3}.
 \end{aligned}                                                       \tag{10}
```

常数对 $`r`$ 在固定小邻域内一致。两行中的节点可以随 $`a,r,R`$ 移动；不需要给它们作数值近似。

## 5. 一内一外，夹住最低次数

取固定 $`K_0>C_0`$，在 (10) 分别用 $`r=\pm K_0\rho^{-3}`$，把所得多项式记成 $`P_+,P_-`$。前者在整个尾段入带，后者在自己的 $`N-6`$ 枚节点沿交替方向严格出带。两者都精确匹配七数据，且在固定紧集

```math
                P_\pm=p_{a,0}+\lambda H+O(\rho^{-3}),               \tag{11}
```

其中 $`H`$ 已恢复为 (1) 的临界函数。这里用 $`a-\kappa=O(1/\rho)`$ 和邻近谱系数的解析性。

**局部读数。** 令 $`T_y(p)=[p(y+1)-p(y)+2y-6]/[y(y-1)^2(y-2)^2]`$，用可去值。临界归一余量只有一处取零，位于正向折线 $`y_*\in(0,1)`$，且二次非退化。由 [Analytic §3](Analytic.md) 的横向严格性和紧集间隙，(11) 的两张势在局部图闭包上的最小归一余量都仍在这条折线的内部取到。由非退化性，在线性扰动下极小位置相对于 $`p_{a,0}`$ 移动 $`O(\lambda)`$，值的一阶变化只看函数本身。因此两张势的最小值都是

```math
                    M(a)+\lambda\ell(H)+O(\rho^{-3}),               \tag{12}
```

其中 $`M(a)=\min_{0\le y\le1}T_y(p_{a,0})`$，且 $`M(\kappa)=0,\ M'(\kappa)=\beta>0`$。用 $`\ell`$ 在临界位置而不是移动位置只引入 $`O(\lambda|a-\kappa|)`$ 误差。

**充分性。** 若 (12) 对 $`P_+`$ 非负，则 $`[0,4]^2`$ 局部可行。配合 (10) 的尾带，由第四辑的行拆分可知 $`P_+`$ 在 $`[0,R]`$ 全部可行。

**必要性。** 若另有任一次数至多 $`N`$ 的可行势 $`P`$，取 $`P(0)=0`$，其七数据也被强制固定。所以

```math
              Q=(P-P_-)/P_7,\qquad \deg Q\le N-7 .
```

在 $`P_-`$ 的 $`N-6`$ 枚节点上，$`Q(u_i)`$ 符号恰为 $`(-1)^{i+1}`$。按这些节点作 Lagrange 插值，每项在 $`[0,4]`$ 都是正常数乘 $`\prod_{j\ne i}(u_j-u)`$，故 $`Q`$ 严格正且递减。因此对 $`0<y<1`$，

```math
       T_y(P)-T_y(P_-)=y(y+1)Q(y+1)-(3-y)^2Q(y)<0 .
```

在 $`P_-`$ 的极小位置应用这一式，(12) 对 $`P_-`$ 必须严格正。这里不需要估计有限网格的对偶权大小，也没有对真实有限最优势的接触结构作任何假设。

**取整。** 由 $`M`$ 的局部解析逆，存在常数 $`C_1`$ 使得

```math
 \begin{array}{ll}
    n\ge \rho\kappa-\ell(H)/(\beta\rho)+C_1/\rho^2
          &\Longrightarrow N=n+1\text{ 次足够},\\
    n< \rho\kappa-\ell(H)/(\beta\rho)-C_1/\rho^2
          &\Longrightarrow N=n+1\text{ 次不够}.
 \end{array}
```

上述结论只需在 $`|n-\rho\kappa|\le2`$ 内使用：对上阈值取上整、对下阈值取上整再减一，然后用次数嵌套即可。由 (3)，中心等于 $`X_R+O(R^{-3/2})`$。最后 $`d_*=N_{\min}+1`$，得到 (2)。

这是一个独立的渐近夹逼。未借用有限区间上的精确解析拼接；在 (2) 两个上整不同的窄窗口内，单靠本篇不能再决定取哪一边。
