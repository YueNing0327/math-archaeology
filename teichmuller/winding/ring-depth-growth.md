# 多重 ζ 的深度没有统一上限：每一列最终都越过任意固定深度

[模素数的两个非零系数](ring-depth-prime.md) · [首点生成器](ring-edge-generator.md) · [临界权重的两列幂](ring-edge-powers.md) · [动机与实数的接口](ring-edge-motivic.md)

**结论。** 给定任意固定正整数 $`d`$，在以下四列中，**每一列所有充分高阶的系数**都超越于深度不超过 $`d`$ 的多重 ζ 生成的域：
```math
 C_r,\quad s_r,\quad a_k,\quad b_k.
```
这里允许深度不超过 $`d`$ 的生成元具有任意权重，允许分式，也允许在所得域上取代数扩张；$`b_k`$ 中不含外面的 Airy 常数 $`C_*`$。更强地，每一列都能选出一个在该域上代数独立的无穷子列。这比只证明某些系数超越于普通 ζ 的域更强，也不是说四列的全部高阶系数彼此独立。

先对生成器的**动机提升**证明，上述域取代数数为底。最后按[动机稿 §1](ring-edge-motivic.md)中所列的外部 Hoffman 基底结果转到实际数值；若不使用这一输入，以下不可约结论保留在动机层。所有形式运算都按阶进行，不假设无穷渐近级数收敛。

## 1. 如何防止固定输入把非零多项式变成零

固定 $`m\ge1`$，令 $`p=2m+5`$ 为素数，$`w=3m+5`$。沿用[模素数稿 (1)、(2)](ring-depth-prime.md)，
```math
 \mathcal D_m=(\mathrm{ad}_{\partial_3})^m\partial_5,
 \qquad D=\varepsilon\mathcal D_m,\qquad
 \lambda_w=[X_{w-1}]F_w\ne0,\quad \gamma_w=G_{w,w-2}\ne0 .
```
$`\varepsilon`$ 是动机权重零投影。$`D`$ 只读权重 $`w`$，有 $`D(PQ)=D(P)\varepsilon(Q)+\varepsilon(P)D(Q)`$。把它和 $`\varepsilon`$ 都逐系数作用在形式级数上。**本页先固定 $`m`$，再让展开阶趋于无穷**；隐含常数和充分大的门槛均可依赖 $`m`$。

取 $`z=e^2`$。用[齐次稿 (1)、(2)](ring-edge-jets.md)的记号
```math
 \begin{gathered}
 h_0=1,\qquad \frac{h_j}{h_{j-1}}=
 \frac{(6j-5)(6j-3)(6j-1)}{24j}\quad(j\ge1),\\
 S_r(z)=\sum_{j\ge0} h_j\frac{(3j+1/2)_r}{r!}z^j,\qquad
 X_r=S_0^{r-1}S_r\quad(r\ge1).
 \end{gathered}
```
$`(a)_r`$ 为升阶乘。齐次性证明与读数无关，故对本页 $`D`$ 仍给
```math
 \begin{aligned}
 \sum_{j\ge1}D(C_j)e^j&=e^{w-1}F_w(X),\\
 \sum_{j\ge u}D(P_{j,u})e^j
       &=e^{w-2}S_0^{u+2}G_{w,u}(X).
 \end{aligned} \qquad (1)
```
$`F_w`$ 对 $`X_r`$ 赋次数 $`r`$ 后齐次于 $`w-1`$，$`G_{w,u}`$ 齐次于 $`w-2-u`$，后者在 $`u\gt w-2`$ 时取零。虽然每个多项式只含有限项，但 $`X_r`$ 是已经固定的一组无穷级数，仍须排除代入时的抵消。

关键是：在这里，固定个数的因子相乘，增长幂次由**最大**的单个因子控制，而不是下标的和。因此可以把仅靠模素数证明非零的两个系数，放大到支配其余所有项。

## 2. 阶乘卷积的两个估计

对任意固定实数 $`r\ge0`$，记
```math
 \Omega_j^{(r)}=h_j(j+1)^r .
```
若没有混淆，以下写成 $`\Omega_j`$。先证
```math
 \sum_{i=1}^{n-1}\Omega_i\Omega_{n-i}
     =O_r(\Omega_n/n^2),\qquad
 \sum_{i=0}^n\Omega_i\Omega_{n-i}\le C_r\Omega_n. \qquad (2)
```
事实上 $`h_j/(j^2h_{j-1})=(6-5/j)(6-3/j)(6-1/j)/24`$ 递增，且上下有固定正界。因此 $`h_i h_{n-i}/h_n\le\binom ni^{-2}`$，只须将 $`h_j/(j!)^2`$ 的前 $`i`$ 个比值与最后 $`i`$ 个比较。对 $`1\le i\le n/2`$，有
```math
 \frac{\Omega_i\Omega_{n-i}}{\Omega_n}
 \le\frac{(i+1)^r}{\binom ni^2}
 \le\frac{i^2(i+1)^r}{n^2\,4^{i-1}},
```
因为 $`\binom ni=(n/i)\binom{n-1}{i-1}`$，后一个二项式至少 $`2^{i-1}`$。另一侧对称。故 (2) 成立。

下文称一个级数受 $`\Omega^{(r)}`$ 控制，指其第 $`j`$ 项的系数绝对值至多 $`C\Omega_j^{(r)}`$。由 (2)，两个这样的级数 $`V,W`$ 有
```math
 [z^n]VW=V(0)[z^n]W+W(0)[z^n]V+O(\Omega_n^{(r)}/n^2)\quad(n\to\infty). \qquad (3)
```
特别地，有限个受不同 $`\Omega^{(r)}`$ 控制的因子相乘，只须取最大的 $`r`$。若只有一个因子的增长达到这一阶，其他因子均为严格低阶，则主项来自该因子的第 $`n`$ 项乘其他因子的常数项。

还要处理**因子个数随取出的阶数增长**的情形。若 $`U,V`$ 受 $`\Omega^{(r)}`$ 控制，$`|\theta_n|\le C(n+1)`$，则
```math
 [z^n]V(z)\big[(1+zU(z))^{\theta_n}-1\big]
          =O(\Omega_n^{(r)}/n). \qquad (4)
```
这里 $`V`$ 也可随 $`n`$ 变，只须系数界一致。展开二项式，第 $`j`$ 项的模至多
```math
 \frac{(C_1 n)^j}{j!}\,C_2^{j+1}\Omega_{n-j}^{(r)}
 \quad(1\le j\le n).
```
这用了一次二项式系数界和 $`j`$ 次 (2)。又有
```math
 \frac{\Omega_{n-j}^{(r)}}{\Omega_n^{(r)}}
 \le C_3^j\left(\frac{(n-j)!}{n!}\right)^2
 \le \left(\frac{C_4}{n^2}\right)^j.
```
因为最后 $`j`$ 个正整数的几何平均至少是 $`(n!)^{1/n}\ge n/\exp(1)`$。相加后相对误差至多 $`C_2(\exp(C_5/n)-1)`$，得 (4)。此处不能将随 $`n`$ 变化的幂次视作固定多项式。

## 3. 首点系数

由 (3) 和 $`S_0(0)=1`$，$`X_j`$ 受 $`\Omega^{(j)}`$ 控制，且对每个固定 $`j\ge1`$，
```math
 [z^l]X_j\sim h_l(3l)^j/j!\quad(l\to\infty).
```
在 $`F_w`$ 中，除 $`\lambda_w X_{w-1}`$ 外，每项所有变量下标都至多 $`w-2`$。所以其余部分受 $`\Omega^{(w-2)}`$ 控制。由 (1) 以及 $`s_r-C_r`$ 为有理数，
```math
 \boxed{\displaystyle
 D C_{w-1+2l}=D s_{w-1+2l}
 \sim\lambda_w h_l\frac{(3l)^{w-1}}{(w-1)!}.} \qquad (5)
```
因此对所有充分大的 $`l`$，两者都非零。这不是关于单个最低阶 $`C_{w-1}`$ 的断言。

## 4. 临界两列：先看响应，还不换元

沿用[临界幂次稿 §3](ring-edge-powers.md)，把响应写成 $`e f(e)-\rho_2(0)e^{4/3}g(e)`$。此处 $`f,g`$ 是两支响应，不是齐次化时的输入函数。定义有理级数
```math
 \begin{aligned}
 V_0&=1,\qquad
 V_l=\prod_{j=1}^l\frac{4(3j)(3j-1)(3j-2)}{12j+2},\\
 \mathcal F_b(z)&=\sum_{l\ge0}\frac{h_l}2
          \frac{(3l+1/2)_{b-1}}{(b-1)!}z^l,\\
 \mathcal G_b(z)&=\sum_{l\ge0}V_l
          \binom{3l+b-1}{b-1}z^l .
 \end{aligned}
```
由[响应展开 (3)](ring-edge-powers.md)，或逐项对照[生成器的 response 函数](generate_ring_edge_powers.py)，
```math
 f=\mathcal F_2+\sum_{u\ge0}\mathcal F_{u+4}
                     \sum_{j\ge u}P_{j,u}\,e^{j+2},
 \qquad
 g=\mathcal G_2+\sum_{u\ge0}\mathcal G_{u+4}
                     \sum_{j\ge u}P_{j,u}\,e^{j+2}.
```
同一次幂只有有限项。因 $`P_{j,u}`$ 只有正权重，$`\varepsilon f=\mathcal F_2,\ \varepsilon g=\mathcal G_2`$。由 (1)，
```math
 \begin{aligned}
 Df&=e^w\sum_{u=0}^{w-2}\mathcal F_{u+4}\,S_0^{u+2}G_{w,u}(X),\\
 Dg&=e^w\sum_{u=0}^{w-2}\mathcal G_{u+4}\,S_0^{u+2}G_{w,u}(X).
 \end{aligned} \qquad (6)
```

须注意两支的增长标度有一点不同：
```math
 \frac{V_l/h_l}{V_{l-1}/h_{l-1}}
 =\frac{(3l)^2(3l-1)(3l-2)}
 {(3l+1/2)(3l-5/2)(3l-3/2)(3l-1/2)}
 =1+\frac1{3l}+O(l^{-2}).
```
各因子为正。取对数求和，或再除以 $`(l/(l-1))^{1/3}`$ 后用可和余项，可知 $`V_l/h_l\sim c_0 l^{1/3}`$，$`0\lt c_0\lt\infty`$。

记第一支 $`\delta=0`$，第二支 $`\delta=1/3`$。给定 $`u`$，相应响应核受 $`\Omega^{(u+3+\delta)}`$ 控制，$`G_{w,u}(X)`$ 受 $`\Omega^{(w-2-u)}`$ 控制。因此在 $`u\lt w-2`$ 时，乘积只需 $`\Omega^{(w+\delta)}`$。唯一能多长一幂的是 $`u=w-2`$，这时 $`G_{w,w-2}=\gamma_w`$ 是常数，$`S_0^w`$ 的常数项为 1。由 (3) 得
```math
 \begin{aligned}
 [e^{w+2l}]Df&\sim \tfrac12\gamma_w h_l
                        \frac{(3l)^{w+1}}{(w+1)!},\\
 [e^{w+2l}]Dg&\sim \gamma_w V_l
                        \frac{(3l)^{w+1}}{(w+1)!}.
 \end{aligned} \qquad (7)
```
两个主系数都由[素数稿 (2)](ring-depth-prime.md)保证非零。下面检验最左点坐标换成编号时有没有同阶抵消。

## 5. 最后换元：把增长中的指数也算进去

置 $`\sigma=2/3`$，令 $`x=e/\sigma`$，$`t`$ 为[临界展开](ring-edge-powers.md)的倒对数变量。形式换元是
```math
 x=t\phi(x),\qquad \phi(x)=1-\sum_{r\ge1}s_r\,\sigma^r x^{r+1}.
```
仍写 $`z=e^2`$。先求它的两种读数：
```math
 \varepsilon\phi(e/\sigma)=\phi_0(z)=1+zU(z),\qquad
 (D\phi)(e/\sigma)=-\sigma^{-1} e^w F_w(X).
```
第二式由 (1)。第一式来自连续对数质量的有理修正，按[传播稿 §3](ring-edge-propagation.md)，
```math
 [z^j]U=-\frac{[z^{j+1}]\,S_0^{-1}}{2j+1}.
```
为给出所需的界，记 $`1/S_0=1-\sum_{n\ge1}c_nz^n`$。由 $`h_n/h_{n-1}`$ 递增，$`0\lt c_n\le h_n`$：$`c_1=h_1`$，若前面各项为正，用 $`h_{n-i}/h_{n-1-i}\lt h_n/h_{n-1}`$ 于 $`1\le i\lt n`$ 得
$`\sum_{i=1}^{n-1} c_i h_{n-i}\lt h_n`$，这里用了 $`\sum_{i=1}^{n-1}c_i h_{n-1-i}=h_{n-1}`$。再由乘积递推即可。故 $`U`$ 受 $`\Omega^{(1)}`$ 控制。

两列统一写成
```math
 A_k=[t^k]\,C\,(x/t)^\alpha\,J(\sigma x),
 \quad
 \begin{cases}
 (A_k,C,\alpha,J)=(a_k,-2,1,f),\\
 (A_k,C,\alpha,J)=(b_k,1,4/3,g).
 \end{cases}
```
按形式拉格朗日反演，
```math
 A_k=\frac{C}{k+\alpha}[x^k]\,
       (\alpha+x\partial_x)J(\sigma x)\cdot \phi(x)^{k+\alpha}.
```
微分只作用在 $`J`$ 上。此式对有理数 $`\alpha\gt0`$ 也成立：对每个单项式 $`x^j`$，所需系数为
$`[t^{k-j}]\left(x/t\right)^{j+\alpha}`$。令 $`\psi=x/t=\phi(x)`$，对 $`\phi(x)^{j+\alpha}`$ 用通常反演，得
$`(j+\alpha)[x^{k-j}]\phi(x)^{k+\alpha}/(k+\alpha)`$；$`j=k`$ 时两边直接都是 1。

令 $`k=w+2l`$，取读数 $`D`$，利用增广乘积法则及 $`D(\phi^\theta)=\theta(\varepsilon\phi)^{\theta-1}D\phi`$，得
```math
 \begin{aligned}
 \frac{D A_k}{C\sigma^k}
  ={}&[e^k]\left(\frac{\alpha+e\partial_e}{k+\alpha}DJ(e)\right)
                   \phi_0^{k+\alpha}\\
    &-\sigma^{-1}[e^{k-w}]
       \big((\alpha+e\partial_e)\varepsilon J(e)\big)
            F_w(X)\,\phi_0^{k+\alpha-1}.
 \end{aligned} \qquad (8)
```
此处先对 $`x`$ 的形式系数取读数，**再**以 $`\sigma x=e`$ 作纯变量替换，不把隐式解 $`x(t)`$ 错当作权重零的系数。

* 第一行剥掉 $`e^w`$ 后按 $`z`$ 取第 $`l`$ 项。微分因子把第 $`j`$ 项乘以 $`(w+2j+\alpha)/(k+\alpha)`$，当 $`j\le l`$ 时不超过 1，在 $`j=l`$ 恰为 1。可将 $`j\gt l`$ 的项截掉，得到一致受 $`\Omega^{(w+1+\delta)}`$ 控制的多项式。由 (4)，去掉 $`\phi_0^{k+\alpha}`$ 仅损失 $`O(\Omega_l^{(w+1+\delta)}/l)`$。故 (7) 的非零主项完整保留。
* 第二行中，$`(\alpha+e\partial_e)\varepsilon J(e)`$ 受 $`\Omega^{(2+\delta)}`$ 控制，$`F_w(X)`$ 受 $`\Omega^{(w-1)}`$ 控制。由 (2)、(4) 及 $`w\ge8`$，整行仅为 $`O(\Omega_l^{(w-1)})`$，不能消去第一行的主项。

因此
```math
 \boxed{\begin{aligned}
 D a_{w+2l}&\sim -\sigma^{w+2l}\gamma_w h_l
                            \frac{(3l)^{w+1}}{(w+1)!},\\
 D b_{w+2l}&\sim \phantom{-}\sigma^{w+2l}\gamma_w V_l
                            \frac{(3l)^{w+1}}{(w+1)!}.
 \end{aligned}} \qquad (9)
```
这里的阶乘增长只说有理读数的渐近；没有把它解释为原实系数的数值下界。

## 6. 量词：不是只有一个稀疏子列

记 $`K_d^{\mathfrak m}`$ 为所有深度至多 $`d`$ 的动机多重 ζ 在 $`\overline{\mathbb Q}`$ 上生成的分式域。底域扩张及整环性可按[五系数稿 §2](ring-edge-span.md)的 shuffle 模型理解。若 $`m\ge d`$，$`\mathcal D_m`$ 在这个域上为零。若 $`Y`$ 代数于此域，则对其最小多项式关系求导，得到
```math
 P'(Y)\mathcal D_m(Y)=0.
```
特征为零，$`P'(Y)\ne0`$，故 $`\mathcal D_m(Y)=0`$。因此 $`DY\ne0`$ 就足以排除代数性。只须 $`\mathcal D_m`$ 消灭底域，并不要求较低阶的各个 $`\partial_r`$ 消灭它。

任意大的 $`m`$ 可以在**两种奇偶性**中选到：取 $`p\equiv1`$ 或 $`3\pmod4`$ 的大素数，令 $`m=(p-5)/2`$。这两类素数各有无穷多：给定含 2 的有限素数表，记其积为 $`M`$，则 $`4M-1`$ 有一个新素因子为 $`3\bmod4`$，而 $`M^2+1`$ 的任一素因子都使 $`M`$ 的模乘法阶为 4，故为新的 $`1\bmod4`$ 素数。

给定 $`d`$，只须选择两个奇偶性不同的 $`m\ge d`$。其 $`w=3m+5`$ 也有不同奇偶性。(5) 覆盖首点两列的 $`w-1+2l`$，(9) 覆盖临界两列的 $`w+2l`$，每个式子对充分大的 $`l`$ 都非零。取有限个门槛中的最大者，便得到四列各自**从某一阶起每一项**都超越于 $`K_d^{\mathfrak m}`$。没有给出最早的越界阶，也没有声称某个固定的导子可同时解决任意大的深度。

**无穷独立子列。** 固定 $`d`$ 和任一列。每次再选 $`m\ge d`$，使 $`w`$ 严格超过已经选的所有输出的最高权重；再按 (5) 或 (9) 选比以前更靠后的一个非零读数。$`\mathcal D_m`$ 此时还消灭所有先前选出的元素，因为它降低的权重大于每一个已有权重。因此新元素超越于 $`K_d^{\mathfrak m}`$ 添加先前元素后的分式域。归纳即得代数独立的无穷子列。

**实际数值。** 若采用[动机稿 §1](ring-edge-motivic.md)列出的外部输入，即跨全部权重的 Hoffman 字在代数数上数值线性无关，则周期映射在这里的动机代数扩标后单射，也就给出分式域的嵌入。上述结论原样转给实际多重 ζ 数值所生成的域。若不采用这个输入，保留动机结论；不能单靠模素数或解析增长证明数值不可约。上游的形式化核验不覆盖本页推导。

**范围。** 这里的展开阶趋于无穷是考察一串逐阶定义的常数。没有让渐近展开阶随原始粒子数或权重参数同时变化；也不涉及将 $`C_*`$、欧拉常数或其他额外实数加入底域后的独立性。有限检查入口见[模素数稿 §5](ring-depth-prime.md)及[核验脚本](verify_ring_depth_prime.py)。
