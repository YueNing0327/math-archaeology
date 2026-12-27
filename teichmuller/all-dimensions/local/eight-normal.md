# 八维接触与七维至 6.70：法向、整环和负价预算

令 $`r=n-2`$，取 $`c=\log2,\ d=1/6,\ \theta=d/(c+d)`$，有 $`.19\lt\theta\lt.2`$。本页证明
```math
 \boxed{n=8,\quad 1<p\le R_8;\qquad n=7,\quad 1<p\le6.70}
```
时同一规则给出的价格满足法向条件 (N)（含任意合并行）、环引理、第一层切向导数界及负补差的指数预算。这里不证明压底或两层合计，也不把 $`6.70`$ 当作七维的精确临界指数。

相对[九维法向证明](nine-normal.md)，需要重新核验短段凹性、七维支撑线和切向导数的分段余量。七维的斜率帽略高于八维接触斜率的上界，所以对偶比较须一直做到 $`.613`$。所有十进常数均为有理数。

## 1. 价格

截线 $`I`$ 的错位费和修正长度为
```math
 \delta(I)=\min_{\tau\ge0}\{c|I\setminus(0,\tau)|+d|(0,\tau)\setminus I|\},
 \qquad L(I)=|I|e^{-\delta(I)/|I|}.
```
空线的修正长度取零。设
```math
 M=.613,\qquad \kappa=.10,\qquad \lambda=4.12 .
```
因 $`\kappa M\lt1`$，下列对偶费用在所需斜率范围内均有定义：
```math
 \begin{aligned}
 C_r(a)&=r[(1+a)\log(1+a)-a],\\
 E(a)&=\frac{\lambda}{\kappa^2}[(1-\kappa a)\log(1-\kappa a)+\kappa a],\\
 A(u)&=\max_{0\le a\le M}\{au-C_1(a)\},\\
 B(t)&=\max_{0\le a\le q}\{a(t-t_0)-E(a)\},\\
 H(t)&=t+B(t)\quad(t\ge0),\qquad
 \Psi(u)=1+u+A(u)-B(-u).
 \end{aligned}\qquad (1)
```

| $`n`$ | $`r`$ | $`q`$ | $`t_0`$ | 指数上界 |
|---:|---:|---:|---:|---:|
| 8 | 6 | $`(.611,.612)`$ | $`(.258,.259)`$ | $`R_8\lt6.697`$ |
| 7 | 5 | $`.613`$ | $`.256`$ | 给定 $`p\le6.70`$ |

第一行不能在区间内任取。令 $`v_*`$ 为八维在 $`p=R_8`$ 的矩形接触宽度，$`u_*=\log(2/v_*)`$，取
```math
 q=e^{u_*/6}-1,\qquad t_0=T_6(q),\qquad
 T_r(a)=\frac{C_r(a)-E(a)}a\ (a>0),\quad T_r(0)=0 .\qquad (2)
```
下文用预备价定位接触点，再确定第一行的真实参数。第二行不依赖接触点。

$`A`$ 在负侧为零，正侧为 $`e^u-1-u`$ 到 $`\log(1+M)`$ 后沿切线延伸。由 $`E'(a)=-(\lambda/\kappa)\log(1-\kappa a)`$，置 $`w=\kappa(t-t_0)_+/\lambda`$，有
```math
 B'(t)=\min\{q,(1-e^{-w})/\kappa\},\qquad
 B(t)=\frac{\lambda}{\kappa^2}(w-1+e^{-w})
 \quad\bigl((1-e^{-w})/\kappa\le q\bigr).
```
达到斜率 $`q`$ 后 $`B`$ 沿切线延伸；在 $`t\le t_0`$ 时 $`B`$ 为零。两种补差均凸且一阶连续。在光滑段上有
```math
 \boxed{0\le A'(u)\le\min\{M,(e^u-1)_+\},\quad
        0\le B'\le.613,\quad 0\le B''\le(1-.10B')/4.12.}\qquad (3)
```
最后一项在弯曲段取等，两端直线段有 $`B''=0`$。

## 2. 对偶比较与环

若 $`q\le M`$ 且 $`T_r(a)\le t_0`$ 对所有 $`a\in[0,q]`$ 成立，逐项比较 (1) 中的仿射函数就有
```math
 B(t)\le rA(t/r)\qquad(t\in\mathbb R).\qquad (4)
```
由 $`a^2T_r'(a)=\int_0^a x[C_r''(x)-E''(x)]\,dx`$，
```math
 T_r'(a)=\int_0^1 s\left(\frac r{1+as}-\frac{\lambda}{1-\kappa as}\right)\,ds
```
递减。对数级数给出
```math
 T_6'(.612)>.006,\qquad T_6'(.613)>.005,\qquad
 .258<T_6(.611)<T_6(.613)<.259.
```
因而 $`T_6`$ 在整个 $`[0,M]`$ 上递增。八维定位 $`q`$ 后，由 (2) 得到 (4)。定位之前，先取 $`q=.612,\ t_0=.259`$ 作预备价，同样有 (4)。

七维若 $`a\le.05`$，用 $`C_5''\le5,\ E''\ge\lambda`$ 得 $`T_5(a)\le(5-\lambda)a/2\lt.256`$。若 $`.05\le a\le.613`$，由 $`C_1(a)\ge a^2/[2(1+a)]`$ 得
```math
 T_5(a)=T_6(a)-C_1(a)/a\le.259-\frac{.05}{2(1+.05)}<.256.
```
故七维也有 (4)。

[原环引理](actual.md) §4 因而成立。若普通正步合计 $`X`$、回到固定面的步长为 $`s`$（内部环置零）、负步为 $`-t_i`$，由 $`A`$ 凸非减、$`A(0)=0`$ 得超可加性；再用 $`A'\le1`$ 及普通正步至多 $`r`$ 个，补零后取 Jensen：
```math
 \sum_i B(t_i)\le rA((X+s)/r)\le rA(X/r)+s
 \le\sum_{\rm 普通正步}A(u)+s.
```
返回边保留 $`2/L_i`$ 原价，支付 $`2(e^s-1)-s\ge s`$。

## 3. 末端线的长段

写 $`\gamma_p=1-1/p,\ h_p(v)=\gamma_p(1-v)[1-(1-v)^p]/v`$。目标为
```math
 h_p(v)\le H(t),\qquad
 t=-\log v+\min\{c,d(1-v)/v\},\qquad 0<v\le1 .\qquad (5)
```
若 $`v\ge\theta`$，则 $`t=-\log v+d(1-v)/v\le\log(2+12c)\lt2.34`$。未截断的斜率至多
```math
 [1-e^{-\kappa(2.34-.256)/\lambda}]/\kappa<.611\le q .
```
两档及预备价统一取 $`P=6.70,\ b=.259`$。只要 $`p\le P,\ t_0\le b`$ 就有
```math
 h_p(v)\le h_P(v),\qquad B(t)\ge Q(t):=\frac{\lambda}{\kappa^2}(y-1+e^{-y}),
 \qquad y=\kappa(t-b)_+/\lambda .
```
当 $`1/2\le v\lt1`$，用 $`-v\log v/(1-v)\ge\log2`$（左侧递增）与 $`\gamma_P\lt\log2+d`$ 得 $`h_P(v)\lt t`$。在 $`v=1`$，(5) 取等。

当 $`\theta\le v\le1/2`$，置
```math
 g(v)=v[t+Q(t)]-\gamma_P(1-v)[1-(1-v)^P].
```
把 $`t`$ 的 $`d`$ 分支及上述 $`Q`$ 延伸至 $`[.19,.5]`$，仅用于插值。$`g`$ 一阶连续，光滑段内
```math
 g''(v)=\frac{Q''(t)(1+d/v)^2-1-Q'(t)}v
          +(P^2-1)(1-v)^{P-1}
 <(6.70^2-1)\cdot.81^5<16 ,
```
因为 $`1+d/v\lt2,\ Q''\le1/\lambda,\ 4/\lambda\lt1,\ Q'\ge0`$。故 $`g-16v^2/2`$ 凹。在 $`v=j/100,\ 19\le j\le50`$ 的各节点，先用
```math
 \underline t=10^{-10}\left\lfloor10^{10}
 \left(\sum_{i=1}^{64}(1-v)^i/i+d(1-v)/v\right)\right\rfloor
```
代替 $`t`$，再将 $`Q(\underline t)`$ 中的 $`e^{-y}`$ 换成 13 阶 Taylor 下界。各点仍有 $`g\gt.0009`$，由端点弦得全区间
```math
 g>.0009-\frac{16}{8\cdot100^2}=7/10000>0 .\qquad (6)
```

**同时排除八维长段接触。** 置 $`u=\log(2/v)`$，$`F(u)=6(e^{u/6}-1)`$。若 $`v\ge\theta\gt1/32`$，八维[矩形最小费](../../high-limit/rect-limit.md)为 $`F(u)`$。取 §2 的预备价，因 $`u\ge t`$，
```math
 F(u)\ge t+6A(t/6)\ge t+B(t)\ge h_P(v).
```
在 $`v\lt1`$ 时由上述余量严格，在 $`v=1`$ 时因 $`u\gt0=t`$ 也严格。这一步没有先假设接触点的位置。

## 4. 末端线的短段

现在 $`0\lt v\le\theta`$，$`t=u=\log(2/v)\gt\log10\gt2.3`$。写 $`x=1-v,\ f_p(u)=h_p(2e^{-u})`$，有
```math
 f'_p(u)=\gamma_p[(1-x^p)/v-px^p].
```
括号在 $`p=1`$ 时等于 $`v`$，对 $`p`$ 的导数为 $`x^p[(1/v+p)(-\log x)-1]\gt0`$，故 $`f'_p`$ 随 $`p`$ 增加。

**凹性仍覆盖整个 $`u\ge\log10`$。** 对 $`6.696\le p\le6.70`$，
```math
 \frac{f_p''(u)}{\gamma_p}
 =\frac{1-x^p}{v}-p x^{p-1}(1+pv)
 \le\frac p2[1-x^{p-1}(1+2pv)]\le0 .
```
第一步用凸函数 $`s^{p-1}`$ 在 $`[x,1]`$ 上的梯形上界。第二步因 $`(1-v)^{p-1}(1+2pv)`$ 的导数符号为 $`p+1-2p^2v`$，故在 $`[0,1/5]`$ 只须看两端。左端为 1，右端由 $`.84^{10}\lt.8^7`$ 和 $`p-1\le5+7/10`$ 得到下界
```math
 (4/5)^5\cdot.84(1+2\cdot6.696/5)>1.
```
更低指数只用 $`h_p`$ 随 $`p`$ 增加。

**八维。** 令 $`G_p=F-f_p`$，则在上述范围 $`G_p''\ge e^{u/6}/6\ge1/6`$。当 $`1/32\le v\le\theta`$ 时，$`G_p`$ 是矩形最小费减去损失。若 $`v\lt1/32`$，用[矩形最小费公式 (4)](../../high-limit/rect-limit.md) 的第一支而非对数下界：
```math
 7[(4/v)^{1/7}-1]-1>7(2-1)-1=6>5.70\ge h_p(v).
```
置 $`P_-=6.696,\ P_+=6.697,\ u_0=\log(2/.114),\ u_1=\log(2/.1142)`$。有理幂证书给出
```math
 \begin{gathered}
 G_{P_-}(u_0)>.00018,\quad |G_{P_-}'(u_0)|<.0007,\quad G_{P_+}(u_0)<-.00026,\\
 G_{P_+}'(u_0)>.0003,\qquad G_{P_-}'(u_1)<-.0013.
 \end{gathered}\qquad (7)
```
由二阶导数下界，$`G_{P_-}`$ 在整段至少为
$`G_{P_-}(u_0)-3G_{P_-}'(u_0)^2\gt.00018-3(.0007)^2\gt0`$。结合 §3、极小宽度段和负见证，得 $`6.696\lt R_8\lt6.697`$。阈值接触必在短段的 $`F`$ 分支内部，严格凸性保证唯一。因 $`G'_p`$ 随 $`p`$ 递减，(7) 第二行给出 $`.114\lt v_*\lt.1142`$。用
```math
 (1+.611)^6<2/.1142<2/.114<(1+.612)^6
```
得 §1 的 $`q`$ 区间，进而由 §2 得 $`t_0`$ 区间和 (4)。

令 $`R=R_8`$。在接触点 $`u_*`$，$`f_R`$ 与 $`F`$ 的值和导数相等。由凹性、(2) 和 (1) 中 $`a=q`$ 这一支，
```math
 f_p(u)\le f_R(u)\le(1+q)u-C_6(q)
 =u+q(u-t_0)-E(q)\le H(u).
```
这证明了八维的 (5)。实际有 $`u_*-t_0-E'(q)=qT_6'(q)\gt0`$，即接触处已经落在 $`B`$ 的直线段上。

**七维。** 取 $`P=6.70,\ q=M=.613,\ t_0=.256`$，则
```math
 H(u)\ge(1+q)u-qt_0-E(q)>(1+q)u-.94734.
```
选 $`u_c=\log(2/.11403)`$。此处不能把斜率粗略放大到千分位，所用界为
```math
 2.86444<u_c<2.90,\qquad f_P(u_c)<3.672954,\qquad
 1.61299<f_P'(u_c)<1+q .
```
在 $`u\ge\log(2/\theta)\gt\log10`$ 上，
```math
 \begin{aligned}
 f_p(u)&\le f_P(u_c)+f_P'(u_c)(u-u_c)\\
 &\le3.672954+(1+q)(u-2.86444)+.00001\cdot.60\\
 &<(1+q)u-.94738<H(u)-.00004 .
 \end{aligned}
```
其中 $`u\lt u_c`$ 时换斜率只损失 $`.00001(u_c-u)\lt.00001\cdot.60`$。故七维也有 (5)。

## 5. 不规则线与两项负价预算

**不规则线与法向。** 沿用 [actual.md §3](actual.md) 的边际及两端弦归约。最优前缀为空或整段时直接用本页 (5)；内部前缀时，记该文连接两端的仿射错位费为 $`a_0x+b_0`$，则 $`0\le b_0/x\le c+d`$。置 $`\xi=-\log x+a_0+b_0/x`$，因 $`1+c+d\lt2`$ 和 $`4/\lambda\lt1`$，
```math
 [xH(\xi)]''=\frac{B''(\xi)(1+b_0/x)^2-1-B'(\xi)}x
 \le(4/\lambda-1)/x<0
```
在光滑段成立。一阶导数连续，端点弦有效；结合该文式 (5) 得
```math
 \boxed{\int_S(G-g)\le\sum_{j\ne i}\widehat q_j\int_S H(-\log L_j).}\qquad (N)
```
其中 $`g`$ 恢复为自身面上实际行的法向导数。此步不使用实际行的变量个数，故任意合并行仍成立。

**第一层切向导数。** [paths.md §2](paths.md) 式 (6)–(7) 的正向补差估计不变。沿用[第一层余量](lower.md) §2，令
```math
 \xi(\beta)=\min\{c,d(1-\beta)/\beta\},\quad Z(\beta)=-\log\beta+\xi(\beta),
 \quad S(t)=\min\left\{M,\frac{1-e^{-\kappa(t-.256)_+/\lambda}}{\kappa}\right\}.
```
比较空集、整段得 $`\delta_x/\beta\le\xi(\beta)`$，旧线高度不超过 1，负侧斜率的自变量不超过 $`Z(\beta)`$。由 $`B'\le S`$ 且 $`S`$ 非减，只须证
```math
 (1+\xi(\beta))S(Z(\beta))\le\beta-1-\log\beta\quad(0<\beta\le1).\qquad (8)
```
当 $`\beta\ge.85`$，$`Z(\beta)\le-\log(.85)+3d/17\lt.256`$，左端为零。当 $`\beta\le.1`$，右端至少 $`3c-1\gt(1+c)M`$。

中段保留指数斜率而非其线性上界。两式都随 $`\beta`$ 非增，因此对任意闭区间 $`[a,b]\subset[.1,.85]`$，用右式在 $`b`$ 的下界减左式在 $`a`$ 的上界；若结果大于 $`.001`$ 即通过，否则对半细分。左式取 $`\xi(a)`$ 的上界 $`\min\{.6932,d(1-a)/a\}`$，$`-\log a`$ 取级数上界再向上舍至 $`10^{-12}`$，在此上界处对负指数用 13 阶下界。这样连跨过 $`\theta`$ 的区间也有效。默认共 63 个闭区间，最大深度 12，覆盖整个中段，余量均大于 $`.001`$。故旧线负侧附加斜率可支付，切向导数贡献仍至多为 2。

**指数预算。** 此处只需 $`B'\le\min\{M,(t-.256)_+/\lambda\}`$。因 $`.256+\lambda M/2\gt1`$，有
```math
 B(t)\le D_0(t)=\int_0^t\min\{M,(x-.256)_+/\lambda\}\,dx
 \le M(t-1+e^{-t})\qquad(t\ge0).\qquad (9)
```
后一式在 $`t\le.256`$ 显然，在 $`t\ge.256+\lambda M`$ 用 $`D_0(t)=M[t-.256-\lambda M/2]`$。中段右减左的导数为 $`M(1-e^{-t})-(t-.256)/\lambda`$，它凹，左端正、右端负，故原差的最小值在两端。

## 6. 复算

[verify_eight_normal.py](verify_eight_normal.py) 仅使用标准库，从 [15 维脚本](verify_fifteen_normal.py) 和 [13 维脚本](verify_thirteen_normal.py) 复用有理幂和级数函数，不调用旧参数证书。$`(1-v)^p`$ 与 $`(2/v)^{1/6}`$ 均用整数幂夹在相邻的 $`10^{-10}`$ 网格点之间。$`\log(1+a)`$ 用交错级数到 16 和 17 次，$`-\log(1-x)`$ 用前 100 项及几何尾界，正指数用 20 阶级数及几何尾界，负指数的 13 阶下界由 Taylor 余项符号给出。默认对 (6)、(8) 分别认证 31、63 个闭区间；加密两次分别为 124、252 个。

~~~sh
python -B verify_eight_normal.py
python -B verify_eight_normal.py --refine 2
~~~

脚本不依赖数值求出的接触点，不验证几何归约、压底或两层合计。
