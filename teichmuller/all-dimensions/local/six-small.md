# 六维小相对价：把缺陷按多余格分摊，再拆开两个对数

**结论。** 取
```math
 7.91633\le p\le7.916331,\quad 0<z\le2.78,\quad
 c=\log2,\quad d=.157,\quad A_0=2c/d,\quad M=1.0472,\quad F=1+M,
 \qquad \alpha=.65,\quad A=11.70 .
```
沿用[六维价格](six-normal.md)的 $`B`$，正侧补差记作 $`A_M`$（以区别于物理支付倍数 $`A`$），置
```math
 C(m)=(1+m)\log(1+m)-m,\quad
 A_M(x)=\max_{0\le m\le M}\{mx-C(m)\},\quad P(x)=A_M(x)-B(-x),\quad
 \Psi(x)=1+x+P(x).
```
特别地 $`0\le P'\le M`$。本页证明[换尺度平片目标](seven-next-scale.md)式 (3) 的小段。物理端点按 $`\alpha w(Av,y)+(1-\alpha)w(0,y)`$ 取得支付后，这一段取 $`\eta=\infty`$，即前一项只按自身坐标估计，后一项用纯投影。

与[七维直接配对](seven-next-small.md)相比，这里另保留三项：原图横线错位费、新格自身补差之差、旧格斜率随自变量增加所能下降的幅度。不能把边际最大落差乘以移动长度就结束。计算中把横向缺陷费的一部分换成对数，再以两个一元极值消去标签和坏行比例。

## 1. 平片及需要比较的量

沿用[七维记号](seven-next-small.md)。纵线 $`I`$ 长 $`l`$，令
```math
 \delta(I)=\inf_{\tau\ge0}\{c|I\setminus(0,\tau)|+d|(0,\tau)\setminus I|\},\quad
 L(I)=l\exp[-\delta(I)/l],\quad v=\delta(I)/(2c)\le l/2 .
```
空线取 $`L=0`$。非空纵线的底长归一为 1，$`b`$ 是坏线 $`\{v\gt0\}`$ 的底长，$`V_2=\int v`$。记 $`H`$ 为原图，$`H_1`$ 为高 $`l-v`$ 的贴底图，$`\mathcal C(H)=\int_H\Psi(\log(L_j/L_i))`$，其中 $`L_i,L_j`$ 为过点纵横线的修正长度。令
```math
 \begin{gathered}
 Z=z^p,\quad \gamma=1-1/p,\quad X=(1+1/Z)^\gamma,\quad
 h=\frac{(1+Z)^\gamma-1}{\gamma Z},\quad
 D_0=(1-\alpha)X,\quad s=\alpha A X/z-1/Z,\\
 g=(1-h)/h,\quad d_0=D_0/h,\quad s_0=s/h .
 \end{gathered}
```
$`h=\int_0^1(1+xZ)^{\gamma-1}dx\in(0,1)`$。要证
```math
 \boxed{1-\mathcal C(H)-h[1-\mathcal C(H_1)]+D_0 b^2+s V_2\ge0 .}\qquad (1)
```

设 $`\xi=-\log L(I)`$，$`C_b=\min(A_0(1-b),-2\log b)`$（$`b=0`$ 时取零）。对横线 $`S`$，记 $`\beta=|S|`$，$`\mathcal H=\int-\beta\log\beta`$。由 $`\log L_j\le0`$、$`P\le A_M`$ 以及[好坏行交叠界](../../limit-closure/alternate.md) $`\mathcal H\ge C_b V_2`$，
```math
 1-\mathcal C(H)\ge
 \int[1-l(1+\xi+A_M(\xi))+C_b v]+\int\delta(S).\qquad (2)
```
前一积分按非空行底，后一积分按高度。特别地最后一项还没有动用。每根好线的第一部分非负，因为 $`1+\xi+A_M(\xi)\le e^\xi`$ 且好线 $`e^{-\xi}=l`$。

## 2. 同一横线的多余格分享错位费

先取有限网格。每根坏线置
```math
 k=l/v\ge2,\quad f_k=\log(1-1/k)+2c/k,\quad
 K(k)=k e^{-2c/k},\quad W(k)=(k-1)f_k .
```
则 $`1/v=K(k)e^\xi`$。把原纵线的标签 $`\log L(I)`$ 冻结，与 $`H_1`$ 比较；在 $`H_1`$ 恢复实际标签，价格差每线至多 $`F(l-v)f_k=FvW(k)`$。这里 $`f_k\ge0`$ 来自 $`\log(1-\lambda)+2c\lambda`$ 在 $`[0,1/2]`$ 凹且两端为零。

按 $`l-v`$ 非增排序，从每个第一层横线逆序删去缺格，再顺序加入多余格，详见 [seven-next-small.md §2](seven-next-small.md)。某一格的缺失高度长 $`m_0`$，多余高度长 $`m_0+v`$，且 $`m_0\le\min(l-v,A_0v)`$。写
```math
 n=m_0/v,\qquad 0\le n\le\min(k-1,9),
```
其中用了 $`A_0\lt9`$。按两类高度归一化配对，以相同正填充量取边际，加入时的背景 $`S_-`$ 包含于删除时的背景 $`S_+`$。**还有 $`S_-\subseteq S`$，其中 $`S`$ 是加入格所在高度的原横线。** 这是先删除再加入的好处；一般不要求 $`S_+\subseteq S`$。

写 $`\ell=|S_-|,\ u=\delta(S_-)/\ell\in[0,c]`$，连续填充用[冻结标签证明](nine-marginal.md)的网格前缀延拓。原横线 $`S`$ 中多余格总宽 $`e`$ 不超过 $`b`$，因为只改动坏线。复用 $`S`$ 的最优前缀可知
```math
 \delta(S)\ge\ell u-d(|S|-\ell)\ge\ell u-de .
```
所以每单位新增宽度可分得
```math
 \delta(S)/e\ \ge\ Q_*:=\left[\frac{\ell u}{b}-d\right]_+ .\qquad (3)
```
$`e=0`$ 时无须分配。此下界沿实际加入过程使用；把每一格所加的宽度积分，合计至多 $`\delta(S)`$，在 (2) 中只占一份。

## 3. 重新写余缺配对的单价

设 $`\mathcal F`$ 为冻结横线价格。令 $`Y=\log(|S_+|/\ell)`$，$`\Delta=\log L(S_+)-\log L(S_-)`$。由前缀导数及 $`\delta(S_+)\ge\delta(S_-)-d(|S_+|-\ell)`$，
```math
 0\le\Delta\le Y+(1-e^{-Y})(u+d).
```
用[旧坡引理](six-small-slope.md)取唯一的 $`y\in[0,Y]`$ 使 $`\Delta=T`$，记
```math
 \begin{gathered}
 r=e^{-y},\qquad S_0=1+d+u,\quad V=1+r(d+u),\quad T=y+S_0-V,\\
 H_0(T)=\max(0,M-.52T,M-.067-.38T),\qquad
 D=S_0M-y-rV H_0(T),\\
 t=-\log\ell+u-\xi,\qquad -t=\xi+\log L(S_-).
 \end{gathered}
```
后文把 $`y,u`$ 视为自由变量。$`D`$ 是几何核中的边际上界，不是平片系数 $`D_0`$。

添加格 $`j`$ 的边际为
$`\Psi(-t)+(1+u-\delta_j)(1+\mathrm{avg}_{S_-}P')`$，故
```math
 \mathcal F_{j,-}\le 2+d+u-t+P(-t)+S_0 M .
```
两背景的边际相减，线性部分至多为 $`-Y`$；各旧点的附加斜率差与此 $`-Y`$ 合用[旧坡引理 (1)](six-small-slope.md)，按旧格平均前就已不超过 $`D`$。新背景新增的旧点斜率非负，可舍去。注意保留当前格自身的补差，得
```math
 \mathcal F_{j,-}-\mathcal F_{j,+}\le D+P(-t)-P(T-t) .
```
这包括前缀外的格，见该引理末段。若 $`m_0=0`$，只用绝对边际，取 $`y=0`$ 即可。

将 (1) 的前两项写成 $`(1-h)[1-\mathcal C(H)]-h[\mathcal C(H)-\mathcal C(H_1)]`$，把 $`D_0 b^2`$ 均分到坏线。除以 $`hv`$，每对高度中的费用是
$`\mathcal F_{j,-}+n(\mathcal F_{j,-}-\mathcal F_{j,+})`$；(3) 则按 $`g(1+n)`$ 倍抵扣，因为它作用在全部 $`m_0+v`$ 高度上。由 (2)，每根坏线、每次同步填充只需证明下式**上界非正**：
```math
\begin{aligned}
 \mathcal E={}& 2+d+F W(k)-s_0\\
 &+S_0 M+u-t+nD+(1+n)P(-t)-nP(T-t)\\
 &-(1+n)g Q_*+g k[1+\xi+A_M(\xi)]
          -(g+d_0 b)K(k)e^\xi-g C_b .
\end{aligned}\qquad (4)
```
上述配对与积分顺序同[七维小段 §2](seven-next-small.md)：在两类高度的归一化乘积测度上平均，按填充量从零到格宽积分，再逐格相加。空背景零点的对数奇性可积。全证明只需有限网格；若传递到有界可测集，可先把 (4) 积分得到 (1)，在有界框中用网格逼近，按 [shorter.md §2](shorter.md) 传递两张图的价格。但 (1) 的 $`b`$ 不能靠任意对称差逼近来传递。可另将好线、坏线及空线分别按纵行分类，用保类别的逼近：先把每类的纵截线用有限个网格区间并按对称差就近替代（好线用非空初始区间，坏线用非初始的并，空线仍空；逐层加密时这些集合族在各类中稠密）。有限个可测底集再用网格并作任意精度的同一分割。这样非空底长和坏线底长均收敛；压底图的收敛由 $`l,v`$ 对纵线对称差的 Lipschitz 性保证。归一化可在逼近后另作，因为恢复底长平方时各项同次。

## 4. 从缺陷费提出一个对数

关键变量是 $`\chi=b e^\xi`$。由 (3) 及 $`t=-\log\ell+u-\xi`$，
```math
 Q_*=[u e^{u-t}/\chi-d]_+.
```
设 $`N=(1+n)g`$，任选 $`R\ge0`$，当 $`u=0`$ 限取 $`R=0`$。则
```math
 -N Q_*\le R(t+\log\chi-\log u-u)+\Pi(N,R),\qquad
 \Pi(N,R)=
 \begin{cases}
 R\log d,&R\le Nd,\\
 Nd+R[\log(R/N)-1],&R\ge Nd .
 \end{cases}\qquad (5)
```
$`R=0`$ 时涉及 $`R`$ 的各项均作零。此式直接极大化 $`R\log x-N(x-d)_+`$。将 (5) 代入 (4)，含水平背景的项分成两类：

* **$`t\ge0`$。** 保留几何核
  ```math
  S_0 M+u+nD+(R-1)t-(1+n)B(t)-nP(T-t)-R(\log u+u).
  ```
  [非负参数核](six-small-geometry.md)给其上界，记作 $`\Gamma`$；置 $`v_0=0`$。
* **$`t\lt0`$。** 设 $`w=-t\gt0,\ m=A_M'(w)`$，则 $`A_M(w)=mw-C(m)`$。由[正标签核式 (1)](six-small-positive.md)，
  ```math
    A_M(w+T)-A_M(w)\ge J_m(T)=mT+(1-m/M)A_M(T).
  ```
  此支只取 $`0\le R\le1`$，令 $`v_0=1-R+m\ge0`$。因 $`-\log\ell\ge Y\ge y`$，有 $`w\le\xi-u-y`$。将 $`v_0w`$ 放大到 $`v_0\xi-v_0(u+y)`$，保留 $`v_0\xi`$ 给下节，余下的核是
  ```math
  S_0 M+u+nD-R(\log u+u)-v_0(u+y)-C(m)-nJ_m(T).
  ```
  由[正标签核式 (2)](six-small-positive.md)给其上界 $`\Gamma`$。

两核都用 $`u\in[0,.12],[.12,.31],[.31,.6932]`$ 三带。第一带只用 $`R=0`$；另两带非负参数核可取 $`R=0,.5,1,1.5,2`$，正标签核可取 $`R=0,1`$。$`n`$ 在 $`0,1,9`$ 上核验，中间按仿射表达式用端点弦。经过此步，(4) 只需
```math
 \begin{aligned}
 2+d+FW(k)-s_0+\Gamma+\Pi(N,R)
 &+gk[1+\xi+A_M(\xi)]-gK(k)e^\xi+v_0\xi\\
 &+R\log\chi-d_0 K(k)\chi-g C_b\ \le0 .
 \end{aligned}\qquad (6)
```

## 5. 两个极值及其界

给 $`K(k)`$ 一个正下界 $`K_0`$。记
```math
 \begin{aligned}
 B_j(k,K_0,g,q)&=(jgk+q)\log\frac{jgk+q}{gK_0}
                  -jgk\log j-q\qquad(j=1,F),\\
 B_*&=\max(B_1,B_F),\qquad
 E_*(w,\nu)=w[\log(w/\nu)-1] .
 \end{aligned}
```
零乘对数取极限。对 $`q\ge-gk`$，
```math
 \sup_\xi\{gk[1+\xi+A_M(\xi)]-gK_0 e^\xi+q\xi\}\le B_* .\qquad (7)
```
$`\xi\le0`$ 和 $`\xi\ge\log F`$ 的两种仿射支各延伸到全轴取最大，分别给 $`B_1,B_F`$。中段函数为 $`g(k-K_0)e^\xi+q\xi`$，因 $`K_0\le k`$ 而凸，端点已被覆盖。另一方面 $`\sup_{\chi\gt0}(w\log\chi-\nu\chi)=E_*(w,\nu)`$ 对 $`w\ge0,\ \nu\gt0`$ 成立。

在 (6) 中，除第一行开头的 $`2+d+FW(k)-s_0+\Gamma+\Pi(N,R)`$ 外，其余项分两支作上界：

1. 若 $`C_b=-2\log b`$，任选 $`0\le q_1\le2g`$，用 $`2g\log b\le q_1(\log\chi-\xi)`$，得
   ```math
    B_*(k,K_0,g,v_0-q_1)+E_*(q_1+R,d_0K_0).\qquad (8)
   ```
   此处 $`v_0-q_1\ge-2g\ge-gk`$。脚本尝试 $`q_1=2g`$ 和
   ```math
     q_1=\max\left\{0,\min\left(2g,\frac{d_0(kFg+v_0)-Rg}{g+d_0}\right)\right\}.
   ```
   后者是对 $`B_F`$ 支求驻点并截断；只利用其可行性，不声称对两支合取最优。
2. 其余情况必有 $`b\lt.015`$，因为 $`(-\log b)/(1-b)`$ 递减且 $`-2\log(.015)\lt A_0(1-.015)`$。于是 $`C_b\gt8.69`$。用 $`\log\chi\lt\xi+\log(.015)`$，丢掉 $`-d_0K(k)\chi`$，得
   ```math
    B_*(k,K_0,g,v_0+R)-8.69g+R\log(.015).\qquad (9)
   ```

### 5.1 无限长的 $`k`$ 尾部

若 $`k\ge18`$，使用 $`W(k)\le2c-1`$ 和 $`K(k)\ge K(18)`$。对 (7) 要保留 $`K(k)=k e^{-2c/k}`$ 的准确依赖，不能直接把 $`k`$ 固定在 18。令 $`x=1/k`$，$`a_j=jg`$，则
```math
 B_j(k,K(k),g,q)
 =\frac{(a_j+qx)\log[(a_j+qx)/g]-a_j\log j}{x}
   +2c(a_j+qx)-q .
```
第一项为 $`t\log(t/g)`$ 的割线型增量，等于
$`q\int_0^1[1+\log((a_j+qrx)/g)]\,dr`$。**其关于 $`x`$ 的二阶导数符号取决于 $`q`$**，因此要分别处理两种方向。
若 $`q\ge0`$，积分项和后面的仿射项均非减；若 $`q\lt0`$，积分项凸。两种情形都只需 $`x=1/18`$ 及 $`x=0`$，后者取极限 $`2cjg+q\log j`$。在 (8) 的第二项用 $`K(18)`$ 即可。$`n`$ 上界此时固定为 9，所选对偶参数在整条尾部同时有效。

## 6. 有限区间覆盖

### 6.1 靠近零

当 $`0\lt z\le.75`$，有 $`Z\lt1/7`$。用 $`h`$ 的积分式可知
```math
 1-h\ge\frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}>Z/24,\qquad
 h\ge(1+Z)^{-1},\qquad Z/24<g\le1/7,\qquad s_0>6/Z .
```
在 (4) 用 $`D\le S_0M\lt2,\ W\le 2c-1`$，丢去所有非正扣项。因 $`-t\le\xi`$ 且 $`P`$ 非减，
```math
 -t+(1+n)P(-t)-nP(T-t)\le F\xi_+ .
```
所以除 $`-s_0`$ 外只需上界
```math
 2+d+F(2c-1)+20+
 \sup_\xi\{F\xi_++gk[1+\xi+A_M(\xi)-e^{\xi-2c/k}]\}.
```
$`\xi\le\log F`$ 时极值项不超过 $`F\log F+2cgF`$（用 $`1+\xi+A_M(\xi)\le e^\xi`$）。其余用 (7) 的 $`B_F`$ 支、$`q=F`$，由 $`\log(1+x)\le x`$ 得上界
```math
 2cgF+F(\log F+2c/k)+F\log(1+1/(gk)).
```
故总计不超过 $`29+2.1\log(13/Z)`$；乘 $`Z`$ 后递增，在 $`1/7`$ 处仍小于 6。这处理了任意 $`k`$。

### 6.2 只在原式取端点

在 $`z\in[.75,2.78]`$ 的每个闭片上，用定向整数区间运算包围 $`g`$，并求 $`D_0,s_0`$ 的下界。$`h`$ 的积分式对 $`Z`$ 递减、对 $`\gamma`$ 递增，$`s_0`$ 用
```math
 s_0=\gamma\alpha A+(\alpha A-1)\gamma/[(1+Z)^\gamma-1].
```
以 $`D_0`$ 下界乘 $`(1+g)`$ 代 $`d_0`$，以 $`s_0`$ 下界代收入。两者只放大 (4)；此时 (4) 对 $`g`$ 仿射，故只验 $`g`$ 的两端。

对 $`k`$ 用端点
```math
 2,\ 2.25,\ 2.6,\ 3,\ 4,\ 5,\ 6,\ 8,\ 10,\ 13,\ 18 .
```
因 $`K''(k)=e^{-2c/k}(2c)^2/k^3\gt0`$，$`W''(k)=[k/(k-1)-4c]/k^3\lt0`$，且 $`W'(k)\to0`$，故 $`W`$ 递增至 $`2c-1`$。各段用中点切线给 $`K`$ 下界和 $`W`$ 上界。$`n`$ 只须验 $`0,\min(k-1,9)`$；在每一段上这两种选择都关于 $`k`$ 仿射，所以代入切线后的 (4) 也关于 $`k`$ 仿射，再只验两端。$`k\ge18`$ 用 §5.1。

正标签情形还要处理 $`m\in[0,M]`$。先用 $`A_M(w+T)-A_M(w)\ge J_m(T)`$和 $`A_M(w)=mw-C(m)`$ 改写 (4) 的正标签项；这在真实 $`m=A_M'(w)`$ 下给出上界。随后把 $`m`$ 放宽为独立变量。所得表达式加回 $`C(m)`$ 后仿射，故在
```math
 0,\ 1/8,\ 2/8,\ \ldots,\ 1,\ 1.0472
```
的节点以弦控制，$`C''(m)\le1`$ 给出的弦误差至多 $`(1/8)^2/8\lt.002`$。代码把这笔误差加在所有正标签端点上。

**取端点的是 (4) 的上述放宽式，不是 (8)、(9) 的最小上界。** 各端点的对偶参数可各自选择；不需要这些选择的最小值关于参数为凸。$`y,u,t`$ 的允许域不使用 $`g,k,n,m`$ 的具体取值，余缺比例的限制已经放宽。因此逐层端点归约成立。

## 7. 复算

[主脚本](verify_six_small.py)按下列端点给 $`z`$ 分片，每片覆盖整个指数范围：
```math
 .75,\ 1,\ 1.10,\ 1.15,\ 1.18,\ 1.21,\ 1.23,\ 1.25,\ 1.27,\ 1.29,\ 1.31,\ 1.33,
 \ 1.35,\ 1.37,\ 1.40,\ 1.43,\ 1.46,\ 1.5,\ 1.55,\ 1.65,\ 1.9,\ 2.2,\ 2.5,\ 2.78 .
```
23 个闭片上，(4) 的共同认证上界 $`\le-.051076431351`$；再将各片四等分，92 片的上界 $`\le-.103298974003`$。这里是**除以 $`hv`$ 后**的余量，非端点总费的绝对下界。

~~~sh
python -B verify_six_normal.py
python -B verify_six_small_slope.py
python -B verify_six_small_geometry.py
python -B verify_six_small_positive.py
python -B verify_six_small.py
python -B verify_six_small.py --refine 2
~~~

[旧坡](verify_six_small_slope.py)、[非负参数核](verify_six_small_geometry.py)和[正标签核](verify_six_small_positive.py)是独立子证书；主脚本导入非负参数核的上界表和正标签核的上界函数，不自动重跑全部子证书。合并这些比较即得 (4) 非正，从而 (1) 成立。本页不单独处理大相对价段或法向条件。
