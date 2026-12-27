# 七维小相对价：直接把多余层配给第一层的缺口

**结论。** 对 $`7.14\le p\le7.141,\ 0\lt z\le2.65`$，取
```math
 c=\log2,\quad d=1/6,\quad A_0=2c/d,\quad M=.776,\quad F=1+M,\quad
 \alpha=.70,\qquad A=11.14 .
```
使用[七维原法向价格](seven-normal.md)及[第一层退费](seven-rebate.md)中的 $`B`$，其光滑段 $`0\le B''\le1/3.32`$；正侧补差在本页记为 $`A_M`$，以区别于支付倍数 $`A`$：
```math
 A_M(x)=
 \begin{cases}
  0,&x\le0,\\
  e^x-1-x,&0\le x\le\log F,\\
  Mx+M-F\log F,&x\ge\log F .
 \end{cases}
```
令 $`P(x)=A_M(x)-B(-x)`$，$`\Psi(x)=1+x+P(x)`$。本文只用 $`P\le A_M,\ 0\le P'\le M`$ 及光滑段 $`P''\ge-1/3.32`$，且 $`P`$ 一阶连续、有限分段光滑。不使用不同曲率的拼接负价。

沿用[平片归一化](lower-small.md)和[第二层分界](seven-next-scale.md)的记号。纵线 $`I`$ 长 $`l`$，$`v=\delta(I)/(2c)\le l/2`$，第一层 $`H_1`$ 高 $`l-v`$，非空纵线的底集 $`D_{\mathrm{base}}`$ 长 1，坏线集 $`\{v\gt0\}`$ 长 $`b`$，$`V_2=\int v`$。过点的纵横修正长度分别为 $`L_i,L_j`$，$`\mathcal C(H)=\int_H\Psi(\log(L_j/L_i))`$。第二层按 $`\alpha w(Av,y)+(1-\alpha)w(0,y)`$ 取得支付后，本段取 $`\eta=\infty`$：第一项只用 $`w(Av,y)\ge a_i^{1/p}Av`$，第二项用纯投影。令
```math
 Z=z^p,\quad\gamma=1-1/p,\quad X=(1+1/Z)^\gamma,\quad
 h=\frac{(1+Z)^\gamma-1}{\gamma Z},\quad a=1-h,\quad
 D=(1-\alpha)X,\qquad s=\alpha A X/z-1/Z .
```
因此没有第二层高度核损失，$`0\lt h\lt1`$。本页证明[平片目标 (3)](seven-next-scale.md)：
```math
 \boxed{1-\mathcal C(H)-h[1-\mathcal C(H_1)]+Db^2+sV_2\ge0.}\qquad (1)
```

[八维小段](eight-small.md)先压到等长的贴底图，再删去第二层。这里**直接与第一层比较**。多余层比缺失层多出 $`v`$，它们的边际既要相减，也要单独估价。两项共享同一个截长比，故可一并取最坏值。

## 1. 同一对背景有两项估计

先取有限网格。横格 $`j`$ 的宽度为 $`b_j`$，标签冻结为原纵线的 $`d_j=\log L(I_j)`$，零长纵线略去。对一条横线的连续填充量 $`s_j\in[0,b_j]`$，沿用[跨层配对](nine-marginal.md)的前缀延拓：
```math
 \ell=\sum_j s_j,\quad
 \delta=\min_\tau\left\{d\tau+c\ell-(c+d)\sum_{j\text{ 在前缀 }\tau\text{ 内}}s_j\right\},\quad
 u=\delta/\ell,\quad R=\log\ell-u,\quad
 \mathcal F=\sum_j s_j\Psi(R-d_j).
```
$`\tau`$ 遍历网格前缀端点，空隙计入长度。零总长取 $`\mathcal F=0`$。向格 $`j`$ 填充时，以最右最优前缀取右导数，$`\delta_j`$ 在前缀内为 $`-d`$，在外为 $`c`$。写 $`x=1+u-\delta_j`$，则
```math
 \mathcal F_j=\Psi(R-d_j)+x\left[1+\ell^{-1}\sum_i s_i P'(R-d_i)\right].
```

在嵌套背景 $`S_-\subseteq S_+`$ 中同步给格 $`j`$ 填相同的正长度。设
```math
 y=\log(\ell_+/\ell_-),\quad r=e^{-y},\quad U=1.86>1+c+d,\quad
 V=1+(U-1)r,\quad T=y+U-V,\quad \xi=-d_j .
```
两背景都在 $`D_{\mathrm{base}}`$ 内，故 $`\log\ell_-\le-y`$。有
```math
 \begin{aligned}
 \mathcal F_{j,-}-\mathcal F_{j,+}
 &\le \mathcal D(y):=UM-y-rV[M-T/3.32]_+,\\
 \mathcal F_{j,-}
 &\le 1+\xi+(1+d+UM)+A_M(\xi-c)-y .
 \end{aligned}\qquad (2)
```

第一式是[九维边际证明 §1](nine-marginal.md)的常曲率版。最右最优前缀只会右移，故 $`\delta_{j,+}\le\delta_{j,-}`$；又 $`u_+\ge r u_--(1-r)d`$，得 $`x_+\ge x_--(U-V)`$ 及 $`0\le R_+-R_-\le T`$。其中非负性来自每格 $`\ell R_j\ge1-c\gt0`$。因 $`\Psi'\ge1`$，两项 $`\Psi(R-d_j)+x`$ 的差至多 $`-y`$。若一旧格附加斜率为 $`m`$，则新斜率至少为 $`m'=[m-T/3.32]_+`$。按旧格平均前，其附加差至多
```math
 x_-m-rx_+m'\le U m-rV m'\le UM-rV[M-T/3.32]_+ .
```
首步用 $`m\ge rm'`$，末步用 $`rV\le U`$。新增部分的附加斜率非负。

第二式中，$`\log\ell_-\le-y`$ 给出线性节省；$`u_-`$ 在线性部分与 $`x_-`$ 相消。附加项用
```math
 P(\xi+\log\ell_--u_-)+M x_-
 \le A_M(\xi-u_-)+M(1+d+u_-)
 \le A_M(\xi-c)+MU
```
即可，因为 $`0\le u_-\le c`$ 且 $`A_M'\le M`$。**保留平移后的 $`A_M(\xi-c)`$**，而不是还原成 $`A_M(\xi)`$。

## 2. 高度不等的层相配

按 $`l_j-v_j`$ 非增给横格编号，同长时任选固定顺序，不移动格子。每层原横线记为 $`S`$，第一层横线记为 $`T_1`$，后者是排序的前缀。从 $`T_1`$ 逆序删除 $`T_1\setminus S`$，再顺序加入 $`S\setminus T_1`$。某格 $`j`$ 加入时的背景只含前格，删除时的背景则含全部前格（均不计格 $`j`$）。所以可将任一加入高度与任一删除高度配成式 (2) 的两背景。

固定格 $`j`$，记本格纵线为 $`I`$，$`\lambda=v/l,\ \xi=-\log l+2c\lambda`$。删除高度集与加入高度集分别为
```math
 (0,l-v)\setminus I,\qquad I\setminus(0,l-v),
```
长度分别为 $`m,m+v`$。有 $`m\le\min(l-v,A_0v)`$：比较前缀若长于 $`l-v`$，其内空隙至少为 $`m`$；若短于 $`l-v`$，其外占据至少为 $`m+v`$。两种情形均有 $`\delta(I)\ge dm`$。

当 $`m\gt0`$，在两组高度上分别取归一化长度测度，用其乘积作平均。对每一对高度、每一相同填充量，先合并
```math
 (m+v)\mathcal F_{j,-}-m\mathcal F_{j,+}
 =m(\mathcal F_{j,-}-\mathcal F_{j,+})+v\mathcal F_{j,-}.
```
由 (2)，右侧至多为
```math
 v[1+\xi+1+d+UM+A_M(\xi-c)]+\mathcal R(l,v),
```
其中
```math
 \mathcal R(l,v)=\sup_{y\ge0}\left\{
   \min(l-v,A_0v)\,[\mathcal D(y)]_+-v y\right\} .\qquad (3)
```
这里不能先把两项的长度比分开取坏值。$`m=0`$ 时第二式直接用 $`y=0`$，且 $`\mathcal R\ge0`$。从正填充量积分到格宽，零总长处按连续性取极限，导数的对数奇性可积。再逐格求和，就是原图与保留冻结标签的 $`H_1`$ 之差的上界。

折点为 $`\rho=1/(1+A_0)`$，**不是** $`1/A_0`$。对固定 $`l`$，$`\mathcal R(l,\lambda l)`$ 在 $`[0,\rho]`$、$`[\rho,1/2]`$ 上各是仿射函数族的上确界，因而分别凸。在 $`\lambda=0`$ 取零；两个非零端点满足
```math
 \mathcal R(l,\lambda l)\le j_\lambda v,\qquad
 j_\rho=3.334,\qquad j_{1/2}=.112 .\qquad (4)
```
确实，除以 $`v`$ 后只须对 $`k=A_0,1`$ 各自上界 $`k\mathcal D(y)-y`$ 与零。$`T'=V,\ T''=1-V\le0`$，故 $`[M-T/3.32]_+`$ 是非负非增凸函数，$`rV`$ 亦然，其积凸，所以 $`k\mathcal D(y)-y`$ 凹。依次取 $`y=.4791,.208`$ 作上切线，均在方括号为正的区间。用
```math
 \mathcal D'(y)=-1+r(2V-1)(M-T/3.32)+rV^2/3.32
```
得两条切线斜率均为负，截距分别小于 $`3.333059,.110412`$，由此得 (4)。

## 3. 从冻结标签恢复第一层

令 $`f(\lambda)=\log(1-\lambda)+2c\lambda`$，在 $`[0,1/2]`$ 上凹且两端取零，故非负。第一层分母与冻结分母之比的对数正是 $`f`$，从而每根纵线由冻结价回到实际价时，差额至多为 $`F(l-v) f(\lambda)`$。结合 §2，
```math
 \mathcal C(H)-\mathcal C(H_1)\le
 \int_{D_{\mathrm{base}}}\!\big\{
 v[1+\xi+1+d+UM+A_M(\xi-c)]+\mathcal R(l,v)+F(l-v)f(\lambda)
 \big\}.
```

写 $`\psi(l)=1-l+l\log l`$，$`C_b=\min\{A_0(1-b),-2\log b\}`$ 对 $`0\lt b\le1`$，$`C_0=0`$。按[原图交叠](../../limit-closure/alternate.md)和 $`L_j\le1`$，
```math
 1-\mathcal C(H)\ge\int_{D_{\mathrm{base}}}\left[\psi(l)-2cv-lA_M(\xi)+C_bv\right].
```
在 (1) 中用 $`a[1-\mathcal C(H)]-h[\mathcal C(H)-\mathcal C(H_1)]`$，把 $`Db^2`$ 均分给坏线，利用恒等式
```math
 a\psi(l)-2ca v-h[(1+\xi)v+(l-v) f(\lambda)]
 =\psi(l)-h\psi(l-v)-2cv .
```
于是每条坏线只须证明
```math
 \begin{aligned}
 G_l(\lambda)={}&Db+\psi(l)-h\psi(l-v)
 -a l A_M(\xi)-h v A_M(\xi-c)-Mh(l-v)f(\lambda)\\
 &+[s-2c-h(1+d+UM)+a C_b]v-h\mathcal R(l,v)\ \ge0 .
 \end{aligned}\qquad (5)
```
在 $`\lambda=0`$ 处，即使去掉 $`Db`$ 仍有 $`a[\psi(l)-lA_M(-\log l)]\ge0`$，也就处理了好线及 $`b=0`$。

上述比较只需有限网格。若使用有界可测图，逼近时须保留 (2) 所用的底长归一化。先在同一有界框内以网格并按对称差分别逼近 $`H`$ 和非空底集 $`D_{\mathrm{base}}`$，把前者裁到后者的纵向条带内。裁切后的图仍收敛到 $`H`$，纵线长在 $`L^1`$ 中收敛。其非空底长上极限至多为 1，下极限至少为 $`|\{l\gt\varepsilon\}|`$（任意 $`\varepsilon\gt0`$），故趋于 1。将两轴同除以该底长，由伸缩在 $`L^1`$ 中的连续性仍得原极限。

按 [shorter.md §2](shorter.md) 的对称差估计，实际价和冻结价的积分连续；$`v,l`$ 在 $`L^1`$ 中连续，且 $`l-v\ge l/2`$。含对数的逐线项在零长处连续延拓，因为其绝对值受常数倍 $`l(1+|\log l|)`$ 控制。(3) 中因 $`y\gt UM`$ 无正贡献，可限于紧区间，故 $`\mathcal R`$ 关于 $`l,v`$ 一致 Lipschitz。只需对冻结比较取极限，原图交叠界及其实际 $`b`$ 直接在极限图上使用，不要求近似图的 $`b`$ 收敛。

## 4. 两条弦及删点退费

在两个分段内，(5) 中带 $`A_M,\mathcal R`$ 的三项均凹；对 $`v A_M(\xi-c)`$ 用两个非负非减凸函数的积仍凸。其余非仿射项的二阶导数为
```math
 \frac{d^2}{d\lambda^2}\big[-h\psi(l-v)-Mh(l-v)f(\lambda)\big]
 =hl[4cM-F/(1-\lambda)] .
```
因 $`.107\lt\rho\lt.108`$，方括号在两段上分别小于 $`.38,.17`$。对各段 $`[\lambda_0,\lambda_1]`$，如 [eight-small.md §2](eight-small.md) 从 $`G_l`$ 减去对应二次项后取弦，亏损至多
```math
 \tfrac12\kappa hl(\lambda-\lambda_0)(\lambda_1-\lambda),\qquad
 \kappa=.38,\ .17 .
```
第一段用 $`.38\cdot.108/2\lt.025`$，第二段用 $`(\lambda-.107)(.5-\lambda)\le.29\lambda`$（判别式为负），均不超过 $`.025hv`$。该扣款关于 $`\lambda`$ 线性。因此只须在 $`\rho,1/2`$ 用 (4) 且另扣 $`.025hv`$。

在这两个非零端点，置
```math
 \begin{gathered}
 m=a+h\lambda,\quad E=e^{2c\lambda},\quad t=l/E,\quad u=mE,\quad
 W=Fm/\lambda,\quad K=F/(\lambda E),\quad X_b=a+Db,\\
 J_\lambda=h[1+d+UM+j_\lambda+.025+F(1-\lambda)f(\lambda)/\lambda],\qquad
 R_b=s-J_\lambda+a C_b .
 \end{gathered}
```
这里的 $`m`$ 改指端点系数。$`\xi=-\log t`$。按[九维端点展开](nine-small.md)合并 $`\log l`$ 和 $`-2cv`$，有
```math
 \begin{aligned}
 G_l(\lambda)-.025hv\ \ge\
 &X_b+\lambda E R_b t-u t[1-\log t+A_M(-\log t)]\\
 &+hv\,[A_M(-\log t)-A_M(-\log t-c)] .
 \end{aligned}\qquad (6)
```

* **$`t\ge1/F`$。** 方括号 $`1-\log t+A_M(-\log t)`$ 乘 $`t`$ 后不超过 1，末项非负。若 $`R_b\ge0`$，只须 $`X_b+\lambda E R_b/F-u\ge0`$。
* **$`t\le1/F`$。** 由凸性及 $`\log F\lt c`$，末项方括号至少为 $`A_M(\log F)=M-\log F\gt.20`$。以 $`x=Ft`$ 代换，使用 $`v=\lambda Et`$，右侧至少为
  ```math
   X_b+(u/W)(R_b+.20h)x-u x(1-\log x).
  ```
  对 $`x\gt0`$ 取最小即 $`X_b-u\exp[-(R_b+.20h)/W]`$。

所以两段合计的充分条件为
```math
 \boxed{s-J_\lambda\ge
 \max\left\{0,\ W-KX_b-a C_b,\ W\log\frac{u}{X_b}-a C_b-.20h\right\}
 \quad(0<b\le1).}\qquad (7)
```
两端均保留了 $`h`$ 份中删点的平移补差。这份退费不是另一次调用第一层的导数余量。

## 5. 连续证书

**$`0\lt z\le1/2`$。** 有 $`Z\le1/128,\ 1-\gamma\gt.14`$，故
```math
 a=\int_0^1 [1-(1+xZ)^{\gamma-1}]\,dx
 \ge\frac{(1-\gamma)Z}{2(1+Z)^{2-\gamma}}>Z/16,\qquad
 sZ=\alpha A(1+Z)^\gamma-1>6 .
```
因 $`0\le f(\lambda)\le2c\lambda`$，有 $`J_\lambda\lt9,\ u\le2,\ W\lt17`$。由 $`1-X_b/u\le\log(u/X_b)`$，(7) 右侧至多为 $`17\log(32/Z)`$。$`Z[9+17\log(32/Z)]`$ 递增，右端用 $`\log4096\lt9`$ 即小于 6。

**$`1/2\le z\le2.65`$。** 每个闭片均覆盖全部 $`p`$。由上述积分，$`h`$ 对 $`Z`$ 递减、对 $`\gamma`$ 递增。用 $`h`$ 的上界算 $`J_\lambda`$ 上界和 $`a`$ 下界，用 $`h`$ 下界算 $`m=1-h(1-\lambda)`$ 的上界及 $`.20h`$ 的下界。右侧的 $`a,D,K`$ 同取正下界，$`u,W`$ 同取上界；原对数非正时由零支控制，否则上述替换只会升高对数支。记替换后的两函数为
```math
 H_1(b)=W-K(a+Db),\qquad H_2(b)=W\log[u/(a+Db)] .
```
$`H_i(b)-aA_0(1-b)`$ 取端点 $`0,1`$ 即可。$`H_i(b)+2a\log b`$ 的最大值分别在
```math
 b_1=\min\{1,2a/(KD)\},\qquad
 b_2=\min\{1,2a^2/[D(W-2a)]\}.
```
这是由各自一阶导数的符号得到，$`W\gt2a`$。第二函数所得上界再减退费下界。由此 (7) 无须抽样 $`b`$。

[复算脚本](verify_seven_next_small.py)只复用原库的定向整数区间算术。表中为 (7) 左减右的认证下界，均向下截断。

| 闭区间数 | $`\lambda=1/(1+A_0)`$ | $`\lambda=1/2`$ |
|---:|---:|---:|
| 430 | .076749004249 | .174575890978 |
| 860 | .098130990526 | .177031252069 |
| 1720 | .099464084929 | .178257000499 |

~~~sh
python -B verify_seven_next_small.py
python -B verify_seven_next_small.py --refine 2
~~~

故 (1) 在所述范围内成立。本页不单独解决大相对价段，也没有在两份取完期望的报价之间逐点择优。
