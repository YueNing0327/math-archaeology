# 保留低维齐次行：任意维的弱自身保证，五维的强自身保证

以下是针对项目加权等周模型的独立推导。沿用[四维完整定理](../../cross-scale/theorem.md)、[五维位置价与交换判据](../../recursive-transfer/theorem.md)及其中的已证引理。没有假定一般 $`p_5=R_5`$，也没有假定 $`p_n=R_n`$。本页的解析论证无需新的数值近似；旧引理中的计算机辅助部分仍是依赖。

**结论。**

1. 任意维，一张切向行可同时拆出一份真正的低维齐次行、一份不扣角度的位置投影和一份只读正端点总数的价格。保留低维行的比例不是单点，而有显式区间。若各行保留的内部流能一起平衡，直接使用低一维定理，其余项可按任意维已证的无角度路径处理。即使不平衡，末边每个额外正端点也能留下 $`8/5`$ 份流价吸收角度。**任意维、任意严格正平衡边际表都有一整族弱自身实现**，见 §3.2，不需要任何未决的低维结论。
2. 五维中不必要求全部可保留的低维行直接平衡。先抽尽一张低维行，**余图每个内部四环都至少含一条不扣角度的边**。因此只要补证三条 $`A^*`$ 加一条纯投影 $`B`$ 的四环，不需要四条 $`A^*`$ 同时承受角度损失。下文给出能直接重算的余图判据。
3. 任意严格正平衡五维边际表 $`q`$，无论有向四环多强，对每个 $`1\lt p\le R_5`$，**该表都有一整族强自身实现保证最优盒**。一个显式充分条件是归一化后
   $`a_{ii}^{1/p}\ge 22C Q_i`$，其中
   $`Q_i=\sum_{j\ne i}q_{ij}`$，$`C=(\max_{i\ne j}q_{ij})/(\min_{i\ne j}q_{ij})`$。
   这不是对同一 $`q`$ 的每一种实现的断言。
4. 对[原未决示例](../../recursive-transfer/theorem.md)「单位有向四环加任意 $`\epsilon\gt0`$ 全图双向底流」，以四环上相同的自身系数实现时，**所有五个法向均通过**，不必把自身系数放大。对每个固定 $`\epsilon`$，还包括这些表的一个相对开邻域。

## 1. 整行比较：可保留的齐次部分

最优盒归一为单位盒，固定法向 $`k`$ 并取网格并 $`S\subset(0,1)^{n-1}`$，$`V=|S|`$。切向行 $`i`$ 写成
```math
w(s,u,y)=(a s^p+b u^p+\sum_{j\ne i,k}a_j y_j^p)^{1/p},
\quad s=x_i,\quad u=x_k,\qquad
v(s,y)=w(s,s,y).
```
本篇取严格正系数、$`n\ge3`$、$`p\gt1`$。原行在 $`s=1`$、其他坐标独立均匀处取 $`F=\mathbb Ew,\ G=\mathbb E\partial_s w,\ q_j=\mathbb E U_j\partial_j w`$，固定方向边际为 $`q_k`$。带星号的是对 $`v`$ 用同一定义重算。以下 $`j`$ 只跑内部方向。置
```math
d_j=q_j-q_j^*,\quad \rho_0=\frac{a}{a+b},\quad c=(a+b)^{1/p}.
```
把 $`U_k`$ 换成 1 只会压低其他方向的偏导，故 $`d_j\ge0`$。对 $`u\,w(1,u,y)`$ 积分求导并用齐次性可得
```math
F^*=F+q_k,\qquad G^*=G+2q_k+\sum_j d_j,\qquad
\rho_0 G^*\le G<G^*< c .
```
最后一行的第一处比较来自 $`\rho_0\partial_s v(1,y)=\partial_s w(1,1,y)\le\partial_s w(1,U_k,y)`$。

设每根 $`s`$ 线有 $`N(y)`$ 个正端点，零端不计；$`\mathcal N=\int N`$。$`W_w`$ 是真实端点按 $`w(s,1,y)`$ 计价的总和，$`W_v`$ 按 $`v(s,y)`$ 计价。定义
```math
\alpha^-=\max\left(0,\frac{\rho_0 c-G}{c-G^*}\right),\qquad
\alpha^+=\frac{G}{G^*}.
```
则 $`\alpha^-\le \rho_0\le\alpha^+\lt1`$。对任意 $`\alpha\in[\alpha^-,\alpha^+]`$，有
```math
\boxed{\begin{aligned}
W_w-GV\ \ge\ &2q_k\mathcal N+\alpha(W_v-G^*V)\\
 &+(1-\alpha)\int N(y)[v(1,y)-G^*]\,dy+\sum_j d_j\mathcal N .
\end{aligned}}\qquad (1)
```

证明：$`0\le s\le1`$ 时，
$`\partial_s w(s,1,y)\le\rho_0\partial_s v(s,y)`$ 且 $`0\le\partial_s v(s,y)\le c`$。
于是
```math
\partial_s[w(s,1,y)-\alpha v(s,y)]
 \le(\rho_0-\alpha)_+ c\le G-\alpha G^*=:\kappa .
```
特别地 $`\kappa\ge0`$。从 $`s`$ 积到 1 后在全体正端点相加。每根线上正端点坐标和不小于占据总长，所以
```math
W_w-\alpha W_v\ge(1-\alpha)\int N v(1,y)\,dy-\kappa(\mathcal N-V).
```
重排即 (1)。$`\alpha=\rho_0`$ 时与[单下游行的幂平均](../../cross-scale/internal.md)同方向；这里允许**多输入**，并且给出更大的可用区间。区间外没有声称必定失败。

## 2. 投影部分的统一报价

用 $`D_i=\{N\gt0\}`$、$`E_i=\{N\ge2\}`$，$`\mathcal N_i=|D_i|+M_i`$，$`M_i`$ 为第一堵墙以外的正端点总投影。为免与一维函数混淆，记
```math
B_{ij}=\mathcal B_j(D_i)+\mathcal B_j(E_i),\qquad
A^*_{ij}=B_{ij}-\mathcal T^*_{ij}.
```
这里 $`\mathcal B`$、$`\mathcal T^*`$ 使用[位置行证明 §§1、5](../../binary-transfer/rank-chain.md)的原坐标和折扣核。由该文 (3) 对各层 $`\{N\ge r\}`$ 求和，
```math
\int N[v(1,y)-G^*]\ge\sum_j q_j^* B_{ij}.
```
单位区间上每条集 $`J`$ 满足 $`\int_J y+|J|^2/2\le |J|`$，所以 $`\mathcal N_i\ge B_{ij}`$。由同一文 (6) 及每条坏线的第二正端点，
```math
W_v-G^*V\ge\sum_j q_j^* A^*_{ij}.
```
三笔价格分别用于已经分开的项，并非给原行的不同出边自行挑选下界。

对每一行各选 $`\alpha_i`$，再选 $`0\le s_i\le\alpha_i`$ 使 $`h_{ij}=s_i q^*_{ij}`$ 在 $`I=\{1,\dots,n\}\setminus\{k\}`$ 上平衡。若这些齐次行 $`s_i v_i`$ 在单位盒上对所有形状已知最优，则
```math
\sum_{i\in I}s_i(W_{v_i}-G_i^*V)\ge V\sum_{i,j\in I}h_{ij}.\qquad (2)
```
理由：$`h`$ 平衡保证单位盒在低维盒中驻定，从对数边长凸性即为最优。把 $`S`$ 沿所有坐标反射，零处无墙，端点和与体积同乘 $`2^{n-1}`$，套低维定理。$`s_i=0`$ 的平衡情形由于内部全正，只能全部为零，此时 (2) 直接成立。

余图 $`\bar q=q-h`$ 保留全部法向边，仍然平衡。每条内部边分成两种可独立使用的非负份额：
```math
\begin{array}{c|c}
\text{份额}&\text{每份的报价}\\ \hline
(\alpha_i-s_i)q^*_{ij}&A^*_{ij}\\
(1-\alpha_i)q^*_{ij}+d_{ij}&B_{ij}
\end{array}\qquad (3)
```
每条 $`i\to k`$ 仍有 $`2\mathcal N_i`$ 的单价。法向行本人尚未动用。

## 3. 任意维的无角度出口

以下 $`n\ge4`$。若能取 $`s_i=\alpha_i`$ 使 $`h`$ 平衡，而且 (2) 对这组行可用，所有余图内部边都是 $`B`$。此时对 $`p\le R_n`$ 该面全部通过。理由是 $`B_{ij}`$ 至少有[有限维行定理 §7](../../finite-threshold/finite-rows.md)式 (15) 的两份截长平方，$`\mathcal N_i\ge |D_i|+|E_i|`$。该文 §§1–6 的证明只需这些价格和未动用的法向行，沿余图简单环即可付清，内部平衡子流已按 (2) 单独付清。这里不需要同时让同一单位法向流接受两个不同的核。

平衡条件是一个区间交。令 $`t_i^*=\sum_{j\in I}q^*_{ij}`$，$`P_{ij}=q^*_{ij}/t_i^*`$，$`\pi`$ 为其唯一平稳概率行向量（有限不可约链）。设
```math
\lambda_-=\max_i\alpha_i^- t_i^*/\pi_i,\qquad
\lambda_+=\min_i\alpha_i^+ t_i^*/\pi_i .
```
当且仅当 $`\lambda_-\le\lambda_+`$，可从区间选 $`\lambda`$，取 $`s_i=\alpha_i=\lambda\pi_i/t_i^*`$。此处的充要只针对本次完整抽取。若任意维中选择的每个降维实例继续通过此法，直至已证维数，就得到可递归检查的充分条件；不能把未知的低维最优性当作前提后再宣布全维解决。

### 3.1 任意维保留 $`8/5`$ 份末边单价，吸收未平衡的角度

现在允许第 2 节中 $`s_i\lt\alpha_i`$。令 $`\widehat q^*_{ij}`$ 表示按合并行 $`v_i`$ 重算的[位置行角度系数](../../binary-transfer/rank-chain.md) §1，$`0\le\widehat q^*_{ij}\le q^*_{ij}`$。不把它放大到 $`q^*_{ij}`$，余图中指向自由点 $`j`$ 的总角度费至多
```math
 \kappa_p M_j\sum_{i\in I\setminus\{j\}}(\alpha_i-s_i)\widehat q^*_{ij},
 \qquad \kappa_p=(p-1)(p+1)^{-1-1/p}.
```
这是因为原核在尺度 $`x_i\le1`$ 上仅对坏 $`j`$ 线收费，且至多 $`x_i\max_{0\le v\le1}(1-v)\omega_p(v)=x_i\kappa_p`$；$`|E_j|\le M_j`$。折扣核更小。这里可以直接用原核。于是对 $`n\ge4,\ 1\lt p\le R_n`$，只要被抽出的行满足 (2)，一个充分条件为
```math
\boxed{\displaystyle
\kappa_p\sum_{i\in I\setminus\{j\}}(\alpha_i-s_i)\widehat q^*_{ij}
\le \frac85 q_{jk}\qquad (j\in I).}\qquad (3a)
```
特别地可取所有 $`s_i=0,\ \alpha_i=\alpha_i^-`$，这时 (2) 为空，不需要假设任何低一维定理，也不限制环长。此检验可与平稳抽取或分层递归结合；对固定 $`s_i`$ 取 $`\alpha_i=\max(s_i,\alpha_i^-)`$ 即可。

证明剩下的纯投影和法向费用仍够用。沿用[有限维行定理 §§1–6](../../finite-threshold/finite-rows.md)的 $`L_j=f\exp(-\delta/f)`$ 与截断比值函数 $`\Phi`$，其中 $`f`$ 为一根非空 $`j`$ 线的真实长度，
```math
\delta\le\min(f\log2,(1-f)/6),\quad
\Phi(r)\le r,\quad \Phi(r)=4[1+\log(r/4)]\quad(r\ge4).
```
该证明的末边只需按占据点支付 $`\Phi(2/L_j)`$：高段本来就用它；低段所需的 $`2-q\log L_j`$（$`1\le q\le2`$）不超过 $`2-2\log L_j`$，再用 $`\Phi(e^t)`$ 在 $`t=\log2`$ 的支撑直线即可。好线 $`\delta=0`$，故 $`f\Phi(2/L_j)\le2`$。坏线有更强的统一界
```math
 f\Phi(2/L_j)\le 12/5 .
```
确实，$`f\ge1/2`$ 时左边至多 $`2e^{1/6}\le12/5`$。$`f\le1/2`$ 时 $`2/L_j\ge4`$，故左边至多
```math
4f\left[\frac56+\log\frac1{2f}\right]+\frac23
\le 2e^{-1/6}+\frac23\le\frac{12}7+\frac23<\frac{12}5 ,
```
中间在 $`f=e^{-1/6}/2`$ 取极大。于是 $`N\ge2`$ 时 $`2N-12/5\ge(8/5)(N-1)`$，好线也有对应的零余量。积分得
```math
2q_{jk}\mathcal N_j\ge q_{jk}\int_S\Phi(2/L_j)+\frac85 q_{jk}M_j.
```
按 (3a) 先用最后一项付掉所有内部角度费，再由有限维行定理支付余图全部基准和法向损失。两种核没有混用：法向单独沿用该文的删补价，切向位置核在应用该文之前已付清。此处计入第二堵墙的内部投影与末边的 $`2q_{jk}\mathcal N_j`$ 在 (1) 中分别出现，未重复使用。

### 3.2 任意维、任意边际表的弱自身保证

在 (3a) 中取 $`s_i=0`$、$`\alpha_i=\alpha_i^-`$。写 $`\gamma=1-1/p`$。由[位置行角度系数的积分定义](../../binary-transfer/rank-chain.md) §1，先对参数 $`v`$ 积分即得 $`\gamma\sum_j\widehat q_{ij}^*=c_i-G_i^*`$，这里 $`c_i=(a_{ii}+a_{ik})^{1/p}`$。从而
```math
\gamma\alpha_i^-\sum_j\widehat q^*_{ij}
  =[\rho_{0,i}c_i-G_i]_+
  =\left[\frac{a_{ii}}{(a_{ii}+a_{ik})^\gamma}-G_i\right]_+
  =:e_{ik}\le a_{ii}^{1/p}.
```
$`e_{ik}`$ 恰是[旧自身导数检验 §7](../../finite-threshold/finite-rows.md)式 (14) 的违反量。由于 $`\kappa_p/\gamma=p(p+1)^{-1-1/p}\lt1`$，两个依次较粗的全维充分条件是
```math
\begin{aligned}
&\frac{\kappa_p}{\gamma}\sum_{i\notin\{j,k\}}e_{ik}\ \le\ \frac85 q_{jk}
     &&\text{对一切 }j\ne k;\quad\text{或}\\
&\boxed{\displaystyle\sum_{i\notin\{j,k\}} a_{ii}^{1/p}\ \le\ \frac85 q_{jk}}
     &&\text{对一切 }j\ne k.
\end{aligned}
```
前者允许多行同时不满足旧检验；后者只用边际和自身单价。由 §5 末段的任意维实现论证，给定任何严格正平衡边际表，逐行选取
$`0\lt a_{ii}^{1/p}\le 8\min_{j\ne k}q_{jk}/[5(n-2)]`$
即可实现一族严格正系数表；对 $`n\ge4,\ 1\lt p\le R_n`$，其中每一张都通过所有面片。这里没有给定同一张原始表再把 $`p`$ 变化；量词是先固定 $`p,q`$。低维 $`n=3`$ 已有完整定理，$`p=1`$ 亦另有线性证明。

### 3.3 还可保留中间边的一份截长折减

在 §3.1 令 $`X_j=\sum_{i\in I\setminus\{j\}}(\alpha_i-s_i)\widehat q^*_{ij}`$、$`Y_j=\sum_{i\in I\setminus\{j\}}\bar q_{ij}`$。取有限维行定理中的 $`d`$（$`n=4,5,\ge6`$ 分别为 $`1/8,3/20,1/6`$），并令
```math
\eta=\min\left(\frac{\log2}{p-1},\frac d\gamma\right).
```
则 (3a) 还可换成较弱的条件
```math
\boxed{\displaystyle\kappa_p(X_j-\eta Y_j)_+\le\frac85 q_{jk}\quad(j\in I).}\qquad (3b)
```
理由是 $`\Phi(e^t)`$ 斜率至少为 1，有限维行定理 (2) 的第一处不等式给每份 $`B_{ij}`$ 留下
```math
\int_S[\Phi(\ell_j/L_i)-\Phi(L_j/L_i)]\ \ge\
\int_S\log(\ell_j/L_j)=\int\delta(I_j)\,dx_{\widehat j}.
```
对每个初段 $`J=(0,u)`$、每个截线 $`I`$ 及任意尺度 $`x\gt0`$，原核满足
```math
K^x(I)\le\gamma |J\setminus I|+(p-1)|I\setminus J| .
```
确实，$`J`$ 内空点用 $`\omega\le\gamma`$；$`J`$ 外空点用 $`\omega(v)\le(p-1)v`$，交换积分后每个右侧占据点最多看到 $`x`$ 长的空点。这一比较与截断 $`I\cap(0,x)`$ 相容。在 $`u`$ 上最小化得 $`\eta K^x(I)\le\delta(I)`$。因此射向 $`j`$ 的每份角度费同时受 $`\int\delta(I_j)/\eta`$ 和 $`\kappa_p M_j`$ 控制。先以 $`Y_j\int\delta(I_j)`$ 支付至多 $`\eta Y_j`$ 份，再用末边余额付余下的份额，即得 (3b)。没有把超出 $`\eta Y_j`$ 的同一份角度费计两遍。

## 4. 五维：先抽满一行，再在余图上重算旧判据

令 $`n=5,\ 1\lt p\le R_5`$，因 $`R_5\lt R_4`$，[四维定理](../../cross-scale/theorem.md)无条件给出 (2)。即使第 3 节的区间不交，也可取
```math
\lambda=\lambda_+,\qquad s_i=\lambda\pi_i/t_i^*,\qquad
\alpha_i=\max(s_i,\alpha_i^-).
```
此时至少一个点 $`e`$ 满足 $`s_e=\alpha_e=\alpha_e^+`$，所以 (3) 中 $`e`$ 行**所有剩余出边都只用 $`B`$**。

在余图上计算
```math
\bar U_k=\max_{(a,b,c,d)}
[\bar q_{da}-\bar q_{ac}-\bar q_{ad}-\bar q_{bd}
-\bar q_{kb}-\bar q_{kc}-\bar q_{kd}]_+ ,
\qquad r_k=\min_{j\ne k} q_{jk}.
```
这里枚举四个自由方向的排列。注意 $`\bar q_{jk}=q_{jk}`$。可以把 (3) 两种价格均放小成 $`A^*`$，按[五维定理 §§2–3](../../recursive-transfer/theorem.md)的证明，在这张新的平衡图上使用原有的法向核、路径、短环、四分之一额外端点估计。该证明在报价之后只用流量平衡、报价本身与几何量，**不需要**再用 $`\bar q`$ 重造一组幂根行。于是
```math
\mathcal D_k(S)\ge\sum_{i\in I}(2q_{ik}-\bar U_k/4)M_i .
```
故 $`\bar U_k\le8r_k`$ 足够。它可以与未抽取的原判据 $`U_k\le8r_k`$ 取并；没有声称每一张表都满足 $`\bar U_k\le U_k`$。

更精确地，若不放小 $`e`$ 行，余图中每个纯内部四环都经过 $`e`$，且这一行从不扣角度。因此五维的一个单独充分目标是：对任意四维网格并 $`S`$、$`1\lt p\le R_5`$，证明
```math
\boxed{B_{12}+A^*_{23}+A^*_{34}+A^*_{41}\ge4|S|.}\qquad (4)
```
在 (4) 中 $`B_{12}`$ 保留第二堵墙；其与 $`A^*_{12}`$ 的差正是 $`\mathcal T^*_{12}`$。该目标**本篇没有证明**。同一抽取在任意维也保证余图中覆盖全部自由点的简单环至少有一条 $`B`$ 边；更短环未必经过该点，且一般维的混合路径也须另证。

## 5. 任意边际表的强自身实现

记 $`t_i=\sum_{j\in I}q_{ij}`$。余图最小四环量不超过任意一点的内部出流，因为每个内部四环用该点一次。对第 4 节的饱和点 $`e`$ 有
```math
\bar U_k\le t_e-\alpha_e^+ t_e^*
  =\sum_j d_{ej} +(2q_{ek}+\sum_j d_{ej})\,t_e^*/G_e^*.\qquad (5)
```
这既是直接可算的逐行上界，也能用系数比放宽。

固定一行，除以自身单价 $`a_{ii}^{1/p}`$ 后写自身系数为 1，法向系数为 $`b`$，其余和为 $`Y`$，$`\tau=b+Y`$。全部边际与 $`G`$ 同比缩放，不影响下面的比值。因 $`u\mapsto(1+u)^{-\gamma}`$ 在 $`u\ge0`$ 上斜率绝对值至多 $`\gamma=1-1/p`$，
```math
\sum_j d_j\le\gamma bY/(p+1),\qquad
q_k\ge b(1+\tau)^{-\gamma}/(p+1),\qquad
t^*/G^*\le Y/(1+b).
```
最后一式是把 $`\sum_j a_j U_j^p`$ 逐点放大为 $`Y`$。若 $`\tau\le1`$，前两式给 $`\sum d_j\le2\tau q_k`$。代入 (5) 得
```math
t_e-\alpha_e^+t_e^*\le (4\tau_e+2\tau_e^2)q_{ek}\le6\tau_e q_{ek}.\qquad (6)
```
因而只需在每张待测面使所有可能饱和的行满足 $`\tau_i\le1`$ 且 $`6\tau_i q_{ik}\le8r_k`$。特别地，取
$`C=\max_{i\ne j} q_{ij}/\min_{i\ne j} q_{ij}`$，若每行 $`\tau_i\le1/C`$ 即可。

反过来，仅用预定的 $`q`$ 也能保证此小比值。原行 $`Q_i=\sum_{j\ne i}q_{ij}`$ 满足
```math
\frac{Q_i}{a_{ii}^{1/p}}
  \ge\frac{\tau_i}{(p+1)(1+\tau_i)^\gamma}.
```
右端对 $`\tau_i`$ 严格递增。当 $`\tau_i\ge1/C`$ 时，因 $`p\le R_5\lt10`$，该下界严格大于 $`1/(22C)`$。所以
```math
\boxed{a_{ii}^{1/p}\ge 22 C Q_i\quad\text{对所有 }i}
```
保证所有面通过。这里使用的是归一化后**自身项的单价**，不是自身导数 $`G_i`$。

可实现性：给定严格正平衡的 $`q`$ 与任意所需的自身单价 $`c_i\gt0`$，逐行最小化
```math
\mathbb E(c_i^p+\sum_{j\ne i}e^{p z_j}U_j^p)^{1/p}
          -\sum_{j\ne i}q_{ij} z_j .
```
最大坐标趋向正无穷时指数项至少为其指数的一半；最大坐标有界而某坐标趋负无穷时，正边际使线性项趋正无穷。故极小点存在。第一项是对逐坐标严格凸的指数映射复合正象限单调凸范数后取期望，因全部 $`U_j\gt0`$ 几乎处处而严格凸，故解唯一。驻点方程正给出所需边际。全表平衡使单位盒已归一化。这也证明固定 $`q`$、固定各 $`c_i`$ 的实现服从这些数据的置换对称性。

## 6. 强四环与任意小双向底流

在 $`1,2,3,4`$ 组成的单位有向四环外，所有五个点的有序异点对上均加 $`\epsilon\gt0`$。给定 $`p`$，令前四行自身单价相等，最后一行任取正值，用第 5 节构造实现。

* 检验 $`k=5`$。四个内部行在循环置换下互换，故 $`\rho_{0,i}`$ 都相等，$`q^*`$ 循环对称，$`\rho_{0,i}q^*_{ij}`$ 平衡。取 $`\alpha_i=s_i=\rho_{0,i}`$。第 3 节的余图全用无角度边；也可直接按五维旧法处理经过法向的路径，内部环用主投影 $`B_{ij}\ge\int_S\ell_j/\ell_i`$ 逐点算术几何平均。对比原判据 $`U_5=(1-5\epsilon)_+`$，在 $`\epsilon\lt1/13`$ 原来的 $`8\epsilon`$ 仍不够。
* 检验 $`k=1,2,3,4`$。原四环已经经过 $`k`$，全图双向底流可拆成二点环，故这些面原来就有 $`U_k=0`$。

每个固定 $`\epsilon\gt0`$ 还有稳定性：第 1 节 $`\rho_0 G^*\lt G`$ 严格成立，故 $`\alpha^-\lt\rho_0\lt\alpha^+`$，第 3 节的区间交有正宽度。正系数下各积分和有限不可约平稳向量连续，区间交在小扰动下仍存在；其他面 $`U_k=0\lt8r_k`$ 也有严格松弛。这里只说在归一化平衡表中的相对开邻域，**不**断言对 $`\epsilon\downarrow0`$ 有同一个邻域。

## 7. 证明与未决的边界

以上条件是同一指数和同一张归一化表上的保证，不是任意给定原始系数在改变指数后自动不变。五维之外，完整抽取需保证被抽的低维表本身合格；若不能完整抽取，除了最长环缺一笔角度外，余图仍可能有未经处理的较短内部环。未证明 (4)，也未得到任意维等式或其反例。

[独立验算脚本](verify_homogeneous.py)以有理数据检查抽取、平衡、四环上界和端点恒等式的代数，另以浮点抽样检验末边截断和角度界。合成流量只用于代数检查，不声称每个独立指定的 $`q^*,G^*`$ 都能由同一张实际权表实现。它不取代连续参数的证明。
