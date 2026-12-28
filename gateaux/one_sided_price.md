# 一个单侧方向，给七点分组重新定价

[加托研究入口](README.md) · [数学考古首页](../README.md)

[有理核验](one_sided_price.py) · [输出](one_sided_price.txt) · [旧方向算子](directional_certificate.md) · [任意支撑协方差界](arbitrary-compression.md)

把读数都放大一百万倍。假设平均读数为 690，而且每一处读数都不超过 700。即使允许某处是巨大的负数，**按原质量算，到 700 的平均绝对距离仍然只有 10**。均方距离则未必小。这就是本篇选择逐项开平方、再求平均的原因。

下面从极值条件找到这样一根有单侧上界的方向，并在这根方向上加价，换取其余方向同时降价。加托问题的结论是：**在任意固定有限清单上，若最大投影差超过千分线，则每一份使投影差最大的概率都满足 $`z<0.001990`$（原单位）。** 没有位置数、正负号或变号次数的条件。把投影换成恒等算子也行：如果这份清单的最大**真差**越线，每份真差极值配重均有 $`\|Up\|<0.001990`$（原单位）。不是说每份投影差越线的概率都必须满足此式，更不是说投影差已经全段过关。这一推导不需要先检查八点面。

## 1　记号和一根单侧方向

下文把响应和长度放大 $`10^6`$，概率不变。令 $`u_i=\pm 10^6 V(t_i)`$，$`0\le t_i\le128`$。$`P_0`$ 为投到格号 $`0,8,24,43,63,84,103,120,128`$ 的九个响应所张空间的正交投影。取任意正交投影 $`P\succeq P_0`$，例如 $`P=P_0`$ 或 $`P=I`$。置 $`Y_i=Pu_i`$，$`\mu=Up=\sum p_i u_i`$，$`z=\|P\mu\|`$。$`C_7(p)`$ 为十六轮定义的非负七点分组最小总模。置

```math
 T=1000,\qquad Z=1990,\qquad A=2343.06,\qquad G=493 .
```

取[第十六轮](directional_certificate.md)保证存在的真实正交轴及其价格算子 $`H`$，在 $`P_0`$ 内的降序特征值为 $`h_0=1,h_1,\dots,h_8`$，在外面为 1。令 $`S=\sqrt{I-H}`$。旧界给出

```math
 \langle Hu_i,u_i\rangle\le A^2,\qquad
 C_7(q)\le\sqrt{A^2+\|SYq\|^2}\quad(q\ \text{为概率}).
```

下文可限制到原九维空间与所有 $`u_i,Y_i`$ 合张的有限维空间，它在 $`P,H`$ 作用下都不变。

在概率单纯形上取 $`C_7(p)-z`$ 的最大点，记最大值为 $`\delta`$。存在性见[十三轮 §4](local-peak-and-nine-runs.md)。反设 $`\delta>T,\ z\ge Z`$。由 $`(T+z)^2<A^2+z^2`$ 得 $`z<2245`$。此时[九轴回归](projection_regression.md)给出

```math
 \|(I-P)\mu\|\le\|(I-P_0)\mu\|\le465.883+0.012\|P_0\mu\|
 \le465.883+0.012z<G .
```

这是对合向量的估计，不对单列使用。只保留 $`p_i>0`$ 的项。从此 $`q`$ 也只用这些项。令 $`g=P\mu/z`$，取凸函数 $`C_7`$ 在 $`p`$ 的仿射下支撑。下支撑减投影模在 $`p`$ 也取极大，沿概率切面求导并用 $`p`$ 定常数，得

```math
 T+\langle g,Yq\rangle <\delta+\langle g,Yq\rangle
 \le C_7(q)\le\sqrt{A^2+\|SYq\|^2}.
```

**由每个 $`q`$ 一个上界，转成所有点共用一个方向。** 存在 $`w_0\in\mathbb R`$ 和 $`w\in\mathrm{ran}P`$，$`w_0^2+\|w\|^2\le1`$，使

```math
 \langle v,Y_i\rangle\le b,\qquad v=g-Sw,\qquad b=Aw_0-T .\tag{1}
```

的确，单位球经仿射映射得到向量 $`(Aw_0+\langle Sw,Y_i\rangle-T-\langle g,Y_i\rangle)_i`$ 的紧凸集。若它与非负正交象限不交，严格分离向量可取非负，归一后为某个概率 $`q`$，将与上式平方根的对偶范数写法矛盾。

置

```math
 \gamma=\langle g,Hg\rangle,\quad
 m=\langle v,P\mu\rangle=z(1-\langle g,Sw\rangle)\ge0,\quad d=b-m .
```

于是 $`b\ge d\ge0`$，$`\sum p_i|\langle v,Y_i\rangle-b|=d`$，而且

```math
 d\le\sqrt{A^2+z^2(1-\gamma)}-z-T
 \le\sqrt{A^2+Z^2(1-\gamma)}-Z-T . \tag{2}
```

第一步用 $`\|Sg\|^2=1-\gamma`$ 在标量加向量的直和上作 Cauchy，第二步用单调性。特别地 $`\gamma<0.14`$，$`d<84.10`$。

## 2　沿这根方向加价，其他方向降价

对任意价格算子 $`K\succ0`$，若它对相关空间上所有协方差 $`\Sigma`$ 满足 $`F_7(\Sigma)\le\mathrm{tr}(K\Sigma)`$，其中 $`F_7=e_7/e_6`$，则

```math
 C_7(p)^2\le\|\mu\|^2-\langle K\mu,\mu\rangle+
 \left(\sum_i p_i\sqrt{\langle Ku_i,u_i\rangle}\right)^2 .\tag{3}
```

先用[任意点数协方差界](lorentz_descent.md)展开中心化二阶矩，可得末项为加权平方平均的版本。再将各列除以 $`a_i=\sqrt{\langle Ku_i,u_i\rangle}`$，质量乘 $`a_i`$ 后统一归一。合力和分组总模在归一前不变；乘回总量平方得到 (3)。见[十五轮 §4](energy_budget.md)的逐列缩放。这里不要求 $`K\preceq I`$。

取 $`K=\rho H+c vv^\top`$，$`0<\rho<1,\ c>0`$。设它符合 (3) 的谱条件。由实函数 $`\sqrt{\rho A^2+c t^2}`$ 的 Lipschitz 常数不超过 $`\sqrt c`$，

```math
 \sum p_i\sqrt{\langle Ku_i,u_i\rangle}
 \le \sqrt{\rho A^2+c b^2}+\sqrt c\, d .
```

把 $`-\langle K\mu,\mu\rangle`$ 中的 $`-c m^2`$ 一并算回，用 $`m=b-d`$，

```math
 C_7(p)^2\le z^2-\rho z^2\gamma+(1-\rho)G^2+\rho A^2
        +2d\left(\sqrt{c\rho A^2+c^2 b^2}+cb\right).
```

故定义

```math
 E=T^2+2TZ+\rho Z^2\gamma-\rho A^2-(1-\rho)G^2 .
```

只要 $`E>0`$ 且

```math
 \frac1c\ \ge\ \frac{4bd}{E}+\frac{4\rho A^2d^2}{E^2}, \tag{4}
```

末项就不超过 $`E`$（平方移项即可），得 $`C_7(p)\le z+T`$，矛盾。下一步要证明这样的 $`c`$ 能付够七点分组。

## 3　谱上只需补起一个价格

以[旧表](double_energy.json)的倒特征值比例 $`r_1,\dots,r_8`$ 为起点，只改 $`r_1,r_3`$，记改后为 $`r_i'`$。在八个正数 $`1/r'_i`$ 并补零的谱上对 $`F_7`$ 取切平面。令 $`L=e_1(r'),\,D=e_2(r')`$，按旧公式，八个正谱方向的切面价和每个零谱方向的价是

```math
 h_i'=\frac{(r_i')^2[L(L-r_i')-D]}{D^2},\qquad
 h_0'=1-\frac{L e_3(r')}{D^2}.
```

后式来自 $`(e_6^2-e_7 e_5)/e_6^2`$。因为 $`e_6>0`$，在补零处仍可求导。由凹性、齐次性及迹重排，只要 $`K`$ 的最小八价分别不低于 $`h_8',\ldots,h_1'`$，其他价不低于 $`h_0'`$，就能用 (3)。

取

```math
 \rho=\max_{i=1,\ldots,8,\ i\ne3}\frac{h_i'}{h_i},\qquad \nu=h'_3 .
```

程序检验新价格依次递减，$`1>\rho\ge h_0'\ge h_1'`$，并且 $`\rho h_2>\nu>\rho h_3`$。令 $`n=\mathrm{rank}P`$（只在上述有限维空间上计算）。在 $`P`$ 内看降序特征值，前 $`n-8`$ 个统一标号 0，其后依次编号 $`1,\ldots,8`$。加正项 $`cvv^\top`$ 不会降低任何一项，故仅编号 3 可能还不够。在 $`P`$ 外的价格都是 $`\rho`$。

令 $`R=(\nu I-\rho H|_{\mathrm{ran}P})^{-1}`$。若

```math
 \boxed{\qquad v^\top Rv>\frac{4bd}{E}+\frac{4\rho A^2d^2}{E^2},\qquad} \tag{5}
```

就在两边中间取 $`1/c`$，有 (4) 且 $`c\,v^\top Rv>1`$。此时 $`R^{-1}-cvv^\top`$ 的行列式与原来异号，负特征值个数只能增加一，故由 $`n-6`$ 个变为 $`n-5`$ 个（原九维情形即由三个变为四个）。这正是 $`K`$ 在 $`P`$ 内的编号 3 价格超过 $`\nu`$。注意 $`R`$ 本身不正定；没有把负项略去。

## 4　四十四个有理小盒

只需控制 $`\gamma,d`$。对每盒选择 $`r'`$ 和三个常数 $`\omega\ge0,\ B>0,\ C\ge0`$。对九个旧价格 $`h=h_i`$（$`h_0=1`$ 允许重复）记 $`k_h=1/(\nu-\rho h)`$，检验 $`B+k_h(1-h)>0`$，取

```math
 J=\min_h\left\{k_h+\omega h-\frac{(k_h+C)^2(1-h)}{B+k_h(1-h)}\right\}.
```

按轴配方，在价格为 $`h`$ 的特征空间上展开 $`\|g^{(h)}-\sqrt{1-h}\,w^{(h)}\|^2`$ 后求和（上标表示正交分量），得到

```math
 \begin{aligned}
 v^\top Rv+\omega\gamma
 &\ge J\|g\|^2-B\|w\|^2+2C\langle g,Sw\rangle\\
 &\ge J-B+B w_0^2+2C\left(1+\frac{T+d-Aw_0}{Z}\right).
 \end{aligned}
```

末步用 $`m=Aw_0-T-d\ge0`$，故用 $`Z`$ 代替 $`z`$ 取下界。

扣去 $`\omega\gamma`$ 以及 (5) 右端。对实际的 $`w_0`$，$`b=Aw_0-T\ge0`$，所得下界分别关于 $`d`$ 和 $`\gamma`$ 凹：前者为凹二次式，后者用了 $`E>0`$ 时 $`-1/E,-1/E^2`$ 的凹性。因此在矩形四角全正就够。每个角再对 $`w_0`$ 在整条实轴取最小，须验的只是

```math
 J-B-\omega\gamma+2C(1+(T+d)/Z)+4dT/E
 -4\rho A^2d^2/E^2-\frac{A^2}{B}(C/Z+2d/E)^2>0 .\tag{6}
```

按 $`\gamma`$ 从 0 到 0.14 分十档，各档由 (2) 在左端取得 $`d`$ 上界，再分成 3、4 或 6 个等长子区间。表中每个盒子只用固定的五个参数，与未知原料无关。全部 176 个角上 (6) 的左端大于 $`0.00081206`$。[程序](one_sided_price.py)复用原来的有理价格函数，检查 (2) 的覆盖、所有谱次序、分母正性及 (6)，不重跑旧曲线核验。Python 标准库：

~~~powershell
python -I -B -OO -X utf8 ./one_sided_price.py
~~~

**能复用的部分。** 只要有一张逐点能量表、一个投影外余长界和允许改价的谱条件，就可以先由极值给单侧上界，再按 (3)–(5) 做一次检验。单侧条件在逐项平方平均里未必管用，却能直接控制开方后的平均。这是本线对分组问题的推演，不是原稿中的论断。
