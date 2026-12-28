# 把七点袋的均值平移，再沿同一根轴压缩

[有理核验](translated_bound.py) · [参数](translated_bound.json) · [输出](translated_bound.txt) · [上轮单侧方向](one_sided_price.md)

先在纸上画一个开口朝右的抛物线。横坐标为 $`s`$，纵向距离为 $`r`$，曲线满足 $`r^2=1+2s`$。把一切点向左平移 4，再把横坐标除以 3。原来在抛物线上方、满足 $`r^2>1+2s`$ 的点，变换后到原点的距离满足

```math
 \sqrt{r^2+(s-4)^2/9}>|s+5|/3 .
```

右边去掉绝对值后是线性的。**因此一整套袋的平均长度有下界，只要知道平均横坐标，不必逐袋追踪。** 上界则换一张方向价格表：平移让原来的单侧读数偏差变得好用，压缩让其中一笔价格更容易付够。

沿用[十八变](one_sided_price.md)的量词，$`P_0`$ 为九个参考响应（格号 $`0,8,24,43,63,84,103,120,128`$）所张空间的正交投影，$`P`$ 为任意满足 $`P\succeq P_0`$ 的正交投影。对任意固定有限带号原料清单 $`u_i=\pm V(t_i)`$，$`0\le t_i\le128`$，记 $`Uq=\sum q_i u_i`$，$`C_7(q)`$ 为至多七种一袋的最小分组总模。则在原单位下

```math
 \boxed{\quad\delta=\max_{q\ \text{为概率}}(C_7(q)-\|PUq\|)>0.001
 \quad\Longrightarrow\quad \|PUp\|<0.001850\quad\text{对每个最大点 }p.\quad}
```

包括 $`P=P_0`$ 和 $`P=I`$，但须分别取各自的最大点。上轮上端为 $`0.001990`$。这不是对所有越线配重的逐份结论，也没有证明全段千分线。

## 1　下支撑给出的抛物线

以下所有长度乘 $`10^6`$。取

```math
 T=1000,\qquad Z=1850,\qquad A=2343.06,\qquad G=493 .
```

设最大点 $`p`$ 满足 $`\delta>T,\ z=\|PUp\|\ge Z`$。令 $`Y_i=Pu_i,\ \mu=Up,\ g=P\mu/z`$。只保留 $`p_i>0`$ 的项。由[十八变 §1](one_sided_price.md)，

```math
 \delta+\langle g,Yq\rangle\le C_7(q)\qquad(q\ \text{任意概率}).
```

这里用到的是最大点的支撑面：$`C_7`$ 的仿射下支撑减投影模在 $`p`$ 也取最大，求切向导数即得。若 $`q`$ 是合法单袋（支撑至多七种），右侧恰为 $`\|Uq\|`$。写 $`s=\langle g,Uq\rangle`$，于是

```math
 \|(I-gg^\top)Uq\|^2>T^2+2Ts . \tag{1}
```

当 $`s\ge -T`$ 时可将 $`\|Uq\|>\!T+s`$ 平方；当 $`s<-T`$ 时右边本就负。这一步不需要假定袋的下支撑总是正的。

任取 $`\ell>0`$。定义压缩算子 $`J`$ 和新原料

```math
 a^2=\frac{T}{T+2\ell},\qquad \alpha=1-a^2,\qquad
 J=(I-\alpha gg^\top)^{1/2},\qquad u_i'=J(u_i-\ell g).
```

由 (1) 逐袋有

```math
 \|U'q\|^2 > a^2(s-\ell)^2+T^2+2Ts=a^2(s+\ell+T)^2.
```

在新原料上取任一最优分法，逐袋去根号用 $`\|U'q\|>a(s+\ell+T)`$ 并平均。记新费用为 $`C'_7`$，得

```math
 C'_7(p)^2>a^2(z+\ell+T)^2=T^2+2Tz+a^2(z-\ell)^2 .\tag{2}
```

这条下界对每个 $`\ell>0`$ 都有效，并不要求原、新原料有相同最优分袋。

还有一条不需要选择 $`\ell`$ 的用法。对 (1) 直接取最小无偏平方平均，用[任意支撑协方差界](lorentz_descent.md)，记 $`\Sigma`$ 为原料的协方差，$`F_7=e_7/e_6`$，秩不足七取零，则

```math
 T^2+2Tz
 <\|(I-P)\mu\|^2+F_7\big((I-gg^\top)\Sigma(I-gg^\top)\big).
```

这里删掉的是实际最大点的方向，不是协方差最小特征值方向。以下用 (2)，因为还需让单侧方向参与第二次改价。

## 2　沿用单侧方向，但把原点移到上界另一边

取[旧价格](directional_certificate.md) $`H`$，在 $`P_0`$ 内降序为 $`h_0=1,h_1,\ldots,h_8`$，其余方向价 1。令 $`S=\sqrt{I-H}`$。有 $`\langle Hu_i,u_i\rangle\le A^2`$ 和 $`C_7(q)^2\le A^2+\|SYq\|^2`$。因此 $`z<2245`$；由[九轴回归](projection_regression.md)，

```math
 \|(I-P)\mu\|\le465.883+0.012z<G .
```

只在 $`P_0`$ 的像与各 $`u_i,Y_i`$ 合张的有限维空间计算，该空间在 $`P,H`$ 作用下不变。

由上轮 §1 的分离论证，存在 $`w\in\operatorname{ran}P,\ w_0^2+\|w\|^2\le1`$，使

```math
 v=g-Sw,\qquad \langle v,u_i\rangle<b=Aw_0-T\quad\text{对所有 }i .
```

严格号只须在分离时把 $`T`$ 换为 $`(T+\delta)/2`$：若没有共同的 $`(w_0,w)`$，非负分离向量归一成某个概率 $`q`$，会使 $`(T+\delta)/2+\langle g,Yq\rangle>\sqrt{A^2+\|SYq\|^2}`$，矛盾。置

```math
 \gamma=\langle g,Hg\rangle,\qquad m=z\langle g,v\rangle\ge0,\qquad
 d=b-m>0 .
```

于是

```math
 0<d\le\sqrt{A^2+Z^2(1-\gamma)}-Z-T \tag{3}
```

（先对 $`Aw_0+z\langle Sg,w\rangle`$ 用 Cauchy，再用 $`z\ge Z`$）。平移后有

```math
 \hat b=b-\ell\langle g,v\rangle=d-(\ell-z)\langle g,v\rangle,\qquad
 \sum_i p_i |\langle v,u_i-\ell g\rangle-\hat b|=d .
```

**$`\hat b`$ 允许为负。** 平移并没有减小平均绝对偏差，而是把单侧上界本身从 $`b`$ 变成 $`\hat b`$。

取 $`0<\rho<1,\ c>0`$，在新原料上试用价格

```math
 K=J^{-1}(\rho H+c vv^\top)J^{-1}.
```

假设 $`F_7(\Sigma')\le\operatorname{tr}(K\Sigma')`$ 对所有协方差成立。由[上轮逐列开方公式 (3)](one_sided_price.md)，

```math
 C'_7(p)^2\le\|J(\mu-\ell g)\|^2
 -\langle KJ(\mu-\ell g),J(\mu-\ell g)\rangle+
 \left(\sum_i p_i\sqrt{\langle Ku_i',u_i'\rangle}\right)^2.
```

先用三角不等式把开根内 $`v`$ 上的读数换为 $`\hat b`$，代价至多 $`\sqrt c\,d`$；再对剩下的开根项用 Jensen。因 $`\langle Hg,\mu\rangle=z\gamma`$，有

```math
 \sum_i p_i\sqrt{\langle Ku_i',u_i'\rangle}
 \le\sqrt{\rho D_\ell+c\hat b^2}+\sqrt c\,d,\qquad
 D_\ell=A^2-z^2\gamma+(\ell-z)^2\gamma .
```

减去均值的方向代价时，$`c(\hat b-d)^2`$ 及 $`\rho(\ell-z)^2\gamma`$ 都要扣回。因而

```math
 C'_7(p)^2\le a^2(z-\ell)^2+(1-\rho)G^2+\rho(A^2-z^2\gamma)
 +2d\left(\sqrt{c\rho D_\ell+c^2\hat b^2}+c\hat b\right).
```

令

```math
 \Theta=T^2+2TZ-(1-\rho)G^2,\qquad E=\Theta-\rho(A^2-Z^2\gamma)>0 .
```

若 $`1/c\ge 4d\hat b/E+4\rho d^2D_\ell/E^2`$，则末项至多 $`E`$，与 (2) 矛盾。验证时移项再平方；右端 $`E/(2d)-c\hat b`$ 在 $`\hat b\le0`$ 时自动正，在 $`\hat b>0`$ 时由上述条件也为正。

现在固定

```math
 \eta=\tfrac32,\qquad \ell=z+\frac{\eta E}{2d} .
```

只要

```math
 \boxed{\qquad \frac1c\ge
 Q:=\frac{4d^2\Theta}{E^2}-2\eta\langle g,v\rangle+\rho\eta^2\gamma ,\qquad} \tag{4}
```

就满足刚才的要求。这里用 $`z^2\ge Z^2`$，把 $`E+\rho(A^2-z^2\gamma)`$ 放大到 $`\Theta`$。这一步是改用平移后的收益；原来的 $`4bd/E`$ 中，$`b`$ 可以比 $`d`$ 大很多。

## 3　两个秩一增量，合成一次检验

改[原表](double_energy.json)中的 $`r_1,r_3`$ 比例，记新表为 $`r'`$，照[上轮 §3](one_sided_price.md)用 $`1/r_i'`$ 并补零作 $`F_7`$ 的切面。具体地 $`L=e_1(r'),\ D=e_2(r')`$，

```math
 h_i'=(r_i')^2[L(L-r_i')-D]/D^2,\qquad
 h_0'=1-L e_3(r')/D^2,\qquad
 \rho=\max_{1\le i\le8,\ i\ne3}h_i'/h_i,\quad \nu=h_3' .
```

核验 $`1>\rho\ge h_0'\ge h_1'\ge\cdots\ge h_8'>0`$ 及 $`\rho h_2>\nu>\rho h_3`$。由迹重排，只要 $`K`$ 的最小八个特征值依次至少为 $`h_8',\ldots,h_1'`$，其余至少为 $`h_0'`$，就能用第 2 节的费用公式。

$`K`$ 的各特征值不小于 $`\rho H`$ 中同序项：令 $`B=\rho H+c vv^\top`$，则 $`K`$ 与 $`B^{1/2}J^{-2}B^{1/2}\succeq B\succeq\rho H`$ 同谱。因此只差把编号 3 的价格补到 $`\nu`$。令 $`R=(\nu I-\rho H)^{-1}`$，注意它不正定。$`K`$ 超过 $`\nu`$ 的根数由下式负惯性给出：

```math
 J(\nu I-K)J=R^{-1}-\nu\alpha gg^\top-cvv^\top .
```

对任意实数 $`y`$，由 Cauchy，

```math
 \nu\alpha gg^\top+cvv^\top
 \succeq\frac{(v+yg)(v+yg)^\top}{1/c+y^2/(\nu\alpha)} .
```

若 $`(v+yg)^\top R(v+yg)>1/c+y^2/(\nu\alpha)`$，则只减去右边这一项就会让行列式变号；负惯性只能增加一个，所以编号 3 的根也超过 $`\nu`$。

因此只需找两个实数 $`y_0,y_1`$，使

```math
 L(y)=(v+yg)^\top R(v+yg)-\frac{y^2}{\nu\alpha},\qquad
 L(y_0)>0,\quad L(y_1)>Q . \tag{5}
```

选 $`1/c`$ 在 $`\max(0,Q)`$ 与 $`\max(L(y_0),L(y_1))`$ 之间即够。要验两条是因为 (4) 右边可以为负；只验 $`L(y_1)>Q`$ 还不足以保证 $`c>0`$。

## 4　有限有理证书

对覆盖 (3) 的每个矩形 $`[\gamma_-,\gamma_+]\times[d_-,d_+]`$，先核 $`E(\gamma_-)>0`$，由平移量定义，

```math
 \frac1\alpha=1+\frac{T}{2\ell}\le
 W:=1+\frac{T}{2Z+\eta E(\gamma_-)/d_+}.
```

对 $`j=0,1`$ 分别取 $`y=y_j,\ \xi=j\eta`$ 及常数 $`B>0,\ C\ge0,\ \omega\in\mathbb R`$。用九个旧价格（其中 1 可重复），置

```math
 k_h=\frac1{\nu-\rho h},\qquad
 M=\min_h\left\{k_h(1+y)^2+\omega h
 -\frac{(k_h(1+y)+C+\xi)^2(1-h)}{B+k_h(1-h)}\right\} .
```

各分母 $`B+k_h(1-h)`$ 都严格正。逐轴配方，利用 $`\|g\|=1`$，得

```math
 (v+yg)^\top R(v+yg)+2\xi\langle g,v\rangle+\omega\gamma
 \ge M+2\xi-B\|w\|^2+2C\langle g,Sw\rangle .
```

用 $`\|w\|^2\le1-w_0^2`$ 和 $`\langle g,Sw\rangle=1-(Aw_0-T-d)/z\ge1-(Aw_0-T-d)/Z`$，再对 $`w_0`$ 在实轴取最小，得到 (5) 两条左减右的下界：

```math
 M+2\xi-B-\frac{W y^2}{\nu}-(\omega+\rho\xi^2)\gamma
 +2C\left(1+\frac{T+d}{Z}\right)-\frac{(CA/Z)^2}{B}
 -j\frac{4d^2\Theta}{E^2}. \tag{6}
```

它分别关于 $`\gamma`$ 和 $`d`$ 凹，故只验四角。参数表中每行依次是两个 $`\gamma`$ 端点乘 $`10^4`$、两个 $`d`$ 端点乘 $`100`$、$`r_3'/r_3`$ 乘 $`10^3`$、$`r_1'/r_1`$ 乘 $`10^5`$，以及两组 $`(B,C,y,\omega)`$ 各乘 $`10^4`$。生成时用浮点试配参数，证明仅用有理比较。

[程序](translated_bound.py)在全部 $`\gamma`$ 分点间检查 $`d`$ 从零到 (3) 上界没有断档，共 45 条、98 个矩形。每个矩形分别检验 (5) 两条的四角，784 项 (6) 均大于 $`0.00177`$。标准库 Python，保留前轮文件：

~~~powershell
python -I -B -OO -X utf8 .\translated_bound.py
~~~

本篇是对抽象分组与具体模型的推演，不归于原稿。平移与压缩仅在辅助分组中使用，没有改变原曲线、原分组目标或投影空间。
