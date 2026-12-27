# 五维备线：$`p=8`$ 的小相对价预算

取
```math
 p=8,\quad c=\log2,\quad d=.157,\quad M=1.0472,\quad F=1+M,\quad
 \alpha=.65,\quad A=11.68 .
```
这一页只用 $`0\lt z\le2.78`$。物理支付倍数 $`A`$ 和正补差 $`A_M`$ 是两个量。采用[五维备线负价](five-backup.md) $`B`$，$`\Psi(w)=1+w+P(w)`$，$`P(w)=A_M(w)-B(-w)`$。保持[六维小段](six-small.md)的原线、第一层及其修正长度；不改变第二层高度 $`v`$。

令 $`Z=z^p,\ \gamma=1-1/p,\ X=(1+1/Z)^\gamma`$。本段用[无穷分界](seven-next-scale.md)，
```math
 h=\frac{(1+Z)^\gamma-1}{\gamma Z},\quad
 D_0=(1-\alpha)X,\quad s=\alpha A X/z-1/Z.
```
目标仍是每张归一化平片的
```math
 \boxed{1-\mathcal C(H)-h[1-\mathcal C(H_1)]+D_0 b^2+sV_2\ge0.}\qquad (1)
```
这里 $`b`$ 是坏行比例，$`V_2=\int v`$。以下只继承无关维数的几何引理，五维的法向条件和环账需要另证。

## 1. 新负价的兼容性

记 $`B_6`$ 为[六维原负价](six-normal.md)。小段迁移使用[本档负价比较](five-backup.md)给出的三项性质：$`B`$ 在负半轴取零且一阶连续，$`0\le B'\le M`$，并且

1. $`0\le B''\le .52`$（光滑段）；
2. 置 $`j=.37-.22/3+.52/2=167/300`$。对 $`B'(x)\gt j,\ \Delta\ge0`$，有 $`B'(x)-B'(x-\Delta)\le .067+.38\Delta`$；
3. $`B'\ge B_6'`$，即 $`\delta_B:=B-B_6`$ 非负且非减。

前两项保证[旧坡引理](six-small-slope.md)中
$`H(T)=\max(0,M-.52T,M-.067-.38T)`$ 仍适用。具体地，沿原证明固定自变量差，降到最小长度比。若旧附加斜率不超过 $`j`$，用 $`(M-j)/1.851\ge.14`$；旧自变量非负时用正补差的凸性。余下用第 2 项。故旧点的斜率差和零支、两条仿射支全部保留，不需要把旧承接曲线代入新价。

[正标签核](six-small-positive.md)只用上述 $`H`$ 和未改变的 $`A_M`$，整个证明不变。对[非负参数核](six-small-geometry.md)式 (1)，原表达式中含负价的项是
```math
 -(1+n)B(t)-nP(T-t),\qquad t,T\ge0,\quad n\ge0 .
```
因此把 $`B_6`$ 换成 $`B`$ 后，核值的增量恰为
```math
 -(1+n)\delta_B(t)+n\delta_B(t-T)\le-\delta_B(t)\le0 .
```
这说明旧的 33 个**上界**可直接使用。原核见证的精度不一定转移到新核，本页也不使用这项精度。这里不能只用 $`B\ge B_6`$，因为第二项的符号与第一项相反。

## 2. 更换指数及支付倍数

设 $`g=(1-h)/h,\ d_0=(1+g)D_0,\ s_0=s/h`$。由上述几何比较，[六维小段式 (4)](six-small.md) 的上界证明只须重新包围 $`g,D_0,s_0`$。两类标签的对偶极大式、$`k=l/v`$ 的切线与尾部仍由同一组 $`c,d,M`$ 决定。各端点取自原放宽式，不对选过对偶参数后的最小值使用凸性。

* $`0\lt z\le .75`$。仍有 $`Z\lt1/7`$，但不能再写 $`1/p\gt1/8`$。只用
  ```math
  1-h\ge\frac{Z/p}{2(1+Z)^{2-\gamma}}
  \ge\frac{Z/9}{2(8/7)^2}>Z/24,\qquad
  s_0=\gamma\alpha A+\frac{(\alpha A-1)\gamma}{(1+Z)^\gamma-1}>6/Z .
  ```
  原文 §6.1 的支出上界 $`29+2.1\log(13/Z)`$ 不变，乘 $`Z`$ 后在 $`1/7`$ 处仍小于 6。
* $`.75\le z\le2.78`$。按[六维小段 §7](six-small.md)的同一组 23 个闭片改用 $`p=8,\ A=11.68`$。取 $`g`$ 的上下界、$`D_0,s_0`$ 的下界；$`h`$ 随 $`Z`$ 递减，$`d_0`$ 中的 $`1+g`$ 与端点同换。默认对除过 $`hv`$ 的逐行差式，认证余量至少为 $`.020681613894`$；各片四等分后为 $`.096026140266`$。这就得到 (1)，包括高度、标签及 $`b`$ 的连续域，不以网格形状抽样替代。

## 3. 复算

[本段脚本](verify_five_backup_small.py)只导入六维证书中与 $`p,A,\alpha`$ 无关的几何表、对偶函数和切线计算。三份输入的独立检查及本段加密复算：

~~~sh
python -B verify_six_small_slope.py
python -B verify_six_small_geometry.py --refine 2
python -B verify_six_small_positive.py --refine 2
python -B verify_five_backup_small.py --refine 2
~~~

新旧负价的比较另见[本档法向与负价](five-backup.md)。脚本允许另给指数与支付参数，此时只复核 (1) 的小段，不表示物理端点、法向、环或大段也成立。
