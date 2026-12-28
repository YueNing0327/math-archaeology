# 过线所要求的空椭球：最大投影差的上端降至 0.002000

[加托研究入口](README.md) · [数学考古首页](../README.md)

[连续常数证明](two_constants.md) · [有理收口](empty_ellipsoid.py) · [原九点归约](local-peak-and-nine-runs.md) · [此前上端](directional_certificate.md)

在三角形里画一个椭圆，椭圆内一点在三角形里，而三条边都不能碰到椭圆内部。那就只能让整个椭圆塞进三角形。现在把三角形换成有九个顶点的八维单纯形。要是九点的投影差在某个内部配比达到超过千分线的最大值，八点的已有上界就不允许这个椭球从任一面漏出去。每个面单独说“不能出去”，九个条件加起来给出比只量内切半径更细的限制。

## 1　先说量词

沿用[第十三轮的模型和投影](local-peak-and-nine-runs.md)。**本篇除标题和明确注明处，将响应、费用和长度一律放大 1000 倍。** 取九个互异位置 $`t_i\in[0,128]`$ 和任意符号 $`s_i`$，写

```math
 U_i=1000s_i v_{1+t_i/128},\qquad
 P=\mathrm{proj}_{\mathrm{span}\{v_{1+t/128}:\,
 t=0,8,24,43,63,84,103,120,128\}},\qquad Y_i=PU_i .
```

$`U,Y`$ 表示相应的列映射。对概率 $`q`$ 记 $`z(q)=\|Yq\|`$。$`C_7(q)`$ 是原料按 $`q`$ 配重、每袋至多七项、平均配重还原时最小的袋平均向量模的期望，仍量完整的 $`U`$，不是 $`Y`$。

**结论。** 固定位置和符号，令

```math
 \delta=\max_{q\in\Delta_8}(C_7(q)-z(q)).
```

若 $`\delta>1`$，对**每一份取得这个最大值的配重** $`p`$ 都有

```math
 \boxed{\qquad 0.023<\min_{q\in\Delta_8}z(q)\le z(p)<2.\qquad} \tag{1}
```

这里 $`\Delta_8`$ 是九分量概率单纯形。新的是上端。**不能**读成任取一份配重，只要 $`z(q)\ge2`$ 就一定过关；后一个逐份结论目前仍可用旧门槛 $`2.245`$。但为排除这九处的全部超线情形，只需在 (1) 内查可能的最大点。若最小可能投影长度已经不小于 2，则这些位置和符号的所有配重都安全。

## 2　最大点支撑面与八项边界

假设 $`\delta>1`$，取达到它的 $`p`$，记 $`z=z(p)`$。由[九列归约及小投影端](local-peak-and-nine-runs.md)、[八项投影界](mass_angles.md)和[逐点能量证书](directional_certificate.md)知 $`Y`$ 满秩、$`p_i>0`$，且 $`0.023<\min z(q)\le z<2.245`$。以下反设 $`z\ge2`$。

令 $`h=Yp/z`$。费用 $`C_7`$ 在非负锥上凸、一次齐次，取在 $`p`$ 处的支撑线性泛函。减去 $`z(q)`$ 后该泛函同样在 $`p`$ 取最大值；沿单纯形切向求导，再对 $`p`$ 取值定常数，就有

```math
 C_7(q)\ge\delta+\langle h,Yq\rangle\quad(q\in\Delta_8).                 \tag{2}
```

这一步用的是极值性，不是任一份超线配重都能给出这个斜率。

在单纯形边界上，至多有八个正项。由[八点平方增量](eight_site_variance.md)及[本轮余长证书](two_constants.md)，

```math
 C_7(q)^2\le\|Uq\|^2+1/0.47^2
       \le (1+\eta)\|Yq\|^2+A,\qquad
 \eta=0.006,\quad A=1/0.47^2+0.195.                                   \tag{3}
```

## 3　可复用的推理：把每张面的余量加起来

以下只在 $`\mathrm{ran}P`$ 中计算，所有逆都在该九维空间取。令 $`b_i=Y^{-*}e_i`$ 为对偶基，$`a=\sum_i b_i`$。有

```math
 a=h/z+\ell,\quad \ell\perp h,\qquad
 c_i=b_i-p_i a\perp h,\qquad \sum_i c_i=0 .
```

因为 $`\langle b_i,h\rangle=p_i/z`$。于是所有坐标和为 1 的实向量 $`q`$（暂时不限制符号）可唯一写成

```math
 Yq=z(1-\langle \ell,w\rangle)h+w,\qquad
 q_i=p_i+\langle c_i,w\rangle,\quad w\perp h .
```

定义

```math
 \begin{aligned}
 u&=z\ell,\quad y=\|u\|^2,\quad v=(1-\eta z)u,\\
 S&=(1+\eta)I+\eta uu^*,\quad L=1+\eta+\eta y,\qquad
 \Delta=2z+1-\eta z^2-A .
 \end{aligned}
```

$`S`$ 作用在 $`h^\perp`$ 上。区间 $`[2,2.245]`$ 内 $`\Delta`$ 递增且严格正。考虑开椭球

```math
 \langle w,S w\rangle+2\langle v,w\rangle<\Delta ,
```

恰好是 $`(1+\langle h,Yq\rangle)^2>(1+\eta)\|Yq\|^2+A`$。右边严格正，左边括号在 $`w=0`$ 为正，所以在整个开椭球内都为正。若球内有任一重心坐标非正，从原点出发的线段必先碰到某个非负边界点。

但在该点 (2) 与 (3) 矛盾。因此**开椭球必须完整地落在正单纯形内**。这也解释了为什么不是把所有有符号组合都当成合法配重。

配方后，椭球中心 $`-S^{-1}v`$，平方半径 $`\rho^2=\Delta+\langle v,S^{-1}v\rangle`$，距离按 $`S`$ 计算。每个 $`q_i`$ 在闭椭球上的最小值非负，即

```math
 p_i-c_i^*S^{-1}v\ge\rho\sqrt{c_i^*S^{-1}c_i}.
```

平方后除以 $`p_i`$，再求和，交叉项因为 $`\sum c_i=0`$ 消失。记

```math
 M=Y\mathrm{diag}(p)Y^*,\qquad
 K=\sum_i c_i c_i^*/p_i=M^{-1}-aa^* .
```

于是

```math
 \mathrm{tr}\big((\rho^2 S^{-1}-S^{-1}vv^*S^{-1})K\big)\le1.
```

$`K`$ 消灭 $`h`$，迹可只在 $`h^\perp`$ 上取。乘上 $`L`$ 后，括号内算子在 $`u`$ 方向的特征值为 $`\Delta`$，在其余方向为

```math
 \frac{L\rho^2}{1+\eta}
 =\Delta+y\,\frac{1+\eta(1-A)}{1+\eta}.
```

第二个等号使用 $`\eta\Delta+(1-\eta z)^2=1+\eta(1-A)`$。取 $`\Pi`$ 为投到 $`\{h,u\}^\perp`$ 的投影。若 $`u=0`$，改为在 $`h^\perp`$ 内任取一个七维投影即可，因 $`y=0`$。由 $`\|a\|^2=(1+y)/z^2`$ 及 $`\Pi a=0`$，得到必要条件

```math
 \boxed{
 \begin{aligned}
 1+\eta \ \ge{}&\Delta\big(\mathrm{tr} M^{-1}-1/z^2\big)\\

 &+y\left(\frac{1+\eta(1-A)}{1+\eta}\mathrm{tr}(\Pi M^{-1}\Pi)
                -\frac{2z+1-A}{z^2}\right).
 \end{aligned}}\tag{4}
```

这一段适用于任何 $`n`$ 个独立投影列，七维换成 $`n-2`$ 维即可。要排除阈值 $`s>0`$ 而非 1，则在起点采用 $`(s+\langle h,Yq\rangle)^2`$，相应将 $`\Delta`$ 改成 $`2sz+s^2-\eta z^2-A`$，$`v`$ 改成 $`(s-\eta z)u`$，式 (4) 中的两个 $`1-A`$ 都换成 $`s^2-A`$，$`2z`$ 换为 $`2sz`$。前提是有 (2) 的极值支撑、(3) 的边界支配，且 $`\Delta>0`$。

## 4　收口

[新九向证书](two_constants.md)给 $`\mathrm{tr}M^{-1}>2.053^2`$。另一方面，

```math
 \mathrm{tr}(\Pi M^{-1}\Pi)\ge0.431^2 .
```

后一条只用[旧七维谱窗 §1](spectral-sleeves.md)的全段行。具体说，对完整算子 $`U\mathrm{diag}(p)U^*`$ 按特征值从大到小排列，最大七个特征值各自取倒数再求和至少为 $`(431/1000)^2`$：同一个七维窗的算子在九维压缩上多出两个单位价，迹重排后丢弃最小两根的贡献，再用 Cauchy。投影 $`P`$ 后各根只会减小。$`M^{-1}`$ 任一七维压缩的迹至少是最小七根之和，故得证。

在 $`[2,2.245]`$，$`(2z+1-A)/z^2`$ 递增。式 (4) 括号内的系数在最坏端仍大于 $`0.028`$，故整项可以舍去。

剩下的两因子随 $`z`$ 同增且为正，代 $`z=2`$：

```math
 \Delta(2.053^2-1/z^2)\ge(5-4\eta-A)(2.053^2-1/4)
 >1.0073>1+\eta .
```

矛盾。各端点比较用[有理程序](empty_ellipsoid.py)直接核验，见[输出](empty_ellipsoid.txt)。

式 (4) 针对分袋费用的最大投影差，不是直接对 $`F_7`$ 作严格化。[取等刚性路线](strict_variance.md)是另一条独立结果。这里的 $`2`$ 不能直接当作原全段最佳误差的新上界，恢复单位后它是待查的投影模上端 $`0.002`$。
