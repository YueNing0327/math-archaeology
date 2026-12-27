# 一圈改在什么地方？窄缝衰减与一次换挡

这是[绕数阶梯](staircase.md)的解析证明。保持该文的单位盘、四个圆洞和记号。这里 $`B`$ 固定，所有大 $`O`$ 常数都允许依赖固定布局；只有 $`\lambda`$ 趋于无穷。记
```math
 L=\pi\lambda,\qquad \epsilon_\lambda=e^{-\pi L}=e^{-\pi^2\lambda}.
```
下面既算出指数和首项系数，又单独控制差商。**函数值上的指数小误差不能自行排除反复换挡。**

## 1. 离开接触点后的正则性

记 $`u=1/\lambda^2`$，比较两个小正参数 $`u,u'`$；本节的 $`u`$ 是几何参数而非误差函数。对 $`W=H_A,H_D,U`$，离开接触点 $`d`$ 的固定区域上，场的变化为 $`O(|u-u'|)`$。这里比较公共部分，在边界上相应地用平移或反射。需要以下具体版本。

**先减去移动洞的双极场。** 用局部坐标 $`w=(z-d)/r`$，记 $`\sigma=1/\lambda,\ h=\cosh\sigma`$，
```math
 V_D(w)=\frac1\sigma\log\left|\frac{w+i\sinh\sigma}{w-i\sinh\sigma}\right|.
```
设 $`W`$ 在上数据洞的边值为 $`v`$。$`W-vV_D`$ 在两数据洞的边值都是零，模至多 2。在以其中一个洞心为心的固定倍数邻域内，外壁取半径 $`4r`$，与 $`2\log(|w-ih|)/\log4`$ 比较（下洞同理），另一洞边值也是零。故在两套几何的公共域边界上，裸露数据圆弧上的残差之差至多 $`C|h-h'|`$。其他边界只须比较双极场。在 $`|w|\ge 4`$，对数的奇次幂展开中系数 $`\sinh^{2k+1}\sigma/\sigma`$ 关于 $`u`$ 正则，级数及一次导数一致收敛；故差为 $`O(|u-u'|)`$。最大值原理给出公共域上残差之差的同一界，外圆两例外点如[基准对主稿](anchor.md)处理。

单独的 $`V_D`$ 在离开 $`d`$ 的任意固定区域也有上述正则性（取 $`\lambda`$ 充分大）。对 $`U`$ 本身还须避开外圆两端点，两个参数的差则因跳跃相消可包括端点。在不碰 $`d`$ 的固定光滑边界段，先作圆反射再用内部导数估计即可控制各阶空间导数。对随洞心移动的圆弧，先以圆心平移识别：远离 $`d`$ 处每个场减去本圈边值后都能在统一宽度的邻域反射，梯度一致有界。平移后外侧共同点用刚才的比较再加平移误差；落入另一圆的薄片用各自零边值和梯度界。故平移差也为 $`O(|u-u'|)`$，再反射即可估导数。

在 $`A`$ 附近读 $`U`$ 的通量，在 $`D`$ 周围的固定大圈读 $`U+V_D`$ 的通量（注意要只计上洞）。后一项具体用[焦点公式](anchor-focus.md)：大圈系数的差为 $`O(|u-u'|B^{-n})`$，在虚轴焦点代值并取实部后只有奇次项贡献，乘 $`\sinh^n\sigma/\sigma`$ 后仍可逐项求差。因此存在常数 $`a_0\gt0,b_0`$ 使
```math
 a=a_0+O(\lambda^{-2}),\qquad b=\lambda+b_0+O(\lambda^{-2}),\qquad
 |\Delta a|+|\Delta(b-\lambda)|\le C|u-u'|. \qquad (10)
```
这里不是在同时包住两洞的大圈上直接积分通量；两洞净通量为零。

**外半圆上的权。** 对 $`i=A,D`$，$`\omega_i(\varphi)=-\partial_n H_i(e^{i\varphi})`$ 满足
```math
 c_1\sin\varphi\le\omega_i\le C_1\sin\varphi,\quad
 |\Delta\omega_i|\le C_1|u-u'|\sin\varphi. \qquad (11)
```
上界由先跨实轴、再跨外圆奇反射所得的二阶导数界，以及端点处一阶法导为零。下界可用固定小域上的比较：对 $`H_A`$ 用稍放大且含所有移动洞的固定圆替换 $`D`$，允许它穿过直径，在余域求 $`A`$ 的调和测度作下障碍。对 $`H_D`$ 用所有移动洞共同包含的固定小圆替换 $`D`$，其调和测度同样是下障碍。两障碍在靠近外半圆的一条固定内半圆上由正性和直径处 Hopf 引理至少为 $`c\sin\varphi`$。在余下的半环与 $`c'(|z|^{-1}-|z|)\sin\varphi`$ 比较即可。

于是[主文 (6)](staircase.md)中 $`G_\lambda(t)`$ 在统一的小区间 $`0\le t\le t_0`$ 上只需使用 $`O`$ 上的边值。因为该处收益为正，另两圈为负，且外圈可用总量有正下界。把条件 $`\int f\,d\mu=t`$ 换成 $`\le t`$ 不变。按 (11)，
```math
 0\le G_\lambda(t)\le C t,\quad
 |G_\lambda(t)-G_\lambda(t')|\le C|t-t'|,\quad
 |G_\lambda(t)-G_{\lambda'}(t)|\le C t|u-u'|. \qquad (12)
```
第二式来自单调、凹性和过原点；第三式把旧最优的 $`f`$ 乘 $`1/(1+C|u-u'|)`$ 使新预算不超支，再比较收益并交换两套几何。

## 2. 窄缝变成长条，第一模态决定指数

上半平面挖去 $`D`$ 后，双极坐标
```math
 \zeta=x+iy=\frac1\sigma\log\frac{w+i\sinh\sigma}{w-i\sinh\sigma},
 \qquad w=i\sinh\sigma\,\coth(\sigma\zeta/2)
```
给出 $`0\lt x\lt1`$、$`y`$ 以 $`2L`$ 为周期的圆柱。直径在 $`x=0`$，数据圈在 $`x=1`$，$`V_D=x`$；洞壁最靠近实轴的点是 $`y=L`$。上半域还要切除基准洞与外圆以外的部分，但这些切口全在 $`|y|\lt K`$ 内（取模周期后的最小绝对值），其中 $`K`$ 固定即可。这是因为离开 $`d`$ 的固定远处对数比除以 $`\sigma`$ 一致有界。可增大 $`K`$ 使 $`y=\pm K`$ 及邻域都对应仅有直径和数据洞的局部区域。在有界的 $`\zeta`$ 区间远离 0 时，逆变换关于 $`u=\sigma^2`$ 正则，极限为 $`2i/\zeta`$。

在长矩形 $`0\lt x\lt1,\ K\lt y\lt2L-K`$ 上，$`H_A`$ 和 $`H_D-x`$ 的左右边值均为零。横截面 $`y=K,-K`$ 上的函数分别取正弦系数，记 $`H_A`$ 的为
```math
 c_n^\pm(\lambda)=2\int_0^1 H_A(x,\pm K)\sin(n\pi x)\,dx.
```
系数一致有界，对 $`u`$ 一致 Lipschitz，且 $`c_1^\pm`$ 的极限严格为正。前两项来自 §1 与逆变换正则性；为说明正性，调和测度在极限域的内部紧集收敛，极限非负，在固定 $`A`$ 上仍为 1（固定领圈屏障），由强最大值原理在内部严格正。对 $`H_D-x`$ 的系数也有前两项性质。截面端点只涉及远离 $`d`$ 的光滑边界。

令 $`z_0=y-L`$ 表示相对最深处的有符号坐标。记 $`M=L-K`$。$`H_A`$ 的第 $`n`$ 个正弦项系数在该点为
```math
 c_n^+\frac{\sinh(n\pi(M-z_0))}{\sinh(2n\pi M)}
 +c_n^-\frac{\sinh(n\pi(M+z_0))}{\sinh(2n\pi M)} . \qquad (13)
```
这是矩形分离变量解。按向外法向在 $`x=1`$ 取导，通量元在保角变换下不变。记数据圈上 $`d\mu=p_\lambda(z_0)\,dz_0,\ -d\nu=q_\lambda(z_0)\,dz_0`$，其中 $`dz_0`$ 指正长度。对任意固定 $`|z_0|\le W`$ 有
```math
 \begin{aligned}
 p_\lambda(z_0)/\epsilon_\lambda
 &=A_+ e^{-\pi z_0}+A_- e^{\pi z_0}+O_W(\lambda^{-2}),\\
 q_\lambda(z_0)&=\frac1{2\pi}+O_W(\epsilon_\lambda),\qquad
 A_\pm=\tfrac12 e^{\pi K}\lim_{\lambda\to\infty}c_1^\pm(\lambda)>0 .
 \end{aligned} \qquad (14)
```
第一行的 $`1/2`$ 来自法导的 $`\pi`$ 除以 $`2\pi`$；第二行的常数项来自 $`x`$。特别地，置
```math
 \alpha=2\sqrt{A_+A_-},\qquad z_c=\frac{1}{2\pi}\log(A_+/A_-).
```
第一行的主项是 $`\alpha\cosh(\pi(z_0-z_c))`$。不要求左右两端的振幅相等，最便宜的位置可能偏离最窄点。

还要记录一个差商事实：$`p_\lambda/\epsilon_\lambda`$ 和 $`q_\lambda`$ 在每个这样的固定窗口内对 $`\lambda`$ 一致 Lipschitz。确实，(13) 的两比值可写成
```math
 e^{-n\pi(M\pm z_0)}
 \frac{1-e^{-2n\pi(M\mp z_0)}}{1-e^{-4n\pi M}}.
```
取法导后多一个 $`n\pi`$，再对几何因子求差商至多再付 $`C_W n`$。第一模态除去 $`\epsilon_\lambda`$ 后指数的主变化正好消掉；其余项在 $`M\gt W+1`$ 时有可和的几何上界。系数差用 §1 即可，不需要假定极值边界随参数可微。

## 3. 一定量的数据改动，最少要牺牲多少基准通量？

定义逆问题
```math
 F_\lambda(v)=\min\left\{\int f\,d\mu:
 0\le f\le 2,\quad \int f\,(-d\nu)=v\right\},\qquad 0\le v\le2.
```
只需在两内圈上取 $`f`$：外半圆贡献负收益，删掉它再按比例缩小其余部分只会降低成本。两内圈上两种密度都为正。最小值可用弱星紧性取得，按 $`d\mu/(-d\nu)`$ 从小到大取满，临界等值集可部分取用。证明是将任意其他选法与此选法相减，再将成本密度减去临界比乘收益密度，逐点乘积非负。相应地，$`F_\lambda`$ 与主文的 $`V`$ 在这里互逆：$`V(F_\lambda(v))=v`$，否则缩小边值就能以更小成本做到 $`v`$。

**为什么只看固定长度的缝内窗口就足够？** 在两个截面 $`y=\pm K`$ 上，$`H_A\ge c\sin(\pi x)`$，由 §1 的局部收敛、极限正性及两端的 Hopf 引理可知。故在整个长矩形内
```math
 H_A\ge c\sin(\pi x)\frac{\cosh(\pi z_0)}{\cosh(\pi M)}.
```
在数据圈取法导得 $`p_\lambda\ge c'\epsilon_\lambda\cosh(\pi z_0)`$。$`q_\lambda`$ 在长矩形中有一致上界：离横截面至少 1 时用 (13) 的级数，其余位置由局部正则性。在 $`|y|\le K`$ 的数据弧及 $`A`$ 圈上，成本收益比有统一正下界。事实上数据弧远离接触点，$`H_A`$ 的极限向洞法导严格为负，$`H_D`$ 法导有界；在 $`A`$ 上则 $`H_A`$ 极限法导严格为正，$`H_D`$ 法导有界。

先选一个固定中心窗口足够长，由 (14) 它在 $`f=2`$ 时可提供超过 3 的收益，且成本收益比至多 $`C\epsilon_\lambda`$。再扩大为 $`|z_0|\le W`$，使外面所有位置的比值都更高。故对于 $`0\le v\le2`$，最优选择都可以限制在这个固定窗口。可再加大 $`W`$ 使下述极限问题的中心区间也完全在内。

**极限选择。** 写 $`J_\lambda=F_\lambda/\epsilon_\lambda`$。在窗口内，缩放的成本与收益密度分别趋于 $`\alpha\cosh(\pi(z_0-z_c))`$ 与 $`1/(2\pi)`$。所以极限选法是在 $`|z_0-z_c|\lt\pi v/2`$ 取 $`f=2`$，其余取零。积分得
```math
 \boxed{J_\lambda(v)=J(v)+O(\lambda^{-2}v),\qquad
 J(v)=\frac{4\alpha}{\pi}\sinh(\pi^2 v/2).} \qquad (15)
```
而且有统一界
```math
 |J_\lambda(v)-J_\lambda(v')|\le C|v-v'|,\qquad
 |J_{\lambda'}(v)-J_\lambda(v)|\le C v|\lambda'-\lambda| . \qquad (16)
```
具体而言，窗口内的两种缩放密度都上下有正界，且有超过 1 的备用收益。要增加或减少给定收益可在剩余或已用部分按比例增减，代价至多为改变量乘最大成本收益比。若两套密度的上确界差为 $`\delta`$，旧最优选法的积分 $`\int f\,dz_0=O(v)`$，所以搬到新问题上，成本和收益都只差 $`O(\delta v)`$。补足或删去这点收益，再交换两套问题即得双边估计。配合 (14) 的误差和差商界即证 (15)、(16)。由连续性及 $`F_\lambda(0)=0`$，其像覆盖 $`[0,F_\lambda(2)]`$，故这一段上也有 $`F_\lambda(V(t))=t`$。

指数的来源至此明确：半条长缝在保角坐标中的长度为 $`\pi\lambda`$，基准洞的信号在宽度 1 的条带中按第一频率 $`\pi`$ 衰减。数据洞自己的通量密度却几乎不衰减。

## 4. 为什么恰好跳一次？

主文宽度恰为 1 的预算满足
```math
 t_*=\epsilon_\lambda J_\lambda\big(2a-2t_*-G_\lambda(t_*)\big). \qquad (17)
```
在 $`t=0`$ 时宽度为零，在 $`t=F_\lambda(2)=O(\epsilon_\lambda)`$ 时 $`V=2`$，宽度已大于 1；故唯一解位于其间，(12)、(15) 均适用。于是
```math
 t_*=\epsilon_\lambda\big(J(2a_0)+O(\lambda^{-2})\big).
```
代回主文的精确右端点，
```math
 Y-s=\frac{b\,t_*}{2a(a-t_*)}+\frac{G_\lambda(t_*)}{2(a-t_*)}
 =C\lambda\epsilon_\lambda(1+O(1/\lambda)),\quad
 C=\frac{J(2a_0)}{2a_0^2}>0 . \qquad (18)
```

**排除回跳。** 比较 $`\lambda'=\lambda+h,\ 0\lt h\le1`$。由 (10)、(12)、(16) 和 $`|\Delta\epsilon_\lambda|\le\pi^2h\epsilon_\lambda`$，在 (17) 右侧求差得
```math
 |\Delta t_*|\le C_2\epsilon_\lambda(h+|\Delta t_*|),
 \qquad |\Delta t_*|\le 2C_2\epsilon_\lambda h
```
对充分大的 $`\lambda`$ 成立。再用 (18) 第一个等式和 (10) 得
```math
 |\Delta(Y-s)|=O(\lambda\epsilon_\lambda h),\qquad
 \Delta s=\left(\frac1{2a_0}+O(\lambda^{-2})\right)h.
```
所以 $`Y`$ 和 $`s`$ 此后都连续且严格递增，并趋向无穷。因有界 $`\lambda`$ 段上候选整数有界，每个充分大的整数 $`m`$ 在整条路径上恰好被 $`Y`$ 命中一次。这时 $`m-1,m`$ 两支并列，左右两边各自唯一（忽略整体互补）。

记这次切换在 $`\lambda_m`$，而 $`s=m`$ 的位置为 $`\lambda_m^\circ`$。进一步有
```math
 \begin{aligned}
 \lambda_m &= 2a_0(m-1/2)-b_0+O(1/m),\\
 \lambda_m^\circ-\lambda_m
 &=2a_0 C\lambda_m e^{-\pi^2\lambda_m}
 (1+O(1/\lambda_m)).
 \end{aligned}
```
第二式用刚证的 $`s`$ 差商界和 $`m-s(\lambda_m)=Y-s`$。这里比较的是同一个域族中的两个事件：整数最优先切换，随后放宽解才恰好取到该整数。

## 5. 向下和向上各调一截要付多少？

对任意 $`0\le\theta,\xi\le1`$，两侧代价有一致公式
```math
 \begin{aligned}
 E(s-\theta)-T &=
 \epsilon_\lambda\left[
 \frac{J(2a_0\theta)}{2a_0^2}+O(\lambda^{-2}\theta)\right],\\
 E(s+\xi)-T &= \frac{\xi}{\lambda}(1+O(1/\lambda)).
 \end{aligned} \qquad (19)
```
左边用主文区间的左端点，得到
```math
 V(t)=2a\theta+(b/a-2\theta)t.
```
在 $`t=F_\lambda(2)`$ 时，左端已经越过 $`s-1`$，故可用 (15) 反解。由 $`J_\lambda(v)\le C_3 v`$，先得 $`t=O(\epsilon_\lambda\theta)`$（吸收 $`O(\lambda\epsilon_\lambda)t`$ 项），再得 $`t/\epsilon_\lambda=J(2a_0\theta)+O(\lambda^{-2}\theta)`$。预算增加量恰为 $`t/[2a(a-t)]`$。

右边用区间右端点，得到
```math
 G(t)+(b/a+2\xi)t=2a\xi .
```
在 $`t=3/\lambda`$ 时右端点已越过 $`s+1`$，所以只用 (12) 就够了。由 $`G(t)=O(t)`$，得到 $`t=2a^2\xi/\lambda\,(1+O(1/\lambda))`$，从而证得 (19)。两式也在零改动时精确为零。

同样要改半圈，往下一侧只多付指数小量，往上一侧要多付约 $`1/(2\lambda)`$。这不是绕数本身不对称；整体取补会把方向也反过来。是选定基准通量方向后，最便宜的局部边界改动只有一侧可用。
