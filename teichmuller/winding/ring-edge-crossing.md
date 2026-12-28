# 第一处刻度穿过原点：临界额外权重在 1.89 和 1.91 之间

在[加权前沿](ring-edge-family.md)的绝对坐标下，令 $`U_1(\eta_*)=0`$。由[运动稿](ring-edge-motion.md)的连续严格递减性，这样的权重至多一个。这里证明
```math
 \boxed{\displaystyle \frac{189}{100}<\eta_*<\frac{191}{100}.}
```
这里 $`\eta`$ 是**额外**权重，所以临界时最近邻的总权重在 2.89 和 2.91 之间。这个区间是无限列的严格界，不是由有限最优解外推的置信区间。其余点穿过原点的定性结论见[强权重稿](ring-edge-harmonic.md)。 编号变大时的斜率、常数项和对数项见[临界权重的双尺度极限](ring-edge-double.md)。

关键技巧是看首点附近展开的**二次项**。常数项给出过零判据，但里面有一个收敛较慢的平方倒数和。二次项恰好能消掉它，剩下的尾部只需对前两道间隙的力作粗估。

## 1. 从两个系数得到判据

仍取 $`0=x_1\lt x_2=1\lt x_3\lt\cdots`$ 为归一化前沿，$`d_j=x_{j+1}-x_j`$。由[刻度族稿 (4)、(5)、(7)](ring-edge-family.md)，
```math
 \begin{aligned}
 L(z)&=1/z+\eta+\sum_{j\ge2}\left(\frac1{z-x_j}+\frac1{x_j}\right),\\
 W(z)&=\sum_{j\ge1}\frac1{(z-x_j)(z-x_{j+1})},\\
 Q(z)&=L'(z)+L(z)^2+2\eta W(z)=B(s-z),\qquad
 B>0,\quad U_1=-B^{1/3}s .
 \end{aligned}
```
以下只考虑两个端点权重。记 $`S_k=\sum_{j\ge2}x_j^{-k}`$，$`S=S_2`$，
```math
 \begin{aligned}
 \Delta_j&=(1/x_j-1/x_{j+1})^2,\qquad D=\sum_{j\ge2}\Delta_j,\\
 M(x,y)&=3/x^2+4/(xy)+3/y^2,\qquad V=\sum_{j\ge2}\Delta_j M(x_j,x_{j+1}),\\
 g(x)&=\frac{2\eta x-(6\eta-5)}{x^4},\qquad G=\sum_{j\ge3}g(x_j),\\
 c&=\eta(3-\eta),\qquad h=2\eta-3.
 \end{aligned}
```
在 $`|z|\lt1`$，$`L=1/z+\eta-Sz-S_3z^2-S_4z^3+\cdots`$，各级数在避开 0 的紧集上一致收敛。用 $`u_j=1/(z-x_j)`$ 和 $`2u_ju_{j+1}=u_j^2+u_{j+1}^2-(u_j-u_{j+1})^2`$，把第 1 条边留在和外面，得到
```math
 2W=\frac2{z(z-1)}+2\sum_{j\ge2}u_j^2-u_2^2-\sum_{j\ge2}(u_j-u_{j+1})^2 .
```
右边常数项为 $`2S-3-D`$，二次项为 $`6S_4-5-V`$。后者用到 $`(u_j-u_{j+1})^2`$ 的二次项正是 $`\Delta_j M(x_j,x_{j+1})`$。于是由 $`-Q(0)=B^{2/3}U_1`$ 和二次项为零，分别得到
```math
 B^{2/3}U_1=c+\eta D-hS,\qquad
 S^2=5+\eta+\eta V+G. \qquad (1)
```
第二式中 $`2\eta S_3-(6\eta-5)S_4`$ 的首项 $`5-4\eta`$ 已单列。由于 $`c,h,S\gt0`$，$`U_1`$ 与下式同号：
```math
 \begin{aligned}
 F&=(c+\eta D)^2-h^2 S^2\\
  &=c^2-h^2(5+\eta+G)+\eta^2 D^2+
       \eta\sum_{j\ge2}\Delta_j\,\alpha(x_j,x_{j+1}),\\
 \alpha(x,y)&=2c-h^2M(x,y).
 \end{aligned} \qquad (2)
```
后一行的加权和要整体估计，不能把两个远尾的误差重复计算。

## 2. 只留下两个参数

记
```math
 d_1=1,\quad d_2=p,\quad d_3=q=pt,\quad d_4=r,\qquad
 a=x_3=1+p,\quad b=x_4=a+q,\quad H=2+2\eta .
```
[运动稿](ring-edge-motion.md)给出间隙递减。由[刻度族稿 (3)](ring-edge-family.md)取极限（平方尾无逃逸，斜率归零），
```math
 H=\eta d_i(1/d_{i-1}+1/d_{i+1})
   +d_i^2\sum_{j\ne i,i+1}\frac1{(x_j-x_i)(x_j-x_{i+1})}, \qquad (3)
```
首项缺失的左邻倒数按 0 处理。我们有
```math
 p>11/20,\qquad t>2/3,\qquad r/q>7/10.
```
依次在 $`i=1,2,3`$ 证明。若 $`d_i/d_{i-1}\ge l`$ 而 $`d_{i+1}/d_i\le v`$，则右侧第 $`j`$ 个外点距 $`x_{i+1}`$ 不超过 $`jvd_i`$。只看左边第一点和右边 24 点，(3) 迫使
```math
 H\ge\eta(l+1/v)+\frac{l^2}{1+l}+\sum_{j=1}^{24}\frac1{jv(1+jv)}.
```
对 $`(l,v)=(0,11/20),(11/20,2/3),(2/3,7/10)`$ 和两个端点权重，右边均严格大于 $`H`$，矛盾。

再记 $`K(x)=1/[x(x-1)]`$。第一道间隙给 $`\sum_{j\ge3} K(x_j)=H-\eta/p`$。第二道间隙给
```math
 \sum_{j\ge4}\frac1{(x_j-1)(x_j-a)}
 =\frac H{p^2}-\frac\eta p(1+1/q)-\frac1a.
```
减去 $`\sum_{j\ge4}K(x_j)`$，左边每项变成 $`a/[x_j(x_j-1)(x_j-a)]\gt0`$。只留 $`j=4`$，再乘 $`p^2`$，得到必要条件
```math
 H-\eta/t-Hp^2+\frac{p(1-p)}{1+p}-\frac a{b(1+t)t}\ge0. \qquad (4)
```

## 3. 两个方向的尾界

**在 $`\eta=189/100`$ 证明 $`F\gt0`$。** 对所有 $`x\gt1`$，有 $`g(x)\le(83/200)K(x)`$。只需令 $`v=1/x`$，检查三次式 $`v(1-v)(2\eta-(6\eta-5)v)`$ 在 $`[0,1]`$ 的上界。脚本均分为 32 段，在每段取三次 Bernstein 系数的最大值；系数为两端值及其各自向内走区间长度三分之一的切线值。故
```math
 G\le g(a)+g(b)+\frac{83}{200}\big[H-\eta/p-K(a)-K(b)\big].
```
此端点 $`\alpha(1,1+11/20)\gt0`$，且 $`\alpha`$ 随两变量递增。故 (2) 的两个正和只取 $`j=2,3,4`$ 即给下界。第四项只用 $`r\ge 7q/10`$，因为 $`[d/(x(x+d))]^2`$ 随 $`d`$ 增加。

**在 $`\eta=191/100`$ 证明 $`F\lt0`$。** 令 $`w=b+7q/10`$。对 $`j\ge1`$ 有 $`w\le x_{4+j}\le b+jq`$。$`g`$ 在正轴先增后减，在 $`[w,\infty)`$ 为正，所以
```math
 G\ge g(a)+g(b)+\sum_{j=1}^{12}\min\{g(w),g(b+jq)\}.
```
另一边，用柯西不等式，
```math
 \sum_{j\ge4}\Delta_j
 \le\sum_{j\ge4}d_j\int_{x_j}^{x_{j+1}}\!u^{-4}\,du
 \le\frac q{3b^3}.
```
因此 (2) 的加权和从 $`j=4`$ 起至多为
```math
 2c\,\frac q{3b^3}-h^2\left(\frac{7q/10}{bw}\right)^2M(b,b+q).
```
这里负项只保留 $`j=4`$，用 $`w\le x_5\le b+q`$。第一项 $`\alpha(1,a)`$ 不必非负，计算其上界时必须允许两种符号。

## 4. 有理区间证书

[复核脚本](verify_ring_edge_crossing.py)用分数对 $`[11/20,1]\times[2/3,1]`$ 上的 $`(p,t)`$ 作二分覆盖。每块先试 (4) 是否不可能，再按 §3 对整个矩形算 (2) 的单侧界。$`a,b,q`$ 直接由两端取界，$`g`$ 除两端外只需检查极大点 $`2(6\eta-5)/(3\eta)`$；对可以变号的乘积取两端的不利值。只有无法判号的矩形才继续分裂。计数如下：

| 额外权重 | 被 (4) 排除的块数 | 直接判号的块数 | 最大分裂深度 | 结果 |
|---:|---:|---:|---:|---|
| 1.89 | 21 | 56 | 10 | $`U_1\gt0`$ |
| 1.91 | 9 | 19 | 11 | $`U_1\lt0`$ |

这是闭矩形的全覆盖，不是抽查网格点。不使用数值最优解、零点表或浮点运算。脚本另用不平衡的有限点列核验常数与二次项的代数公式。运行：

~~~text
python -B verify_ring_edge_crossing.py
python -B -O verify_ring_edge_crossing.py
~~~
