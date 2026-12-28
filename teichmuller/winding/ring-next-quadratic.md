# 二次奇环的下一阶：一个固定峰，一笔稀疏的算术修正

[两种二次参考词](ring-limit.md)都有 $`R=D_AD_B/k^2\to1/16`$。再放大一阶会看到三个不同的现象：

* **全局最高点**最终锁定在第一次孤立翻转旁。固定一对翻转的两个外侧极值会同向平移，量级为 $`k^{-1/2}`$。
* **同一对的极差**却到 $`k^{-1}`$ 才有第一笔改变量，且比极限极差小。全局最低点不能一直跟着第一对走。
* **全局最低点**通常只贡献 $`o(k^{-1/2})`$；但在零密度的特殊环长上，它还能贡献一笔 $`k^{-1/2}`$ 级的修正。其开关是一个只涉及整数或四分之一整数的共振判据。

下述定理仅关于这两个**指定的比较词**，不是[所有奇环赢家](ring-sharp.md)的下一阶定理。

## 1. 结果与可计算的开关

取 $`k=2m+1`$，$`b=m\bmod2`$，$`z=0,1`$ 分别表示[未居中](ring-density.md)和[居中](ring-defects.md)取整。把环从 0 分向两侧读，正侧沿原下标增加方向，负侧沿反向。每侧有一对参数
```math
 (e,h)=
 \begin{cases}
 (b,z),&\text{正侧},\\
 (-b,2-z),&\text{负侧}.
 \end{cases}
```
以下 $`j`$ 是该侧的对子下标。置
```math
 \begin{aligned}
 \theta_j&=\frac{j(j-e)-h(m+e-2j)/4}{k},&
 N_j&=\lfloor\theta_j+1/2\rfloor,\qquad d_j=N_j-N_{j-1},\\
 L_j&=2j-e+h/2,&
 \Delta_j&=k(N_j+1/2-\theta_j)>0 .
 \end{aligned} \qquad (1)
```
正侧的公式定义整个词：$`\sigma_0=1`$，$`(\sigma_{2j-1},\sigma_{2j})=(2d_j-1,1-2d_j)`$，$`1\le j\le m`$。负侧不用再构造：直接代入有 $`N^-_j=N^+_{m-j}-N^+_m+j`$，恰好给出反读。

在两侧合并寻找满足下式的**最小正整数** $`p=p_k`$；无解则 $`p_k=\infty`$，约定 $`1/\infty=0`$：
```math
 \boxed{\displaystyle
 0\le j\le\lfloor m/2\rfloor,\qquad
 \Delta_j+|pL_j-k|\le p^2 .} \qquad (2)
```
只需要搜索 $`p\le\sqrt k/10`$，更大的 $`p`$ 一律不纳入定义。式 (2) 的等号计入；不能把它改成严格不等式。

令 $`a=\log(16/\pi)`$，$`Z=\sum_{n\ge1}1/n^2=\pi^2/6`$。沿用[窗口稿 (1)](ring-windows.md)的补对角势 $`u`$，记 $`\Omega=\max u-\min u`$。**定理：**
```math
 \begin{aligned}
 \max u&=a+\frac{\Gamma_z}{\sqrt k}+o(k^{-1/2}),\\
 \min u&=-a-\frac{Z}{2p_k^2}+o(k^{-1/2}),\\
 \boxed{\displaystyle\sqrt k(\Omega-2a)}
 &=\boxed{\displaystyle \Gamma_z+\frac{Z\sqrt k}{2p_k^2}+o(1)} .
 \end{aligned} \qquad (3)
```
这里 $`\Gamma_0\simeq1.189075`$，$`\Gamma_1\simeq0.761034`$，精确定义在 §3。由 $`\Omega=2\log(1/(k\sin(\pi/k)R))`$，等价地
```math
 \sqrt k(1-16R)=\frac{\Gamma_z}{2}+\frac{Z\sqrt k}{4p_k^2}+o(1).
```
因此这两套词最终都从 $`1/16`$ 下方逼近。$`\sqrt k(\Omega-2a)`$ 在奇数中的自然密度意义下趋于 $`\Gamma_z`$，但没有普通极限：
```math
 \boxed{\displaystyle
 \liminf=\Gamma_z,\qquad
 \limsup=
 \begin{cases}
 \Gamma_0+Z,&z=0,\\
 \Gamma_1+\sqrt2\, Z,&z=1.
 \end{cases}} \qquad (4)
```
还可定位最高点。正侧取第一个 $`d_J=1`$；充分大时，未居中词唯一的最高点为 $`2J+1`$。居中词恰有两个最高点，是正、负侧各自第一次翻转的同一外侧位置（负侧坐标要取反）。两种词的最低点都逐渐离开任何固定编号的翻转；并没有一个固定的第二端点与最高点配对。

**相同的同号边数，排名却会反转。** 由[精确计数](ring-limit.md)，$`k\ge19`$ 时两套词都是 $`F=2\lfloor(k+6)/8\rfloor-1`$。因 $`\Gamma_1\lt\Gamma_0`$，在相对密度 1 的奇数上居中词严格胜出；但沿 §8 的第二族，居中词的修正常数 $`\Gamma_1+\sqrt2\, Z\gt3.08`$，超过未居中词在全部奇数上的上极限 $`\Gamma_0+Z\lt2.84`$，所以这里反而是未居中词严格胜出。两种胜法都保留 $`k^{-1/2}`$ 量级的差距，大于[真实圆域 $`t\ge8k`$ 的比较误差](ring.md)。

作为比较词，这给[一般收敛速度](ring-next-rate.md)的下侧一个渐近加强：
```math
 \log(16\max R)\ge-\frac{\Gamma_0+Z+o(1)}{2\sqrt k}.
```
在相对密度 1 的奇数子集上，用居中词还可把分子换为 $`\Gamma_1+o(1)`$。这里的 $`\max`$ 是在全体定重词上取的；不等式只给一边，且不附显式的起效环长。

## 2. 为什么要看翻转外侧的两个点

置 $`g_0=\log\sin(\pi/k)`$，$`g_l=\log(2\sin(\pi l/k))`$（$`1\le l\lt k`$），$`u=g*\sigma`$。取周期二次原函数 $`\Delta^2 V=\sigma-1/k`$。在每一侧的局部坐标中，它的明式是
```math
 V_{2j}=2N_j-2j(j-e)/k,\qquad
 V_{2j+1}=V_{2j}+(m+e-2j)/k. \qquad (5)
```
用正侧参数时还可以跨过接缝写成
```math
 V_r=2N^{\mathrm{side}(r)}_{\lfloor|r|/2\rfloor}
      -r^2/(2k)+br/k+\tfrac12\mathbf1_{r\ {\mathrm{odd}}}
 \qquad(-m\le r\le m).
```
改在负侧观察时交换两侧并将 $`b`$ 换为 $`-b`$。因此除一个二次多项式和奇偶底色，$`V`$ 是高度 2 的台阶函数。它本身一致有界。

记 $`Z_lV(i)=V_{i+l}+V_{i-l}-2V_i`$。由[密度稿 §2](ring-density.md)，
```math
 u_i-\bar u=-\sum_{l=1}^m w_l Z_lV(i),\quad
 w_l=-\Delta^2g_l,\quad
 f_1=0,\quad f_l=\log\frac{l^2}{l^2-1}\quad(l\ge2).
```
其中 $`\bar u=k^{-1}\log(k\sin(\pi/k))`$，$`w_l\ge f_l`$，$`\sum_{l\le m}(w_l-f_l)\le1/m`$，$`\sum_{l\gt H} w_l\le1/H`$。用 $`f`$ 代替 $`w`$ 并补齐无穷尾只损失 $`O(1/k)`$；但 §4 的两点差要保留原核。写 $`B_l=2+\mathbf1_{l\ {\mathrm{odd}}}`$，则 $`\sum_l f_l B_l=a`$。

对每个固定 $`p`$ 有
```math
 \begin{aligned}
 C_p&=N_{j+p}+N_{j-p}-2N_j,\qquad -1\le C_p\le1,\\
 Z_{2p}V(i)&=2C_p-(2p)^2/k\quad(i=2j,2j+1),\\
 Z_{2p+1}V(2j)&=2C_p+1-2d_{j-p}-(2p+1)^2/k,\\
 Z_{2p+1}V(2j+1)&=2C_p+2d_{j+p+1}-1-(2p+1)^2/k .
 \end{aligned} \qquad (6)
```
上界 $`C_p\le1`$ 对充分大 $`k`$ 成立，见[局部极限稿 §4.3](ring-limit.md)及下文 §6；下界由凸性对所有 $`p`$ 成立。跨接缝的固定偏移可把 (1) 延到负下标，因为固定 $`|j|`$ 时两侧都取 $`N_j=0`$。不越过接缝时三条等式对任意合法偏移成立，不需要 $`C_p\le1`$。

选取任意趋于极值的点，即 $`u_i\to a`$ 或 $`-a`$，用距 0 较近的方向读，$`0\le i\le m`$。由一致短尾、(6) 和 $`f_l\gt0`$（$`l\ge2`$），每个固定偏移都必须取到相应极限的等号。因为 $`L_j/k\le1/2+O(1/k)`$，不可能在附近有任意长的连续 $`d=1`$。所以：

* 最高点只能是奇数位 $`2j+1`$，此时 $`C_1=-1`$，即 $`d_j=1,\ d_{j+1}=0`$，之后任意固定长度的增量全为 0。
* 最低点只能是偶数位 $`2j`$，此时 $`C_1=1`$，即 $`d_j=0,\ d_{j+1}=1`$，之前任意固定长度的增量全为 0。

两种情况都迫使 $`j/k\to0`$（固定长度增量之和与取整前之差相差小于 1）。记该侧第 $`n+1`$ 次 $`d_J=1`$ 的位置为 $`J_n`$，从 $`n=0`$ 开始编号。候选点因此只有
```math
 i_- =2J_n-2,\qquad i_+=2J_n+1 . \qquad (7)
```
下文先证明固定 $`n`$ 的两端确实分别趋于 $`-a,a`$，因而全局极值当然可以用上述筛选。

## 3. 固定编号的台阶：两端同向平移

令
```math
 c=\tfrac12+h/8,\qquad d=\tfrac54-c,\qquad x=\sqrt{n+c}.
```
则 $`J_n=\sqrt k\,x+O_n(1)`$，因为 (1) 的取整门槛为 $`\theta_j=n+1/2`$。在尺度 $`r/(2\sqrt k)`$ 上，两侧的台阶位置趋于
```math
 {\cal Y}=\{\sqrt{j+c}:j\ge0\}\ \cup\
          \{-\sqrt{j+d}:j\ge0\}.
```
正侧台阶向上，负侧向下，这里均以当前观察方向为正。对 (7) 的两点，
```math
 \boxed{\displaystyle
 u_{i_\pm}=\pm a+\frac{\gamma_{c,d}(n)}{\sqrt k}+o(k^{-1/2}).} \qquad (8)
```
下面给出 $`\gamma`$ 的两种表达式。

固定 $`H\gt0`$，先只看 $`2\le l\le 2H\sqrt k`$。在 $`i_-`$ 处，自身台阶和奇偶底色对 $`Z_l V`$ 贡献 $`B_l`$；在 $`i_+`$ 处贡献 $`-B_l`$。这是 $`f_1=0`$ 的用处。扣除自身后，两点的二次项都给 $`-l^2/k`$，其余每个台阶 $`y`$ 在 $`l`$ 跨过它与观察点的距离后，贡献 $`2\mathrm{sgn}(y)\mathrm{sgn}(y-x)`$。端点相差有界格数不影响本阶。用 $`f_l=l^{-2}+O(l^{-4})`$ 求和，乘 $`\sqrt k`$ 后二次项贡献 $`2H+o(1)`$，其余台阶给
```math
 -\sum_{0<|y-x|\le H}
 \mathrm{sgn}(y)\left(\frac1{y-x}-\frac{\mathrm{sgn}(y-x)}H\right)+o(1).
```
截断外用 $`V`$ 一致有界，损失 $`O(1/H)`$。因带符号计数
$`\sum_{0\lt|y-x|\le H}\mathrm{sgn}(y)\mathrm{sgn}(y-x)=2H^2+O_x(1)`$，得到
```math
 \gamma_{c,d}(n)=
 \lim_{H\to\infty}\left(4H-\sum_{0<|y-x|\le H}\frac{\mathrm{sgn}(y)}{y-x}\right). \qquad (9)
```
可将截断改为 $`|y|\le H,\ y\ne x`$：正半轴加出的长 $`x`$ 区间与负半轴减去的长 $`x`$ 区间，各自的加权和都是 $`2x+o(1)`$。

为比较不同编号，令 $`H_n=\sum_{j=1}^n1/j`$，$`H_0=0`$，$`\gamma_{\mathrm{E}}=\lim(H_n-\log n)`$，并定义
```math
 f_x(t)=\frac1{\sqrt t+x},\qquad
 E_x(s)=\sum_{j=0}^{\infty}\left(\int_j^{j+1}f_x(t)\,dt-f_x(j+s)\right).
```
则
```math
 \boxed{\displaystyle
 \gamma_{c,d}(n)=2x\big(H_n-\gamma_{\mathrm{E}}-\log(n+c)\big)
             +\frac1{2x}+E_x(c)+E_x(d).} \qquad (10)
```
事实上对 $`j\ne n`$，
```math
 \frac1{\sqrt{j+c}-x}=\frac{2x}{j-n}+f_x(j+c).
```
在 (9) 的对称截断中取 $`H=\sqrt N`$，两侧都是 $`0\le j\lt N`$；补回缺少的 $`f_x(n+c)=1/(2x)`$，再用 $`\int_0^N f_x=2\sqrt N-2x\log(1+\sqrt N/x)`$，即得 (10)。

### 3.1. 常数的次序

$`s\in[1/2,3/4]`$ 时 $`0\le E_x(s)\le 1/x`$，由 $`f_x`$ 递减凸及望远镜求和。它随 $`x`$ 递减，因为对于 $`x\lt x'`$，$`f_x-f_{x'}`$ 也递减凸（可将 $`(\sqrt t+y)^{-2}`$ 对 $`y`$ 积分）。另外
```math
 E_x(s)\ge(s-1/2)\sum_{j\ge0}(-f'_x(j+s))
 \ge (s-1/2) f_x(s).
```
对 $`n\ge1`$，
```math
 0<H_n-\gamma_{\mathrm{E}}-\log(n+1/2)\le\frac1{24n^2}. \qquad (11)
```
将左侧写成 $`\sum_{j\gt n}(\int_{j-1/2}^{j+1/2}dt/t-1/j)`$。每项正且至多 $`1/(12j^2(j-1/2))`$，再用 $`\sum_{j\gt n}j^{-3}\le\int_{n+1/2}^\infty t^{-3}dt`$ 即得。

于是 (10) 的前两项之和在 $`n=0`$ 时，对 $`c=1/2,5/8,3/4`$ 分别落在 $`(0.86,0.88),(0.45,0.48),(0.07,0.09)`$。对 $`n\ge1`$，若 $`c=1/2`$，由 (11) 该和小于 $`0.52`$；若 $`c\ge5/8`$，因 $`\log((n+c)/(n+1/2))\ge1/(8(n+c))\gt1/(24n^2)`$，该和小于 $`1/(2x)\lt0.40`$。故未居中时，严格最大的是正侧的 $`n=0`$；居中时，两侧 $`n=0`$ 同为最大，其余严格较小。定义
```math
 \Gamma_0=\gamma_{1/2,3/4}(0),\qquad \Gamma_1=\gamma_{5/8,5/8}(0).
```
还要排除固定编号长期成为最低点：对所有 $`n`$，$`\gamma_{c,d}(n)\gt0`$，且随 $`n\to\infty`$ 趋于零。趋零由 (10)、(11) 直接得到。正性对 $`n=0`$ 已证，$`n\ge1`$ 时前两项之和至少
```math
 \frac1{2x}-\frac{2x(c-1/2)}{n+1/2}.
```
只在 $`c=3/4`$ 时可能为负，此时下界为 $`-1/(8x(n+1/2))`$，加上 $`E_x(3/4)\ge1/(4(x+\sqrt{3/4}))`$ 即为正。

## 4. 同一对的极差在下一阶才发生变化

更细地，对固定 $`n`$ 有
```math
 \boxed{\displaystyle
 k(2a-u_{i_+}+u_{i_-})\longrightarrow
 \frac32\lim_{H\to\infty}
 \sum_{0<|y-x|\le H}\frac{\mathrm{sgn}y}{(y-x)^2}>0.} \qquad (12)
```
例如第一对正侧翻转，未居中常数约 $`11.90`$，居中约 $`13.58`$。这与 (3) 的**全局**极差方向相反。

证明需要比 (8) 更仔细地消去尾部。自身台阶加奇偶底色记为
```math
 V^*_r=\tfrac12\mathbf1_{r\ {\mathrm{odd}}}+2\mathbf1_{r\ge 2J_n}.
```
先在整条直线上取 $`w_l,\ 1\le l\le m`$ 对它作对称差分求势。两点极差为 $`2a+O(k^{-2})`$，理由如下。$`l\ge2`$ 时两点差分之差精确为 $`-2 B_l`$，$`l=1`$ 的修正只付 $`O(w_1)=O(k^{-2})`$。$`\sum_{l\le m}w_l=\sum_{l\ge1}f_l`$，而奇数部分之差也是 $`O(k^{-2})`$：对 $`2\le l\le m`$，$`w_l-f_l`$ 等于 $`-\Delta^2\log(\sin(\pi l/k)/(\pi l/k))`$，故为 $`O(k^{-2})`$，相邻差 $`O(k^{-3})`$。用奇偶配对再加上 $`f`$ 的交错尾即得。

余项 $`X=V-V^*`$ 在所需下标上有界，$`X_{i_+}-X_{i_-}=O_n(k^{-1/2})`$。取 $`M=\lfloor2H\sqrt k\rfloor`$。在 $`l\gt M`$ 的两点差中，中心项的贡献为 $`O_n(1/(Hk))`$；另外两臂各把下标平移 3，因 $`w_l`$ 在 $`l\ge2`$ 递减，未配对项及权重差合计 $`O(w_M)=O(1/(H^2 k))`$。在短段内二次多项式的贡献恰好相消。每个其余台阶只影响三个相邻的 $`l`$，每项在 $`Z_lX(i_+)-Z_lX(i_-)`$ 中贡献 $`2\mathrm{sgn}y`$，而 $`kw_l\to1/(4(y-x)^2)`$。先取不经过台阶的 $`H`$，再令 $`H\to\infty`$，得到 (12)。把正负侧按相同 $`j`$ 配对，尾项为 $`O_x(j^{-3/2})`$，改变截断方式不影响极限。每个 $`j\ne n`$ 的配对贡献为正，单独 $`j=n+1`$ 的正贡献就超过 $`j=n,n+1`$ 的两个负项，故极限严格为正。

## 5. 编号趋向无穷时：远尾平均掉了

现在考虑 §2 筛出的候选点，其中翻转编号趋于无穷，因而
```math
 j/\sqrt k\longrightarrow\infty,\qquad j/k\longrightarrow0,
 \qquad \lambda=k/L_j\longrightarrow\infty,\qquad \lambda=o(\sqrt k).
```
这里 $`j`$ 仍是 (6) 的中心：峰点用 $`i=2j+1,\ d_j=1`$；谷点用 $`i=2j,\ d_{j+1}=1`$。把势与基准 $`\pm a`$ 相减，忽略 $`O(k^{-1})`$，即
```math
 u_i\mp a=\sum_{l=2}^m f_l\big(2V_i\mp B_l-V_{i+l}-V_{i-l}\big)+O(k^{-1}). \qquad (13)
```
对任意固定 $`\eta\gt0`$，(13) 中 $`l\ge\eta\sqrt k`$ 的部分都是 $`o(k^{-1/2})`$。

证明：由取整在中心或下一格发生翻转，$`\theta_j`$ 距相应半整数为 $`o(1)`$，从 (5) 得峰点 $`V_i=5/2-2c+o(1)`$、谷点 $`V_i=-2c+o(1)`$。故 $`2V_i\mp B_l`$ 在两种情况下的奇偶平均均为 $`5/2-4c+o(1)`$。在任何固定比例子段 $`\eta\sqrt k\le l\le H\sqrt k`$ 上，按奇偶分别看 $`V_{i\pm l}`$。对子下标写成 $`j+r`$，$`\theta_{j+r}=\theta_j+r/\lambda+r^2/k`$。小数部分趋于均匀：任取固定非零整数频率 $`q`$，线性部分的几何和为 $`O_q(\lambda)`$，二次因子在该段总变差 $`O_{H,q}(1)`$，分部求和后仍是 $`o(\sqrt k)`$。由三角多项式逼近及跳跃点的零测性，取整误差平均趋于零。由 (5)，两种奇偶位分别有平均 $`-h/4`$ 与 $`1/2-h/4`$，合起来每一臂为 $`5/4-2c`$，刚好抵消中心项。分段逼近连续权 $`k f_l\sim(l/\sqrt k)^{-2}`$，再让 $`H\to\infty`$ 用有界尾，即证。

对峰点，短段由 $`C_p\ge-1`$ 及 (6) 直接给出 $`u_i-a\le O(\eta/\sqrt k)+o(k^{-1/2})`$，因为唯一可能的超额来自 $`l^2/k`$。令 $`\eta\downarrow0`$，故所有编号趋于无穷的峰点满足 $`\limsup\sqrt k(u_i-a)\le0`$。结合 §3 的严格比较，任何全局最高点最终都只能是开头指定的第一对。居中时两侧确实并列：$`N^-_j=N^+_{j+b}`$，由 (5) 有 $`V_{-i}=V_{i+2b}`$，于是势也有这条反射轴。这里若 $`b=1`$，只需核对 $`0\le i\le k-3`$，剩下的点 1 自己固定。至此 (3) 第一式及最高点位置已证。

对谷点则不同：$`C_p`$ 可以等于 2，接下来要精确数出这种双侧进位。由 (8) 和 $`\gamma_{c,d}(n)\gt0`$ 且趋零，已知
```math
 \limsup\sqrt k(\min u+a)\le0,
```
并且全局最低点不可能有有界的翻转编号。故谷点只需处理本节的尺度。

## 6. 双侧进位的算术门槛

写 $`\kappa=1/4`$（$`z=0`$）或 $`1/8`$（$`z=1`$），$`Q=k^{1/4}`$。在谷点 (6) 的短段 $`1\le p\le P=\lfloor\eta\sqrt k\rfloor`$ 内，取 $`0\lt\eta\lt1/10`$。因 $`d_{j+1}=1`$，有 $`\Delta_j/k\le1/\lambda+1/k=o(1)`$。令
```math
 A_p=C_p-1,\qquad
 v_p=(p^2-\Delta_j)/k .
```
由 (1)，$`A_p=1+\lfloor p/\lambda+v_p\rfloor+\lfloor-p/\lambda+v_p\rfloor`$。因此 $`A_p\in\{-1,0,1\}`$，且
```math
 \begin{array}{ll}
 A_p=1 &\Longleftrightarrow\ \exists n\in\mathbb Z\ \text{使}\quad
              |pL_j-nk|+\Delta_j\le p^2,\\
 A_p=-1 &\Longleftrightarrow\ \exists n\in\mathbb Z\ \text{使}\quad
              |pL_j-nk|+p^2<\Delta_j .
 \end{array} \qquad (14)
```
第一行中必有 $`n\ge1`$，因为 $`p\le P=o(L_j)`$。第二行也不会出现 $`n=0`$：$`\Delta_j\le L_j+1`$，最小的 $`p=1`$ 也只可能取等。

若第一行成立，令 $`D=pL_j-nk`$，$`\tau=e^2/4+h^2/16-h/8`$。配方得
```math
 \theta_j=\frac{2n^2 k+4nD-hp^2}{8p^2}
             +\frac{D^2}{4p^2 k}-\frac{\tau}{k}. \qquad (15)
```
第一项到半整数的距离至少为 $`\kappa/p^2`$。下证第一项不是半整数，因 $`h`$ 为偶数时分母可约为 $`4p^2`$，就够了。先把 $`p,n,D`$ 同除以 $`\gcd(p,n)`$，不改变该项。

* $`h=1`$ 时，$`2D`$ 与 $`p`$ 同奇偶。若 $`p`$ 奇，分子奇；若 $`p`$ 偶，则 $`n`$ 奇、$`D`$ 整，分子模 4 为 2。
* $`h=0`$ 时，若 $`n`$ 奇则 $`n^2 k+2nD`$ 奇；若 $`n`$ 偶则 $`p`$ 奇且前式是 4 的倍数，均不可能等于奇数乘 $`2p^2`$。
* $`h=2`$ 时，半整数要求 $`n^2 k+2nD\equiv3p^2\pmod{4p^2}`$。一奇一偶时由奇偶性排除。若两者都奇，由 $`e=-b`$，左侧模 4 为 $`-k+2(1+b)\equiv1`$，右侧为 3。

因而
```math
 \frac{\kappa k}{p^2}\le \Delta_j+D^2/(4p^2)-\tau
 \le p^2+1/16,\qquad
 p\ge(\kappa^{1/4}-o(1))Q . \qquad (16)
```
第一步取的是 (15) 中第一项到 $`N_j+1/2`$ 的距离乘 $`k`$；由 (1)，$`\Delta_j`$ 是正的四分之一整数，故括号为正。第二步用 $`|D|\le p^2-\Delta_j`$ 和 $`\tau\ge-1/16`$。对固定 $`p`$，这个论证也排除了 (6) 中 $`C_p\ge2`$：即使没有谷点假设，发生双进位也必有 (14) 第一行的整数，允许 $`n=0`$。

## 7. 为什么只须检查第一重共振

把 (6) 代回 (13)，由 §5 的远尾和短段二次项界，得到
```math
 u_{2j}+a=
 2\sum_{p\le P} f_{2p+1}d_{j-p}
 -2\sum_{p\le P}(f_{2p}+f_{2p+1})A_p
 +O(\eta/\sqrt k)+o_\eta(k^{-1/2}). \qquad (17)
```
固定 $`\eta`$，第一项为 $`(Z/2+o(1))/\lambda^2`$。事实上，沿着 $`p=1,2,\ldots`$ 读，$`d_{j-p}=1`$ 的第 $`n`$ 个位置除以 $`\lambda`$ 趋于 $`n`$。这是因为 $`d_j=0`$，而 $`N_j-N_{j-p-1}`$ 数已过的跳跃，取整前的初始相位趋于 $`1`$，在 $`p/\lambda`$ 趋于非整数 $`s\gt0`$ 时计数趋于 $`\lfloor s\rfloor`$。并且第 $`n`$ 个位置至少为常数乘 $`n\lambda`$：计数至多 $`(p+1)/\lambda+1`$，首个位置另用其极限即可。因此可用 $`\sum n^{-2}`$ 控制尾部。

下面按 (14) 中的整数 $`n`$ 分组。$`A_p\ne0`$ 时 $`p\asymp n\lambda`$，且
```math
 |p-n\lambda|\le \lambda(p^2+\Delta_j)/k.
```
所以每个 $`n`$ 只对应 $`O(1+n^2\lambda^3/k)`$ 个 $`p`$。对任意 $`N\ge1`$ 有
```math
 \sum_{\substack{p\le P,\ A_p\ne0\\n\ge N}}
 \frac1{p^2}
 \le \frac{C}{N\lambda^2}+\frac{C\eta}{\sqrt k}. \qquad (18)
```
确实，逐组求和的第二项每组 $`O(\lambda/k)`$，而组数 $`O(P/\lambda)`$。以下可对任意子列再取子列，使 $`\lambda/Q`$ 在扩充实轴上收敛。

1. 若 $`\lambda/Q\to0`$，使 (17) 变小的只有 $`A_p=1`$，由 (16) 其 $`n\ge c_0Q/\lambda`$，故总损失 $`O(1/(Q\lambda)+\eta/\sqrt k)=o(1/\lambda^2)`$。这不可能是全局最低点。
2. 若 $`\lambda/Q\to\infty`$，由 (18) 及 (17) 先令 $`k\to\infty`$ 再令 $`\eta\downarrow0`$，有 $`\sqrt k(u_{2j}+a)\to0`$。
3. 若 $`\lambda\asymp Q`$，每个固定 $`n`$ 的可能位置至多一个，因为上述允许的半宽为 $`O_n(1/Q)`$。它若存在，(17) 第二项中该位置的系数乘 $`\lambda^2`$ 后趋于 $`-1/n^2`$（尚未乘 $`A_p`$）。若第一重 $`n=1`$ 没有正进位，即 (2) 在该中心没有小偏移解，那么后面的正进位即使全部出现，总贡献也至多为 $`Z-1\lt Z/2`$。由 (18) 截尾再令 $`\eta\downarrow0`$，得到 $`\liminf\lambda^2(u_{2j}+a)\ge1-Z/2\gt0`$。

剩下唯一能向下突破的情况是 $`\lambda\asymp Q`$ 且存在第一重正进位 $`p\sim\lambda`$。这时**每个固定的高重进位都跟着出现**：
```math
 \Delta_j+|npL_j-nk|\le n p^2\le n^2p^2.
```
每个固定 $`n`$ 的唯一可能位置已被占用，不会再有 $`A_p=-1`$ 与之相抵。用 (18) 先取任意多固定组再放开尾部，得
```math
 u_{2j}+a=-\frac{Z}{2p^2}+o(k^{-1/2}). \qquad (19)
```

反过来，若 (2) 有 $`p=O(Q)`$，由 (16) 及 $`|pL_j-k|\le p^2`$ 有 $`\lambda\sim p\asymp Q`$，$`j\asymp k^{3/4}`$。且 $`\Delta_j\le p^2=o(L_j)`$，故 $`d_{j+1}=1`$、$`d_j=0`$。这就满足 (19) 的全部条件，不需要先知道这个位置是赢家。取最小 $`p_k`$ 给出 (3) 第二式的上界；若 $`p_k/Q\to\infty`$，用 §5 的 $`\limsup`$ 代替。下界则对真正的全局最低点使用上述分类，任何 (19) 中的 $`p`$ 都不小于 $`p_k`$。按子列原则，(3) 得证。

## 8. 最大修正与零密度

由 (16)，(3) 中的额外修正上极限至多为 $`Z/(2\sqrt\kappa)`$。以下两个族都在正侧达到它；表中 $`p\ge12`$ 是构造的第一重进位位置，不是预设它为最小解。

| 取整 | 条件 | $`k`$ | $`j`$ | $`pL_j-k`$ | $`\Delta_j`$ |
|---|---|---|---|---|---|
| 未居中 | $`p`$ 偶 | $`4p^4-6p^2+1`$ | $`p(2p^2-3)`$ | $`-1`$ | $`p^2-3/2`$ |
| 居中 | $`p\equiv3\pmod4`$ | $`((16p^2-11)p^2+1)/2`$ | $`((16p^2-11)p+1)/4`$ | $`-1/2`$ | $`p^2-1/2`$ |

直接代入 (1)；第一行 $`b=0`$，第二行 $`b=1`$。第二行恰好是 (2) 取等，说明保留等号的必要性。两行都满足 $`p^4/k\to\kappa`$，所以得到 (4) 的上极限。

最后证明：固定任意 $`B\gt0`$，$`p_k\le Bk^{1/4}`$ 的奇数 $`k`$ 占比趋零。对这样的第一重进位，(15) 给出正整数
```math
 T=8p^2(N_j+1/2)-2k-4D+hp^2
   =\frac{8p^2}{k}\big(\Delta_j+D^2/(4p^2)-\tau\big)=O_B(1).
```
因 $`D=pL_j-k`$ 且 $`2L_j`$ 整，$`T\equiv2k\pmod p`$。于是 $`2k-T`$ 有一个与 $`k^{1/4}`$ 同量级的因子。

这里给一个足够用的零密度短证，以免把“有因子”当成自动稀少。取 $`X\le k\lt2X`$，固定 $`T`$，则 $`2k-T=uv`$，其中 $`u\asymp X^{1/4}`$，$`v\asymp X^{3/4}`$。令 $`Y=X^{1/16}`$，$`\nu(n)`$ 数不超过 $`Y`$ 的不同素因子，$`S=\sum_{p\le Y,\ p\ {\mathrm{prime}}}1/p\to\infty`$（欧拉乘积控制调和和）。对 $`1\le n\le L`$ 均匀取样，$`L\asymp X^t,\ t=1/4,3/4,1`$，分别有
```math
 \mathbb E\nu=S+O(Y/L),\qquad
 \mathbb E(\nu-S)^2\le S+O(Y^2/L).
```
这是把整除指示函数相加：单个素数的概率为 $`1/p+O(1/L)`$，不同两素数的联合概率为 $`1/(pq)+O(1/L)`$。由切比雪夫不等式，除 $`o(X)`$ 对因子外，$`u,v`$ 各有至少 $`0.8S`$ 个这样的素因子。两者共同的小素因子平均数至多 $`\sum_p1/p^2`$（在包含这些因子对的整矩形上平均），故除 $`o(X)`$ 对外，交集大小小于 $`0.2S`$。其余乘积的 $`\nu`$ 就至少是 $`1.4S`$，而在所有 $`O(X)`$ 个整数中这样的数只有 $`o(X)`$ 个。异常因子对也至多产生 $`o(X)`$ 个不同乘积，故结论成立。对有限多个 $`T`$ 求并，再对二进区间求和即得自然密度零。

所以修正项在密度意义下趋零，且非负，得到 (4) 的下极限。特别地，**只做普通环长的数值拟合，很容易漏掉稀疏的第二笔修正。**

## 复算

~~~text
python -B verify_ring_next_quadratic.py
~~~

[脚本](verify_ring_next_quadratic.py)用 Python 3.11+ 标准库及 [verify_winding.py](verify_winding.py) 的有理对数区间，核对常数、两侧台阶公式、进位条件及两族的整数算术。样本检查不代替无穷极限或零密度证明。
