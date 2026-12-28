# 把锁和自由位互换：稀疏修改能抬高代价，却不能压低它

[稀疏锁位](sparse_locks.md)的反向问题。还是四正四负循环。原来是第 $`1,2,4,8,\ldots`$ 阶不许动，其他都可按 $`e^{-\sqrt k}`$ 微调；现在**只许动**第 $`1,2,4,8,\ldots`$ 阶。前者能把代价从 $`\sqrt2`$ 降到 $`4-2\sqrt2`$，后者连一点都降不了。若反过来想提高代价，后者同样能升到 2。

## 1　结论

依旧以 $`J(c)`$ 表示导数 $`k!M_k c_k`$ 的最低双侧延拓率。设 $`s`$ 是非零有限相位和，允许有限前缀改动。若 $`v`$ 只在自然密度零的下标集合上可能非零，$`v_k\to0`$，则

```math
 \boxed{\qquad
   J(s+v)=\max\{J(s),2r\},\qquad
   r=\limsup_{k\to\infty}|v_k|^{1/k}.
 \qquad}                                                          \tag{1}
```

实列、复列均可。这是每一份实际改动的结论，不只是预算的最好值。若给零密度的自由集 $`E`$ 指定逐项误差 $`\epsilon_k\to0`$，取 $`\rho=\limsup_{k\in E}\epsilon_k^{1/k}`$，有限集约定为 0，则可达代价恰为

```math
 [J(s),\ \max\{J(s),2\rho\}].
```

因为不改动可取下端。若有更高档 $`u`$，在 $`E`$ 上用 $`v_k=\epsilon_k(u/(2\rho))^k`$，其余为零，代入 (1) 即得。有限前缀可以保持不变。

## 2　一个稀疏幂级数的短证

需要如下间隙性质：幂级数 $`F(z)=\sum a_k z^k`$ 半径为 1，非零系数下标的自然密度为零，则单位圆是自然边界。给出针对这一情形的直接证明。

反设转动后能穿过以 1 为中心的一小段弧。取 $`m=\lfloor n/2\rfloor`$，$`E_n=\{k:0<|k-n|\le m,\ a_k\ne0\}`$，$`b=|E_n|=o(n)`$。以 $`D=z\,d/dz`$ 记对数微分，令

```math
 P_n(z)=\prod_{k\in E_n}\frac{D-k}{n-k}\ F(z),\qquad
 W_m(z)=\left(\frac{(1+z)^2}{4z}\right)^m .
```

在圆盘与延拓小邻域合成的开集内，$`P_n`$ 在任意固定紧集上满足 $`|P_n|\le e^{o(n)}`$。事实上，对 $`F(ze^w)`$ 在 $`w=0`$ 用统一小圆估计，$`|D^j F(z)|\le C^{j+1}j!`$。将乘积展开，分子总界至多 $`C(C'n)^b`$，因为 $`k\le 3n/2`$、$`j!\le b^j`$。分母至少 $`\lfloor b/2\rfloor!^2`$，每个正整数距离最多出现两次。取对数即得，$`b=0`$ 单独看。

$`W_m`$ 只含 $`-m`$ 到 $`m`$ 次项，常数项 $`\binom{2m}m/4^m\ge1/(2m+1)`$。由于 $`P_n`$ 恰好杀掉附近其他系数并保留第 $`n`$ 项，故

```math
 \frac{\binom{2m}m}{4^m}a_n
 =\frac1{2\pi i}\oint P_n(z) W_m(z) z^{-n}\,\frac{dz}{z}.             \tag{2}
```

原在单位圆内积分。取充分小的固定 $`\theta>0`$，在 $`|\arg z|\le\theta`$ 用半径 $`e^\eta`$ 的圆弧，其余用半径 $`e^{-\eta}`$ 的圆弧，两端径向相接；$`\eta>0`$ 足够小，使路径及变形都在可用域内。在 $`z=e^{h+it}`$ 有

```math
 \left|\frac{(1+z)^2}{4z}\right|=\frac{\cosh h+\cos t}{2}.
```

外弧上 $`\log|W_m z^{-n}|\le O(m\eta^2)-n\eta`$；内弧及接缝上 $`\cos t\le\cos\theta`$，故对充分小的 $`\eta`$，上界为 $`-c_\theta m+n\eta`$，其中 $`c_\theta>0`$ 与 $`\eta`$ 无关。于是 (2) 迫使所有大 $`n`$ 有 $`|a_n|\le e^{-c n}`$，与半径为 1 矛盾。

## 3　为什么取大，连两项同价时也不抵消

若 $`r>0`$，由 $`\mu_k=M_k b_k/k!\sim 1/k`$，变换 $`B_v(z)=\sum\mu_k v_k z^k`$ 的半径为 $`1/r`$，缩放后可用上一节。因此[双弧判据](parabolic_lens.md)给 $`J(v)=2r`$：$`\Omega_D`$ 伸得最远的方向就在实轴上。$`r=0`$ 时变换为整函数，亦成立。

由 $`J(u+v)\le\max(J(u),J(v))`$ 及反向相减，只有 $`J(s)=2r`$ 时还需证明不能降低。设目标最近频率角为 $`\vartheta\in[0,\pi/2]`$。若 $`r=1`$，则 $`J(s)=2`$ 迫使 $`\vartheta=0`$，任意 $`o(1)`$ 误差的[下界](finite_modes.md)已经是 2。若 $`r<1`$，由[精确相位代价](vertical_boundary.md)有

```math
 r=J(s)/2=
 \begin{cases}
 \cos\vartheta,&\vartheta\le\pi/4,\\
 1/(2\sin\vartheta),&\vartheta\ge\pi/4,
 \end{cases}
 \qquad r\le\max(\cos\vartheta,\sin\vartheta).
```

由[固定指数率下界式 (4)](subexponential_tolerance.md)，这时也必有 $`J(s+v)\ge J(s)`$。这一步使用了原目标是有限相位和，并未把等价相加不抵消推广给任意目标。
