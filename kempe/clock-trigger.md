# 只停最少的次数，报时的标记能放在哪里？

[不等比串的几何与记号](unequal.md) · [看看末杆竖直的四个时刻](unequal.html) · [复核](clock_trigger.py)

沿用 $\Theta=\sum\theta_j,\ S=\psi+\Theta$。末格两方向分别是 $Z_N=e^{i\Theta}$ 和 $wZ_N=e^{iS}$。前者取从 $S_{N-1}$ 指向 $N_N$ 的方向，后者从 $N_N$ 指向 $M_N$。

**问题。** 在 $[0,\pi]$ 选恰好 $N+1$ 个不同姿态和正权重，使基准及全部 $N$ 个通道的两两内积与连续时钟完全相同。只求能插值要宽松得多，这里要保留整套正交关系。

**结论。** 所有这样的规则都来自下列同一款标记：

$$
\boxed{\qquad \cos S=\lambda \cos\Theta,\qquad -1\le\lambda\le1 .\qquad} \tag{1}
$$

以 $N_N$ 为中心，沿末短杆方向量 $l>0$，沿前向方向量带号长度 $\lambda l$。**两标记上下对齐就读数**。取足够小的 $l$，必要时给杆件加延长标记。$\lambda=0$ 只要看末短杆是否竖直。取端点参数时两标记可能重合，以下按横坐标相同定义触发。

## 1　两个角合成的核

令 $B_j(\psi)=\operatorname{Re}(Z_j-r_j Z_{j-1})$。由[连续正交](unequal.md)，归一化后的每一行读数向量与另一行的内积为

$$
K(\psi,\varphi)=1+2\sum_{j=1}^N\frac{B_j(\psi)B_j(\varphi)}{1-r_j^2}.
$$

若 $\psi\ne\varphi$，则

$$
K(\psi,\varphi)=
\frac{\cos\Theta(\psi)\cos S(\varphi)-\cos S(\psi)\cos\Theta(\varphi)}
     {\cos\varphi-\cos\psi}.\tag{2}
$$

设 $w=e^{i\psi},v=e^{i\varphi}$，$D_j(w)=Z_j-r_jZ_{j-1}$，$\mathcal B(w)=wZ_N(w)$。由
$1-z_j(w)z_j(v)=(1-r_j^2)(1-wv)/[(1+r_jw)(1+r_jv)]$，逐项相减得

$$
C(w,v)=1+\sum_j\frac{D_j(w)D_j(v)}{1-r_j^2}
=\frac{1-\mathcal B(w)\mathcal B(v)}{1-wv}.
$$

于是 $K=\operatorname{Re}(C(w,v)+C(w,\bar v))-1$。代入 $1/(1-e^{iu})=(1+i\cot(u/2))/2$，用和差化积即为 (2)。

把各行乘以相应的根号权重，得到方阵。要复现连续内积就是列正交归一，等价于行正交归一。故节点间必须 $K=0$，权重只能是 $1/K(\psi,\psi)$。由 (2)，所有节点上的 $(\cos\Theta,\cos S)$ 必须指向同一条直线。这个向量不会为零，否则 $S-\Theta=\psi$ 只能是 0 或 $\pi$，而在两端 $\cos\Theta$ 非零。且 $\cos\Theta$ 只有 $N$ 个零点，不能同时覆盖 $N+1$ 个节点。因此得到 (1) 中的有限参数 $\lambda$。

## 2　只有这一段参数可用

令 $g(\psi)=\cos S/\cos\Theta$。令 (2) 中两角靠拢，得

$$
g'(\psi)=-\frac{\sin\psi}{\cos^2\Theta(\psi)}K(\psi,\psi)<0
$$

（内点且不在极点上）。分母有 $N$ 个简单零点。$g$ 从 1 降到负无穷，在每个中间区间从正无穷降到负无穷，最后从正无穷降到 $-1$。所以仅当 $-1\le\lambda\le1$ 时恰有 $N+1$ 个不同解。反过来这些节点两两正交，按前述权归一即可。

对内点，等式 (1) 也就是 $\operatorname{Re}[(w-\lambda)Z_N]=0$。令

$$
A=\Theta+\arg(w-\lambda),\qquad
\omega=\left(\Theta'+\frac{1-\lambda\cos\psi}{1-2\lambda\cos\psi+\lambda^2}\right)^{-1} .
$$

取上半平面的辐角。内点触发时 $A$ 为 $\pi/2$ 加 $\pi$ 的整数倍，$\omega=1/A'$ 就是所需权重。因为 $\cos S-\lambda\cos\Theta=|w-\lambda|\cos A$，在零点求导，利用 $\cos\Theta=\sin A\sin\psi/|w-\lambda|$ 代回 (2) 的极限，得 $K(\psi,\psi)=A'$。

当 $\lambda=1$ 时另取端点 0，当 $\lambda=-1$ 时另取端点 $\pi$。端点处直接由 $B_j$ 代入核，权为 $1/(1+2\Theta')$，是内点权 $1/(\Theta'+1/2)$ 的一半。这两套规则需经过机构摊平的姿态，实际选支要另行处理。

## 3　两个设计推论

**只看一根末杆的固定朝向。** 若要求整张表由 $S=\beta\bmod\pi$ 触发，$0<\beta<\pi$，对于 $N\ge2$ 只能选竖直。否则在这些位置 $\cos S/\cos\Theta=\cos\beta/\cos(\beta-\psi)$，要取同一有限值就要 $\cos(\beta-\psi)$ 相同，至多有两个角。水平朝向若把首尾都算上会有 $N+2$ 个节点，取其子集也不能同时满足 (1) 的共同参数。单格只需两点，确有不竖直的例外，脚本中给出一例。

**为什么旧版等比时钟算出的角度略有不同？** 若所有比值为 $r$，则 $\Theta=N\theta$，$\arg(w+r)=(\psi+\theta)/2$。故在 (1) 中取 $\lambda=-r$，就是[原来那张停靠表](slot-clock.md)的 $(2N+1)\theta+\psi=(2i+1)\pi$；取 $\lambda=0$ 才是本文的末杆竖直。二者都能无损还原同一组误差。

这是有理正交函数求积在机构中的解释。取[有理 Gauss–Chebyshev 公式](https://doi.org/10.1090/S0025-5718-05-01774-6)的前 $N$ 个参数为 $-r_j$，最后一个为 $\lambda$，就对应内参数规则。这里用 (2) 给出必要性和标记位置的几何实现。

~~~sh
python -B kempe/clock_trigger.py
~~~

[脚本](clock_trigger.py)用有理数插值核验望远镜式和对角式，并测试整个参数族的若干代表，包括端点、单格例外和等比例与旧程序的对照。
