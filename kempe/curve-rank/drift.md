# 轨迹偏了一点，两个读头还能有多准？

[沿曲线降秩](README.md) · [精确复算](drift.py)

让三路读数沿 $v_\epsilon(t)=(1,t,t^2+\epsilon t^3)^\top$ 变化，$-1\le t\le1$。要把 $v_\epsilon^\top A v_\epsilon$ 换成至多两路带权平方，要求在整段轨迹上尽可能接近。可以针对 $A$ 和已知的 $\epsilon$ 重新选两路，而不是沿用原来的两路。度量取最大绝对误差，不取相对误差。

记 $L_\epsilon(M)=v_\epsilon^\top M v_\epsilon$。定义

$$
\begin{aligned}
E_+(\epsilon)&=\sup_{0\preceq A\preceq I}
  \inf_{H\succeq0,\ \operatorname{rank}H\le2}
    \|L_\epsilon(H-A)\|_\infty,\\
E_\pm(\epsilon)&=\sup_{A=A^\top,\ \|A\|_{\rm op}\le1}
  \inf_{H=H^\top,\ \operatorname{rank}H\le2}
    \|L_\epsilon(H-A)\|_\infty.
\end{aligned}
$$

**定理。** 原来 $\epsilon=0$ 时两种误差均为零。只要 $\epsilon\ne0$，读数就能唯一确定整张对称阵，一般不再能精确降秩。但在零附近，

$$
\boxed{\qquad E_+(\epsilon)\sim |\epsilon|^3/8,\qquad
E_\pm(\epsilon)\sim |\epsilon|^3/4.\qquad}
$$

因此丢掉精确关系不代表误差就是一阶。几何漂移缩到十分之一，最坏最优误差渐近缩到千分之一。两栏的**目标类也变了**，不是给同一目标放宽输出符号反而损失精度。

## 1　怎样消掉头两阶

把第三坐标记为 $z$。第一步用抛物线的零关系 $z-t^2$；在新轨迹上它留下 $\epsilon t^3$。再减 $\epsilon tz$，只剩 $-\epsilon^2 t^4$；补 $\epsilon^2z^2$，得到 $2\epsilon^3 t^5+\epsilon^4 t^6$。这三步都只用原坐标的二次式。

还可以把五次项的最大值压小。令 $J_\epsilon$ 是下面这个关于 $(1,t,z)$ 的二次式矩阵：

$$
z-t^2-\epsilon tz+\epsilon^2z^2+
\epsilon^3(-5tz/2+5t/8).
$$

沿轨迹代入后，

$$
L_\epsilon(J_\epsilon)
=\frac{\epsilon^3}{8}T_5(t)+\epsilon^4(t^6-5t^4/2),\qquad
T_5=16t^5-20t^3+5t .
$$

$T_5(\cos\theta)=\cos(5\theta)$。第二项括号的绝对值至多 $3/2$，在 $t=-\operatorname{sign}\epsilon$ 两项同号取等。因此 $u=|\epsilon|$ 时误差恰为 $u^3(1/8+3u/2)$。

**如何让矩阵真降秩？** 沿 $H=A+sJ_\epsilon$ 移动。若 $0\preceq A\preceq I$ 已经奇异，取 $s=0$；否则走到第一次奇异即停。因 $J_\epsilon$ 第二个对角元恒为 $-1$，所需步长至多 1，且到达时仍半正定。事实上这类问题的最坏输入总可取 $I$：任何把 $I$ 送到半正定边界的改变量，从 $A\preceq I$ 出发，沿同一方向不晚于原步长就会触及边界。这条论证适用于任意维数的**降一秩**和任意线性读数范数。

对于任意符号，$J_0$ 的谱为 $-1,1/2,-1/2$。当 $u$ 充分小时 $J_\epsilon$ 可逆，$\det(A+sJ_\epsilon)$ 是实三次式，必有实根。在根处取单位核向量，得 $|s|\le1/\sigma_{\min}(J_\epsilon)=2+O(u)$。两条上界得证。

## 2　为什么第三阶不能也消掉

对误差矩阵 $M=H-A$ 写 $g=L_\epsilon(M)=\sum_{j=0}^6g_jt^j$，令 $s=2M_{02}$，下标从 0 起。直接展开得

$$
\begin{gathered}
g_5-2\epsilon g_4+2\epsilon^2g_3=2\epsilon^3s,
\qquad g_6=\epsilon g_5/2,\\
M_{00}=g_0,\quad 2M_{01}=g_1,\quad M_{11}=g_2-s,\\
2M_{12}=g_3-\epsilon s,\qquad
M_{22}=g_4-\epsilon g_3+\epsilon^2 s .
\end{gathered}\tag{1}
$$

这也证明了 $\epsilon\ne0$ 时的单射性。若误差为 $O(u^3)$，则所有系数均为 $O(u^3)$（次数固定，七点插值即可），由 (1) 得 $s$ 有界。沿任何趋零序列取子列，使 $s\to s_*$，且 $g/\epsilon^3$ 的系数收敛。于是 $M\to s_*J_0$，而极限多项式次数至多五，五次系数恰为 $2s_*$。其最大绝对值至少为 $|s_*|/8$：否则减去 $s_*T_5/8$，一个次数至多四的多项式在 $T_5$ 的六个交替极值点之间至少有五个零点。

对 $A=I$，极限矩阵 $I+s_*J_0$ 必奇异，故 $|s_*|\ge1$。另取 $A_*$，在 $J_0$ 的 $-1$ 和 $1/2$ 两个单位特征向量间作交换，在剩下的 $-1/2$ 方向上不动。它是实对称正交阵，且

$$
\det(A_*+sJ_0)=(s/2-1)(1+s^2/2).
$$

唯一实根为 2，故第二种最坏误差至少有 $1/4$ 的首项。对趋于下极限的近优序列应用以上论证即得所需下界；若归一化误差无界则不用此论证。

## 3　不靠取极限也能核对

令 $0<u\le1/8$，记 $\delta=u/2+u^2+5u^3/4$。对 $E_+$ 取 $(c,b)=(1,1)$，对 $E_\pm$ 取 $(c,b)=(1/2,1/2-\delta)$。则

$$
\frac1{(c+u/2+u^2)(8+16u+40u^2)+42u^3}
\le\frac{E(\epsilon)}{u^3}
\le\frac{1/8+3u/2}{b}.
$$

上界由 $J_\epsilon-J_0$ 的行绝对值和至多 $\delta$ 得。下界对 §2 的两个见证矩阵检验。若 $\eta=\|g\|_\infty$，写 $g=\sum a_jT_j$。由余弦正交性 $|a_j|\le2\eta$；对 $g$ 的奇部用五次交替极值，得 $|a_5|\le\eta$。又 $a_6=\epsilon a_5/4$。于是 $|g_j|/\eta$ 对 $j=0,\ldots,5$ 的上界依次为 $1,13,21,28,16+12u,16$。代入 (1) 逐行取绝对值和得

$$
|s|\le(8+16u+40u^2)\eta/u^3,\quad
\|M-sJ_0\|_{\rm op}\le(u/2+u^2)|s|+42\eta .
$$

两个见证分别有 $\sigma_{\min}(A+sJ_0)\ge1-c|s|$；对 $A_*$ 看二阶块的根 $-s/4\pm\sqrt{1+9s^2/16}$ 和另一个根 $1-s/2$ 即知。因 $A+M$ 奇异，这个最小奇异值不超过 $\|M-sJ_0\|_{\rm op}$。合并即得。

[drift.py](drift.py)用有理数及 $\mathbb Q(\sqrt2)$ 精确核验，输出可行方案及最坏误差的两个不同区间；显示端点向外取整。未把有限 $\epsilon$ 的候选方向当作精确最优方向。

~~~sh
python -B kempe/curve-rank/drift.py
python -B kempe/curve-rank/drift.py -1/1000
~~~

这里是重新标定后的误差。若明知轨迹变了却仍只用旧关系 $z-t^2$，误差就是 $|\epsilon|$，不会自动降到三阶。
