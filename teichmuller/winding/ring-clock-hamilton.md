# 对称步进的三个小哈密顿量与切割反表示

[首点归约 §6](ring-ceiling-action.md) · [切割与规范修正](ring-slope-more.md) · [逐字及变分复核](verify_ring_clock_hamilton.py)

这里给出权 3、5、8 的通用局部公式。只要保留对称生成函数的泰勒系数，就能用向量场取括号。**不能只对两个哈密顿量取泊松括号**：还要计算它们对生成函数本身的变分，并且两个动作的顺序与切割括号相反。

## 1. 端点、导数与符号

设 $`h=y'-y`$，令
```math
 K(y,y+h)=\log h+\sum_{j\ge2}k_j(y)h^j,\qquad
 a=k_2,\quad c=k_4,\quad d=k_6 .
```
这里用**左端**系数，撇号表示 $`y`$ 导数。交换两端时对数的加法常数忽略，正次幂部分对称。比较系数给出
```math
 k_j=\sum_{i=2}^j\frac{(-1)^i}{(j-i)!}k_i^{(j-i)}.
```
这在奇数 $`j`$ 时确定 $`k_j`$，例如 $`k_3=a'/2`$。偶数阶可自由指定：改用中点坐标 $`(y+y')/2`$ 后只含偶次幂，与左端偶次系数间是对角线为 1 的三角变换。中点的四次系数是 $`c-a''/8`$，不是 $`c`$。

取 $`W=x+b`$，$`x`$ 在步进中固定，$`Y=Hy,\ B=HW`$ 满足
```math
 -K_y(y,Y)=W,\qquad K_{y'}(y,Y)=B,\qquad
 H=1+\sum_{j\ge1}x^{-j}U_j.
```
$`K_y`$ 是固定第二端点的偏导，不是固定 $`h`$ 的导数。记 $`\partial_y`$ 为对单点系数的全导数，$`\partial_y k_j^{(i)}=k_j^{(i+1)}`$，$`\partial_y b=0`$。约定
```math
 \{f,g\}=f_y g_b-f_b g_y,\qquad
 \{S,y\}=-S_b,\qquad \{S,b\}=S_y .
```
在含 $`x`$ 的式子中对 $`b`$ 求导等同于对 $`W`$ 求导。$`H`$ 保持该括号，因为 $`dK=-W\,dy+B\,dY`$。

设 $`E=\partial_3,F=\partial_5,A=[E,F]`$，切割中右边先执行。沿用[分块公式](ring-slope-more.md)，对 $`E,F`$ 各在 $`P_X,Q_X`$ **同时加** $`U_1^w/w`$，$`w=3,5`$；对 $`A`$ 不加。下文对基本生成元的 $`P,Q,\mathcal V`$ 均指修正后版本。修正不影响非平凡括号：$`\mathcal V_XU_1=0`$，加 $`T=U_1^w/w`$ 使变化多出 $`Z\mapsto[Z,T]`$，与更新式中多出的交换子相消。两个修正彼此交换。

两张基本表的本原性、平移、反序和 $`HP_X-Q_XH`$ 没有非负幂可由[脚本](verify_ring_clock_hamilton.py)在自由代数上逐项检验。$`x^{-1}`$ 项由首尾各添一个 1 的同一分块抵消，见[首点归约 §1](ring-ceiling-action.md)。这些性质在切割括号下封闭。故 $`P_X,Q_X`$ 作用为导子，在坐标上验证以下公式即可：
```math
 P_X(x)=\{S_X(y,W),\cdot\},\qquad
 Q_X(x)=\{-S_X(y,-W),\cdot\} . \qquad (1)
```
这里 $`P_X(0)`$ 指分块多项式的常数项，不是把含极点的 $`H`$ 代入零。由平移性，常数项的公式将 $`b`$ 换成 $`W`$ 就得到 (1)。在坐标上 $`U_1=\partial_y`$，因此规范修正对 $`y,b`$ 的读数均为零，但不能在一般函数上直接略掉。

## 2. 为什么变分正好是两端相加

以下先对 $`E,F`$ 使用 (1)；§4 给出括号下的封闭证明。对任意单点函数 $`f`$，
```math
 (\mathcal V_XH)f=(HP_X-Q_XH)f
 =\{S_X(Y,B)+S_X(y,-W),Hf\}.
```
右侧的哈密顿量恰是把
```math
 G_X(y,y')=S_X(y,K_y)+S_X(y',K_{y'}) \qquad (2)
```
代回 $`y'=Y`$。令 $`\mathcal V_XK=G_X`$，两端点固定。确实，对任意变分 $`G`$，由隐式式子直接得到
```math
 \delta Y=-G_y/K_{yy'},\qquad
 \delta B=G_{y'}+K_{y'y'}\delta Y .
```
又 $`Y_b=-1/K_{yy'}`$ 且 $`\{Y,B\}=1`$，所以这两个式子正是 $`\{G(y,Y),Y\},\{G(y,Y),B\}`$。注意 (2) 的两项都是加号，第一项的负号已在 $`K_y=-W`$ 内。

**常数规范。** 要求 $`G_X(y,y+h)=O(h^2)`$。由于 $`HP_X-Q_XH=O(x^{-2})`$，代回终点后的哈密顿量对 $`y,b`$ 的偏导都为 $`O(W^{-2})`$：$`Y,B`$ 的雅可比矩阵可逆且它与逆矩阵在无穷处有界。于是其非负幂部分只剩一个常数。给 $`S_X`$ 加常数会给 $`G_X`$ 加两倍常数，故可唯一消去它。由 $`h=W^{-1}+O(W^{-2})`$ 和对称性，余下的 $`h^1`$ 系数也必为零。

因此 (2) 确实在对称生成函数族内给出变化。精确地说，
```math
 \mathcal V_X k_j=[h^j]G_X(y,y+h),\qquad
 \mathcal V_X k_j^{(r)}=\partial_y^r(\mathcal V_X k_j).
```
$`\mathcal V_X`$ 固定 $`y,b`$，并与 $`\partial_y,\partial_b`$ 交换。它作用于系数的方式与 $`P_X`$ 对坐标的作用不同。

## 3. 三个显式公式

以下写 $`S_X=S_X(y,b)`$。前两个是
```math
 \begin{aligned}
 S_E={}&-b^3/3-2ab+\tfrac32a',\\
 S_F={}&-b^5/5-4ab^3+\tfrac52a'b^2
 -(8a^2+\tfrac94a''+4c)b\\
 &+20aa'+\tfrac56a'''+\tfrac52c' .
 \end{aligned} \qquad (3)
```
权 8 取 $`S_A=\sum_{i=0}^5 C_i b^i`$，则
```math
 \begin{aligned}
 C_5={}&2a',\qquad C_4=-a'',\\
 C_3={}&\tfrac{47}{12}a'''-40aa',\\
 C_2={}&18aa''+15(a')^2-\tfrac{15}{8}a^{(4)},\\
 C_1={}&120a^2a'-\tfrac{65}3aa'''-117a'a''
             +24ac'-16a'c\\
       &+\tfrac{43}{48}a^{(5)}-\tfrac{41}{12}c'''-2d',\\
 C_0={}&-28a^2a''-40a(a')^2
             +\tfrac{23}4aa^{(4)}+\tfrac{1429}{24}a'a'''
             +\tfrac{111}2(a'')^2\\
       &-12ac''-9a'c'+4a''c
             -\tfrac{211}{720}a^{(6)}+\tfrac{41}{24}c^{(4)}+d'' .
 \end{aligned} \qquad (4)
```
$`C_0`$ 虽不影响 $`P_Ay`$，却影响 $`P_Ab`$ 和下一次变分。

**直接推导。** 取 $`s=x^{-1}`$，令 $`\beta=Hb-b`$，由 §1 的端点偏导得到
```math
 h=s\left(1-bh+\sum_{j\ge2}(jk_j-k'_{j-1})h^j\right),
 \qquad \beta=\sum_{j\ge2}k'_j h^j,\qquad k_1=0 .
```
逐阶代回后，任一分块字母的作用是
```math
 U_i f=[s^i]\sum_{r,t\ge0}
 \frac{h^r\beta^t}{r!\,t!}\partial_y^r\partial_b^t f .
```
将二进制切割字按时间顺序分块，所得算子从右往左作用于坐标。比如 $`P_E(0)=U_3-2U_2U_1+U_1U_2+U_1^3/3`$，读到 $`P_E(0)y=b^2+2a`$ 和 $`P_E(0)b=-2a'b+3a''/2`$。由 (1) 积分后按 §2 定常数，即得 (3) 第一式。对 $`F,A`$ 的有限字表作同样运算给出其余各式。脚本对两端各自的两个坐标及 (2) 的所有 $`h^j,\ j\lt2`$ 逐单项式检查。

## 4. 反表示与第二种复算

令 $`X,Y_1`$ 为切割，用 $`Y_1`$ 区分终点坐标 $`Y`$。更新式为
```math
 P_{[X,Y_1]}=\mathcal V_{Y_1}P_X-\mathcal V_XP_{Y_1}+[P_{Y_1},P_X],
 \qquad \mathcal V_{[X,Y_1]}=[\mathcal V_{Y_1},\mathcal V_X].
```
这里 $`\mathcal V_{Y_1}P_X`$ 只变动算子系数。由 (1) 和 Jacobi 恒等式得到
```math
 \boxed{S_{[X,Y_1]}=
 \mathcal V_{Y_1} S_X-\mathcal V_X S_{Y_1}+\{S_{Y_1},S_X\}.} \qquad (5)
```
这不是只在模常数意义下成立。对 (2) 作 $`\mathcal V_{Y_1}G_X-\mathcal V_XG_{Y_1}`$，把两端记为 $`z_i`$。除直接变动系数的两项外，链式法则给
```math
 \sum_i\left(S_{X,b}(z_i,K_{z_i})\partial_{z_i}G_{Y_1}
          -S_{Y_1,b}(z_i,K_{z_i})\partial_{z_i}G_X\right).
```
含 $`K_{z_i z_j}`$ 的项因 Hessian 对称而抵消，剩下的恰是两端的 $`\{S_{Y_1},S_X\}`$ 之和。故 (5) 右边自动满足 (2) 和常数规范。$`b\mapsto-b`$ 反转泊松括号，因而 $`Q`$ 的更新也保持 (1)。这证明了从两个基本元开始作任意次括号的合法性。

令 $`D_X=\mathcal V_X+\{S_X,\cdot\}`$，作用于含 $`y,b`$ 及全部系数导数的函数。由于 $`\mathcal V_X`$ 保持泊松括号，(5) 等价地给出
```math
 \boxed{D_{[X,Y_1]}=[D_{Y_1},D_X].}
```
需要迭代的是这个**反表示**，不是单独的泊松向量场。

例如由 (2) 和 (3) 得
```math
 \begin{aligned}
 \mathcal V_E a={}&-10aa'+\tfrac5{12}a'''-c',\\
 \mathcal V_E c={}&-4a^2a'-\tfrac23aa'''-6ac'-2a'a''
                -16a'c+\tfrac{11}{240}a^{(5)}-d',\\
 \mathcal V_F a={}&-140a^2a'+\tfrac{23}6aa'''-28ac'
             +\tfrac{59}4a'a''-28a'c\\
             &+\tfrac9{80}a^{(5)}+\tfrac7{12}c'''-d' .
 \end{aligned}
```
只需这三式即可用 (5) 复得 (4)。脚本另从两端变分取 $`\mathcal V_E d,\mathcal V_F c`$，直接对照 $`\mathcal V_A a=[\mathcal V_F,\mathcal V_E]a`$。这些是有理数上的有限恒等式检查，不是高权消失结论。

~~~text
python -B verify_ring_clock_hamilton.py
python -B -O verify_ring_clock_hamilton.py
~~~
