# 独立复核：接触点还给出第三个代数独立量

此文是数论旁支，不进入任何维数的几何证明。沿用[高维极限的相切条件](../limit-closure/theorem.md)。以下结论明确依赖复数版 Schanuel 命题：给定 $`m`$ 个在 $`\mathbb Q`$ 上线性无关的复数，它们连同各自指数一起生成的域的超越次数至少为 $`m`$。

**推论。** 在上述命题下，$`p_*,v_*,\log(1-v_*)`$ 三个数在 $`\mathbb Q`$ 上代数独立。特别地，临界指数和接触宽度本身均为超越数，且互不满足任何非零有理系数二元多项式。

## 1. 检查原来的两步推导

写 $`p=p_*,v=v_*`$，有 $`p\gt1,\ 0\lt v\lt1`$。设 $`x=\log(1-v), y=px,z=\log(2/v)`$，$`K=\mathbb Q(p,v)`$。在 $`h_p(v)=z`$ 处再用 $`\partial_v(h_p(v)-z)=0`$，可得
```math
e^y=\frac{1-pv/(p-1)}{1+pv},\qquad z=\frac{p(1-v)}{1+pv}.
```
具体地，将导数乘以 $`pv^2/(p-1)`$ 得 $`(1+pv)(1-v)^p-1+pv/(p-1)`$，先解出第一式，代回即得第二式。故 $`z,e^x,e^y,e^z`$ 都属于 $`K`$。

若 $`p=m/n`$，$`m\gt n`$ 为正整数，就有 $`(1-v)^m(1+pv)^n-(1-pv/(p-1))^n=0`$。左边是次数 $`m+n`$ 的非零有理系数多项式，故 $`v`$ 为代数数。于是 $`z\ne0`$ 与 $`e^z`$ 同为代数数，违反[林德曼定理](https://encyclopediaofmath.org/wiki/Lindemann%E2%80%93Weierstrass_theorem)。这一步也可只用所列命题的 $`m=1`$ 情形。因此 $`x,y`$ 有理线性无关。

若 $`x,y,z`$ 有理线性无关，Schanuel 给出 $`\mathrm{trdeg}_{\mathbb Q} K(x)\ge3`$，从而 $`\mathrm{trdeg}_{\mathbb Q} K\ge2`$。若相关，因前两个无关，必有 $`z=(a+bp)x`$，$`a,b\in\mathbb Q`$。左侧非零，故 $`x,y\in K`$；对这两个数用 Schanuel 得 $`\mathrm{trdeg}_{\mathbb Q}K\ge2`$。两种情况都推出 $`p,v`$ 代数独立。

## 2. 排掉相关分支，补上第三个量

若有整数关系 $`A x+B y+C z=0`$，取指数给出
```math
(1-v)^A
\left(\frac{p-1-pv}{(p-1)(1+pv)}\right)^B
(2/v)^C=1.
```
因 $`p,v`$ 代数独立，将它们替换成独立不定元 $`P,V`$ 后上式必须是有理函数恒等式。视作 $`\mathbb Q(V)`$ 上关于 $`P`$ 的有理函数，在 $`P=1`$ 处，中间括号有一阶极点，另两项与 $`P`$ 无关，所以 $`B=0`$。再分别看 $`V=1`$、$`V=0`$ 处的零极点阶数，得 $`A=C=0`$。清除分母后同样排除了所有非平凡有理线性关系。

故只能是无关分支，$`\mathrm{trdeg}_{\mathbb Q}K(x)=3`$，结论成立。

## 3. 对矩形收敛率的一点推论

令 $`G(v,p)=v\log(2/v)-(1-1/p)(1-v)[1-(1-v)^p]`$。由[矩形台阶展开](../high-limit/rect-limit.md)，$`R_n`$ 的 $`1/(n-2)`$ 项系数为
```math
A_{\mathrm{rect}}=-\frac{v z^2}{2G_p},\qquad
G_p=-\frac{(1-v)(1-e^y)}{p^2}
+(1-1/p)(1-v)e^y x.
```
因此 $`G_p`$ 关于 $`x`$ 是一次式，非零的一次项系数和常数项均在 $`K`$，$`v z^2\in K`$ 也非零。故 $`K(A_{\mathrm{rect}})=K(x)`$。同样在所述上游命题下，$`p,v,A_{\mathrm{rect}}`$ 在有理数域上代数独立。这里的系数只属于矩形门槛，不将其认作一般 $`p_n`$ 的展开系数。

**依赖边界。** 对照了[固定提交的 Lean 命题](https://github.com/openai/math/blob/0a7d702ba75d/lean/OAI/NumberTheory/Transcendence/Schanuel.lean)与[Andrew Sutherland 的核验记录](https://math.mit.edu/~drew/schanuel/)。这里用到的是核验页 Schanuel 栏所列的一般复数命题。该记录中的逐项检查与整库补充重放有不同范围；它不包括上面这个推论，也不包括长方体的几何论证。本文只复核命题到推论的逻辑，不把上游的核验算作本文的形式化验证。
