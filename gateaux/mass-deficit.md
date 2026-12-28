# 固定八个中心：质量改得越多，worst-gap至少损失多少？

[加托研究入口](README.md) · [数学考古首页](../README.md)

[插点文的八点极值](insertion.md) · [正质量点的接触曲率](contact-separation.md) · [程序](verify_contacts.py) · [输出](verify_contacts.txt)

把原见证的一成质量改分给别的位置，若挪走的和新增的各占一成，总变差距离就是 $`0.2`$。以下结论说明，即使旧点的读数也可重填，**以这份新质量和符号作证**，它能给出的真损失也至少比旧值少 $`0.2^2/80000=0.0000005`$（这里的距离须相对较近的整体朝向计算）。这不是限制任意新数据的最优见证必须使用该质量。

## 1　全域结论

沿用[第十二轮插点证书](insertion.md)中的加托单位模型，固定八处坐标为下列整数除以 $`10^{12}`$：
~~~text
1000000000000 1090999700146 1255134455346 1408468626780
1573820897062 1746967381239 1913422418180 2000000000000
~~~
令 $`s_i=(-1)^{i-1}`$，$`p`$ 是该文精确最坏概率，$`\mu_i=s_i p_i`$。$`F(c)`$ 是带符号质量 $`c`$ 的七项分组最小总模减去全部合成模，$`\delta=F(\mu)\in[0.0007946181146284200931906,0.0007946181146284200931907]`$。则

```math
 \boxed{\quad\|c\|_1=1\quad\Longrightarrow\quad
 F(c)\le\delta-\frac1{80000}\min_{\epsilon=\pm1}\|c-\epsilon\mu\|_1^2.\quad}\tag{1}
```

**无「充分靠近」条件**，但不允许移动八个中心或加新点。比如离极值不到 $`10^{-10}`$，与某个朝向的距离必小于 $`\sqrt{80000\cdot10^{-10}}<0.002829`$。

## 2　先分出方向的精确二次损失

因两个 $`\ell^1`$ 单位向量的距离至多为 2，只须处理 $`F(c)>\delta-1/20000`$。若有零项，$`F=0`$；若非交替，由[第十二轮第 2 节](insertion.md)得 $`F<1/(\sqrt3\cdot957)`$，也无需再证。整体反号后，设 $`c_i=s_i p'_i`$。

取 $`U`$ 的列为 $`u_i=s_i v_{x_i}`$，$`H=U^*U`$，$`Q=H^{-1}`$，$`d_i=\sqrt{Q_{ii}}`$，$`D=\sum d_i`$，$`w=Q\mathbf1`$，$`C=\mathbf1^\top w`$。对新质量 $`p'`$，在七项分组费用上取支撑泛函 $`\beta'`$。因 $`F(c)>0`$，由[单删公式 §2](one-deletion.md)的开锥论证，存在 $`\lambda'_i\ge d_i`$ 使

```math
 \beta'=H\lambda'/\sqrt{b'},\qquad b'=\|U\lambda'\|^2-1>0 .
```

令 $`l=\sum\lambda'_i`$，$`S(l)=l+\sqrt{l^2-C}`$，

```math
 \delta'=\frac1{\sqrt{b'}S(l)},\qquad
 g'=\frac{U\lambda'}{\sqrt{b'}}-\delta' U w.
```

单删公式给出 $`\|g'\|=1`$，$`\delta'`$ 是这个泛函对所有质量的最大漏差，故 $`F(c)\le\delta'\le\delta`$。对当前质量，设 $`B'=\|Up'\|`$，$`e'=Up'/B'`$。代回 $`\beta'=U^*g'+\delta'\mathbf1`$ 即得

```math
 \delta-F(c)=\underbrace{\delta-\delta'}_{\epsilon_1}
   +\underbrace{\tfrac12 B'\|e'-g'\|^2}_{\epsilon_2}.
 \tag{2}
```

原极值处照用无撇记号 $`\lambda,b,L=\sum\lambda_i,g=Up/B,B=\|Up\|`$。下文把 $`\epsilon_1`$ 用于约束 $`g'-g`$，再用 $`\epsilon_2`$ 拼回去。

## 3　双向量包络如何控制整个向量，而不只控制它的和

取[原证书](insertion.md)中的 $`a=H\lambda+t\mathbf1\ge0`$，其中 $`t=b/\sqrt{L^2-C}`$。置

```math
 \alpha=a^\top d,\quad \gamma=\frac{a^\top w}{C},\quad
 V=a^\top Qa-C\gamma^2,\quad l_*=\alpha/\gamma,
```

```math
 P(l)=l^2/C-1+(\alpha-\gamma l)_+^2/V,\qquad
 K(l)=1/(\delta S(l))^2 .
```

旧证书证明 $`b'\ge P(l)`$，$`P(L)-K(L)=(P-K)'(L)=0`$，在 $`[D,l_*]`$ 有 $`(P-K)''\ge m>0`$（右端取左二阶导数，程序中的 mu），之后 $`P-K`$ 递增。因 $`\epsilon_1<1/20000`$，

```math
 0\le b'-K(l)=b'(1-\delta'^2/\delta^2)
 \le \frac{2\epsilon_1}{\delta(\delta-1/20000)^2 S(D)^2} \le 2080\,\epsilon_1
 \tag{3}
```

最后一符号在 $`\epsilon_1=0`$ 时取等。又 $`m(l_*-L)^2/2>2080/20000`$，所以 $`l<l_*`$。故

```math
 |l-L|\le\sqrt{2(b'-K(l))/m}\le8820\sqrt{\epsilon_1}.
```

**保留被舍掉的平方项。** 在这段上令

```math
 \lambda_0(l)=l w/C+(\alpha-\gamma l)(Qa-\gamma w)/V .
```

它满足 $`\mathbf1^\top\lambda_0=l`$，$`a^\top\lambda_0=\alpha`$，$`\|U\lambda_0\|^2=P(l)+1`$，$`\lambda_0(L)=\lambda`$。又

```math
 \langle U\lambda_0,U(\lambda'-\lambda_0)\rangle
 =(\alpha-\gamma l)(a^\top\lambda'-\alpha)/V\ge0 ,
```

故 $`\|U(\lambda'-\lambda_0)\|^2\le b'-P(l)`$。另一方面 $`\|U(\lambda_0-\lambda)\|^2=A(l-L)^2`$，其中 $`A=1/C+\gamma^2/V`$。由三角不等式再用加权 Cauchy–Schwarz，

```math
 \|U(\lambda'-\lambda)\|^2
 \le(1+2A/m)(b'-K(l))
 \le 71^2\epsilon_1 . \tag{4}
```

这一步是把单变量极值证明变成全域稳定性的方法。

## 4　回到质量距离

由 $`K'(l)=-2K(l)/\sqrt{l^2-C}`$，以及 $`K(D)<0.723`$、$`\sqrt{D^2-C}>523`$，有

```math
 |b'-b|\le b'-K(l)+|K(l)-K(L)|
 \le\big(2080\cdot0.0071+2\cdot0.723\cdot8820/523\big)\sqrt{\epsilon_1}
 \le40\sqrt{\epsilon_1}
```

（零差仍取等）。又有 $`b'\ge K(l_*)>0.53`$，$`b>0.68`$，$`\sqrt{bb'}>0.60`$。记 $`\rho(b)=\sqrt{1+1/b}`$，则 $`|\rho'(b)|=1/(2b^{3/2}\sqrt{1+b})`$。两个向量的距离平方等于模差平方加上模的乘积乘单位方向距离平方，故

```math
 \left\|\frac{U\lambda'}{\sqrt{b'}}-\frac{U\lambda}{\sqrt b}\right\|^2
 \le(\rho(b')-\rho(b))^2+
     \frac{\|U(\lambda'-\lambda)\|^2}{\sqrt{bb'}}
 \le\left(\frac{40^2}{4(0.53)^3(1.53)}+\frac{71^2}{0.60}\right)\epsilon_1
 \le101^2\epsilon_1 .
```

因 $`\|Uw\|=\sqrt C<802`$，$`802\sqrt{\epsilon_1}<6`$，所以

```math
 \|g'-g\|\le107\sqrt{\epsilon_1}.
```

又 $`B'\ge1/\sqrt C`$，因为 $`1=\langle Uw,Up'\rangle`$。由 (2)

```math
 \|e'-g\|^2\le(107^2+2\cdot802)(\epsilon_1+\epsilon_2).
```

最后，$`\|U^{-1}z\|_1\le\sqrt{\sum|Q_{ij}|}\,\|z\|\le802\|z\|`$，此处只在列空间上求逆。这个估计来自按所有符号列取对偶范数。由归一化与三角不等式，

```math
 \begin{aligned}
 \|p'-p\|_1 &\le
 \|p-(B/B')p'\|_1+|1-B/B'|\\
 &\le2B\,\|U^{-1}(g-e')\|_1.
 \end{aligned}
```

这里用的是**旧值** $`B<0.00151`$，不要求 $`B'`$ 有同样上界。由 $`(2\cdot0.00151\cdot802)^2(107^2+2\cdot802)<80000`$，得到 (1)。

## 5　复算

[有理程序](verify_contacts.py)调用[十二轮插点证书](insertion.py)的 system，按原公开的 $`10^{60}`$ 有向区间算术，从接触组恢复 $`\lambda`$，复核上述每项比较。其余两部分复核[接触曲率与间距](contact-separation.md)。Python 3.10+ 标准库：

~~~powershell
python -I -B -OO -X utf8 ./verify_contacts.py
~~~

[预期输出](verify_contacts.txt)。全域系数 $`1/80000`$ 不是锐值。特别地，同号局部还能用另一篇的二阶检验得到系数 $`0.0000431`$。以上都是固定八个位置的结论，不把 $`F`$ 的质量亏损当成任意新位置的亏损。
