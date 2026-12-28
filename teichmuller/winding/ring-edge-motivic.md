# 多重 ζ 能不能消掉？把实数问题接到一个精确的代数检验

[首点系数](ring-edge-generator.md) · [临界权重系数](ring-edge-powers.md) · [显式双洗牌等式](ring-edge-shuffle.md) · [全阶分类](ring-edge-propagation.md) · [有理复核](verify_ring_edge_motivic.py)

本文所说的普通 ζ 值，是 $`\zeta(k)=\sum_{n\ge1}n^{-k}`$，整数 $`k\ge2`$。讨论的系数是 $`C_r,s_r,a_k,b_k`$，不包括欧拉常数所在的换元，也不包括第二支外面的 Airy 常数 $`C_*`$。这里不研究任意复自变量的 ζ 函数、导数或允许所有实数系数的表达。

取普通值域
```math
 K=\overline{\mathbb Q}(\zeta(2),\zeta(3),\zeta(4),\ldots).
```
我们的检验先作用于指定的动机多重 ζ 值，再通过 §1 列明的上游定理传递到实数。第一次非零的地方，已经有
```math
 \begin{aligned}
 C_7&\equiv-\tfrac{15921}{512}\zeta(5,3),\\
 a_8&\equiv-\tfrac{79970}{2187}\zeta(5,3),\\
 b_8&\equiv \tfrac{1041269}{6561}\zeta(5,3).
 \end{aligned}
```
这里 $`\zeta(5,3)=\sum_{m\gt n\ge1}m^{-5}n^{-3}`$，$`\equiv`$ 表示差为普通 ζ 值的有理系数多项式（完整等式另见[双洗牌稿](ring-edge-shuffle.md)）。只做消元不等于证明剩下的数真的消不掉。下面解释后一步。

## 1. 哪一步需要上游结果？

**动机侧。** 在 Brown 的多重 ζ 代数 $`\mathcal H`$ 中，把严格降序和替换为同指标的动机版本。这里有两点是已有理论：

1. [Brown，Mixed Tate motives over ℤ，定理 1.1、§§2–3](https://arxiv.org/pdf/1102.1312)给出由 2、3 构成的 Hoffman 词基，以及相应的分次和余作用。乘法可用收敛交错求和关系，参见 [Soudères，命题 4.24](https://arxiv.org/pdf/0808.0248#page=23)。因此两份生成器按相同有理运算在该代数中产生确定的元素。取周期映射后就是原来的实数系数。
2. 按 [Brown 的分解与切割规则，§§3–4](https://arxiv.org/pdf/1102.1310)，可用交换的偶字母 $`f_2`$ 和奇字母的洗牌代数描述它。特别地它是整环，单个奇数 ζ 可以归一为对应的单字母。向下所用的权 3、5 不可分解商都是一维。

**实数侧。** 还需要排除取周期后多出新的关系。我们引用独立可指认的外部输入：公开的 Lean 命题 [HoffmanBasisOver 的定义与所要求的结论](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HoffmanBasis.lean)及[同一版本的解模块，hoffman_basis_alg](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L19-L26)。所用的是该命题的第一项：所有 Hoffman 词的数值在代数数域上线性无关，**包含空词，并且跨全部权重**。不是只用同一权重的维数，也不能只用奇 ζ 的代数独立性代替它。

核对约定：上游的求和指标按严格递增的自然数逐个加 1，恰好遍历严格递增的正整数；把指数串反转就是本文的严格降序和。其布尔词遍历所有 2、3 词，包括表示 1 的空词。因而将 Brown 的基扩标到 $`\overline{\mathbb Q}`$，基的像恰为该线性无关族，故
```math
 \mathrm{per}:
 \mathcal H\otimes_{\mathbb Q}\overline{\mathbb Q}
 \longrightarrow\mathbb C
```
在此范围内单射。这一步无需再假设一般周期猜想。采用此输入后，实数侧的收敛交错乘积等式也可经上述单射直接提升。若不采用这一外部输入，本系列的否定结论应保留在动机层；相反，写出的**正向等式**仍可以直接取周期。

[Andrew V. Sutherland 的独立核验记录](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis)列出同一提交的挑战、核验方式和结果。挑战文件里的占位声明不是解文件。我们核对了声明和数学约定，没有本地重放该 Lean 证明。上游核验不覆盖本系列的生成器、计算证书或本文推论；本系列是研究手稿，非形式化成果。

## 2. 三个有理读数，不用拟合小数

用 $`\varepsilon`$ 取权重零部分，$`\partial_3,\partial_5`$ 是按单 ζ 归一的切割导子。算子按右边先作用，写
```math
 \delta=\tfrac15(\partial_5\partial_3-\partial_3\partial_5),\qquad
 D_3=\varepsilon\partial_3,\quad D_8=\varepsilon\delta,\quad
 D_{11}=\varepsilon\delta\partial_3 . \qquad (1)
```
$`D_w`$ 只读权重 $`w`$，即使输入是混合权重的总和也无妨。注意 $`D_{11}`$ **不是**三重李括号。选择这个顺序是为了保住[全阶传播证明](ring-edge-propagation.md)需要的符号。$`D_3`$ 是辅助量，它不消灭单 ζ。

定义细节见 [Brown 的定义 4.4 及式 (4.9)](https://arxiv.org/pdf/1102.1310#page=11)。为便于独立复算，以下完整说明[切词脚本](verify_ring_edge_motivic.py)的记号。

* 将严格降序的 $`(n_1,\ldots,n_d)`$ 编为 $`10^{n_d-1}\cdots10^{n_1-1}`$。使用微分形式 $`dt/(t-a)`$，所以从该字的迭代积分还原 ζ 时乘 $`(-1)^d`$。外端点补 0 和 1。
* $`\partial_r`$ 遍历所有长 $`r`$ 的连续段，删除该段后保留余字，乘上该段相对于左右紧邻端点的系数，再相加。两端相等给 0。若为 $`1\to0`$，反转段并乘 $`(-1)^r=-1`$，化到 $`0\to1`$。
* 对 $`0\to1`$ 的切段，所需的是模去正权乘积后相对单 ζ 的系数。若以 $`k`$ 个 0 起头，用洗牌正则化 $`I(0;0;1)=0`$：去掉首个 0 再插入，前 $`k`$ 种插法均给原词，因而原值等于其余插法之和乘 $`-1/k`$。若以 1 结尾或 1 多于 0，就倒序并交换 0、1，乘 $`(-1)^r`$。
* 最后对收敛词按上面的方法反解成降序指标。深度一的切段给 $`-1`$；权 5 深度二的 $`(3,2),(2,3),(4,1)`$ 分别给 $`-11/2,9/2,2`$。可由乘积、对偶和洗牌关系复得，另见[独立切词复核](verify_ring_edge_jets.py)。

例如本项目的 $`\zeta(5,3)`$ 对应 [Brown §6 中升序的 $`\zeta(3,5)`$](https://arxiv.org/pdf/1102.1310#page=17)，先切 3 再切 5 得 0，先切 5 再切 3 得 $`-5`$，故按 (1) 其 $`D_8`$ 恰好为 1。不能把两种指标顺序混用。

## 3. 为什么非零读数比“化简程序卡住”更强？

在动机分式域中记普通单 ζ 生成的子域为 $`K_{\mathrm{m}}`$，底域取 $`\overline{\mathbb Q}`$。每个 $`\partial_j`$ 作用于单个奇 ζ 时，仅在同权时给 1，其他情形给 0；偶 ζ 也给 0。所以 $`\partial_3`$ 保持 $`K_{\mathrm{m}}`$，而 $`\delta`$ 是在 $`K_{\mathrm{m}}`$ 上为零的导子。

若 $`x`$ 代数于 $`K_{\mathrm{m}}`$，取最小多项式 $`P`$。对 $`P(x)=0`$ 作用 $`\delta`$，得 $`P'(x)\delta x=0`$。特征零下 $`P'(x)\ne0`$，所以 $`\delta x=0`$。再对同一关系作用 $`\partial_3`$，得
```math
 \partial_3 x=-\frac{(\partial_3 P)(x)}{P'(x)}\in K_{\mathrm{m}}(x),
```
其中 $`\partial_3 P`$ 只作用在系数。因此 $`\partial_3 x`$ 也代数于 $`K_{\mathrm{m}}`$，故 $`\delta\partial_3 x=0`$。取逆否命题和 §1 的单射便有

```math
 \boxed{\displaystyle D_8 x\ne0\ \text{或}\ D_{11}x\ne0
 \quad\Longrightarrow\quad
 \mathrm{per}(x)\ \text{超越于}\ K .} \qquad (2)
```

这里 $`x`$ 取自生成器在动机代数中的表达；只有证明时才把导子扩到分式域，**不要求** $`\varepsilon`$ 在分式域处处有定义。由 $`\pi^2=6\zeta(2)`$，即使再允许 $`\pi`$ 或普通 ζ 域上的代数元素，(2) 仍是障碍。我们没有往底域加入一般 Gamma 值、欧拉常数或其他任意超越数。

需注意两个读数都为零时**不能**作反向推论。低权的正向可化简需要另证，下节用到的是已知维数和显式化简。

## 4. 首次命中及两个互相独立的检查

两份生成器直接按 (1) 作有理计算：

| $`w`$ | $`D_w C_{w-1}`$ | $`D_w a_w`$ | $`D_w b_w`$ |
|---:|---:|---:|---:|
| 8 | $`-15921/512`$ | $`-79970/2187`$ | $`1041269/6561`$ |
| 11 | $`-426309909/32768`$ | $`-114153483455/15116544`$ | $`79400976121/2125764`$ |

$`s_r`$ 和 $`C_r`$ 只差有理数，所以两种读数相同。权 8 的结果也与完全不同的[双洗牌消元](ring-edge-shuffle.md)逐项相符。权重不超过 7 或等于 9 时，用 $`f`$ 字母可直接看出普通乘积张满：除交换的 $`f_2`$ 外，若有两个不同的奇字母至少要花掉权重 8，要在权重 9 再加一个单位不可能；只用同一个奇字母的词本来就是其洗牌幂除以阶乘。按[原始权重奇偶限制](ring-edge-generator.md)，这也解释了为什么 $`C_8`$ 和 $`a_9,b_9`$ 暂时回到普通值，不能由首次非零就宣称往后每一阶都有障碍。

有限证书有两套实现：

1. [直接符号法](verify_ring_edge_jets.py)保留每个变量单项式，按[齐次化稿](ring-edge-jets.md)的等式算出多项式。
2. [插值法](verify_ring_edge_motivic.py)对同一齐次化问题先赋有理值，在每个有理点只递推所需的和式，再恢复系数。因为已证变量次数齐次，可以先取 $`X_1=1`$。对变量次数 $`k`$ 的多项式，枚举总和不超过 $`k`$ 的、部件至少为 2 的分拆，令 $`X_r`$ 取部件 $`r`$ 出现的次数。脚本在有理数上检查整个方阵的主元非零。把省略的 $`X_1`$ 次数补回，就恢复了**所有**系数，而不只是这些测试点上的符号。

两路在权 3、8、11 分别得到 4、41、133 个非零系数，逐个核对相等，包括空单项式和所有下标。可复算：

~~~text
python -B verify_ring_edge_motivic.py --short
python -B verify_ring_edge_motivic.py --cross
python -B -O verify_ring_edge_motivic.py --cross
~~~

[传播稿](ring-edge-propagation.md)把有限检验变成所有阶的分类。[五系数稿](ring-edge-span.md)用另一组导子研究低权空间内到底生成了多少种独立成分。那里的三重李括号与本稿的 $`D_{11}`$ 不一样，数值不能直接互比。
