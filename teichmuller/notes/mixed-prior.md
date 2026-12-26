# 16、21、26 号：哪一步是老定理，哪一步还值得查？

**结论。** 按现有同期书评，泰希米勒的极限交换命题可归入 W. H. Young 的全微分判据。没有找到可据以确认“后来某某直接沿用泰氏命名”的外部论文，也不能说定义已经失传。较有区分力的候选是**把无穷小余项改成有限误差，求两条拟合斜率间的最坏差值**。它还能给出一个位置权和法向权不对偶的平面等周问题。两种表述均须继续查重；没有首创结论。

## 1. 历史证据与误读风险

| 全集号 | 可直接核对的材料 | 能说到哪一步 |
|---|---|---|
| 16 | [Klose 书评，JFM 65.0210.01](https://api.zbmath.org/v1/document/2510254)，Deutsche Mathematik 4 (1939), 131–133 | 提出按总距离控制偏导余项、两次新意义的偏导可交换，未附证明，书评指向 1940 年详文。 |
| 21 | [1940 正文书目，JFM 66.0232.03](https://zbmath.org/2506049) / [Zbl 0022.32205](https://zbmath.org/3036467)，卷 5, 64–72；[M. Müller 长评，JFM 66.0232.04](https://api.zbmath.org/v1/document/2506050) | **长评的题头却是勘误**，正文包含四种等价定义、混合偏导结论及向量分析等。按经校订的综述使用，不能说亲见了 1940 年某页原文。 |
| 26 | [Schulenberg 书评，JFM 67.0180.02](https://api.zbmath.org/v1/document/2502522) / [Zbl 0026.10603](https://zbmath.org/3041462)，卷 6, 281–282 | 书评说明原作的评介已计入更正。数据库标 1941，[Schappacher–Scholz 1992，印刷页 34](https://irma.math.unistra.fr/~schappa/NSch/Publications_files/1992_Teichm.pdf#page=19) 标 1942。不能仅据书评反推具体改了哪个公式。 |

按上表的公开链接可核对 zbMATH 记录 2510254、2506050、2502522、3036467、3041462。JFM 和 Zbl 是不同条目，不是五篇文章。3041462 带有被引标记，不能据此确认外部定义传承，也不能声称零引用。

## 2. 与经典判据的精确关系

平移到原点，记 $r=\sqrt{x^2+y^2}$。据上述长评，$`g`$ 的泰氏 $x$ 偏导等于 $p$，指

```math
g(x,y)-g(0,y)-px=o(r).
```

这恰等价于 $g(x,y)-g(0,y)$ 在原点全微分，导数为 $(p,0)$。它蕴含普通 $x$ 偏导存在并同值；反向不成立：$`g=xy^2/(x^2+y^2)`$ 在原点补零，普通偏导为零，但沿 $x=y$ 检查即失败。

若 $f$ 在邻域有普通一阶偏导，设

```math
F(x,y)=f(x,y)-f(x,0)-f(0,y)+f(0,0).
```

对 $`f_x`$ 取泰氏 $y$ 偏导 $c$，对 $`f_y`$ 取泰氏 $x$ 偏导 $d$，等价于

```math
F_x=cy+o(r),\qquad F_y=dx+o(r).
```

所以 $`F_x,F_y`$ 在原点全微分，[Máté 定理 3，页 3–4](https://www.math.purdue.edu/~eremenko/dvi/mixedpartial.pdf#page=3) 以及 [Minguzzi 第 2 页第 3 条](https://arxiv.org/pdf/1309.5841#page=2) 所列的 **Young 判据直接给出 $c=d$**。如果内层偏导也要求按泰氏定义在邻域存在，这仍是充分论证，因为它们在那里逐点等于普通偏导。这里说的是数学上的化归，**不是**对抄袭、直接承袭或完整向量分析理论等价的判断。

另一近邻 [Minguzzi 定义 2，第 3 页](https://arxiv.org/pdf/1309.5841#page=3) 的强偏导用同一切片上任意两点的间距控制余项，比总半径更强。取 $g(x,y)=x^2\sin(1/x)$，在 $x=0$ 补零。泰氏 $x$ 偏导为零，但 $x\ne0$ 处的导数有不趋零的序列；若强偏导存在，在两点差商中让第二点趋近第一点就会迫使这些导数趋零。故不能把两个定义当作同一条。

## 3. 有限误差才是候选

令 $`|F_x-cy|\le Ur`$、$`|F_y-dx|\le Vr`$，$`U,V\gt0`$。此时 $c,d$ 是拟合参数，**未必是轴上真实混合偏导**。待查的精确对象为

```math
M(U,V)=\min_{t\gt0}\{U H(t)+V H(1/t)\},\qquad
H(t)=\int_0^1\sqrt{1+t^2 s^2}\,ds .
```

取最简单的对角矩形及端点估计，$`U=V=1`$ 时只能给出 $2\sqrt2$；积分比较并构造饱和例得到的候选锐值为 $`\sqrt2+\mathrm{arsinh}(1)`$。Young 的零余项命题既不提供这个非零误差常数，也不提供取等构造。该几何比较还可在不假定偏导连续的条件下，分别减去显式光滑上、下界的原函数，使用一元中值定理；不必直接对任意偏导套基本定理。

## 4. 不能只搜偏导：等周问题的撞车点

若取得 $c-d=M$ 的全平面 $C^1$ 锐例为 $G$，则沿正向分段光滑 Jordan 曲线有

```math
M\,\mathrm{Area}=\oint (G_x-cy)\,dx+(G_y-dx)\,dy
\le\oint r\,(U|dx|+V|dy|).
```

这把相同常数转为**欧氏位置权、加权一范数方向成本、普通面积**的问题。用外法向写，方向成本为 $`V|\nu_x|+U|\nu_y|`$，注意系数互换。需另外验证取等；仅有一般等周不等式并不自动证明原分析问题存在拟合斜率的锐例。

| 近邻 | 已核材料与关键区别 |
|---|---|
| Brasco–Franzina 的加权 Wulff 不等式 | [附录定义 A.1、定理 A.4，页 27–29](https://cvgmt.sns.it/media/doc/paper/1907/pstekl_final_rev.pdf#page=27) 采用 $`V(\lVert x\rVert)\lVert\nu\rVert_*`$，位置范数与法向范数为**对偶配对**。本问题要求欧氏位置权配加权一范数法向权，不是该公式的直接代入。例：$`U=V=1`$，若径向改用无穷范数才与一范数对偶，得到常数 2；仅放大到欧氏权仍只能沿用 2，尚未得到约 2.29559 的锐值。 |
| Cabré–Ros-Oton–Serra 的齐次加权 ABP 法 | [摘要与引言](https://arxiv.org/pdf/1304.1724#page=1) 的周长和体积采用相同密度，并有凹性条件；本题面积不加权。 |
| Paoli–Trani 的各向异性边界矩 | [第 2 页，定理 1.2 前的定义](https://arxiv.org/pdf/1807.05007#page=2) 用极范数及配套的各向异性周长、体积，对有界凸集优化，不等同于这里的混合范数。 |
| Saracco 的加权 Cheeger 问题 | [定义 2.4，第 4 页](https://arxiv.org/pdf/1610.02717#page=4) 涉及随位置变化的 Finsler 型成本，有一致比较条件；本题 $r$ 在原点退化。抽象存在性、相对等周性质也不等同于明确最优常数的公式。 |
| Saracco–Stefani 的径向加权各向异性周长 | [引言及目标](https://cvgmt.sns.it/media/doc/paper/6082/weighted_Archimedes.pdf#page=1) 研究嵌套凸体的单调性，不是本题的定面积锐界。 |

已知校准法、散度定理和 Wulff 形理论都不是本项目首创。更精确的比对目标是上面的**非对偶**位置与法向组合，以及一般 $U,V$ 时最优长宽比随二者变化的公式。即使找不到一字不差的先例，仍可能是更一般定理的推论。

## 5. 检索边界

- 查德文题名、Teichmüller + Vektoranalysis、partielle Differentialquotienten、Vertauschbarkeit、gemischte Ableitungen，英文 partial strong differentiability、Young / Peano / Mikusiński、quantitative symmetry of mixed partial derivatives、sharp constant；另查俄文术语、arXiv 全文检索及 zbMATH 的评述引文和参考文献字段。例：[参考文献短语检索](https://api.zbmath.org/v1/document/_search?search_string=rft%3A%22partiellen%20Differentialquotienten%22) 命中一篇换热论文的**符号说明**，不是该作的引用。
- [zbMATH 的 ci 字段合并检索](https://api.zbmath.org/v1/document/_search?search_string=ci%3A%280026.10603+%7C+65.0210.01+%7C+66.0232.04+%7C+66.0232.03+%7C+67.0180.02+%7C+0022.32205%29) 本次只返回 2506049（21 号本身）。该字段只查摘要或评论中的文献号，不是所有期刊的引文网络。
- 几何另查 weighted Wulff、anisotropic perimeter + radial density、boundary momentum、weighted Cheeger、taxicab isoperimetry、anisotropic Caffarelli–Kohn–Nirenberg、nondual norms。搜到了上表近邻，未在已核定理中定位相同常数和同一组假设。
- 非完整引文普查。数据库未收录参考文献、扫描识别不佳、用另一套定义重述、通过更一般的变分对偶或各向异性 Hardy 型不等式间接推出，都可能造成漏检。结论应写作“当前可查范围内未定位直接先例”，而不是“后人未做”或“新定理已获确认”。
