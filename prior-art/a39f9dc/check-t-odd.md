# d790113｜奇环离散优化专项查新（不含 Airy 前沿）

[三线查新汇总](README.md) · [对应研究目录](../../teichmuller/winding/README.md) · [核对版本](https://github.com/YueNing0327/math-archaeology/tree/a39f9dca497f1f1e9c501c6ca8ef594b488120ce/teichmuller/winding)

范围：以 a39f9dc 中 git show d790113:teichmuller/winding/… 的文本为准。以下是先例比对，不是对证明、全局枚举或数值证书的重验。「未见」限本次公开检索；强弱指与目标的接近程度及能否直接推出，不是优先权概率。

## 主结论

**最值得单独提出的是同一个离散极值的锐极限和全奇数正修正阶。** 未见旧定理同时处理固定奇根网格、互补两色、各色最坏点之积，给出 max R = 1/16 + Θ(k^(-2/3))。最接近的旧结果有两种，分别改变了取极值的地方和优化的范数，均不能直接套用。反倒是用来对照的几何平均版本，确实已有一般定理覆盖。

检索识别式：设 P、Q 分别为两色根上的首一多项式，PQ=z^k−1，Λ 为全部 k 次单位根。对 P 的根 ξ，有 |P′(ξ)Q(ξ)|=k，故
**1/R = ‖P‖∞,Λ ‖Q‖∞,Λ**，亦即 k² 乘两组标准重心插值权的最大模之积。查过 roots of unity partition、product of distances、norms of factors、barycentric weights、polarization、maximally even、signed logarithmic potential 等口径。该等价改写本身初等，不宜当作新定理。

* **强邻题，不是同题。** [Hardin–Kendall–Saff，定理 1](https://arxiv.org/pdf/1208.5261#page=2) 对整圆上可移动的单组点优化最小势。取 −log sin(θ/2) 即知单因子的整圆最大模 ≥2，正多边形取等。这里采样网格的最大模反而 ≤ 整圆最大模，不能用这个下界替代网格下界；两组亦不能独立移动。偶数情形的交替最优可由 Vandermonde–Hadamard 加等号直接推出，无需新原则。
* **同代数量，方向相反。** [Pritsker，定理 2.1](https://arxiv.org/pdf/math/0101164#page=5) 控制因子一致范数之积相对乘积范数的上界；本网格上乘积范数为零，有限集容量为零，且本问题求下界。不能据此认定 1/16 已知。
* **强命中，可推。** [Krantz–Douthett–Clough 原作者短文](https://archive.bridgesmathart.org/1999/bridges1999-295.pdf)；[Bushaw–Cody–Leffler 完整再证，定理 2.16、3.1](https://arxiv.org/pdf/2407.18785#page=10)。图距离 r 上 g(r)=−log(2 sin(πr/k)) 严格递减严格凸；各组 log D_C(i) 之和即负两倍配对能量。最大均匀集及其补集同优，半满奇环恰是一条同号边。这覆盖 ring.md §2 **平均对照**，不覆盖最小 D_C(i)。13 起单同号边失优正好区分两个目标。

## 分项判断

| 稿件及主张 | 查新判断 |
|---|---|
| ring-sharp、ring-order、ring-corridor、ring-rigid-front | **未见同结论，首选。** 锐极限和正修正同阶应合并陈述。下界靠受限构造，上界涵盖任意定重词；不等于已知修正常数或极值词分类。达到正同阶增益迫使二次原函数振幅 Θ(k) 是另一个可辨识推论。 |
| ring-ceiling、ring-splits、ring-windows、ring-phase | **未见同题，中强。** 大环禁三连，赢家同号边渐近下、上界分别严格高于 0.04501047、低于 0.4745，间距不为 2 的串数下密度 >0.002；R 不退化即排除次线性段数的有界周期拼接，随机根极限有满支撑不变相位。不能把平均能量的均匀性移植过来；原下密度来自前稿 ring-density，不是本提交首得。满支撑不等于均匀分布。 |
| ring-slit、ring-band、ring-embed | **构造未见，中强。** R→1/16 可实现每个 f∈[0.248,0.2609]，另有约 k/1200 个独立自由位的连续带；不是说精确赢家有这些密度或指数多重性。 |
| ring-lock、ring-lock-shifts、ring-exchange | **同指标，专用界未见。** [Gabric，导言](https://arxiv.org/pdf/2110.01120#page=1) 研究循环移位汉明距离 2 的词及其计数；反射复合为平移，单交换保镜像 iff ρ≤4 属短初等推论（前提：原词对称、此处定重）。更有内容的是 R 控制移位距离、赢家 ρ=Ω(log k) 及换轴障碍，不意味着所有赢家有镜轴。[Elishco–Barg](https://arxiv.org/pdf/2010.00589#page=1) 已有邻域恢复框架；特定分数阈值逼出半径 7 固定整数解码规则不是其一般结论。 |
| ring-search、ring-next-search、ring-lock | **专门有限事实未见，但优先级次于一般定理。** 65→67 同号边回落、67–81 奇数尺寸手性山口是离散证书；67、75、87 的冠亚反转及并列来自真实半径变化，不能当离散同分，也不是动力学结论。 |
| ring-abstract §1、ring-tilt-path | **工具已知，需降低方法性宣称。** [Murota 离散凸分析 §7](https://arxiv.org/pdf/2212.03598) 与 [Gallo–Grigoriadis–Tarjan 参数最大流](https://epubs.siam.org/doi/abs/10.1137/0218003) 是集合方向下降、参数割的背景。群同态提升的能量最优可按每个方向对固定余数及固定和作严格凸均分；多通道峰谷在最高最低点逐项夹逼，属初等可推。仅降最高整层的判据比一般子集检查更具体。线性偏置只选下凸包支撑点本属常识；115、117 连并列都漏掉优胜词才是专用反例，未证首次失效或见证即冠军。 |
| ring-next-gain、ring-abstract §2、ring-abstract-height | **邻近模型已知，精确量未见。** 无偏置镜像稳定词增益 O(log²k/k) 据正修正阶即可排除大环最优。平滑正偶平均核下最优极差趋于 5/2 及正密度八格降能伤分不适用于原对数核。仅高度模型 Δ²V=σ−1/k 经平移、变号即二阶一比特 ΣΔ 常输入状态方程；[Thao–Güntürk §§2、5](https://arxiv.org/pdf/math/0308223) 研究给定调制器的不变集与铺砌，特别是无理输入，非有理 1/k 上全部周期输出最小振幅。未见 5/2−(6+o(1))/√k 或有限线性算术算法；这是独立次选，勿与平滑核或原分数混用。 |

建议摘要只主张「在该互补根网格极值问题中证明……」，不称首次求解既有公开猜想。检索无法排除异名、未收录稿件或进一步可推关系。
