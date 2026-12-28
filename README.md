# 数学考古 · Math Archaeology

从一篇原作或一道历史问题出发，找出可以单独使用的数学方法。按人物进入，分别看原文、后续推导和可复算的实验。分组表示问题的来源，不表示后来的结论出自本人。

## 按人物阅读

| 研究人物 | 从一个问题开始 | 证明与实验 |
|---|---|---|
| **[阿尔弗雷德·布雷·肯普](kempe/README.md)** · Alfred Bray Kempe | [走完一圈，笔尖背后的杆都回来了吗？](kempe/return-law.md) | [原始论文](kempe/sources.md) · [行程图](kempe/cognates/README.md) · [单侧校正](kempe/straight/README.md) · [干涉测量](kempe/cognates/transfer.md) · [Lean：显式谱体的极边界](kempe/lean/fawzi-polar/README.md) |
| **[勒内·加托](gateaux/README.md)** · René Gâteaux | [两点的所有阶导数相同，附近的曲线也一定相同吗？](gateaux/cancellation.md) | [伸缩和](gateaux/dilations.md) · [整段抵消](gateaux/interval.md) · [校正矩阵](gateaux/construction.md) · [周期障碍](gateaux/periodic.md) |
| **[奥斯瓦尔德·泰希米勒](teichmuller/README.md)** · Oswald Teichmüller | [两个斜率能否来自同一个函数？](teichmuller/lab/mixed-partials.md) | [34 项作品](teichmuller/catalog.md) · [六条路线](teichmuller/routes.md) · [全维证明路线](teichmuller/all-dimensions/local/README.md) · [Lean：全维临界指数](teichmuller/lean/README.md) |
| **[克里斯蒂安·哥德巴赫](goldbach/README.md)** · Christian Goldbach | [预筛后只算两两重叠，什么时候会第一次多算？](goldbach/README.md) | [配对比较](goldbach/balance.md) · [互质占比](goldbach/coprime-mass.md) · [计数程序](goldbach/pair_sieve.py) |

## 从研究工具进入

- **肯普**：[同一输出，两种接法](kempe/return.html) · [七方向反例](kempe/moments.md) · [三杆以上的分类](kempe/endpoint.md)。九臂试验能做到 [42 个姿态任丢 5 个](kempe/cognates/fourteen.md)，[为什么仍然测不准？](kempe/cognates/next.md) [翻肘互动](kempe/cognates/blind.html) · [换装预算](kempe/cognates/budget.html) · [连续极限与复算](kempe/cognates/continuous.md)
  - 从[九臂的最佳三种装法](kempe/cognates/triples/README.md)到[批量寻找观测盲点](kempe/observability/README.md)：37 个站，只把累计和的截止点挪一站，为什么七条不用测的边全都必须测？[半圈判据](kempe/observability/half-turn.md) · [换序实验](kempe/observability/chain.html) · [树上多中心公式](kempe/observability/tree.md)
  - [每个方向都试过，为何仍会漏解？](kempe/observability/escape.md) [22 站实验](kempe/observability/resonance.html) · [最低改善次数](kempe/observability/fixed-second.md) · [分层路径](kempe/observability/layers.html) · [凸集与圆的高阶接触](kempe/observability/contact.md) · [圆外窄带实验](kempe/observability/contact.html)
- **加托**：先看[为什么第十个小山包会主导第 24 阶导数](gateaux/dilations.md)，再看[相邻几阶能否同时抵消](gateaux/short-window.md)。如果允许重选函数，[每对相邻阶都能保证有一个大导数吗？](gateaux/adjacent.md) [整段拼接的门槛](gateaux/threshold.md) · [位置关联](gateaux/correlation.md) · [九点换位实验](gateaux/nine.html) · [七个位置够不够？](gateaux/inner-triangle-bound.md) · [无偏删点与方向代价](gateaux/unbiased-compression.md) · [任意点数的删点界](gateaux/arbitrary-compression.md) · [从严格号到余量](gateaux/quantitative-gaps.md) · [移动空球](gateaux/moving-the-sphere.md) · [九点与八宽](gateaux/alternating-nine.md) · [局部能做，为什么拼不起来？](gateaux/gluing-obstruction.md) · [导数符号](gateaux/derivative-signs.md) · [微小扰动](gateaux/magnitude-perturbations.md) · [锁一半导数](gateaux/locked-derivatives.md) · [双弧判据](gateaux/parabolic_lens.md) · [复算及原始文献](gateaux/README.md)
- **泰希米勒**：[01 平面问题](teichmuller/routes.md#t01) → [02 高维立方体](teichmuller/routes.md#t02) → [03 方向定价](teichmuller/routes.md#t03) → [04 共同拆环](teichmuller/routes.md#t04) → [05 全维临界指数](teichmuller/routes.md#t05) → [06 半圈与多尺度树](teichmuller/routes.md#t06) · [十洞实验](teichmuller/winding/tree.html)
  - **全维临界指数**：对每个整数 $`n\ge3`$，都有 $`p_n=R_n`$。[分维证明](teichmuller/all-dimensions/local/README.md) · [五维端点](teichmuller/all-dimensions/packing/five.md) · [Lean 主定理](teichmuller/lean/JointEntropy/AllDimensions.lean#L7-L9) · [核验记录](teichmuller/lean/verification.txt#L7974)
- **哥德巴赫问题**：[计数规则与首次多算](goldbach/README.md) · [素数对和双半素数对](goldbach/balance.md) · [两类权重的累计比较](goldbach/coprime-mass.md)。这里的计数结论不是二元哥德巴赫猜想的证明。

## 跨人物资料

**[工具查新对照](prior-art/README.md)** · [三线增量：删点、截面与多重 ζ](prior-art/a39f9dc/README.md)　哪些已有直接先例，哪些还需要另证？按具体结论查原文与差别。例如：[已有重排反例，是否已有判别式？](prior-art/teichmuller.md#t07) · [净流相同，为什么费用不同？](prior-art/cycles.md#c02)

本次补充：[肯普连杆](prior-art/kempe.md) · [观测盲点](prior-art/observability.md) · [加托线](prior-art/gateaux.md) · [半圈与绕数](prior-art/winding.md) · [最优盒与投影](prior-art/geometry.md)

使用旧路径的读者可在[分组前的仓库快照](https://github.com/YueNing0327/math-archaeology/tree/7d89eee5a7735545f46d36b4e058afa40bc09e90)找到原文和对应版本的脚本。

## 怎么读

- 数学推导与代码分开。数值区间验证的是具体计算，样例与浮点图形不能替代证明。单页 HTML 需下载后在本地浏览器打开。
- 历史证据只按已核材料标注。正文未取得时会明确写明评注、书评或同题文献。第三方文献只列出处，不在此仓库转载。
- 研究笔记不作首创声明。“没有查到直接先例”不等于“尚无人研究”。若找到更早的等价结果，应据此修订判断。

## 许可与引用 · License and citation

本项目的原创内容采用 [MIT + NO CLAUDE（MITNC-1.0）](LICENSE) 许可。第三方材料的权利归原权利人所有。

如果这里的推导、方法或代码帮到了你，希望你在论文、文章或项目里提一句「数学考古」，或附上[仓库链接](https://github.com/YueNing0327/math-archaeology)。谢谢！[引用信息](CITATION.cff)供取用。学术引用是自愿的，不替代许可证要求保留的声明。

If this work helped you, please cite *Math Archaeology* or [link to the repository](https://github.com/YueNing0327/math-archaeology). Thank you! Citation is voluntary and does not replace the notice requirements in the [license](LICENSE).
