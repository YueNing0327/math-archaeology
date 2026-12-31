# 只靠行列合计，最少还要问几格？

**[打开离线实验台](index.html)** · [定理与证明](Proof.md) · [六模块 Lean 回执](verification.json)

二元表每个格子只能是 0 或 1。行列合计可信，已锁格也可信。可以把行看成参与者、列看成项目。已知各自合计，并不等于知道谁选了哪一项。

## 三个容易混淆的价格

| 情景 | 已知真表要几格核验 C | 逐步询问最坏 P | 事先定好全部位置 F |
|---|---:|---:|---:|
| 4×4 各行列一个 1，每格单价 1 | 3 | 6 | 9 |
| 4×4 每行列两个 1，首行 1100，随后循环右移 | 4 | 7 | 9 |
| 4×4 各行列一个 1，末两行单价 1、前两行免费 | 1 | 1 | 3 |
| n×n 各行列一个 1，每格单价 1 | n−1 | n(n−1)/2 | (n−1)² |

第一列允许只针对一个指定真相作证。后两列都不能预知真相。自适应计划可以把答案用于选下一问；固定计划不能。所有问题都只问一个指定位置，不是问一整行。

**为什么值得区分？** 若仅最后两行收费的场景扩展到 n 阶，价格分别为 1、1、n−1。收费差距会随维数无界增长。每格费用若是行价加列价，还有一组精确公式。对两轴单调的更一般费用，有一个三行三列的判据：只需检查小子表，就知道所有方形子表能否按左上阶梯总价自适应恢复。详见[第三节](Proof.md)。

## 两个跨台来源怎么接上

[五流研究台单位流存在性](lean/Conjectures/FiveFlow/ReachableUnitCurrent.lean)、[割对偶](lean/Conjectures/FiveFlow/CutDualCurrent.lean)和[有向图短圈提取](lean/Conjectures/CaccettaHaggkvist/CycleExtraction.lean)均以固定上游原件导入。前两个将允许改动的格子解释为定向单位流；第三个把回路缩为经过指定格的简单圈。一个是边上的守恒方程，另一个是点上的行走，组合后给出带指定位置、任意锁定掩码和改动上限的**充要条件**。

- [MarkedCycle.lean](lean/MarkedCycle.lean) 的 switch_iff_return、marked、realize、short_flip_iff：任意有限无环边网络中的带标记单位变化与简单圈，允许平行边。此处“无环边”指每条边两端不同，并非图中没有回路。
- [Binary.lean](lean/Binary.lean) 的 binary_ring、table_iff：换成二元格，显式复原行列合计。某格能改动且总共至多改 k 格，恰好等价于有一个包含它的允许有向圈且圈长不超过 k。
- [Windows.lean](lean/Windows.lean) 的 four_test：无锁时若存在第二份合法表，就能找到一份至多四格不同的表。这里不指定必须改哪一格。
- [独立审计 Lean](lean/Audit.lean) 读取编译后的定理体，要求 17 条指定直接引用都存在。验 6 个模块、103 个声明（含定义及自动生成项），每个模块分别用 leanchecker 回放，仅检查出 propext、Classical.choice、Quot.sound 三条常规公理。

**四格并不总够。** [三阶案例](example.json)真表为单位阵，另锁定右上、左中、中下三个零。只剩两种可能，两份表恰好六个位置不同。仅试四格永远看不出来。即使无锁，若指定一个位置，也不必存在经过它的四格变化，例如 001、101、010 三行中的首格，最少要改六格。

## 等和表免枚举与容错

无锁二元 m×n 表，各行分别同为 r、各列分别同为 c，且 mr=nc、0<r<n。这时**任意简单偶圈都能恰好成为两张候选的全部差异格**。这个性质使固定计划不必枚举全部候选。程序还能给出一对所要求的表。

每格最多问一次，若容忍 e 处错报、s 处明确缺测，要求的读数距离是 d=2e+s+1。异价时应保留最贵的合法未读图；见[第四、五节的构造和证明](Proof.md)。

| d | 未读格的充要条件 | 每格收费 1 时的最低花费 |
|---|---|---:|
| 1 | 森林 | (m−1)(n−1) |
| 2 | 星形森林 | (m−1)(n−1)+1 |
| 3 | 至多一格 | mn−1 |
| 4 | 不留未读格 | mn |
| ≥5 | 无解 | — |

这部分借用了此前大黎曼 M221 的读数距离口径。M221 解决逐格有整数上下界、固定计划的通用问题；本工具在二元等和情形给出不枚举简单圈的结构式，并另外研究事后证书和自适应。以上价格公式、全圈可实现性和容错分类有纸笔证明与计算对照，**未宣称是 Lean 定理**。不加假设地从等和表推广到任意掩码会出错。

## 运行

Python 3.10+ 标准库，无需联网。在本目录执行：

~~~sh
python -I -B binary.py example.json
python -I -B binary.py --permutation 20
python -I -B uniform.py 4 6 3 3
python -I -B robust.py 4 6 3 --missing 1
python -I -B robust.py 4 6 3 --errors 1 --count
~~~

- [binary.py](binary.py)：输入 table 为等长字符串行，locked 是从零起的 [行,列] 列表，cost 是同形非负整数矩阵，后两者可省。先按真表推合计；最坏问题只读合计和已锁格。输出 edit_counts（逐格最小改动数，null 表示不可改）、alternative（最邻近不同表）、certificate、adaptive、fixed。自适应有一般决策树，单调价定理适用时用行扫描规则及一份真表的逐问路径。选 --local 跳过一般的全表计划搜索。
- [uniform.py](uniform.py)：前三项为 m,n,r，列合计自动算；可加 k 要求一对候选沿指定 2k 圈改变。异价用 --cost 指向 JSON 费用表。--answers 输入三元组 [行,列,值] 的数组，恢复未读图无圈的表。函数 two_tables 可直接指定圈的行列顺序。
- [robust.py](robust.py)：同样输入 m,n,r，可加 --errors、--missing、--cost。带 --answers 时按输出 read 的顺序交一列单格读数，缺测用 null。--count 直接给单位价理论问数，省去显式矩阵。错误超出承诺时不保证恢复。
- 三个脚本均使用从零开始的坐标，浏览器页面从一开始。binary.py 接收行列数之和至多 80 的表；已知表核验按强连通分量精算，单分量上限 19 个顶点。一般 P/F 分支默认至多 350 份候选，枚举 50 万步、每项决策递推 25 万状态；超出则报告 limit，不作为无解或最优。等和表的固定计划和置换闭式可跳过候选枚举。uniform.py 与 robust.py 的显式表上限 2 万格；星形森林精算限候选中心组合数乘行列数之和不超过 2,000 万，带错报复原限试算量 1,200 万格。

## 复验

~~~sh
python -I -B test_graphs.py
python -I -B test_robust.py --gln ../older
python -I -B verify.py --project PATH_TO_LEAN --compare verification.json
node test_web.cjs
~~~

- [独立有限检查](test_graphs.py)对 2×3 全部 4,096 种真表和锁掩码，用带免费格的异价逐一核对三价。3×3 全部 262,144 种真表与掩码，246,214 个唯一，15,834 个最少改四格，96 个最少改六格。另查 3×3 的所有 980 个两轴不降、格价取 0…3 的矩阵，324 个严格超过阶梯下界；2,140 个等和表的指定圈构造全部按原始格复验。[回执](tested.json)
- [容错检查](test_robust.py)枚举 197,904 个完整读取子集，核对 336 个费用组合，注入 3,296 例错报或缺测，另与原 M221 实调核对 48 例。不带 --gln 时只做前述独立检查。[回执](robust.json)
- [核验器](verify.py) 需要 Lean 4.36.0 以及已构建依赖的 Mathlib 项目，提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。上游[固定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures)三份源码逐字保留。参考前版的编译与审计器，独立配置依赖边和验证范围。见[许可](../../licenses/Apache-2.0.txt)。
- [页面测试](test_web.cjs) 需要 Node、Playwright、Chrome（可设 CHROME_PATH）。1366、375、320 三档宽度，21 个预设、15 个容错选择及 2,560 个候选表状态通过；无外部资源请求。[回执](web.json)
