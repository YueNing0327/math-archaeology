# 合流 Ⅱ · 多少次检查才够？

[研究台总目录](../README.md) · [第一辑](../01/README.md) · [来源账](lineage.json) · [核验说明](../SOURCES.md)

**目标不是把某个猜想攻掉，而是从不同研究台找出可移植的判据。** 上一辑记录了研究台之间已有的显式引用。这次特意选择在上一份 27 种方向中都没有出现过的 7 个台，抽出 15 份真实原件做推导和对照。来源是[平台公开目录](https://www.goldbach.tech/problems/?lang=zh)及[锁定源码 f6a71f16](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e)。沿用同一快照，便于比较，不代表实时平台进展。

## 最值得尝试的三件事

1. **同一个系统，改变操作顺序。** 在[四态试验](switch/README.md)里，单做 A、单做 B、固定配比独立抽取都不会暴露错误。换一次配比，两步就能检出。这使广义拉马努金台的压缩恒等式、liuxiv 的迹分解和隔壁的首返工具接在了一起。
2. **重新算补测成本。** 一批实验若逐项补齐要多测 22 个读数；隐藏维数上限为 1 时，预先只选 BB、ABB 两个就足够。把上限改为 3，连下一项可能有差异的读数都变了。[补测方法](realize/README.md)。
3. **把“完全相同”换成“非常接近”。** 一个三态例子中，前 100 步某项概率差始终小于 5×10⁻⁹，到第 10¹² 步却超过 0.9997。若知道混合率，又可以给出所有长度的最坏误差界。[看增长与稳定两种情形](stability/README.md)。

## 这批材料怎样接起来

| 研究台或工具 | 最终可用的东西 | 证明与限制 |
|---|---|---|
| 广义拉马努金 × liuxiv | [压缩检查](returns/README.md)与[混配实验](switch/README.md) | h 维隐藏空间，检查到 h+1 步足够；纯词、混配、迹与完整矩阵不能混用 |
| 压缩缺陷 × 多线性展开 | [切换次数和时刻表](switch/Tickets.md) | 任意配比最坏 ⌊(h+1)/3⌋ 刀；固定正票另有[完整分档](switch/Tickets.md) |
| M45、M245 × 多操作返回 | [还原器](realize/README.md)、[最省问单](realize/Panel.md)、[有额外隐藏容量的参考核验](realize/Guard.md) | 任意有理权。输出是最小线性模型，不保证正概率实现；最优性按模型与协议分开 |
| 五流 × Caccetta–Häggkvist × M221 | [二元表补读](graphs/index.html) | 指定格要改动多少，等于经过它的最短有向圈长度。已知真表、自适应与固定读单是三种代价 |
| AI 基础 × ReLU 宽度 | [全半径误差实验](relu/index.html) | 两隐藏层的指定模型。所有整数上都答对，仍可能在 1/2 处错 1。看[证明与精确折线](relu/README.md) |
| liuxiv × 朗兰兹互反律 | [平方零判据](chart/README.md)（[离线工具](chart/plan.html)） | 特征 2、两个维度、每项已经平方零。8 项、至多 2 个零点、1 次丢读和 2 次误读时，最优 40 次，不用逐对测 168 次 |

### 最少切换并不等于最省时间

先从表示里删掉无论如何都看不见的部分，留下 h 个有效隐藏坐标。h≥1，至少两种操作。当每一步都可独立按段内配比抽取时，如果存在错误，就有一份实验同时满足：长度 ℓ≥2、切口数 d、3d≤h+1、ℓ+d≤h+1。不是只试一份配比就能保证成功。固定总票数，若每种操作至少一票，**额外 4 票**已足以保住最坏切数；保住长度和切数的合计上限却另有代价。

| 想知道什么 | 直接看 |
|---|---|
| 有限长度、最坏切数与取等构造 | [有理输入的 Lean 主链](switch_lean/README.md) |
| 怎么把无限分布改成有限张票 | [严格正网格](switch_lean/grid/README.md)和[额外四票](switch_lean/four/README.md) |
| 精确切数、切口计价和所有长度下的秩门槛 | [前缀秩与体积块](switch_review/README.md)，[三操作六票的特例](switch_review/SixTickets.md) |
| 多少张票能保住两个预算 | [最小余量与反算公式](switch/Window.md) |
| 只能预先安排几种换挡时刻 | [时刻表的充要条件、盲例生成器](switch/Calendar.md) |
| 允许的偏差不是零 | [远期风险](stability/README.md)和[稳定性上界的 Lean 核验](stability/lean/README.md) |
| 把实验逐问停在同价层中间 | [独立反查、原顺序反例及正序版](panel_review/README.md) |

## 核验与复现

- [来源账](lineage.json)将原始 Git 对象、站方命题摘要、程序源码与冷验记录对上。**本辑 54 个模块通过独立内核重放**，其中包含原件，不按新定理数宣传。计数按模块源文件去重；1,354 项声明含辅助定义与自动生成项。对应的 8 份回执见[隐藏返回](returns/verification.json)、[切换](switch_lean/verification.json)、[正票网格](switch_lean/grid/verification.json)、[四张票](switch_lean/four/verification.json)、[长期稳定](stability/lean/verification.json)、[二元表](graphs/verification.json)、[平方零](chart/verification.json)和[半径](relu/verification.json)。
- [正向](switch/checked.json)、[预算](switch/windows.json)、[反向](realize/verified.json)、[同价复核](panel_review/result.json)、[噪声](stability/checked.json)、[二元表](graphs/tested.json)、[容错](graphs/robust.json)、[检测图](chart/checked.json)、[神经网络](relu/tested.json)分别有数值证书。固定分母下的全部锐界、通用时刻表、一般计价和逼近最优性并未全部形式化；各文分开说明。未宣称这些数学陈述均为文献首创。
- [大黎曼复用](older/README.md)记录 M45、M221 和 M245 的实际调用。在本辑中看见的分数都是具体模型的数值，不替实际采样提供统计置信保证。

研究脚本和核验记录按专题存放。单页 HTML 下载后在浏览器打开。Lean 核验需已编译 Mathlib 的可信 Lean 4.36.0 项目，Mathlib 固定为 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。请一并阅读[第三辑对比较参数的勘误](../03/errata/README.md)和[来源与许可](../SOURCES.md)。
