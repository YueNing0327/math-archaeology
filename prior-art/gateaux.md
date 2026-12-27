# 加托研究线：给定频谱和重新设计函数是两种任务

[查新总表](README.md) · [加托研究入口](../gateaux/README.md)

先分清两个问题：已给定一组频率和振幅，对手可以任意调相位，能否保证在短窗里找到大导数？如果反过来让我们选函数，能否把窗口缩成相邻两阶，而且每一对都成功？后一个问题没有保留前一个问题的相位自由。

<a name="ga01"></a>

## GA01 · 固定频谱，任意相位能否同时压低一窗导数？

**部分重合** · [短窗证明](../gateaux/short-window.md)

[加托 1919 年刊本 §46](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=28) 给出阶乘加权的伸缩和。任意相位的双指标频谱是后来选取的检验模型，不是原文结论。

- [Bernal-González，2008，Lemma 2.1，p.1287](https://idus.us.es/server/api/core/bitstreams/0df6d996-ba47-41cc-a5f7-d79d3d9e0d11/content#page=4)：给定正阈值和无限阶数集，满足条件的函数在光滑函数空间中构成剩余集。对其中每个函数有无穷多对相邻阶，在每点至少有一阶越过指定阈值。这里没有预先固定全部频率和振幅。
- [fedja，MathOverflow，2011 年 11 月 21 日的回答](https://mathoverflow.net/questions/43462/existence-of-a-smooth-function-with-nowhere-converging-taylor-series-at-every-po)：以相邻两阶的较大者检测一项余弦，再让前后项相对较小。可以自行选择足够稀疏的单频序列。
- [Gautschi，1962，定理 1](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/016.pdf#page=3)与[1975，§§3–4](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/051.pdf#page=3)：以拉格朗日插值组合连续幂和，提取指定项并约束系数大小。对有限个不同节点，这是已有工具。

本仓库另需控制每个频块内未插值的无限尾项，并允许不同指标产生同一频率。对任意固定比隙 $`q\gt 1`$，每一充分大的指定块 $`K`$ 都要在宽 $`O(K/\log^2 K)`$ 的窗口内实现归一化最大值一致趋于 1。找到的大导数阶数可以随点、相位及频块改变。未查到上述文献给出这一整套保证；不据此认定首创或最优窗宽。

<a name="ga02"></a>

## GA02 · 不固定频谱，能否在每一点、每对相邻阶都超过指定阈值？

**部分重合：目标已明确提出，原配方与替代证明分开核对。** [原配方反例](../gateaux/adjacent-counterexample.md) · [替代构造](../gateaux/adjacent.md) · [复算](../gateaux/verify_adjacent.py)

[Bernal-González，Remarks 2.2(1)，p.1288](https://idus.us.es/server/api/core/bitstreams/0df6d996-ba47-41cc-a5f7-d79d3d9e0d11/content#page=5) 已明确提出逐点、全部正整数阶的实值目标，并列出一个正弦级数。本文只核对这一实值配方，不讨论同一备注中另一个复值配方。

1. 固定 $`c_n=3`$，原配方每一对相邻阶都能找到一个失手点，点可因阶而异。在反例页的频率增长条件下，仅改常相位也无效。不影响原文此前独立证明的 Lemma 2.1。
2. 替代构造在每一层约束折点的位置，再用半周期反号的积分算子使后续误差可求和。每次只用两阶，在局部直线段上还原大折点值。所得函数仍可写成实正弦级数，但不是原系数，也没有给 GA01 的任意相位保证。

本次未定位到专门修订该处的公开勘误。这里区分“原文提出目标”“列出的公式成立”“另有证明”三件事，研究笔记不作优先权认定。
