# 勒内·加托 · René Gâteaux

[数学考古首页](../README.md) · [原文与整理说明](dilations.md) · [从一个反例读起](cancellation.md)

**两处的函数值和所有阶导数完全相同，附近的曲线也一定相同吗？**

把同一条曲线横向压缩 1 倍、2 倍、3 倍……，按阶乘的倒数加权：

```math
g(x)=\varphi(x)+\frac{\varphi(2x)}{2!}+\frac{\varphi(3x)}{3!}+\cdots .
```

在加托的横带条件下，可以选出同一个核，让和函数在 1 到 1.5 之间恒为零，从 1.5 往右却立刻升起。于是 1.25 和 1.5 两点的泰勒级数都是零：前者确实描述了附近的曲线，后者没有。换到原点，这个和函数的泰勒级数甚至没有正的收敛半径。

## 阅读路线

| 想看什么 | 研究笔记 |
|---|---|
| 高度几乎看不见的一项，为什么会主导第 24 阶导数？ | [伸缩矩、收敛半径和换中心次数](dilations.md) |
| 离开原点，能不能在整段上完全抵消？ | [三个观察点和两种相反结果](cancellation.md) |
| 如何把有限个点的插值，推进到整个区间相等？ | [区间校正引理与自然边界](interval.md) |
| 如何计算校正项？哪些目标不能指定？ | [正定矩阵、网格收敛与导数增长界](construction.md) |
| 周期性为何会阻止整段抵消？ | [同频抵消与局部滤波](periodic.md) |
| 在一个具体例子中，相邻多阶能否同时抵消？ | [任意相位下的短窗证明与有限证书](short-window.md) |
| 每个点、每对相邻阶都能保证有一个大导数吗？ | [原公式的反例](adjacent-counterexample.md) · [替代构造](adjacent.md) · [交互对比](adjacent.html) |

## 原始材料

1919 年《法国数学会通报》第 47 卷。研究依据是整理后的刊本，没有把刊本当成未经编辑的手稿。

- [泛函积分与势论，pp.47–70](https://www.numdam.org/item/10.24033/bsmf.994.pdf)：pp.47–48 有 Hadamard 和 Paul Lévy 的说明，pp.67–70 为 Lévy 末注。
- [无穷多个独立变量的函数，pp.70–96](https://www.numdam.org/item/10.24033/bsmf.995.pdf)：p.70 是 Lévy 的整理说明，[pp.94–96 的 §§45–46](https://www.numdam.org/item/10.24033/bsmf.995.pdf#page=26) 给出本文研究的构造。

原文提出伸缩和；上面的区间校正、周期障碍及数值构造是沿此问题展开的研究手稿，未经同行评审或形式化验证。

**后续文献。** 查相邻阶抗抵消的先例时，我们核对了 Bernal-González 2008 年论文中的一条实值构造。该目标来自后来的论文，不是加托的命题。见[查新对照 GA01–GA02](../prior-art/gateaux.md)。

## 复算

在仓库根目录运行，Python 3.11 或更新版本，只用标准库：

~~~sh
python -I gateaux/verify_moments.py
python -I gateaux/verify_filter.py
python -I gateaux/verify_interval.py
python -I gateaux/verify_adjacent.py
~~~

- [矩与积分](verify_moments.py)：对照 64 个正阶矩、连续混合的积分余项及插值积。
- [短窗检验](verify_filter.py) · [有理数证书输出](verify_filter.txt)：同时保留绝对值估计失效和通过的参数。
- [区间拟合](verify_interval.py) · [精度与截断对照](verify_interval.txt)：用 3、5、9、17 个网格点分别拟合，另用 32 个点检验。有限点残差不是整个区间的误差上界。
- [相邻两阶](verify_adjacent.py)：核对旧公式的第一阶反例、替代构造的首层网格和后续多层误差界。下载[交互对比](adjacent.html)后可离线打开。
