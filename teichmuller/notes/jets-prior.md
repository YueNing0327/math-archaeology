# #23、#31 近点取样的查重与反例

**判断：可作为可检验的组合工具，尚无根据称为首创。** [多尺度证明](../lab/scale-laws.md)中较值得单独查重的是：固定整条圆周、只标有限树的叶子、允许不同分支旋转兼放缩时，$`\log K_*`$ 的一阶最大边公式及 $O(\log^{-2}(1/r))$ 余项。只看一层、整圈插值、四点下界或“跨层取最大值”的思想，都有直接先例，不能拿来单独主张创新。

## 哪些已经有人做过？

| 线索 | 已有的具体内容 | 与这次试验的关系 |
|---|---|---|
| [#23 的评注，PDF 第 2、4–5 页](https://arxiv.org/pdf/1603.05026#page=2) | 用局部坐标的有限阶展开理解高阶标点，把它比喻为多个无限接近的点；Jenkins 继续发展系数定理。 | 不是失传。有限半径标记、任意拟共形自同胚和一点上的坐标喷射是不同模型。 |
| [#20 §27 的评注，PDF 第 15–16 页](https://arxiv.org/pdf/1511.01313#page=16)；[#31 位移论文评注，PDF 第 1–2 页](https://arxiv.org/pdf/1511.01444#page=1) | 四标点球面的极值问题及逐点固定圆周时的单点位移问题。 | 历史切入口，并非他留下了本文的树状问题。 |
| [Shishikura §1–2，定理 6 及后文](https://arxiv.org/pdf/1802.09137#page=3) | 用四点 $`0,z_1,z_2,\infty`$ 比较局部倍率，交比目标空间取曲率 $-1$；其带 Beltrami 积分的估计比仅用 $\log K$ 更精细。 | 直接覆盖交比这一步。若只求一个交比的下界，保留双曲距离比代入 Hempel 初等界更强。 |
| [Yamashita §4 引 Hempel (4.1)](https://www.acadsci.fi/mathematica/Vol19/yamashit.pdf#page=9)；[Sugawa 等关于尖点距离的讨论，§2](https://arxiv.org/pdf/1704.07954#page=3) | 前者给两次穿孔平面全域密度下界；后者讨论穿孔圆盘及三穿孔球面，采用曲率 $-4$。 | 本文将对数半径折叠后变成上半平面距离，避免假设最短路留在小圆盘。比较论文时应先统一 2 倍常数。 |
| [Astala、Iwaniec、Prause、Saksman §3 定理 3.1 的证明](https://arxiv.org/pdf/1303.2325#page=10)；[Prause 定理 1.1 证明](https://arxiv.org/pdf/1309.6748#page=2) | 前者已将全纯流、复对数、半平面 Schwarz 引理用于旋转与伸缩；后者给盘外保形的主解族统一有界。 | 两点版本及单层首项是这些工具的短推论。不能只拿一般归一化定理中未控的加性常数去证明 $K\to1$ 时的精密首项。 |
| [Balogh、Fässler、Platis，§3.3](https://users.math.uoc.gr/~jplatis/fd.pdf#page=11)；[Quantitative stability of the spiral-stretch map](https://arxiv.org/abs/2511.04164) | 已有圆环间螺旋伸缩的极值及稳定性工作，特别涉及积分型畸变。 | 我们对单环最坏畸变用平均导数下界重证，并以不相交圆环构造多层上界。完整的圆环边值问题不能直接替代只固定有限个点。 |
| [Minsky 产品区域定理 6.1，导言第 2 页](https://arxiv.org/pdf/math/9407222#page=2) | 退化曲面的 Teichmüller 距离与上确界积距离相差有界加性误差。 | “最困难的一条边”与此相似，但单凭 $O(1)$ 误差不能分辨趋零的 $1/\log(1/r)$ 主项；另需核对有限型曲面与逐点固定边界、允许同伦类变化的差异。 |

## 证伪判据

- 固定中心，给同阶的两条向量不同倍率且目标互异：交比发生固定非零变化，故 $`K_*`$ 不能趋于 1。一个具体配置是 $r,ir\to r,-ir$。
- 若不标中心，单用两个同尺度点不能比较两条相对中心的向量；此时对这两点总能拟合一个复仿射相似变换。树公式只使用真实标点或真正固定的圆周点。
- 只要求导数固定、不规定它在多大的邻域内有效，和指定一整圈边值并不等价。不能由近点构造断言解决了任意高阶极值问题。

## 检索边界

核对过的英文检索族包括 “quasiconformal rotation stretching identity boundary sharp”, “cross ratio Hempel hyperbolic distance twice punctured plane”, “concentric circles annuli prescribed rotation interpolation”, “Teichmüller metric pinching product regions additive error plumbing”, “cluster collision marked points quasiconformal trees”, “prescribed jets Teichmüller Jenkins”。现有检索没有定位到与上述有限树模型、边界条件、余项三者同时对应的原定理；这只是未定位，不是证明无人研究。若准备公开主张新颖性，应再核对带标记球面退化的精细渐近、拟共形手术中的多圆环拼接，以及德、日、俄文原始文献；优先查同一估计是否能从更一般的结果不费力推得。
