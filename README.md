# 数学考古 · Math Archaeology

从历史文献里找可迁移的研究方法。每条路线都分清三件事：作者当年解决了什么，后人接着做了什么，以及我们换个条件后能证明什么。

## 03　方向分别定价：长方体何时仍然最省？

把边界刷上不同的漆：每个坐标方向按投影面积收费，各自的位置单价由一组严格正的系数和同一个幂指数决定。这个指数多大时，还能保证每组价格都有一个全局最优的轴平行长方体？

- **三维有精确分界。** 临界指数约为 32.03301528。取 32 仍有保证；取 33，已经能构造出某一组价格，使一座薄台阶比任何长方体都省。不是说每一组价格都会失败。
- **高维有上下界。** 真实临界指数随维数不升，极限在 3.551322 与 5.074943 之间。上端来自矩形台阶这一类反例，还不能当成真实极限。整数指数 4 和 5 在任意维数是否都能得到保证，仍待解决。

[高维极限与证据](high-limit/README.md) · [三维分界与反例](norm-frontier/README.md) · [线性定价原型](research-next/matrix-balance.md) · [指数分界交互页](norm-frontier/phase.html) · [维数与上界交互页](high-limit/limit.html)

在仓库根目录使用 Python 3.11 或更新版本复算：

```sh
python -B norm-frontier/verify.py
python -B high-limit/entropy_limit.py
python -B high-limit/rect_limit.py
```

## 02　从正方形到高维立方体

把围线问题改成围住一块立体区域。表面每一小片的成本，按它离原点的距离乘以它在三个坐标平面上的投影面积之和计算。体积相同时，球和立方体谁更省？

在这个计费规则下，**最省的是以原点为中心、面平行于坐标平面的立方体**。三维用欧氏距离，每单位体积，球花 4.5，立方体只花约 3.842368。即使不预先限制形状，若费用不超过 3.843，至少 95.45% 的体积也必须落在指定的等体积立方体内。

[研究说明与适用条件](research-next/README.md) · [任意维证明](research-next/cube-symmetric.md) · [近似最优与形状误差](research-next/cube-stability.md) · [交互页](research-next/cube.html) · [文献对照](research-next/highdim-prior.md)

这是由下面的平面实验延伸出的研究笔记，不是对泰希米勒原文的转述。位置权有对称性要求，不能把结论套到通常的表面积上。

## 01　泰希米勒

[34 项作品和后续证据](teichmuller/catalog.md) · [工具、条件与复算命令](teichmuller/README.md)

| 从哪里开始 | 可复验的问题 |
|---|---|
| [混合偏导的有限误差判据](teichmuller/lab/mixed-partials.md) | 两个斜率分别允许随距离增加的误差。它们能否同时来自同一个函数？ |
| [从斜率到加权周长](teichmuller/lab/weighted-area.md) | 同一个锐常数为什么决定了围住一块地的最低成本？ |
| [非对称双点位移](teichmuller/lab/certify_asym.md) | 单点分别移动所需畸变都小于 2，为什么一起移动却超过 4？ |
| [不同尺度的点簇](teichmuller/lab/scale-laws.md) | 把一组点压缩到一点，哪些约束还会留下可观测的代价？ |
| [重排的反例](teichmuller/lab/rearrangement.md) | 为什么将零极点分到相反方向，在另一类函数上反而更差？ |

### 两个可直接运行的例子

在仓库根目录用 Python 3.11 或更新版本运行，不必安装第三方包。

```sh
python -B teichmuller/lab/mixed_check.py 1 1 2.29 0
python -B teichmuller/lab/mixed_check.py 1 1 2.30 0
```

第一组应返回两次 YES，第二组应返回两次 NO。两个误差系数都为 1 时，分界为 $`\sqrt2+\mathrm{arsinh}(1)`$。这是在指定的**整个邻域误差包络**下判断存在性，不是从几个带噪样本恢复函数。

### 怎么读

- 数学推导与代码分开。数值区间验证的是具体计算，样例与浮点图形不能替代证明。单页 HTML 需下载后在本地浏览器打开。
- 历史证据只按已核材料标注。正文未取得时会明确写明评注、书评或同题文献。第三方文献只列出处，不在此仓库转载。
- 研究笔记不作首创声明。“没有查到直接先例”不等于“尚无人研究”。若找到更早的等价结果，应据此修订判断。
