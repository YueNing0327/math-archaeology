# 数学考古 · Math Archaeology

从历史文献里找可迁移的研究方法。每条路线都分清三件事：作者当年解决了什么，后人接着做了什么，以及我们换个条件后能证明什么。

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

第一组应返回两次 YES，第二组应返回两次 NO。两个误差系数都为 1 时，分界为 $\sqrt2+\operatorname{arsinh}(1)$。这是在指定的**整个邻域误差包络**下判断存在性，不是从几个带噪样本恢复函数。

### 怎么读

- 数学推导与代码分开。数值区间验证的是具体计算，样例与浮点图形不能替代证明。单页 HTML 需下载后在本地浏览器打开。
- 历史证据只按已核材料标注。正文未取得时会明确写明评注、书评或同题文献。第三方文献只列出处，不在此仓库转载。
- 研究笔记不作首创声明。“没有查到直接先例”不等于“尚无人研究”。若找到更早的等价结果，应据此修订判断。
