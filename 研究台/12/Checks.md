# 读者怎样核对这些结论

[本辑总论](README.md) · [全部原台出处](Sources.md) · [源命题与文件凭据](evidence.json)

本辑新增内容分成三层：原台提供的数学事实、本文在同一问题下的推导、另行用 Lean 核对的部分。**原站状态、纸笔证明、Lean 回放不能互相替代。**

## 哪些部分有机器证明？

| 精确范围 | 可复用入口 | 记录 |
|---|---|---|
| 由列内闭流的统一费用界推出同边际两表的读数上界，保留总变差因子；含逐边权重版和三角面版本 | [主换算](flowlean/FlowTransfer.lean#L154) · [三角面](flowlean/FlowTriangles.lean#L211) | [七模块回放](flowlean/README.md) |
| 若指定四角对零差有识别力，则单个实乘积的期望差至多为这些四角绝对差之和的一半 | [通用单项界](lean/ProductExpectation.lean#L80) | [三模块回放](lean/README.md) |
| 格上单调次模函数的正负混合差预算上界；代入联合熵与有限并集 | [一般定理](budgetlean/MonotoneBudget.lean#L78) · [联合熵](budgetlean/BudgetModels.lean#L44) · [名单](budgetlean/BudgetModels.lean#L83) | [四模块回放](budgetlean/README.md) |

用 Lean 4.36.0，Mathlib 固定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。三条证明的编译与内核回放均通过，前两条共享两个基础模块，去掉重合后是 12 个回放模块，不是 12 条新定理。所核声明的公理依赖只出现 `propext`、`Classical.choice`、`Quot.sound`。有向引用和原始核验输出可分别在[换算](flowlean/verification.json)、[单乘积](lean/verification.json)、[混合预算](budgetlean/verification.json)查阅。

混合预算的两份原件来自不同研究台，直接在证明项中使用，并非只是导入：[信息不等式的次模性](budgetlean/Conjectures/InfoInequalities/Submodular.lean#L123)和[中心组的有限名单分支](budgetlean/Conjectures/CenterManuscripts/ComponentClassification.lean#L3)。三份重放说明给出了独立编译顺序，不需要复编全平台。

## 哪些是数学证明，尚未形式化？

- [局部换算](Transfer.md)中由专用边列达到上界的反向、[两种封口的精确常数](Integral.md)、[非负步骤的最少垫付](Buffer.md)均为数学推导。三角面版的机器证明以填充率为假设，并没有替某根具体柱计算填充率。
- [短证书](Rank.md)中的奇偶转移、统一常数 11 和[四态实验](Quantum.md)的等号，不是单乘积通用界自动给出的。相应读数必须满足文中写明的形状或测量条件。
- [信息预算](Entropy.md)的可实现性、整份离散间隙、[共用时钟不等式](Race.md)、[全局割线与尾部损失](Surface.md)、[拉丁方系数](Latin.md)、[两两均匀的推广](Pairwise.md)和[两笔费用同时变化的精确公式](Corner.md)都是数学证明。整数对数附近的精确式只断言固定参数下某个充分小邻域，不给统一邻域宽度，也不等于给出了任意两笔预算的全局闭式。

关键证明经过另行纸笔复核。给定任意层数的柱和任意阶数的取等方都由公式直接构造。文中的相位排程、有限分解和存在性推理不依赖枚举数据表、拉丁方、路径或参数。文档链接、源码指纹和排版检查不作为数学证据。

## 结论的边界

基础背景包括[较少变量函数之和的逼近](https://encyclopediaofmath.org/wiki/Diliberto-Straus_algorithm)、[二部图上的交换](https://www.numdam.org/article/AFST_2015_6_24_4_885_0.pdf#page=9)和[拟阵与熵函数的联系](https://www.mdpi.com/1099-4300/23/3/323)。本文给出的换算、界和构造是针对这批材料作的推导，未做文献首创性认定，也不把局部命题的应用称为解决其所在研究台的母问题。

[平台总览](https://www.goldbach.tech/problems/?lang=zh)和[固定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures)不是同一时间的全量快照。每个实际取材的研究台保留一条能追到原文件、命题行和登记任务的记录；材料限于对应公开命题，原件中引到的外部依赖不保证全部随附。往辑在同级目录按辑号存放，历史计算不充当本辑的证明。
