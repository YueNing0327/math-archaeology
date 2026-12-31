# 从邻近声明到能替换的证明，再到双读数选择

**一组配对标签，临时只能收到两个读数之一，最多可保留多少对，仍然不会认错？** [离线计算器](scores.html)会选出一组，并用两个短清单证明不可能更多。例如行标签有 0、1、2，列标签有 0、1、2、3；如果只报 x+y，能保留 6 对；改成只报 x+y 或 3x−2y，且收件人知道收到的是哪一项，就只能保留 5 对。不是把两项一起报。

选中的 5 对可以是 (0,0)、(0,1)、(0,2)、(0,3)、(1,3)。第一项取 1、2、3、4 的四类，加上第二项取 0 的一类，就覆盖了全表 12 个位置。每类至多选一个，因此这 5 对已经最优。

## 先审查“相似”到底指什么

下列六个独立文件在[固定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures)均只导入 Mathlib，彼此没有直接导入。线索取自全站的[邻近声明检索](../atlas/README.md)。以下判断另用 Lean 读取实际声明、重建证明和核对证明项，不以相似分数作证据。

| 候选 | 实际核对 | 能做什么 |
|---|---|---|
| [MolsTen.SumsetIntegerLowerBound](lean/Conjectures/MolsTen/SumsetIntegerLowerBound.lean) 与 [Goldbach.AcantIntsumG2](lean/Conjectures/Goldbach/AcantIntsumG2.lean) | 声明类型定义相等 | 可相互直接替换。前者沿最小、最大点构造，后者调用有序加法的和集界，不能把两份证明说成相同 |
| [ZeroErrorCodes.ProductIndependentSetCertificate](lean/Conjectures/ZeroErrorCodes/ProductIndependentSetCertificate.lean) 与 [MolsTen.ShannonProductIndependentSetCertificate](lean/Conjectures/MolsTen/ShannonProductIndependentSetCertificate.lean) | 声明类型不同；前者特化后能证后者 | 两种字母表、两种关系都改成同一种，在证明体内提供经典可判等实例，取出需要的合取项即可。不要求给后者的用户新增参数 |
| [Legendre.LiLiuRampFloor](lean/Conjectures/Legendre/LiLiuRampFloor.lean#L291) 与 [QuadraticPrimes.LiLiuRampFloor](lean/Conjectures/QuadraticPrimes/LiLiuRampFloor.lean#L1726) | 同名、相同权函数，声明类型却不等 | 前者在相邻平方开区间上取 H(n)，下界 X；后者在 [X,2X) 上取 H(n²+1)，下界 X/2。不能原样替换；没有断言它们不能通过其他推理相接 |

## 一条额外读数：原台成果确实联用

设 K、L 是两个固定的非混淆池：每个池内任意两个不同符号都不会被自身的通道混淆。两个通道可以不同。考虑从 K × L 里选子集，要求无论是收到原联合通道的输出，还是只收到某个整数读数 h，都能区分所选对象。这里的联合混淆条件是两坐标分别相同或混淆，且必须同时成立。

[Readout.lean](lean/Readout.lean) 的 `exact_readout` 调用零错误编码台的乘积独立集定理，说明最大可选数等于 h 的不同取值数：每个值取一个代表即可，再多就一定有两个读数相同。令 h(x,y)=f(x)+g(y)，`additive_readout` 再调用拉丁方台的整数和集界。两池非空时，若 f、g 各有 m、n 个不同标签，最大数至少 m+n−1。两组标签都为连续整数时恰好达到。标签不要求一一对应。组件池本身如何选，不在该结论内。

[核验文件](lean/Audit.lean)中明确检查了 `additive_readout → exact_readout → ProductIndependentSetCertificate` 和 `additive_readout → SumsetIntegerLowerBound` 的证明项引用。哥德巴赫台的另一份同型证明可替代拉丁方台那份，不重复算成两个条件。

## 两条备选读数：从和集推广到匹配

以下是本次另做的延伸。把每个位置变成一条边，左端是第一项读数，右端是第二项读数。互不混淆就是边不共端点。此时**最大可选数 = 能覆盖全部位置的最少读数值个数**。同一个整数出现在两侧，按两个不同的读数值计。重复边保留一个代表就够了。

[Twin.lean](lean/Twin.lean) 对任意有限对象池和两张读数表证明了这个对偶。关键是把缺的名额补成虚拟选项，应用有限 Hall 定理。若每种值在池内最多出现 d 次，则覆盖 N 个位置至少需要向上取整的 N/d 个值；因此一定能同时选出这么多位置。d 必须为正。

对于 m×n 的矩形，m,n 均至少 2。两个读数分别沿两轴严格单调；对同一读数，每条轴的增减方向必须在整个矩形内固定。把一个读数的正负整体翻转不改变重复关系。令各读数都沿第一轴递增，再比较第二轴：

| 条件 | 至少能保留 | 每个尺寸都能达到保底的例子 |
|---|---:|---|
| 第二轴同向 | m+n−1 | 两项都是 x+y |
| 第二轴反向 | m+n−2 | x+y 和 (n−1)x−(m−1)y |

例中的 x=0,…,m−1，y=0,…,n−1。此处“保底”是这批条件下逐尺寸最好的普适下界，不是说每张表都只能选那么多。

- 同向时沿矩形的一条单调阶梯从角到角，m+n−1 个位置都能区分。只报和时不同取值也只有 m+n−1 个。
- 反向时改看整个边框，共 2(m+n−2) 点。任一读数在其中至多重复两次，因为按它自己的方向，边框能拆成两条单调阶梯。因此由上述覆盖对偶至少选出 m+n−2 点。
- 反向取等例只需选第一项的中间和 1,…,m+n−3，余下最小、最大和分别只在两个对角出现，第二项在它们处都为 0。因此覆盖恰需 m+n−2 项。

[Frame.lean](lean/Frame.lean) 的 `frame_code`、`parallel_code` 证明前两项构造；`sharp_opposite`、`sharp_parallel` 证明上界与取等。Lean 里 m=a+1，n=b+1，取等例的第二项平移了常数 ab，使读数为自然数。实际假设 `oriented` 只要求对应方向上两个可比较的不同格子读数不同，严格单调是这个条件的特例。若有一边只有一种标签，另一边被每项严格区分时可保留全行或全列。

## 直接使用与复核

Python 3.10+ 标准库，在本目录执行：

```sh
python -I -B readout.py example.json > my-result.json
python -I -B test_readout.py --check example.json my-result.json
python -I -B readout.py --sharp 6 8
python -I -B test_readout.py
```

- [example.json](example.json) 的 `left`、`right` 为标签列表，`forms` 为一或两组整数系数，每组 [a,b] 表示 ax+by。允许重复标签；这种输入的单调界只数不同标签。也可用 `{"tables":[[[1,2],[2,4]],[[2,1],[4,1]]]}` 直接给一或两张同形整数表。
- [readout.py](readout.py) 返回原表从 0 起计的位置、两端读数、最优值，以及证明上界的两个覆盖清单。若输入只有一项，内部把它同时放在两侧。单调检查不通过时不套用几何保底，仍计算精确匹配。内存至少与展开的网格成正比；代码没有用到渐近猜测。
- [独立核对](test_readout.py)重算每格并验证两份证书；另做 8,161 个完整小规模搜索、1,800 个取等输入和 8 个拒绝输入，见[回执](tested.json)。[网页核验](test_web.cjs)覆盖 3 种宽度及 4,096 对二值表，见[记录](web.json)；只有此测试依赖 Node、Playwright 和 Chrome。
- Lean 4.36.0 与编译好的 Mathlib（提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842）。[主链回执](verification.json)：7 个模块、359 个声明、6 项类型比较、6 条指定证明引用、7 次内核回放。[双读数回执](twin.json)：2 个模块、65 个声明、9 条指定证明引用、2 次回放。声明计数含编译器生成项。原版和集及勒让德文件的未用策略、旧名等警告按原样保留，新增模块无警告。两条链都仅检出常用三公理。原件和衍生文件使用 [Apache 2.0](../../licenses/Apache-2.0.txt)。

```sh
python -I -B verify.py --project PATH_TO_LEAN_PROJECT --compare verification.json
python -I -B verify_twin.py --project PATH_TO_LEAN_PROJECT --compare twin.json
```
