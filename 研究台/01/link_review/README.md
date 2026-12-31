# 跨台调用复核：导入、用名与真正依赖

**先看结论。** 在 708 条跨台直接导入中，164 条在调用文件的同名主定理右侧，确实出现了被引定理的完整标识符。这 164 条涉及 132 个调用文件、89 个提供文件，去重后共 216 个文件；按「提供台 → 使用台」有 27 种方向。逐条证据在 [rows.json](rows.json)，均为原文件的 1 起始行号。

**这不是 164 项独立的新成果。** 检验只到 Lean 语法树，不跑这些声明、不展开宏、不证明依赖项可用，也不等价于检查内核证明项。例如第 8 行直接用 `exact Conjectures.Erdos.Oai14Beal` 的 [BealFull](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Goldbach/BealFull.lean#L8) 是裸转发，仍是 164 条用名之一。

## 一个读法，两处纠偏

- 定位 583 个调用文件。581 个有同名主定理；另 2 个 Liuxiv 文件中，对应名称是命名空间，未定位到同名定理。每份主定理只解析第一条命令，对 `theorem` 的类型和 `:=` 右侧分别遍历标识符；另解析 1 个后续声明。582 条命令均无语法错误。708 条导入中，164 条命中主定理右侧，169 处标识位置；542 条没有这种精确命中，2 条无同名定理。没有仅在签名中出现的命中。
- 之前按「导入且从主声明右侧起往后出现全名」做文本筛选得到 150 条。语法树复核保留其中 149 条；[Kloosterman 接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/EmberEdisonNumberTheory/FrontierKloostermanInterface.lean#L11-L26) 的同名定理止于第 18 行，第 24 行是在另一个命名空间中的后续定理里使用。
- 反方向补出 15 条。例如 [ArtinPowerPlain 第 42 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/MathEncyclopedia/ArtinPowerPlain.lean#L42) 在全名后紧跟 `.2.1`，Lean 仍把全名单独识别为标识符。简单地把后随句点排除会漏掉它。反过来，`.transcendental` 与 `.restrictScalars` 在本次环境中是较长标识符的一部分；这三条只记 `dotted_hits`，不猜解析后的绑定。
- `rhs` 只表示上述精确标识出现。`other` 不表示没有依赖：可能通过局部辅助定理、缩写、打开命名空间、点法或证明自动化间接使用。`bare_alias` 只覆盖 `:= 原名` 或 `:= by exact 原名` 两种形状。`later_hits` 只针对本次 150 条与语法结果的差异复核。`hits`、`signature_hits`、`dotted_hits` 为位置列表，某行两次用名则行号会出现两次。`body_line` 标在 `:=` 上。

## 五条值得复用的路线

以下是对固定源码的解读，不是独立认证站点全部前置定理。与主台是否有猜想被攻克无关。

### 1. 候选足够多 → 丢掉例外仍能选出互不重复的代表

[FrontierWeakGoldbachSemiprimeCount，第 12–25 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/EmberEdisonNumberTheory/FrontierWeakGoldbachSemiprimeCount.lean) 给出一个按候选数识别例外的接口。[WeakShiftsDistinctPrimeMatching](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Goldbach/WeakShiftsDistinctPrimeMatching.lean) 第 29 行接入，第 120–159 行借助 `s ↦ N−s` 的单射性从偏移集合中扣除例外。原陈述要求充分大尺度、偶数与区间约束、偏移数在两种幂界之间等；保留至少半数偏移后，才保证选到互不同的素数。不能把「例外很少」直接换成「每一项都有解」。

可单独拿走的是第 30–50 行。若保留了 m 个请求，且每个请求的候选数至少是 m，则任一非空子族的并至少含其中一张完整名单，故满足 Hall 条件。下面的小工具保留这一步，去掉「各行同一下限」限制。它不依赖任何数论前提。

### 2. 指数和的积分矩 → 两边幂和相等的有序计数

[Hua1938LemmaWeylExponentialSumMoments，第 4–14 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Goldbach/Hua1938LemmaWeylExponentialSumMoments.lean) 是积分侧接口。[FrontierPowerMomentCount](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/EmberEdisonNumberTheory/FrontierPowerMomentCount.lean) 第 25–74 行先做独立于幂函数的恒等式：对有限整数值标签，指数和的 2s 阶积分等于两组长 s 的有序元组总标签相同的对数。第 87 行调用上游，第 89–118 行取 `s=2^(j−1)`、标签 `x^k`。在 `1≤j≤k`、`ε>0`、`M≥1` 下，计数上界为 `C·M^(2^j−j+ε)`。允许重复且有序；常数可依赖 k、j、ε。不把所有其他标签的解析上界也一并承诺。

### 3. 单列平方和界 → 双列带权乘积界

[SharpMultiplicativeLargeSieve，第 85 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Goldbach/SharpMultiplicativeLargeSieve.lean) 是单列二次界。[BuchstabSharpPrimitiveCharacterBilinearBound](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/EmberEdisonNumberTheory/BuchstabSharpPrimitiveCharacterBilinearBound.lean) 第 16–29 行限定原始特征、半开区间和权重；需要 `C_W≥0`，并且 `φ(r)|W(r)|/r≤C_W` 对 `1≤r≤R` 成立。先吸收权因子，对同一索引上的两列应用柯西不等式，再在第 128、134 行分别调用单列界，得到两列各自的 `√(L+R²)` 与系数二范数之积，再乘 `C_W`。不能省略权重条件直接外推到任意加权和。

### 4. 代数闭域上的结论 → 原域上的可逆性

[AuditFieldGeneratorInverse，第 2430–2446 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/PlanarJacobian/AuditFieldGeneratorInverse.lean) 需要代数闭且特征为零；[InverseDescent，第 50–66 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/PlanarJacobian/InverseDescent.lean) 则说明二元多项式映射存在双边多项式逆的性质可沿域嵌入传递并下降。[DaniilkiKellerFieldGeneratorAnyCharZero](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/EmberEdisonNumberTheory/DaniilkiKellerFieldGeneratorAnyCharZero.lean) 第 7–70 行单独搬运生成元假设；第 87–98 行转到代数闭包，调用前者再用后者下降。消去的是代数闭假设，**没有**消去雅可比行列式为单位和函数域能由第一个坐标再加一个元素生成的条件。

### 5. 整数上确界先取到 → 再把好子集拉回

[Erdos.P787，第 29–36 行](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/Erdos/P787.lean) 约束的是所有大小为 n 的有限实数集合上都能保证的子集大小之自然数上确界。[BenGreen.RestrictedSums](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/BenGreen/RestrictedSums.lean) 第 17 行接入，第 21–36 行证明可选大小的集合非空且上界为 n，因此存在取到该上确界的见证。接着把整数集合嵌入实数、筛回原集合，保持基数及加法，得到充分大 n 时可取至少 `(log n)^100` 个元素，任意**不同**两元素之和不在原集。没有排除同一个元素相加，也没有给出具体起始 n。

## 新工具：名单长度能保底多少不撞号？

有 n 个请求，每个只能选一个标签，不允许不同请求选同一标签。只知道第 i 张名单至少有 `d_i` 个**不同**标签，最多有 R 个标签会在所有名单中同时停用。要求先确定保留哪些请求，具体标签可以在名单和停用信息揭晓后再选。各请求的价值是正整数。

[slots.py](slots.py) 对每张名单取 `c_i=max(0,d_i−R)`，按从小到大排列。最坏情况下保证可服务的最多请求数恰为

`n − max(0, max_i(i−c_i))`，其中 i 从 1 开始；没有请求时结果为 0。

**证明。** 前 i 个请求最坏可只有前 `c_i` 个共同可用标签：取第 j 张原名单为前 `d_j` 个正整数，停用前 R 个。于是至少要丢掉 `i−c_i` 个请求。反过来，删掉这个最大缺口对应数量的最短名单，余下第 j 张至少有 j 项，依次贪心即可。对任意待选子集同理，故保留方案可行当且仅当按剩余容量升序重排后的第 j 项至少为 j。

**带权版本。** 逐张把当前行放入最小堆，若堆长超过该行容量就弹出价值最小者。归纳不变式：每一步堆中按价值最大的前 k 项，都是当前前缀内大小为 k 的最优可行方案，适用于所有可行 k。加入新行时，要么不选它，要么把它放到最末、前面选 k−1 个；两种最优值取大，正好是旧堆加新行后最大的 k 项之和。超出当前容量的 k 此时不可能，这正是弹出最低值的理由。时间 `O(n log n)`，不需要展开潜在标签。

运行：

```sh
python -I -B slots.py --lengths 1 3 3 3 5 --weights 10 8 2 7 4 --lost 1
python -I -B slots.py --verify
```

例中停用 1 个标签后，仍能保证 3 行、总价值 19。返回的行号从 0 开始，`[1,3,4]` 是可按次序指派的三行。独立小规模[回执](slot_checks.json)：四行、三标签下遍历 4,096 组名单，逐一枚举所有停用集合与每行 1 或 3 的权重，524,288 个组合全部通过，无需 Lean。

**接到部分样本压缩时，只是充分条件。** 对每行保留至多一个位置及其标签，合法消息数是已知位数加 1（含空消息）。让每行分到不同消息一定能为它们设定解码输出。然而相容样本也可能同用一条消息，所以这个工具不是压缩器的精确判定器。嵌套名单的最坏例也不必能由真实样本生成。

## 复核

[逐项位置](rows.json)与[直接导入、用名和源文件信息](../routes/links.json)保留了可核对的行号及 Git 对象。[上游固定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e)中的文件名和上表对应。这里不重复搬入整批源码片段或解析缓存。

当时使用 [Lean 解析器](Parse.lean) 在 Mathlib、Topology、ENNReal 通用语法环境内检查声明边界与标识符位置，不展开检验各站的自定义宏和局部声明。语法命中和证明项实际依赖仍然是两种不同的证据。
