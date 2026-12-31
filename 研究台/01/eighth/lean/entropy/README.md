# 同熵不等于同命中率：二元响应的上界与实权等号

把每个可见键视为一行，两格为两种响应的非负质量。每个键只能猜一个响应，最优命中率就是各行较大者之和除以总质量。

**结论。** 两表的每行总质量分别相同，且全表的归一化 Shannon 熵相同，则最优命中率的绝对差至多 **log(5/4) / log 4 ≈ 0.160964**。行数任意有限，总质量非零，允许零格。这个上界不需要假定其他投影或二阶矩相同。[Lean 总定理](EntropyGap.lean#L133)

**等号范围。** 只保留上述条件，实权两行就能恰好达到上界，见 [row_extremum](RowWitness.lean#L97)。这不表示在全部删位边际相同、二阶矩相同、质量为整数等附加要求下也能取到等号。那部分的构造、逼近与验证请看[整数表研究](../../../entropy_review/README.md)，不属于这个 Lean 等号结论。

## 从原站定理到命中率

本附录直接导入正交拉丁方台的 [GibbsRelativeEntropyNonnegative](Conjectures/MolsTen/GibbsRelativeEntropyNonnegative.lean)，[固定原件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/MolsTen/GibbsRelativeEntropyNonnegative.lean) 原样保留，许可见 [LICENSE](../../../../licenses/Apache-2.0.txt)。其输入要求各概率严格为正；零格在外层另证。

记 L=log 4、s=log(5/4)，f(x)=x log x，约定 f(0)=0。对一行 (x,y) 计算余项

```text
ρ(x,y) = f(x+y) − f(x) − f(y) − L·min(x,y).
```

[逐行证明](EntropyGap.lean#L79)得到 0 ≤ ρ(x,y) ≤ s(x+y)。若 x≥y>0，下界用 4xy≤(x+y)²；上界将原站 Gibbs 不等式用于 (x,y)/(x+y) 和对照分布 (4/5,1/5)。交换列覆盖另一种次序。两表各行总质量相同且同熵，余项之和相减后所有 f 项抵消，剩下 L 乘命中量的差。每表余项总和都在 0 与 s 乘总质量之间，因而两者之差的绝对值至多为 s 乘总质量，绝非两倍。

## 两行实权等号实例

令 u=s+L/5，w=L−2u。两者都严格为正，A、B 的总质量均为 L。

| 键 | A 的两格 | B 的两格 |
|---|---|---|
| 第一行 | (u, u) | (8u/5, 2u/5) |
| 第二行 | (w, 0) | (4w/5, w/5) |

A 的条件熵负载为 uL，B 的为 (2u+w)(s+L/5)=uL。行总质量相同，故全表熵也相同。A 最优命中量为 u+w，B 为 4L/5，两者相差 s。详见 [row_witness](RowWitness.lean#L54)。

## 复核

本附录与[多重集、二阶矩版本](../README.md)分别编译。需 Lean 4.36.0 及已构建的 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。把路径换成本地含有 `.lake/packages/mathlib` 的 Lean 项目目录，执行：

```text
python -I -B verify.py --project PATH_TO_LEAN --compare verification.json
```

[核验记录](verification.json)覆盖原站 1 个模块、附录 2 个模块共 41 个声明（含自动生成项），12 条指定证明体直接引用、3 次内核回放。源文件字节指纹与公理也逐项检查。这只核验本附录，不等于对全站原证明重新验算。
