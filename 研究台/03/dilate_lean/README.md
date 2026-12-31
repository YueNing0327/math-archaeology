# 有限多个高阶整数幂和不收紧上确界

**Lean 端点：[supremum_iff](Supremum.lean#L42)。** 在下述行模型里，不限二元键的位数；给定任意旧的非负整数阶集合，再要求任意有限多个 ≥3 的整数阶全表幂和相同，绝对命中率差的上确界不变。实际证明更强：[全部上界组成的集合相等](Supremum.lean#L18)。例如旧阶取 {2}，即可把已有的「同熵且同二阶矩」上确界原样带到任意有限多个新增高阶约束。此处不限制归一化行型的大小，也不把结论直接套到非整数阶。

**模型。** 每行由非负整数 (x,y) 表示，共用非负整数步长 t。A 的两格为 (x,y+t)，B 为 (x+t,y)。有 2ⁿ 行，允许重复，正总质量。两表每行质量相等；全表 x log x 之和相同即归一化 Shannon 熵相同，零格按 0 处理。每个可见键只猜一个响应，按行取较大格求和，rate 是 B 减 A 再除总质量。定理比较 |rate| 的上确界，不断言固定维数、固定行数、同时增加无限多个阶数或极值实际取到时也不变。

## 证明入口

1. **接原站。** [telescope](Dilate.lean#L45) 在证明体中直接调用 [MolsTen.DeltaEncodingTelescopingIdentity](Conjectures/MolsTen/DeltaEncodingTelescopingIdentity.lean)；[固定源文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/MolsTen/DeltaEncodingTelescopingIdentity.lean) 原样收录。
2. **放大与抵消。** 每行改写为 a 行 (ax+it, ay+it)，i 从 0 到 a−1。任意 f 的 B−A 格子差求和后，[只剩两个端点差](Dilate.lean#L52)。于是 j 次幂差、[x log x 差](Dilate.lean#L82)、总质量分别乘 aʲ、a、a²。把这一组行的 x、y 对调，再加 aᵏ 份原行，则 [j 次幂差乘 aᵏ−aʲ](Dilate.lean#L123)，恰消去第 k 阶，所有旧的零差也保留。
3. **控制代价。** k≥3、a≥1 时，新增反向部分相对原复制部分质量至多 1/a，故[一次变换](Transfer.lean#L69)造成 rate 的变动至多 2/a；[迭代 r 次](Transfer.lean#L104)至多 2r/a。整数性、非负性和正总质量都保留。
4. **恢复二幂行数。** 复制 c 份，补不足一份的 (0,0) 行。补行不是零质量：单行质量为 t，但任何 f 的差为零。[填充误差](Binary.lean#L73)至多 1/c。[binary_transfer](Binary.lean#L127) 因而可在任意给定正误差内满足全部精确等式。最后反证：若新增约束后存在更低的上界，取一个超过它的旧可行表，把误差选得比超出量更小即可。

这是上确界**转移**证明，不单独计算原上确界。这里的 Lean 工程直接处理行表示及二幂行数；把行安排成具体二元表时，可按键的奇偶同时调换两表的两列，见另册的 [checker_faces](../eighth/lean/Parity.lean#L31)。后者不是本工程的导入依赖。

## 冷验

准备 Lean 4.36.0 及已构建的 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。路径指向含 `.lake/packages/mathlib` 的本地 Lean 项目，离线运行：

```text
python -I -B verify.py --project PATH_TO_LEAN --compare verification.json
```

[核验记录](verification.json)列出源码摘要、声明、公理和直接引用。脚本从空输出目录编译，读取证明体并对每个模块执行 leanchecker 回放，不依赖旧结果的编译产物。不需要把理论上构造的巨型表展开。
