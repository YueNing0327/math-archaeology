# 一条消息的极限：分数表、局部箭头与确定性解码

一张分数表可以通过所有样本，而任何确定表都必错。下面这个九串例子只差**一条**：最多答对 68/69，在原表上加一条指定的双位消息便能全对。另一方面，若只检查接近完整的样本，即使候选表是确定的，也可能漏掉真正的失败。最坏时，四位要检查到擦除两位，十一位要检查到擦除九位；一般是 **n−2**。

先看 [九串表与手证](#九串表与手证)，再看 [任意维的局部判据和层级定理](Depth.md)。这里的“宽度一”指可以保留 **一个带位置的已知标签**，并不等于“只传输 1 bit”。

## 九串表与手证

概念类 H = {0000, 0001, 0010, 0100, 0111, 1001, 1010, 1011, 1111}。每个串可任意擦除坐标，得到的样本**去重**计数。编码器只允许发送输入的子样本；解码器对同一消息一律还原同一个完整串，只要所有原来已知的位都正确便算成功。允许解码器输出不属于 H 的串。样本 01?1 的合法消息是 ????、0???、?1??、???1，不能保留未知的第三位。

| 消息 | 分数表：两票，每票 1/2 | 确定表：一票 |
|---|---|---|
| ???? | 0100、0111 | 1111 |
| 0??? | 0010、0111 | 0010 |
| 1??? | 1111、1001 | 1001 |
| ?0?? | 1011、0000 | 1011 |
| ?1?? | 1111、0100 | 0100 |
| ??0? | 1001、0000 | 0000 |
| ??1? | 1011、0010 | 0111 |
| ???0 | 1010、1010 | 1010 |
| ???1 | 0001、0001 | 0001 |

**分数表检验什么？** 每条消息总权重 1。对任意样本，遍历所有可发送的消息，累加会答对的票权，合计至少 1 就过关。左表对所有样本都至少有两张半票；例如 01?1 从空消息和 0??? 各得到指向 0111 的半票。这是研究台的可行性条件 W，不是单次发一条消息能达到的随机成功概率。右表只错 01?1；加一条 01?? → 0111 就修好。可不是把某一行多数投票，就能从左表变出完美右表。

**任何确定表为什么都过不了？** 反设可以，实际上只需假设九个完整样本和全部缺一位的样本都能还原。

1. **挤满。** 九个不同完整串必须占九条不同消息，恰好用满：空消息加八个位置标签。于是每个串只对应一条消息，每条消息的输出也必须在 H 内。
2. **画箭头。** 若串 x 分到第 i 位，就把它指向翻转第 i 位得到的 y。擦掉该位后，原消息无法发送，唯一可能的另一个输出就是 y，所以 y 必在 H。若 y 又指回 x，那条缺一位的样本仍无人能答，因此不能对头。
3. **同步。** 看中心 A=0000、B=1011。第 2 位的标签 0 只能分给 A 或 B。第 3 位只有 A—0010 和 1001—B 两条边；两个标签都要用，又不能对头，所以两边各用一次。A、B 在第 3 位的标签相反，故要么两中心同时往外指，要么都收箭。前者不行，因为一个中心已使用第 2 位。于是 0010 和 1001 被占用。第 4 位同理，0001 和 1010 也被占用。
4. **矛盾。** 第 1 位仅有 0001—1001、0010—1010、0111—1111。前两条边的两端都没了空位；两个标签只能在最后一条边上对头。

这不是单纯的 9! 枚举。**同源排斥、对头排斥、双边同步**可以移植到任意饱和二元类。这里“饱和”指 n 个位置有 2n+1 个不同完整串，刚好填满空消息和所有单标签消息。对未饱和类不能直接使用该论证。图上的整表障碍并不否定原研究台的 W 定理，也不反驳样本压缩猜想。

## 哪些部分已经形式化

- [Obstruction.lean](Obstruction.lean)：Comp 允许任意解码输出。arrows_of_local 为一般有限饱和类提取箭头；sync、noArrows、impossible_local 和 no_comp 给出上面的四步反证。
- [Fractional.lean](Fractional.lean)：直接导入[研究台原文件](Conjectures/SampleCompression/MaximumFeasibleTableSupport.lean)里的 W，证明两张半票组成可行表。maximal_separation 还实际调用了原定理 MaximumFeasibleTableSupport，证明存在支撑极大的可行表，仍无完美确定表。
- [Sharp.lean](Sharp.lean)：total 证过去重后正好有 69 个样本；upper 对**任意**解码器给出 68 上界，sharp 验证上表达到；patch_ok 和 min_width 证明加一条消息可修复且最小完美宽度是 2。
- [Orientation.lean](Orientation.lean)：一般性证明 local_iff_arrows，即饱和时箭头判据与“完整及缺一位可解”等价；comp_iff_large 证明不要求饱和、任意宽度 k 时检查大小大于 k 的样本便足以判断是否存在完美表。
- [Depth.md](Depth.md) 中的环闭包算法、任意维下界构造、计数公式与两组程序验证分别是纸笔证明与有限实测，没有把这些部分标成 Lean 机器证明。未主张文献首创。

上游是 [CGandGameEngineLearner/goldbach-proofs 固定提交中的 MaximumFeasibleTableSupport](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/SampleCompression/MaximumFeasibleTableSupport.lean)，Git blob 9fbaccfa2c082119eeb8bb7a7cc0a9244340e3cd，未改动，见 [LICENSE](../../licenses/Apache-2.0.txt)。Comp 采用[同版本 ConflictListColoring 的约定](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/SampleCompression/ConflictListColoring.lean)。例子和分数证书来自同批有限样本解码实验。上述三个新证明文件及通用 Orientation 在此基础上另写。

## 重放

在本目录、Python 3.10+ 标准库下执行。前两项无需 Lean；第三项将路径替换成已备好依赖的本地 Lean 工程，要求 Lean 4.36.0 和 Mathlib 提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。脚本使用新的临时输出目录，不写依赖库。

~~~text
python -B verify_arrows.py
python -B verify_depth.py
python -I -B verify_lean.py --project PATH_TO_LEAN
~~~

[逐模块编译与核重放](verified.json)记录源文件 SHA-256、leanchecker -v 结果与十处 #print axioms。没有使用 native_decide 或新增公理。四位全检见 [arrows.json](arrows.json)，层级实例见 [depth.json](depth.json)。
