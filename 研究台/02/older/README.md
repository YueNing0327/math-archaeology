# 从大黎曼工具取什么，又增加了什么

这里保留大黎曼项目中实际复用的独立工具和原有编号；“复用”不表示原作者证明过本辑的延伸。原数学库版本可对照 [GLN 固定源树](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451)。

| 旧工具 | 这次怎样使用 | 实际增加的能力 |
|---|---|---|
| M45 [线性观测停测](round7/chain/chain.py) | 固定一种操作时对照可达空间维数 | 多种不交换操作、是否逐步合并、切换次数与步数的取舍 |
| M245 [边界返回](round30/equal/returnmap.py) | 直接调用有理矩阵运算，对照单操作最小实现与最短前缀；含 [M112 的有理解析](round16/trace/powertrace.py) | [多字母与异价实验](../realize/README.md)，不足前缀也给可行性、自由参数和区分对手。旧版对一份 6 项序列只报未定；新版识别为要求至少 4 个隐藏坐标，故上限 3 不可能 |
| M221 [容错补读](round27/flip/flip.py) 与[运输可行性](round27/transport/transport.py) | 用旧求解器对照 48 个例子 | [二元表的锁定格、改动圈、先后读数成本、等边际容错公式](../graphs/Proof.md) |

[原 M45 的 Lean 线索](round7/chain/Chain.lean)与[原 M245 的 Lean 线索](round30/equal/CosetConvolution.lean)供溯源，并不计入本辑内核重放数。通用的最小线性表示、Hankel 秩和可达性并非本作首创。数学背景可参考 [Petreczky 等，离散切换线性系统的实现理论](https://arxiv.org/abs/1103.1343)，[加权自动机等价与最小化](https://arxiv.org/abs/1302.2818)，以及[非交换多项式的前后缀矩阵方法](https://pgadey.ca/seminar/Saptharishi-survey.pdf#page=100)。本辑把具体贡献限定为附带推导、形式化、软件及实例，不声称文献优先权。
