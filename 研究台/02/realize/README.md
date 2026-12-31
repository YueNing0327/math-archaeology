# 只测两个词，就能省掉二十次试验

如果每次按钮组合只能看到部分输出，接下来还得测哪些次序？这里的答案不只给一条最坏步数。程序先判断已有数据能否来自给定大小的系统；能，就给一个最小模型，找出**首次可能分歧的代价**和**无论后面测到什么都足够的代价**。若真实隐藏维数已知恰为最小，还能开出一张提前选定的、逐项可逆的检测单。

## 先试一台双模式机器

两种动作 A、B 分别花 1、4 个单位。每次从可见位置重启，按字母从左向右操作，最后测回到可见位置的路径总权重；途中可以回来再离开。只计最后结果，不是只计第一次回来。所有权重都是精确有理数。

[已测数据](weighted.json) 含成本不超过 6 的全部 12 个非空词。只有 AB 读到 1/4，AAB 读到 1/8，其余都为零；所以先 A 再 B 与先 B 再 A 不能互换。若最多只有一个隐藏坐标，程序算出至少要有一个，因而实际恰好一个。

| 已测总价层上限 | 仍可自由选择的独立标量数 | 首个可分歧的试验 |
|---:|---:|---|
| 5 | 3 | AAB，成本 6 |
| 6 | 2 | BB，成本 8 |
| 7 | 2 | BB，成本 8 |
| 8 | 1 | ABB，成本 9 |
| 9 | 0 | 再无歧义 |

表中第 5、7、8、9 层取自[这份完整记录](complete.json)的相应截断。补齐到 9 需要再测 22 个词，但在这个模型承诺下，**仅补 BB、ABB 两个标量就够**。例如 BB=0、ABB=3/16，[反演结果](panel-result.json)为：

~~~text
M_A = [0, 1;  0, 1/2]     M_B = [0, 0;  1/4, 3/4]
~~~

于是 ABAB 的总返回权重为 5/32，恰好第四步才第一次回来的权重为 3/32；另外 1/16 在第二步已回来过。首返时刻乘路径权重的和为 1/2。该具体模型可以解释为带流失的转移，但**识别和反例允许任意有符号有理数**，不要求输出模型非负、行和为一，也不保证物理网络唯一。

[同一批数据放宽到隐藏维数至多 3](pair.json)，答案变了：

| 价位 | 真正含义 |
|---:|---|
| 7 | 在 AAAB 首次可以分歧，1/16 与 17/16；对手至少用两个隐藏坐标 |
| 17 | 如果以后始终与选定最小模型吻合，核到这一层就能停 |
| 25 | 不预设未来读数，最晚到这一层总能停；有两个对手首次在 ABBBBBB 分歧 |
| 28 | 只知道维数上限而不看具体前缀的最坏保证 |

这不是把前表平移：隐藏维数上限为 1 时，成本 7 确实无新信息；上限为 3 时，允许额外隐藏状态，成本 7 就能看到差异。17/16 是一般线性权重而非概率。四个数不是一次试验的总开销。读到第 N 层指测完**每个单次代价不超过 N** 的非空词；稀疏清单另算每项成本。[完整双对手证书](pair-result.json)与[首差谱证明](Proof.md)可以独立核对。维数只保证至多 3 时，拿到 BB 和 ABB 不够；若只想核验程序给定的参考行为，成本 6 到 17 之间共有 462 个新词，而[充分核验清单](Guard.md)只需其中 24 项。

## 使用方法

在本目录运行，Python 3.10+ 标准库；验证旧版时保留相邻的 older 目录。输入用 JSON，按词查表，允许整数或有理数字符串（如 "1/4"），拒绝浮点近似。命令不发网络请求。

~~~sh
python -I -B realize.py weighted.json
python -I -B realize.py pair.json --pair
python -I -B realize.py pair.json --insert 1 BBB 4 5/7
python -I -B panel.py weighted.json
python -I -B pivots.py weighted.json
python -I -B panel.py weighted.json --answers 0 3/16
python -I -B guard.py pair.json --expand
python -I -B verify.py --compare verified.json
python -I -B verify_panel.py --compare panel-verified.json
python -I -B verify_guard.py --compare guard-verified.json
~~~

- [realize.py](realize.py) 的 `solve(doc)`：必填 `cap`（隐藏维数上限）与 `returns`（非空词到同阶可见方阵）。每个动作是一个字符。可选 `costs`（正整数，默认全为 1）、`limit`（默认已测词中的最高成本）、`visible`（可见维数）、`predict`（待算词，可含空词），以及 `parameters`（最小模型自由参数的有理数列表）。若某个动作因昂贵而从未测过，必须在 costs 中声明；空前缀还要给 visible。缺少预算内任何一个词都会拒绝，不能把这里的证书套在任意漏测输入上。
- `status=inconsistent`：精确最小隐藏维数 `hidden_rank` 已超过上限。左右两份秩增长证据均保留。这里不是求“最接近”的近似模型。
- `status=unique`：在上限内整个未来输出都唯一，`min_prefix` 为恰好足够的价位。`witness` 是**少测一层时**还排不掉的另一个系统，不是说还能同时符合全部现有读数。
- `status=undetermined`：已构造出两组确实可行的系统；`next_difference` 是最早分歧价位，`minimum_model_threshold` 是相对于所选最小实现的确认价位，`worst_case_prefix` 才是统一最坏价位。`witness` 默认用最少的隐藏维数实现在 next_difference 分歧。`--pair` 展开达到最坏价位的两个模型。`--delay k` 展开一对比最小实现确认价位再晚 k 个最大单价的对手，k 从 0 到剩余维数。`--insert q w p δ` 可以按首差谱指定两侧价格、连接词和非零变化量，须在已测范围以外。
- `realization` 是一组规范化最小矩阵，坐标顺序始终为可见在前；`directions` 存储参数的稀疏方向，`free_parameters` 是独立参数个数。参数化的对象仅限最小实现。`reach`、`observe` 分别是关闭侧与开启侧的首次满秩成本（含首尾字母）。`predictions` 按当前模型给出总返回、首次返回、首返时间加权和；未唯一时，`guaranteed_by_prefix` 仅标出由完整层保证的项，false 不是该单个词必定能变。词、行、列下标均按程序约定，矩阵行列从 0 开始。
- [panel.py](panel.py) 的 `panel(doc, values=None)`：先返回要测的词、行、列，再按清单给读数。允许只输入前几项，`remaining` 说明还剩多少自由量，`determined_through` 说明目前已知的完整层，全部确定时为 null。默认要求 cap 等于已证最小维；使用 `--minimum` 只求最小族，不验证真实系统是否属于它。每项查询是**一个指定的标量**，不是一次免费读出整张矩阵。[为什么清单恰好足够及最优范围](Panel.md)。

**为什么这两问不会相互重复？** [旧数据枢轴法](pivots.py)直接从已知的 AB=1/4 找到非零对角。在[这个例子](pivot-result.json)的两个自由参数上，BB 和 ABB 的读数增量分别为参数增量的 1/4。一般各探针允许已有参数形成多项式背景，但每项新参数的系数是旧材料就能固定的非零数。这提供了第二种选题办法，独立于先造一份最小机器再选列。

## 与已有材料的关系

- 研究台中的 [HeckeCompressionDefect](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures/GeneralizedRamanujan/HeckeCompressionDefect.lean) 给出投影乘积的缺项。把投影取成可见坐标投影，二步缺项就是 BₐCᵦ。本工具把这项沿不同模式延长；已知矩阵时检验“会不会返回”的问题，和只看到返回记录时反推未知机器，不是同一问题。
- 隔壁大黎曼 [M245 原程序](../older/round30/equal/returnmap.py) 的单模式首返反演、最小隐藏维与精确停止门槛是本次起点，来源见[原始 Lean 材料](../older/round30/equal/CosetConvolution.lean)。保留其符号模型，延伸到完整多模式词、异价分层、任意短前缀的精确可行性、规范化参数族、首差谱、双对手及预定标量清单。不是把这些结论都归给上游。
- 有限观测和最小实现已有系统理论背景，可对照 Petreczky 与 van Schuppen 的 [部分实现研究](https://arxiv.org/abs/1010.5160)及[离散切换系统实现理论](https://arxiv.org/abs/1103.1343)。此处给出所用模型的独立论证，不主张文献优先权。这部分是数学证明与程序验证，不称为 Lean 全链证明。

## 复查

[verify.py](verify.py) 用按首返时刻分类的路径模拟器、按全部切分展开反卷积、直接构造全行秩表，与实现中的递推、选基、稀疏见证逐项对照。[核验回执](verified.json)覆盖 256 对二元二阶矩阵的两套收费、2,304 份预算截断、65,280 组两系统配对、105 份任意短前缀、55 个有理模型，并实调 M245 比较 81 个有符号系统和原两端口实例。[verify_panel.py](verify_panel.py) 另测 270 组系统，含 2,477 个探针、211 组双向参数与任意答案复原，详见[清单回执](panel-verified.json)。

[这个单模式例子](legacy-gap.json)有实际增益：读数 0,1,0,1,0,0，上限 3。原程序尚不能确定，本次证出最小隐藏维 4，因而拒绝。另见[逐矩形看秩会漏掉的三步例](impossible.json)。

计算规模受词数、矩阵维数和有理数位长制约。按总价读齐全部词，输入本身就可能指数增长。清单候选数至多是“模式数 ×（可见维数＋最小隐藏维数）²”，不枚举所有更长的词；显式展开双对手仍要存放上限维数的矩阵。
