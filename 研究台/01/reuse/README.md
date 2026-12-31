# 旧工具接在哪里

所有工具在本地按已有接口读取。不以关键词命中来冒充定理调用。以下文件均沿用其来源与署名，见 [Apache 2.0](../../licenses/Apache-2.0.txt)。

| 来源 | 接入方式 | 这次得到什么 |
|---|---|---|
| 大黎曼 M01 [audit.py](audit.py) | 用记录表实际调用 | [16 行两表](../eighth/checked.json)的条件熵与最少错行数；[样本压缩](../decoder/verified.json)固定编码后，每个可见位能否被答对 |
| M21 [dedup.py](dedup.py) | 读提取到的非空声明文本，保留每条路径 | 相同文本只提示合并阅读；同名或同文本都不等于命题与证明等价 |
| M22 [cover.py](../routes/cover.py) | 把上下游两端打成独立包作为对照，实际调用 | [阅读规划器](../routes/README.md)进一步利用跨包共享的端点，17 个方向变为 18 个 |
| M27 [pairs.py](pairs.py) | 对齐后按台名与任务 ID 逐项核账 | 见[差异统计](../atlas/diagnostics.json)。未对上不代表未证 |
| 上一版合订本 [curves.py](interface/curves.py) | 从完整截顶能量恢复频数、容量曲线，再反向验算 | 两表同一全局曲线，但分组决策有 1/8 的锐差 |
| 上一版 [ledger.py](costs/ledger.py) 和 [frontier.py](frontier/frontier.py) | 同一目标 12 行，比较固定宽度、条件消息熵、随机信道互信息 | 左表三种成本分别为 1、0.25、约 0.061278 bit；右表为零 |

M01 在使用条件熵额外上界时还有函数确定性前提。这里的例子没有提供使其成立的例外标记，因此只使用命中率和条件熵的直接计算，不援引该上界。旧版“全局曲线”与“逐组曲线”原本就是两种数据，不能混淆。

本次使用大黎曼工具 M01、M21、M22、M27 和上一版合订本里的独立脚本。原技术底本：[goldbach-grh-circle-toolkit 固定版](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/tree/8d600d4097696ff41f27c32c02d6687ffd3ea3ec)。原件与许可见[来源说明](../../SOURCES.md)。
