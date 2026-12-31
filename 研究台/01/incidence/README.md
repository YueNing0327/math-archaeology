# 三人分组：两台的成果接起来之后

**给定每人参加的次数，每组三人、任何两人最多同组一次，能不能排出来？** [离线试排](triads.html)可直接输入次数，看分组、搭档矩阵和失败原因，还能导出 CSV。数字只在本地处理。本目录的 [数学说明](Proof.md) 给出递归判据的证明、有限范围和补位公式。

最有用的结论：**没有禁配、参与人数不超过 19 时，做一串搭档数检查就能准确判定**。通过后有具体分组；失败能指出哪一步需要的搭档多于可能的搭档。19 是完整证书的覆盖规模，不是已知的理论分界。

| 每人的次数 | 人次总数 | 平方和 | 可行性 |
|---|---:|---:|---|
| A：3,3,3,1,1,1,1,1,1 | 15 | 33 | 不行；最少补 3 名各出现一次的人 |
| B：4,2,2,2,1,1,1,1,1 | 15 | 33 | 能排 5 组 |
| C：5,3,3,3,3,2,1,1,1,1,1 | 24 | 70 | 第一轮搭档数够，删掉第一人后失败；最少补 3 名 |

A 的前三人要出现 9 次。五组各先给他们一个位置，还要四个；每多放一人至少消耗他们之间一对搭档，总共却只有三对。B 按 1 起编号，可取 **234、156、127、138、149**。两份名单都能画出符合每人搭档数的普通图；仅看图能不能画出来，无法代替分组检查。

## 联用了什么

上游是 [goldbach-proofs 固定版 f6a71f16](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures)，原文件未改，见 [LICENSE](../../licenses/Apache-2.0.txt)。

* **斯坦纳四五二十一台**：[ArbitraryUniverseResidualCertificate，第 3 行](Conjectures/SteinerFourFiveTwentyOne/ArbitraryUniverseResidualCertificate.lean)。从两两交集至多三点的五元组中固定两个锚点，排除任意指定的其他点，再移除锚点。剩下的三元组不重复使用任何点对，组数不变。
* **十阶正交拉丁方台**：[ErdosGallaiSubsetInequality，第 3 行](Conjectures/MolsTen/ErdosGallaiSubsetInequality.lean)。把每组的成员两两相连，得到一个简单图；参加 d 次便有 2d 位不同搭档。于是每个点集都要通过影子图的度数检查。
* [ResidualCut.lean](ResidualCut.lean) 的第 121 行把上游两条定理真正接到同一个结论；第 23、56、69 行分别证明搭档计数、影子图割和整数点对割。[Lean 回执](lean.json) 是对证明体实际引用的核对，不是仅计 import。原库 2 模块与新桥共 34 个声明（含辅助项），全部独立重编、审计公理并运行 leanchecker。原斯坦纳模块有 3 处旧名弃用警告，新桥无警告。

跨台工作新增了交换、删人、按前缀和压缩种子、构造补位方案及核验程序；不声称这些数学技巧在文献中首次出现。**形式化到两条割及其联用**；后续交换论证是纸笔证明，19 人分类是有逐案见证的有限计算，未声称它是 Lean 定理。

21 个点固定两个锚点，正好至多还有 19 个。因此一个这样的局部次数表可以完全判定。反过来，任何不重复点对的三元组加回同样两个锚点，都构成一个合法的局部五元组族。不同锚点的多份局部方案能否同时实现、能否补成完整设计，**都不在结论内**。

## 运行

Python 3.10+，标准库，无需安装依赖或联网。工作目录为本目录。网页及导出 CSV 从 **1** 编号；Python / JSON 从 **0** 编号。

~~~text
python -I -B triads.py 5,3,3,3,3,2,1,1,1,1,1
python -I -B triads.py 3,3,3,3,3,3,3,3,3
python -I -B incidence.py 3,3,3,1,1,1,1,1,1
python -I -B incidence.py 4,2,2,2,1,1 -k 4 --ban 0,1 --budget 250000
~~~

- [triads.py](triads.py)：调用 `realize(loads)`。非负整数，0 次者保留原编号、不参与。无禁配三人组。`status=yes` 给出每一组，`no` 给出次数总数或首次失败的割。超过 19 名参与者的输入若通过必要检验又没有可用种子，返回 `unknown`；没有把通过当作可行。
- [incidence.py](incidence.py)：`repair(loads, k=3, forbidden=(), budget=100000)`。每组 k≥2 人，可禁用若干原成员点对，新增的人各出现一次且无禁配。`extras` 为最少补位人数的闭区间，`groups` 为总组数区间；`exact` 表示是否精确。`plan` 达到上界：每条记录把 `members` 列出的原成员分到同组，重复 `repeat` 次，每一组的空位各用互不相同的新成员补齐。`verify_plan(loads, plan, k, forbidden)` 可验上界。`bounds` 给出各项下界，不把搜索限额耗尽算作失败。`budget` 是搜索步数，不是秒数；0 保留解析界、三人证书和可行构造。一般搜索最坏指数级。
- `residual(n, blocks, anchor, excluded=())` 从原五元组做真实切片。检查所有四元组不重复，再返回三元组和原编号次数，输入索引须在 0 至 n−1 之间。不检查未给出的其他五元组。

## 验证和边界

| 复核 | 结果 |
|---|---|
| [16 人快速档](check16.json) | 152,860 个有单点上界的正次数表，298 个种子，重建 26,121 表 |
| [19 人完整档](check19.json) | 3,199,739 表，含 2,133,128 个总数非 3 倍数；余下 1,066,611 表中，512,666 首轮被拒、106,515 删人后被拒、447,430 逐组重建通过 |
| [补位独立测试](test.json) | 66,048 个输入与枚举合法组核心的独立最优值一致；另检 2,068 个搜索受限区间及非法输入等 |
| [网页测试](web.json) | Chrome 离线在 1366、375、320 宽度检查预设、高亮、导出和错误输入；JS 完整遍历与 Python 各桶数量相同 |
| [种子再发现](discovery.json) | 重新生成 1,411 份极大次数表见证，文本统一 LF 后逐字相符 |

~~~text
python -I -B verify_profiles.py --limit 16 --deep
python -I -B verify_profiles.py --deep
python -I -B test_incidence.py
python -I -B build_seeds.py
python -I -B verify_lean.py --project PATH_TO_LEAN
node test_web.cjs --deep
~~~

[verify_profiles.py](verify_profiles.py) 不运行生成器，逐份检查 [seed 数据](seeds19.jsonl)，再覆盖全部次数表；`--deep` 还将每个通过的输入重建成分组，并按组对直接检查交集。去掉 `--deep` 可只重放支配关系与拒绝证书。[build_seeds.py](build_seeds.py) 是可选的发现过程，部分步骤使用固定种子的随机顺序；如生成器在不同 Python 版本走了不同路径，仍以成品见证能否独立通过为准。

[verify_lean.py](verify_lean.py) 需可信 Lean 4.36.0 + 编译完好的本地 Mathlib 项目，`PATH_TO_LEAN` 目录下含 `.lake/packages/mathlib`，Mathlib 提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。Node 测试才需要 Playwright，`CHROME_PATH` 可指定浏览器。打开网页、运行分组、验算次数表都不需要这些工具。
