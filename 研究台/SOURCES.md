# 版本、来源与许可

[研究台总目录](README.md) · [数学考古](../README.md) · [引用信息](../CITATION.cff)

## 来源

研究台的数学原件以 [goldbach-proofs 固定提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures) 为准。[平台公开目录](https://www.goldbach.tech/problems/?lang=zh)与这个版本不是同一时间的全量快照。第十二辑以 2026 年 12 月 31 日核对的 59 个公开台为目录范围，58 台各留一条可追溯的数学原件；另一个只核目录。每条声明的适用范围、来源和在正文中的作用见[出处账](12/Sources.md)。没有复编整站。

- 第一、二辑：[公开目录的对齐口径](01/atlas/README.md)、[第一辑证明来源](01/lineage.json)、[第二辑证明来源](02/lineage.json)。旧工具的具体用途见[首辑复用说明](01/reuse/README.md)与[第二辑复用说明](02/older/README.md)。
- 第三至五辑：原件与上游路径、Git 对象的对应见[第三辑](03/sources/origin.json)、[第四辑](04/sources/origin.json)、[第五辑](05/sources/origin.json)。后续引用依正文给出的链接回查；[第六辑](06/kappa/README.md)还注明了第三辑一个局部充分条件的使用限制。
- 第十二辑：[公开记录与源文指纹](12/evidence.json) · [闭流换算](12/flowlean/README.md) · [单乘积](12/lean/README.md) · [混合预算](12/budgetlean/README.md)。内核回放的边界见[核验说明](12/Checks.md)。
- 第十三辑：[原命题与文献对照](13/Sources.md) · [七组形式证明的范围](13/Checks.md)。
- 第十四辑：[取材与前人结果](14/Sources.md)标明上游命题、前辑推导和本辑新增结论的关系。三组证明分别核对[胜负投影的唯一性](14/orderlean/README.md)、[固定分表的剥离界](14/peellean/README.md)与[整数半径的有理分支](14/radiuslean/README.md)。共 43 个证明模块，另有三份核查程序；各自假设和未覆盖的部分见[证明边界](14/Checks.md)。

## 阅读本与原件的区别

各辑改用独立目录，篇名及交叉引用直接指向 Markdown。公式按本站格式排版。插图、独立交互页、证明源码及相关核验数据随对应正文保存，不另附整包网站、重复排版的 HTML、全文检索与采集缓存。阅读路径中只作引文的上游文件链接到固定提交。核验数据反映原试验时的结果，不代表每条旧试验都为本次排版重新运行。

- 第一、二辑的工具按各自小节说明使用。第二辑的旧版比较参数问题见[勘误及更正脚本](03/errata/README.md)。
- 第七辑 [复算入口](07/replay.py) 和 [κ 核验器](07/kappa/verify.py) 仅将第六辑的相对位置改为本目录布局。数学公式、参数和判定条件不变。
- 第十四辑的[三标号复跑脚本](14/orderlean/verify.py)从源码重编并核对[原回执](14/orderlean/verification.json)。另两组的命令见各自目录说明。三组均使用 Lean 4.36.0 与 [Mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。
- 重放 Lean 需另备对应版本的 Lean 和 Mathlib。原件中导入的外部依赖不保证全部随附。

## 许可与署名

本仓库原创内容依[仓库许可](../LICENSE)；已有单独许可的文件、第三方材料及其署名仍按各自声明处理。源码所附的 SPDX、版权和来源说明保留。此处集中放置的[Apache License 2.0 全文](licenses/Apache-2.0.txt)用于以下相应材料，不改变本仓库其他作品的许可：

- [goldbach-proofs 上游原许可](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6a71f16f0bab7e2fb9b14af044f50450665b81e/LICENSE)：各辑引入的 Conjectures 原件、第三至五辑 sources 里的上游源码，以及第十二辑 original 中按固定版本保留的源文件。
- [GLN 原许可](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/LICENSE)与[圆法工具库原许可](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/blob/8d600d4097696ff41f27c32c02d6687ffd3ea3ec/LICENSE)：所引用的底本及[第一辑](01/reuse/README.md)、[第二辑](02/older/README.md)明确说明的复用材料。引用底本不表示原作者提出或认可这里的延伸。
- 第十三、十四辑的 Lean 源文件均注明 Apache-2.0，原声明随文件保留。其他在文件头或对应小节已另行注明的证明、脚本及衍生文件，按各自原声明处理。
