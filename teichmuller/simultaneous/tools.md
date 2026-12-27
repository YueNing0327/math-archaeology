# 复算：先看结果，再看拆法

克隆仓库或解压完整仓库，进入 simultaneous 目录。需要 Python 3.11 或更新版本，无须安装第三方包。交互示例下载后可以离线使用。

## 1. 实数份额：预算、拆法和证书

~~~sh
python -B common.py --minima
python -B common.py --table five.json --budget 0 0 0 1/7 1/8
python -B common.py --table five.json --budget 0 0 0 1/4 1/4 --witness
python -B common.py --verify fair.json
~~~

[实数工具](common.py)默认使用[五点正流表](five.json)，每条非对角边都已加 $`1/10`$。方向从 1 开始，输出 JSON，分数以字符串原样保存。第一条命令把预算设成各点单独最小值，这时五项全零，总超支 $`1/2`$。第二条的超支是 $`1/2-1/7-1/8=13/56`$。第三条可达标。第四条不需要求解器，直接重验[第三条的证书](fair.json)。

| 字段 | 含义 |
|---|---|
| U、P | 各自单独下界与对称的双项下界矩阵 |
| M、F | 一份分解的最小总价、最小最大单点费用，这两个目标分别优化 |
| D、feasible | 当前预算的最小合计超支、是否可行 |
| witness.cycles、X | 具体朝向、权重、实际逐点费用；环尾自动连回环首 |
| witness.y、c | 对偶边价、上限的价格，与恢复出的分解一起给出最优性证据 |

不传预算时默认全零，所以 $`D=M`$。--fair 把**所有点**的上限都设为 $`F`$。求解器只优化超支，不在同样超支的解中继续压低总价。例如五点正流表给所有点 $`1/4`$，可出现费用 $`(0,1/5,0,1/4,1/4)`$，最重负担最优，总价却还不是最低。若希望前面三点也为零，请像第三条命令那样明确给零。

--witness 会枚举所有简单环并调用上轮 [flow5.py](../recursive-transfer/flow5.py) 的通用精确单纯形例程；仅建议用于小表。--verify 会重新计算下界，逐边恢复流量，对每个简单环检查对偶不等式，并核对原始、对偶目标相等。只想知道答案时不必使用这两个选项。

## 2. 整数份额：支撑、奇偶与可以付费的点

~~~sh
python -B integral.py --table core.json --fast
python -B integral.py --fast --budget 1 0 0 0 0
python -B integral.py --fast --budget 0 1 0 0 0
python -B integral.py --budget 0 1 0 0 0
~~~

[整数工具](integral.py)默认使用[五点整数洞](core.json)，与实数工具的默认例不同。这个例子允许半份时完全免费，整份时至少付 1。只给点 1 一份预算，还是超支 1；改给点 2 即可通过。所有可以单独付费的漏点为 2、4、5。

- I、F_Z、D_Z 分别为整数最小总价、最小最大单点费用、最小合计超支。D_Z 为零等价于预算可行。
- --fast 启用[结构检验](fast_parity.py)，与打分算法合计为三次方算术界。遇到洞时，support.omitted 是所有可漏点，separator 是按奇偶标记的有向边列表。
- 不加 --fast，若 $`M=0`$ 则用子集动态规划计算全部免费环的模二张成空间，另给出秩，**空间和时间都可能随点数指数增长**。两个程序输出的奇偶证书不必相同。若 $`M\gt0`$，无须奇偶检验。
- 该工具只计算数值，不返回整数拆法；命令行按漏点设置预算，不按具体环设置。

## 3. 换成自己的表或重跑验证

输入是 JSON 方阵，第 $`i`$ 行第 $`j`$ 列为从 $`i`$ 到 $`j`$ 的非负流量。至少四个点，主对角全零，每一点行和等于列和。输入整数或用引号括起来的精确分数、小数，不输入浮点近似。整数程序要求每项与预算都是整数。几何应用应先取得平衡边际表，不能直接把原始幂根系数放进来。

~~~sh
python -B verify.py
~~~

[总复核入口](verify.py)执行 14 组标准库脚本及命令行检查。详见[输出记录](verification.txt)。其中：

- [直接运输](verify_transport.py)、[全排列与精确线性规划](verify_common.py)对照[三次方算法](algorithm.md)；
- [稀疏例](examples.py)、[总流量锐界](verify_sharp.py)、[非均匀星](verify_star.py)、[两中心折线](verify_double_star.py)和[逆向构造](verify_inverse.py)检查边恒等式、得分和界；
- [整数反例](integer/verify_examples.py)、[全正情形](integer/verify_full.py)、[整数增广](integer/verify_augment.py)检查逐边交换；
- [极小洞](integer/verify_holes.py)、[奇偶标记](integer/verify_parity.py)、[快速支撑算法](verify_fast.py)、[整数预算](verify_integral.py)对照递归整拆、二元消元与快速判据。
