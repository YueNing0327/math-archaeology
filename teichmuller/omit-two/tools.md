# 复算与工具：从一张流量表查到具体拆法

克隆仓库或解压完整仓库，进入 omit-two 目录。所有命令使用 Python 3.11 或更新版本的标准库。离线网页不依赖 Python。若只想动手试试，先开[六点预算](fixed-demo.html)或[分母交换](exchange.html)。

输入为 JSON 方阵，第 $`i`$ 行第 $`j`$ 列是有向边 $`i\to j`$ 的流量，至少五个点，主对角全零，每个点行和等于列和。允许零边。用整数或带引号的分数、十进制字符串，避免浮点误差。预算表也为方阵，对称、非负、对角为零，点对只计算一次。用户输入输出的点编号从 1 开始，输出的环由末点自动连回首点。构造证明中使用的模 $`m`$ 编号则从 0 开始。

## 1. 从六点例子开始

~~~sh
python -B single.py --table face-six.json --all
python -B solver.py --table face-six.json --budget face-six-budget.json --stats
python -B solver.py --verify face-six-proof.json
python -B diagnose.py face-six-proof.json
~~~

第一条的结果是所有 15 个点对的单独最小值都为零。第二条却发现合计还差 $`1/2`$。第三条独立核对保存的证书，不再运行线性规划。第四条给出造成这笔缺口的预算，以及一种最省的补法：

| 漏掉的点对 | 预算系数 | 初始上限 | 一种最省补法 |
|---|---:|---:|---:|
| 2、6 | 1/2 | 0 | 0 |
| 4、6 | 1/2 | 0 | 0 |
| 5、6 | 1 | 0 | 1/2 |

系数乘上限再求和，必须至少为 $`1/2`$。这张表中该不等式同时充分。一般输入得到的是当前超支的一份精确下界和一份等价的最少补款方案，**不是**说以后随便改预算只查这条不等式就行，也不保证找到项数最少的证书。

[输入表](face-six.json) · [预算表](face-six-budget.json) · [解与对偶证明](face-six-proof.json) · [固定法向定理](fixed-face.md)

## 2. 各工具的适用范围

### 每一对单独优化

~~~sh
python -B single.py --table eight.json --pair 7 8
python -B single.py --table eight.json --all
~~~

[单对计算器](single.py)用三次方次算术操作求全部单独最低值，不需要枚举重数、全环或求解线性规划。[八点例](eight.json)得 $`U_{78}=2/3`$。对整数流还给出只许整份的最低价 1、达到分数价所需的最小合并张数 3。正值时另给逼出的环朝向和二元字或切口。[计算原理](single.md)。

### 所有预算一起优化

[共同分解器](solver.py)不传预算则默认全零，求最低总价；给出预算时求最小合计超支 $`D`$。若只限制某些点对，其余上限给成全表的流量总和即可。不传表时使用[内置六点例](six-default.json)，另有[已保存的精确解](six-default-proof.json)。

- 输出中的 cycles 是实际拆法，X 是逐对费用；y 与 c 是边价和预算价。每条简单环的价格都不超过对应收费，且原始可行解的超支与对偶下界相等，合起来证明已达最优。
- --stats 把迭代统计写到标准错误流，不混入 JSON。--verify 读已保存的完整 JSON，重算逐边流量、逐对收费、下界和[最强违规环](edge_pricing.py)。
- [诊断器](diagnose.py)读相同的证书。minimum_extra 是至少还要补多少，terms 给出要重点看的上限与系数，necessary_weighted_sum 是它们的加权和必须达到的数，one_repair 给出一种补法。--full 会另附经过压缩且重新核过的完整证书。其数学依据是[小范围合查定理](upper.md)。
- 这两个工具只针对实数份额的共同优化。分解器采用精确分数列生成，复用了上轮的 [common.py](../simultaneous/common.py) 与 [flow5.py](../recursive-transfer/flow5.py)。列生成会有限终止，但没有保证总轮数为多项式。大表若只想找必需项，优先用 single.py。

### 单独检验三对三的取整差异

~~~sh
python -B bipartite.py --table mod-three.json
python -B bipartite.py --table mod-three.json --integer
python -B solver.py --verify mod-three-proof.json
~~~

[三对三专用分解器](bipartite.py)只接受 6 点且边只跨越奇、偶两组的表。第一条能给出总价零的分数分解，第二条给出整份最低价 1，并实际构造各条环。第三条重验通用分解器的结果。[14 条边的表](mod-three.json) · [通用证书](mod-three-proof.json) · [模三理由](zero.md) · [七项公式](bipartite.md)。

### 造一张最低总价恰为指定分数的整数表

~~~sh
python -B all_rationals.py 5 13
python -B all_rationals.py 5 13 --proof
python -B verify_extension.py 10 5 13
~~~

前两条用[一次改道构造](all_rationals.py)生成 32 点族，最低价 $`13/5`$，整份最低价 3。--proof 返回输入表、两种拆法、对偶价格分子和分母；--table 只输出表；--sparse 不加严格正底流；--price-check 用独立的分离器核对全部环价，适合较小规模。

第三条用[紧凑版](verify_extension.py)输出 12 点的严格正整数表。同样的最低价与整数价，点数却更少。三个参数依次为 $`m,k,N`$，要求 $`m\ge 2k\ge4,\ N\ge1`$；输出点数为 $`m+2`$。[两种构造的证明](all-rationals.md)。

## 3. 全部复核

~~~sh
python -B verify.py
~~~

[总入口](verify.py)核查样例与命令行，再重跑 14 组脚本。[本次实际输出](verification.txt)列明了各组的边界，部分样例相互重叠，不应合加为独立样本总数。

- **结构**：[必需环](verify_forced.py)、[最低总价名单](verify_active.py)、[合查上界](verify_upper.py)、[双侧锐例](verify_conflicts.py)、[单侧下界](verify_one_sided.py)。
- **分母及整数**：[单个漏对](verify_single.py)、[任意有理数](all_rationals.py)、[紧凑正表](verify_extension.py)、[三对三模三](verify_zero.py)、[双外点消元](verify_denominators.py)。
- **求解器**：[闭走的局部条件](verify_walks.py)、[分离器](verify_pricing.py)、[与全环规划比较](verify_solver.py)、[预算诊断与补款复算](verify_diagnose.py)。

程序检查的是所列有限情形；任意点数、任意实权的结论看对应手稿。
