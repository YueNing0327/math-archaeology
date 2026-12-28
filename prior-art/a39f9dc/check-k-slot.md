# 肯普补查：调槽、换支与读序

[三线查新汇总](README.md) · [对应研究目录](../../kempe/README.md) · [核对版本](https://github.com/YueNing0327/math-archaeology/tree/a39f9dca497f1f1e9c501c6ca8ef594b488120ce/kempe)

据版本 a39f9dc，按 <code>git show --format= --name-only</code> 7fa634f 与 0af7230 列目。下列相对路径均从 kempe/ 起；同名 Python、HTML 随正文，非另项。仅比较文献，不审稿件证明。未见同题只指本次原文与关键词范围；已在 [K18–K26](../kempe.md#k18) 交代的主线不重判。

## 7fa634f

* **史料有据，正文未独核。** liguin.md、sources.md：[Liguine 1883，第117条](https://www.numdam.org/article/BSMA_1883_2_7_1_145_0.pdf#page=14) 确认俄文卷 XXII、149–156 页及题目；[1877 原卷](https://upload.wikimedia.org/wikipedia/commons/6/6d/Записки_Императорского_Новороссийского_университета_1877_Том_022.pdf#page=327) 本轮直接访问受限。不能借书目确认原图或自由末点解释。**另有一篇很近的俄文史料**：[同书目第132条，印页158](https://www.numdam.org/article/BSMA_1883_2_7_1_145_0.pdf#page=15)，Н. Жуковский，Описание прибора Кемпе для решения уравнений высших степеней，莫斯科技术学校理工学会会刊第1辑，列在1878年。检得题录，未核其是否处理共铰系数限制或纵槽。
* **局部算法未见同题。** slots.md §§2–4、slot-range.md §§2–3：把正乘子 1−2rx+r² 展成三带是余弦积化和差的短推；这既不涵盖只保根集且允许非连续设置时 n 格的最小依赖半径 ⌈(n−2)/2⌉，也不涵盖 n+1 格降到一、原值约束下全串最小最大行幅度。按 Kempe mechanical solution / coefficient linkage / slot 调节检索，不能把相邻混合或开槽本身算新。
* **同款诊断，非同一设计。** slot-fault.md §§1–3 对照[随机奇偶空间诊断，§§3.3–3.4，图1](https://people.isy.liu.se/rt/fredrik/reports/08JARAP.pdf#page=4)：单错时按残差夹角辨别失效方向、复错时方向叠加已有。无符号直线在半圆均分使最小夹角最大可短推；稿件具体选择机构比例和姿态使抄数、调槽两类方向交错，未见该实现。slot-clock.md 见下。
* **同构的阶数放大，不是同一换支定理。** toggle/README.md、toggle/contact.md §§1–5：[Tarnai–Lengyel 2011，§3 图2–3、§4 图4](https://msp.org/jomms/2011/6-1/jomms-v6-n1-p36-p.pdf#page=5) 已用串联共线三铰单元产生四、八阶伸长及 2^M−1 阶无穷小机构，非仅泛称“高阶奇异”。旧文量的是允许部分杆伸长时首次约束破坏；稿中所有杆保持定长，等速输入的两实际运动支分离，坐标与末四杆内平方距离分别 2^d、2^(d+1)，并用中间标记取不同阶。未见这些观测结论同题。
* **几何消元部分重合，极值未见同题。** toggle/plate.md §§2–5、toggle/five.md §§1–4：[Petitjean，式 (8)–(9)、定理3、引理1–2](https://arxiv.org/pdf/1008.5259) 以五点仿射相关权消去轴心，得到方向二次型及齐次三次式；与稿中三点和两点各等距、再比较两组平方半径差有实质同法。旧题要求差为零，非差的极小极大。[圆柱壳算法，§1](https://www.math.tau.ac.il/~michas/shellqq.pdf#page=2) 量 R−r，不是 R²−r²。未见单位球任意五点上界 2/3、唯一正四面体加球心、共面 1/2 及不达例整体；也未见高维单形加内点同名杆最优设计和两次平移的一次界。加权消平移本身即方差恒等式。

## 0af7230 机械读数

* **求积同款，触发机构另论。** slot-clock.md §§2–3、unequal.md、clock-trigger.md §§1–3、fixed-angle.md §§1–4：[van Diejen–Emsiz，§§6–8 式 (8.2a–c)、备注8.1](https://arxiv.org/pdf/1903.00868#page=13) 已给规定极点的 Chebyshev 有理高斯求积。横坐标通道共分母 D=∏(1+2r_j cosψ+r_j²)，乘积以 D² 为分母，分子至多 2N 次；旧式取 m=N，d=2N，各 r_j 重列两次，端点参数为零，即覆盖竖直触发的高斯规则。对保至 2N 次的 N+1 节点，节点多项式正交于 ≤N−1 次，故只能是相邻两正交多项式组合，见[线性组合与求积，§1、§3 定理3–4](https://arxiv.org/pdf/1307.5999)。换回 cos S=λ cos Θ、端点范围与固定朝向唯一性需再识别机械相位；不宜说整套求积分类独创。等角对照的相邻混合亦属旧逆问题；λ_j 恒定及首范数正是低阶矩短推，有限截断、连续实现与末格最优灵敏度不由无限序列结论自动给出。
* **无约束同款，受限可短推。** early-stop.md §§2–3：[Chebyshev–Blaschke products，§2 Problem II′、定理2.1，§4.1](https://www.sciencedirect.com/science/article/pii/S0377042714003859) 正是对称区间上固定次数 Blaschke 积最小最大模，未加第一格预算。两格将首零点反射成 p≥0，预算即 p≤(B−T)/(1−BT)；端点随第二零点单调相反，在 q=−p 平衡，界 L=(T²−p²)/(1−T²p²)。直到 L=p² 都能取到，之后用无约束最优值即可。未定位带首步预算的同题，但从旧题加端点平衡只差这一步，不是全新逼近法。已知清单固定目标时按因子升序也只是交换论证。
* **双谱反演同款，丢失编号不同。** one-missing.md §§1–5、read-order.md §§1–3：[Golinskii–Kudryavtsev，式 (1.9)、(2.3) 至定理2.2，PDF 页4、6–7](https://arxiv.org/pdf/0705.4353#page=6) 以不同边界相位的两套交错谱恢复多项式。这里 Φ=∏(w+r_j) 实，±i 谱互为共轭；两首一谱多项式取平均即 wΦ。若缺口编号已知，直接用常数项乘积补根。原文未给无正反标记、未知缺口下交替符号变化时的“取最后可插处”、缺口辨不清而全表仍线性稳定、再与位置刻度合并的顺序恢复；不可把经典根重数敏感性与事件补全混为一谈。
* **探针、投影未见同题；若干子步可短推。** chord-probe.md §§1–4、projection.md §§1–5、exchange.md §1。对比[Alexeev 等，§2 引理2.1、式 (2.1)–(2.4)](https://arxiv.org/pdf/1210.7752#page=3)，旧文以强度极化获取相对相位并沿图传播；此处直接量有方向的复弦 A−B，单位圆和正向小于 π 消掉二义性，不是同一测量。弦定相邻两端和漏测相邻可交换，使偶位覆盖数 ⌊N/2⌋ 可短推。单轴取相邻正弦差，未知清单 N−1 次补总和及单调支反演也直接；未见同一机构下多测一处最坏误差降一格数因子，或已知清单按清单选单角恢复 ⌊N/2⌋ 次并给小角余量。已知有限清单避开有限碰撞角是次数计数，不等于通用固定角。

## 相邻等待链的范围

skew-clock.md、skew-collision.md、double-skew.md、edge-clock.md：[非齐次交替更新，§2.4 命题2.4](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/nonhomogeneous-alternating-renewal-process-model-for-interval-censoring/315A4D6EB631049AC354FF33B372AE34) 量现阶段年龄及剩余时间，不是整个任务的前缀、后缀之差，更不是交替带号的边界汇总。按 alternating renewal / residual lifetime / phase order / skew / simplex endpoint 检索，未见斜钟八站全频碰撞、倒数双钟六站恢复、期限折点跳跃 a+b≥N−1 同题；该方向只作邻近排除，未核完整优先权。tilt.md §4 仅保指定两站独立的逆向唯一性未核。§23 已覆盖的灯、跨度、相位与换权主结论不重复。
