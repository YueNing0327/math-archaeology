# 泰希米勒／欧拉刻度与多重 ζ：增量查新

[三线查新汇总](README.md) · [对应研究目录](../../teichmuller/winding/README.md) · [核对版本](https://github.com/YueNing0327/math-archaeology/tree/a39f9dca497f1f1e9c501c6ca8ef594b488120ce/teichmuller/winding)

范围：快照 a39f9dc，按 <code>git show --format= --name-only</code> 1d0a624 cddfa88 核对 teichmuller/winding/；下列省略 .md。README、ring-edge-guide 汇总，原有 ring-edge-euler、ring-edge-response 只增后续链接；同名 generate / verify Python 随命题分组。只比对公开原文，不审证、不复跑。未见同题限于本次英文题名、公式、摘要、全文和引文检索，非首创证明。

**较值得单列的候选**：固定 Airy 输入的四列逐项越过任意固定深度、纪录线性增长；同四列把所有阶同时投影仍只有多项式数量的生成方向；脱离 Airy 的两个明确深度族。另有一项可独立比较的数据：全空间降深度至权 37，先例能覆盖部分权重，不能把整段或深度三分之一猜想本身称为新。五坐标、锯齿及线性纪录都是 ζ 深度问题，不是几何曲线斜率。

## 先把数域分开

* **同款（基础输入）**：[Brown，Mixed Tate motives over ℤ，定理 1.1、§§2–3](https://arxiv.org/pdf/1102.1312#page=1) 的 2、3 词基是动机版；[分解稿 §§3–4](https://arxiv.org/pdf/1102.1310#page=8) 有切割与奇字母洗牌。[深度稿 §§3、4.4、6.4](https://arxiv.org/pdf/1301.3053#page=8) 有深度滤过和奇偶消失。动机不是任意形式双洗牌商。由深切割检测到非零导子、消去浅值、进而消去其分式域及代数扩张是**可短推**；算出指定和式不抵消是另一个问题。正向多项式表示可直接取周期。
* **同款（外部新增输入，已核声明）**：确有 [OpenAI 挑战定义 HoffmanBasisOver](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HoffmanBasis.lean) 和[同提交解文件第 19–26 行](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L19-L26)，[Sutherland 独立核验表](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis) 对 0a7d702ba75d 的 HoffmanBasis 记为通过。线性无关索引是全 List Bool，含空词、跨权、代数数域上；与 Brown 基合用，周期在该扩标空间单射为**可短推**。所以实际值的负向结论有可指认的外部依据，不应误写成 Brown 已证或只能假定一般周期猜想。本次未回放；上游没有核验本仓生成器或推导。下文 Δ 是在代数数加深度 ≤h、权重不限的全部收敛 MZV 所生成域 K_h 上成为代数元的最小 h；不把欧拉常数或外乘 Airy 常数放进域。

## 1d0a624

1. **ring-edge-uniform、zeta、generator、high、powers：刻度定义可短推，整列及两列展开未见同题。** exp(H_{i−1}−γ)=exp ψ(i) 贴近 i−1/2 见 [DLMF 5.11.2](https://dlmf.nist.gov/5.11.E2)。[Allez–Dumaz §4](https://arxiv.org/pdf/1312.1283) 是随机 Airy 高温分布；[Wakhare–Vignat §5，尤其 pp.20–21](https://arxiv.org/pdf/1702.05534#page=20) 是对 Airy 零点本身取倒幂求和。两者均非给全对数排斥的相邻对另加权、先取无限前沿、再增权的确定性刻度。未见同一全编号绝对误差等价 1/(6 log η) 和 Φ 修正、首点 (π²−10)/24 与 −ζ(3)/24、固定任意阶有限 MZV 递推与权重奇偶约束、过零权重至 13/3 阶和任意阶仅 t^(1+k)、t^(4/3+k) 两支且 k=1 消项。不是级数收敛或有限行联合极限。
2. **ring-edge-shuffle、motivic、jets、propagation：基础部分重合，四列分类未见同题。** [Brown 分解稿 p.4、§4](https://arxiv.org/pdf/1102.1310#page=4) 已点名权 8 首障碍（升序 ζ(3,5) 即此处降序 ζ(5,3)）；[非单 ζ 费曼展开 pp.11–14](https://arxiv.org/pdf/hep-th/9607174#page=11) 也早有类似现象。不同在特定有理倍数（如 C₇ 的 −15921/512）、权 3/8/11 的 Taylor 多项式符号和隐式换元后全阶传播：C、s 在 7 及 ≥9，a、b 在 8 及 ≥10 超越于 K₁，其余所列阶可化为普通值多项式；不等于每阶增加新独立元。
3. **ring-edge-span：部分重合。** [Brown 基与洗牌](https://arxiv.org/pdf/1102.1312#page=7)、[Naef–Willwacher 表 1，p.3](https://arxiv.org/pdf/2508.08081#page=3) 已给低权维数背景，至 12 除普通值外的 1+1+1+2 个方向可短推；具体 a₈、a₁₀、a₁₁、a₁₂、b₁₂ 满秩、生成与独立性未见同题。
4. **ring-edge-quadratic：未见同题。** 仅形式首点递推。二次全消去；X₁>0、其余非负时第七阶检测等价于 X₃…X₇ 中有非零项；非负系数多项式在正有理点归一化后给次数 ≤2 的判别，不能推广至任意符号或临界两支。

## cddfa88

1. **ring-depth、ring-depth-cubic、matrix、specialize、prime、growth、ring-slope-growth：核心未见同题。** [Puhlfürst–Stieberger pp.30–35](https://arxiv.org/pdf/1507.01582#page=30) 已有超几何函数、结合子与 MZV 展开；词积改写成 ₃F₂ 的步骤可短推。[Nagloo §2 命题 2.3](https://arxiv.org/pdf/1708.02962#page=3) 已有无代数解的 Riccati 方程两不同解代数独立，属于**同款引理**。区别在无穷小三次变分和两个三行矩阵读数、固定形式 Airy 输入的加权齐次专门化、2m+5 素数检测及阶乘卷积控制。前者只给无穷多次非零；后者指每个固定 d、四列各自**所有充分高阶**超越于 K_d，并有独立无穷子列；加强为逐项 liminf Δ(A_n) log log n / log n ≥1/4。非一般 MZV 存在任意深度、非只凭 ₃F₂ 书写深度。形式级数单射也不是固定参数数值超越。
2. **ring-edge-capacity：投影压缩未见同题，维数推论可短推。** [Brown 定理 1.1](https://arxiv.org/pdf/1102.1312#page=1) 给指数总维数；给定每权多项式个生成元，用带色分拆估计得次指数维数。关键不同是把任意高阶夹带的低权同时投影，Airy 三参数与共用响应把原始方向压至 O(w³)。加单 ζ 后偶权 2–42 合计至少缺 759、每权 ≥47 均不足、47 缺 ≥1555，送至三重仍缺 ≥520；加任意固定深度后可达比例趋零。仅排除**多项式生成**，非分式或代数生成上限；42、47 非首缺口。
3. **ring-edge-depth-finite、ring-slope、ring-slope-more、teeth：算法及指定读数未见同题。** [Brown 深度稿 §3、§8 的权 12 元](https://arxiv.org/pdf/1301.3053#page=25) 与正则化双洗牌是旧工具，more §5 的交错乘积消失有既有理论路径。区别是两个状态、三个累计量压缩四列实际词和，三起点 8/10/12，逐字至八重后延伸。Y_w=(C_{w−1},s_{w−1},a_w,b_w)，h(3d,3d+1,3d+2) 分别 d,d−1,d；w=8、10–37 才称各项恰等，38–96 只下界，9 例外，88 权各选一项在 K₁ 上独立。首达 d=4…12、8→7→8→9 回落属有限结论。
4. **ring-slope-upper：部分重合，须分段。** [Data Mine p.1](https://arxiv.org/pdf/0907.2557#page=1) 全约化至 22，模算更高并非完整覆盖。[Naef–Willwacher 定理 5、推论 6–7、表 1，pp.2–3](https://arxiv.org/pdf/2508.08081#page=2) 的线性化 Lie 代数全深度至 29，结合包含、维数与奇偶性可短推这段降深度；30 起表有问号，不能据此认定已覆盖 37。[Brown §§8.3–8.5](https://arxiv.org/pdf/1504.04737#page=27) 的深度四构造与 BK 生成猜想给同一预期。未见不假定该猜想、逐权满秩直至 37 的同范围证书；这只讲**动机不可分解商及据此所得多项式上界**，非完整线性化 KV 猜想。任意权的半权界及去掉全 2、单 3 的改进可由 [Brown 定理 4.3](https://arxiv.org/pdf/1102.1312#page=12) 短推。
5. **ring-slope-commutator、integral、second、record、deficit：固定列纪录未见同题。** 权 12 交换子来源同上；反复切 3 对三次变分、原函数消去与第二支分母控制、模 7 一次退化及余数次数损失用于**固定输入**，从 N/9 推至 N≥35 各列纪录 ≥⌊9N/77⌋，上界 ⌊(N+1)/2⌋ 可短推。不要求同阶，也不是逐项线性或无限锯齿。
6. **ring-slope-family：独立候选，未见同题。** [Brown 奇权首项](https://arxiv.org/pdf/1504.04737#page=12) 提供删坐标工具；[Charlton p.1](https://arxiv.org/pdf/2606.09544#page=1) 的固定尾串是总和生成式，不是单值最小深度。此处 d≥4、a+b=d+1 的每个 ζ(2a,2b,1^{d−2}) 恰需 d 重；另 d≥2 固定，ζ(2a,2,1^{d−2}) 从 a≥d+1 起在 K_{d−1} 上代数独立，d≥4 含 a=d。不是同权全族独立，也不能替代四列的非抵消。

未核：其他未索引仓库、未公开稿及全量后续引文；本文不判断证书和推导正确性。
