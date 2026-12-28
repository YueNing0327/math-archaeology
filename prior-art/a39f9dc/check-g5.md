# 加托第五轮｜a39f9dc 文献对照

[三线查新汇总](README.md) · [对应研究目录](../../gateaux/README.md) · [核对版本](https://github.com/YueNing0327/math-archaeology/tree/a39f9dca497f1f1e9c501c6ca8ef594b488120ce/gateaux)

只对照指定六篇，不是复算或优先权证明。**已有同款部件：距离对偶、测度单射的一般判据、保矩兼顾一项单侧得分的消点。较值得单列的是最坏漏差等式的反向实现，以及本核任意节点下的匹配指数尺度。**

- [唯一见证](../../gateaux/unique-witness.md) §1。[Luenberger §5.8 定理 1](https://sites.science.oregonstate.edu/~show/old/142_Luenberger.pdf#page=156) 对凸集给最小范数对偶；代入 A 的预算球像，连续函数空间对偶取实测度，支持函数就是 R‖Vμ‖。等号迫使测度按残差符号落在极值集上，**不等于**整个极值集都是必选点。[Sriperumbudur 等命题 2](https://jmlr.org/papers/volume12/sriperumbudur11a/sriperumbudur11a.pdf#page=13) 给有限符号测度嵌入单射与普适性的等价，不可只凭有限 Gram 严格正定。核特定工作是验证单射；此后两最优测度取平均、Hilbert 三角等号给同向，再用单射和单位总变差即唯一。有限限制的对偶就是限支撑，配合取到性便得精确点集判据；近优弱星收敛也由紧性与唯一性短推。
- [压缩](../../gateaux/compress.md) §2、[有限反证](../../gateaux/finite-witness.md) §2。[Hayakawa、Oberhauser、Lyons 算法 1 及其说明](https://papers.neurips.cc/paper_files/paper/2022/file/2dae7d1ccf1edf76f8ce7c282bdf4730-Paper-Conference.pdf#page=4) 已有保质量、保 n−1 项测试量并使额外指标不增的消点操作。这里用负的带符号得分作指标，符号放进特征列；与其核求积误差不同，比较新旧范数和共同投影即只损失 Rδ。129→9 的有理权重是实例，不是新的一般消元原理。
- [最坏漏差](../../gateaux/worst-gap.md) §§1–4。C_m 是单纯形上把 m 稀疏点的 ‖Uz‖ 取下凸包（各组除以质量即得）。[Wegmann 公式，见 Fradelizi 等定理 2.15 及紧前定义](https://arxiv.org/pdf/1704.05486#page=16) 针对紧集，统一的是取上确界后的可参与分解点距离、平均偏差、均方根偏差与内半径，普通距离一般只给下界。**不是这里的等式**：此处分解保标签重心 p，代价是 E‖UZ‖−‖Up‖，不是 E‖UZ−Up‖。例如固定两标签取 U=(1,2)、m=1、均分，前者 0，后者 1/2；这是逐配置区别，不是比较全局上确界。若 U 单射且 Up=0，取 A 为稀疏单纯形的像，才直接对应此点的平均偏差。未见原定理给出本稿 §2.2 由分组对偶价格造连续目标、**任意换点**仍守住漏差的反向实现，也未见 §4 式 (3) 同款双边宽度界。
- [尖锐见证](../../gateaux/sharp-witness.md) §§1–3 与[有限反证](../../gateaux/finite-witness.md) §4。[Hilbert 空间求积下界文献](https://arxiv.org/pdf/2004.00274#page=21) 有矩阵秩技术，但不是本稿的对数频率矩阵及拟合结论。单看任意有限支持或无限支持恰为必需，可用相应概率测度 μ，取 h=τ+A(RVμ/‖Vμ‖)、τ>0，由唯一见证短推。更强之处是将秩缺口经 Mellin 估计转为统一投影距离，既覆盖 τ=0 时任意 m 点可插值、m+1 点失败，又给 τ>0 的**同一光滑目标**对所有 m 的下界；配合输出频率截断上界，漏差为 exp[−Θ(√(m log m))]。未查到这一组合的同款；不是上下界首常数相等，也不是无限预算原题。
