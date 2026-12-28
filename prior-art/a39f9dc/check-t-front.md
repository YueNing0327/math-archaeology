# 泰希米勒两次增量查新：Airy 及加权前沿

[三线查新汇总](README.md) · [对应研究目录](../../teichmuller/winding/README.md) · [核对版本](https://github.com/YueNing0327/math-archaeology/tree/a39f9dca497f1f1e9c501c6ca8ef594b488120ce/teichmuller/winding)

版本 a39f9dc 中 d790113、277574b 的提交文件表及对应版本正文。下列省去 teichmuller/winding/ 与 .md；非 Airy 的奇环优化另列专项。只比命题，不审证明。页码按链接 PDF 从 1 起。未见同题仅指本轮公开检索，不是首创证明。

## d790113

- **部分重合；具体奇环极限未见同题** — ring-order §2、ring-tilt、ring-rigid-front、ring-front-limit、ring-airy。已知 Hermite 极端零点按 Airy 排列，见 [Gorin–Kleptsyn，pp.9、11](https://arxiv.org/pdf/2009.02006#page=9) 及 [DLMF 18.16.17–18](https://dlmf.nist.gov/18.16#E17)；[Belloni–Robinett，pp.5–6](https://arxiv.org/pdf/1007.1623#page=5) 从已知零点导出倒数幂和。都不是从固定负偏置奇环的稳定镜像配对推出中心 γk、尺度 cλ k^(1/3) 和首两零点给出的原问题 liminf 下界。不要把这组位置说成所有冠军的极限。
- **未见同题** — ring-edge、ring-edge-rate。对任意有限点列逐固定编号检查 dᵢ(Fᵢ₊₁−Fᵢ)→0，推出首隙归一的 Airy 端点或双侧等距内部；另有有限加权残差线性界。[Huang–Zhang，定义 1.7、定理 1.15，pp.7–10](https://arxiv.org/pdf/2411.10586#page=7) 也用亚纯变换及极点，但要求 Airy 型控制及随机演化；[Gorin–Kleptsyn，假设 2.7、定理 2.17，pp.15–17](https://arxiv.org/pdf/2009.02006#page=15) 处理多项式求导阵列。均非无先验密度的静态相邻力差判据。
- **同款基准，扩展未见同题** — ring-edge-example、ring-edge-power。精确连续二次势解即 Hermite 零点，缩放后固定编号渐近同上 DLMF；勿单列创新。总能量差 ε≤1 导出全点最大偏差 O(N^(-2/3)√ε)、o(1) 门槛与格点转移，以及任意固定 p>1 的首隙归一 O(N^(-1/3))、四次势绝对定标未见同题。Freud 正交多项式零点与最小能量点不能仅按权函数等同。
- **部分重合，所述加权族未见同题** — ring-edge-counter、ring-edge-grid、ring-edge-family、ring-edge-phase、ring-edge-guide。[Bogomolny–Gerland–Schmit，pp.5–7](https://arxiv.org/pdf/nlin/0011036#page=5) 将对数作用截断到有限邻居，考察随机间距统计。此处保留全对数作用再对近邻加 η，研究确定性极小解。未见同一实线/格距 ≤ C/N 的 Airy 当且仅当 η_N→0、加倍时四点排除、唯一连续可辨刻度族或实线绝对刻度相移 −η/2。相移先固定权重取无限前沿，再取大编号。

## 277574b

- **未见同题** — ring-edge-motion、ring-edge-obstruction、ring-edge-crossing 及 family、guide 增补。有限维截断运动方程收敛、各点严格左移、规范整函数排除二阶有理系数齐次线性方程（含有限零点改动）、首点临界额外权重 (1.89,1.91)。上述随机极点演化不是权重演化，二阶排除不等于排除所有阶。
- **类似极限可短推，本文模型未见同题** — ring-edge-harmonic。[McKeague–Levin，p.1 (1.1)](https://arxiv.org/pdf/1412.1563#page=1) 的纯邻近递推有间距 1/(x₁+…+xⱼ)；首点发散时，固定 j 各 xⱼ/x₁→1，故首隙归一后间距→1/j。该短推不覆盖先成无限全对数前沿、再令 η→∞ 的极限，更不提供其绝对坐标。
- **连续核同款，连续质量可短推；离散临界列未见同题** — ring-edge-double §§1–2。[Luck，p.7 (3.13)–(3.15)](https://arxiv.org/pdf/cond-mat/0309341#page=7) 给出白噪声势的旋转 Airy 对数导数及虚部。取 X=−x/c^(2/3)，则稿中 F_c(x) 为 Luck 的 F(X) 取复共轭后乘 c^(1/3)，ρ_c 为其正虚部按 c^(1/3)/π 缩放。旧文对应的是**积分态密度**的表达式，不是同一个粒子计数问题。由 Ai−iBi 在 X 从正无穷到 0 的相位变化 π/6（[DLMF §9.2](https://dlmf.nist.gov/9.2)、[§9.7](https://dlmf.nist.gov/9.7)）即得 M_c(0)=c/6。若已有离散计数与该质量的主阶匹配，c→2 后斜率 3 随即得到；旧核本身不给匹配，更不给半格计数精度。
- **未见同题** — ring-edge-double 后半、ring-edge-euler、ring-edge-log、ring-edge-response。关键差别是控制离散端点及响应，得到稀疏端 (2/3)(−xᵢ)^(3/2)=log(η/π)+γ_E−H_(i−1)+O(1/log(η/i))，以及 U_n(η_n)=0 的 η_n=3n−1−1/(2Λ)+C*/Λ^(4/3)+O(Λ^−3)，Λ=log(3n/π)+γ_E。固定 η 相移与此双尺度不能互换；不应把斜率、首版对数项和完整响应算成三个独立模型。

**未核**：交互页、各 verify 脚本的独立软件新颖性，以及 obstruction 末节特殊三阶子类。检索线索包括 Airy zeros Stieltjes equilibrium force gaps、weighted Fekete Freud soft edge、nearest-neighbor additional log repulsion、short-range plasma、many interacting worlds、white noise integrated density Airy、phase shift critical weight。以上最近先例均按原文对象对照，未作穷尽性声明。
