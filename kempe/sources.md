# 沿脚注退回去：Kempe 是怎么找到这些杆的？

[研究入口](README.md) · [最少回态数](return-law.md) · [行程图](cognates/README.md)

这次最有用的史料不是一句“任何曲线都能画”，而是两条往回指的线索和一段自述。老刊各卷年份与文末署期不总一致，列出能在图上直接核对的日期。

## 1872 → 1874 → 1876：先有求根问题，后有连杆

**一、当时还留白的那一节。** [《On the Solution of Equations by Mechanical Means》，《Messenger of Mathematics》新系列 II，pp. 51–52](https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN599484047_0002/LOG_0024.pdf#page=2)（文末 London，1872-05-01，合订卷标 1873），另见[卷末图版 I，图 3](https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN599484047_0002/LOG_0060.pdf#page=2)。

Kempe 先用实根范围选一个尺度 $c$，代入 $x=c\cos\theta$，把一元方程改为有限余弦和。把常数项放在起点，后续各向量转到 $\theta,2\theta,\ldots$，末点横坐标就是待检验的数。第 52 页还特意说负系数要把向量反过来。再读图 3：相邻杆之间反复标同一个角。文章说明了这些角应当怎样联动，**没有在这两页给出完整的纯杆等角器**。

这有一个容易误读的地方：零点不必穿越纵轴。例如 $x^2=0$ 只让末点横坐标碰到零又回去。若在模拟器里只用符号改变判根，就会漏掉重根。这是对读出方式的提醒，不是指控原文用了符号改变法。

**二、发明方向与讲解方向相反。** [《On Some New Linkages》，新系列 IV，pp. 121–124](https://gdz.sub.uni-goettingen.de/download/pdf/PPN599484047_0004/LOG_0039.pdf#page=2)（文末 Royal Institution，1874 年 10 月，卷标 1875）；[图版 I 下部，图 27–33](https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN599484047_0004/LOG_0042.pdf#page=2)。

1. pp. 121–122 第 1 节从直线运动开讲，区分沿直线运动与一段有限的往返运动。把扁椭圆压到极限，得到后一种。
2. 第 4 节跨 pp. 122–123，图 31 把相同的六根杆换一种接法，几组长度为 $a,b,b^2/a$。固定不同的杆，就得到反向等速转动的关系。
3. p. 123 第 8 节在图 33 接续相似四边形，下一层出现 $b^3/a^2$，从而把等角关系串起来。p. 124 第 9 节反过来读就是分角。
4. **最后的第 10 节才交代动机**：把图 31 用回 1872 年 8 月那篇机械求根法；他正是在寻找这个结果时遇见这些机构。文章从直线讲到求根，发现的线索却从求根通往连杆。不能据此把他的全部连杆研究归成一个动机。

**三、把一个角变成两个角。** [《On a General Method of describing Plane Curves of the nth degree by Linkwork》，PLMS 7，pp. 213–216，四页原图](https://dynref.engr.illinois.edu/aml_PLMS-1875-Kempe-213-6.pdf#page=1)；[期刊元数据](https://academic.oup.com/plms/article-abstract/s1-7/1/213/1570315)。

- p. 213 图 1 的脚注明确点到上篇第 4、8 节。p. 214 图 2 倍角，图 3 两对角共用一条中线，图 4 复制一个向量到别处。图 3 的中线画的是有端点的辅助杆，不能不加说明就当作无向直线。
- pp. 214–215 图 5 把待画点写成两根定长向量之和；图 6 是另一串向量，末点横坐标给出方程值减常数。**要画的点和检验方程的点是两个点。** 现代重写要用带符号的横坐标，允许某个频率为 0；否则连一次项都写不全。
- pp. 215–216 他自己指出通法太繁，并把寻找特定曲线的更简单机构留给后来者。这次没有把“更简单”直接认作杆数少，而是问另一个成本：一圈之后还要记住哪根杆反了向？这是我们的提问，不是 Kempe 已写下的问题。

**为什么有 1875、1876 两种引法？** 期刊平台按卷列 1875 年 11 月；扫描 p. 213 同页的会议记录是 1876 年 6 月 8 日，论文题下却印 6 月 9 日。又循 [V. Liguine 1883 年书目第 83 条](https://www.numdam.org/article/BSMA_1883_2_7_1_145_0.pdf) 找到《Messenger》VI 的[会议记录 p. 143](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN599484047_0006:00000149/full/790,/0/default.jpg) 与[续页 p. 144](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN599484047_0006:00000150/full/790,/0/default.jpg)：将报告列在 6 月 8 日星期四，重述四个组件及简化愿望。两份纪要记录的是同一场活动，不是两次演讲。这里用“1876 年报告”，不借目录年份裁断具体印发日。

## 两个不同的缺口，不能混成一个

1. **杆能走错路。** 四杆摊平时，平行形和交叉形会合。只用四条边长约束，下一步可以换支，连输出公式都可能不再对。[Kapovich–Millson，2002，导言、§14 特别是注 14.2](https://www.math.ucdavis.edu/~kapovich/EPR/KM_2002.pdf#page=4) 把退化、覆盖与解析平凡性分开。[Power，§4.2，预印本 pp. 13–15](https://arxiv.org/pdf/1511.09002#page=13) 给出另一种修补思路：把原点移远，使给定圆盘对应的角落在受控的窄区间内，再加平行形支撑。这不是让每个输入都能整圈自由转。
2. **杆始终走对，却没回来。** [Abbott，2008，§1.7，pp. 17–18](https://web.mit.edu/tabbott/www/papers/mthesis.pdf#page=17) 已明确说到加角器的非平凡覆盖；[命题 3.7，p. 38](https://web.mit.edu/tabbott/www/papers/mthesis.pdf#page=38) 直接写出二选一的角平分杆。[p. 52](https://web.mit.edu/tabbott/www/papers/mthesis.pdf#page=52) 还用半整数频率求其坐标。这些都不是本次发现。此次改变的是量词：给一批频率和一批闭路，允许重新接线甚至加反馈，**全体方案中最少有几种可达回态**？[证明](return-law.md)与[带撑实现](bars.md)分开写。

## 同期的两条旁路

**从不完美直线到带公差的不等式。** [Kempe，《How to Draw a Straight Line》，1877，图 4](https://www.gutenberg.org/files/25155/25155-pdf.pdf#page=18) 的四杆只画近似直线。把它和同书图 7 的反演、[车比雪夫关于有限区间近似的讨论](https://history-of-approximation-theory.com/fpapers/cheb11.pdf#page=3) 并读，得到一个不同的设计问题：不追求左右最均匀，要求只在水平线一侧。反演出现在**可接受误差的两个边界**，不在实体四杆里。[推导与反例](straight/README.md)。

**从四件机构到误判试验。** [Kempe，《On Conjugate Four-piece Linkages》，首面 p. 133](https://archive.org/download/london-mathematical-society-proceedings_1877-1878_9/page/n138.jpg) 与 [p. 142 图 9](https://archive.org/download/london-mathematical-society-proceedings_1877-1878_9/page/n147.jpg)（1878 年 5 月 9 日，平台[卷目](https://academic.oup.com/plms/issue/s1-9/1)列 1877 年 11 月）。[Darboux，1879，pp. 151–157](https://www.numdam.org/article/BSMA_1879_2_3_1_151_1.pdf#page=2) 沿用拆成两部分的对称性，再研究接点约束。这里没有重做他对原问题的分类。我们保留共同轴上的消元，允许任意多条折臂，得到[行程图](cognates/README.md)和[低次数测量的最少装法](cognates/design.md)。

**从目录找回的异议。** [Liguine 1883 年目录第 117 条](https://www.numdam.org/article/BSMA_1883_2_7_1_145_0.pdf#page=14) 所列俄文短文现已核到[敖德萨原卷，1877，学术部印页 149–156](https://upload.wikimedia.org/wikipedia/commons/6/6d/Записки_Императорского_Новороссийского_университета_1877_Том_022.pdf#page=327)。他指出特定共铰接法会把余弦系数绑成等比数列，改在同一根杆上另取铰，并建议开槽调节。原扫描未见图 2、3，文字、末点约定和我们的坐标复原分开写在[八页札记](liguin.md)。由此另问：[只要求判根，能否让设置只看相邻系数？](slots.md)

## 查新边界

查了加角器的非平凡覆盖、一般构形空间、反射闭包、超图着色、二元矩检验、共焦等距、二杆并臂和试验设计的邻近结果，出处放在各项证明旁。不是穷尽全部语种和专利的优先权调查。“这里推导”表示从所列假设给出可复核的独立论证，不表示已有排他性首创证据。装配模拟与数学证明也都不能替代实体机器的验证。
