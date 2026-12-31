# 替换障碍：整数误差、临界分类与精确失效率

对应[《藏住一次多方冲突，至少要多少个标号？》](../Cube.md)。本目录独立于前几辑的证明，入口 `CubeOrder.lean` 汇集主定理，`BiasLaw.lean` 给出编码不变量。

**固定标号律的判据。** 如果有 $`2^k`$ 个正质量标号且 $`k\ge2`$，就有

```math
q(p)=k \quad\Longleftrightarrow\quad
\exists\, f:I\simeq\{0,1\}^k,\ \exists\,(p_j)_{j=1}^k,\ \forall i,\quad p_i=\prod_j p_j(f(i)_j)
```

其中每个 $`p_j`$ 都是正的二值概率律。左侧允许原、新两套有限抽样字母任意不同。主入口有三个：

- [最大阶恰为 k](CubeOrder.lean#L33) 与 [指定轴集存在障碍的充要条件](Attainment.lean#L84)。[一般上界](CubeOrder.lean#L29)按照无障碍时取 1 的约定；$`q`$ 是对所有可行阶数取上确界，不以待证的上界预先截断。
- [临界障碍的完整分解](Classification.lean#L73)：旧集合只读一位，新集合只取四种类型；给出实际出现的质量、开关与失效率。[任意合规开关的反向实现](AnyGate.lean#L86) 不限于环形线性开关。
- [精确最大失效率](OptimalFailure.lean#L19)：在存在障碍的临界规模，固定 $`p`$，所有有限替换方案中可达到的最大值恰为 $`2^k\min_i p_i`$，是最大值，不只是上确界。

## 抽样口径

每个轴独立抽一个字母，每个字母指定一个标号子集；不同字母可指定同一集合。[原始输入](RawObstruction.lean#L14)允许字母权重为零。[删去零权字母保留任意期望](SupportAtoms.lean#L64)，[正概率事件恰有正质量见证](SupportAtoms.lean#L83)。[出现率匹配](RawObstruction.lean#L53)、[混合角单交](RawObstruction.lean#L62)、[全新失败](RawObstruction.lean#L66)在删零前后双向等价；[直接输入原始数据](RawObstruction.lean#L72)即可得门槛和等号必要性。

这里的 $`I`$ 为保留的标号集，$`J`$ 为轴集，$`n=|I|,k=|J|`$。$`p_i`$ 是旧律下每轴出现率的乘积，不是集合字母本身的概率。$`p`$ 作为参数在选择替换方案前给定；$`n`$ 个正质量标号的应用应先选取正质量的输出支持。纯不等式不要求每个标号都有正质量。[完整相容](Selectors.lean#L19)指每轴任选一个支撑中的新集合或旧集合，只要至少有一个来自旧律，就恰交一点。[退回一轴相容](Replacement.lean#L49)仅查一轴旧、其他全新的组合。

## 从误差到乘积律

1. **(1)–(2)**　[整数误差对偶](IntegerDual.lean#L78)允许不同轴取不同的有限空间，整数值函数非零，逐轴均值为零。低阶和的每一项都显式给出所缺的轴，[交换独立副本](AxisLaw.lean#L119)推出正交性；[逐轴减中点](Midpoint.lean#L90)不需要各因子均值为中点。[区间版](IntegerDual.lean#L59)把系数费用换成绝对值乘各轴区间宽度之积。
2. **(3)–(4)**　[单轴条件均值转移](Replacement.lean#L92)由出现率相等推出；[计数下界](Replacement.lean#L113)与[仅收取每轴都变化的标号](Equality.lean#L23)只需退回一轴相容。$`n=2^k`$ 时[每一点同时取等](Equality.lean#L68)，误差限于 $`0,\pm1`$。[互补翻转](Flip.lean#L68)和[字的纤维大小](Words.lean#L85)给出偶字两点、奇字零点。
3. **双交分账**　[逐标号恒等式](Incidence.lean#L93)直接给出 $`\Pr(F\ne0)=2^k\Pr(i\in\cap_j S_j,\ F=1)`$。已知双交时，[每个标号入选率为 2/n](Incidence.lean#L102)，即使 $`p`$ 很偏。这一步和[失效率上界](Incidence.lean#L109)都无须完整混合角相容或预先知道乘积结构。
4. **(5)**　两个旧集合只要在某个两点纤维中选中同一标号，就会[沿相邻纤维传递一致性](Rigidity.lean#L20)，从而[处处相同或完全互补](Rigidity.lean#L56)。[旧位读出](BinaryMarginal.lean#L40)给出双射，[输出律分解](BinaryMarginal.lean#L90)由旧字母的独立性得到。
5. **(6)–(7)**　[四种新集合](FourTypes.lean#L113)由选择子论证得到，[质量分解](Biases.lean#L103)来自两套出现率相等。读出码为 $`f(i)`$，特殊字为 $`v(i)`$，文稿的 $`D`$ 对应 $`v\circ f^{-1}`$。[开关条件](Switch.lean#L17)包括互补配对、各校验字的纤维大小和所有真子集的双射；[必要性](Switch.lean#L50)直接从实际的混合选择推出。[任意临界方案的精确失败率](Classification.lean#L51)为 $`\prod_j 2\theta_j`$。
6. **(8)**　[容许出现率失配的误差界](NoisyBound.lean#L49)采用原稿的算术平均与完整系数 $`B_{n,k}`$，只在 $`n<2^k`$ 时给出有效的上界。[每轴的误差费用](NoisyTransfer.lean#L50)为退回该轴后的绝对误差均值加出现率向量差的绝对值和。[首步保留常数项的节约](NoisyPath.lean#L72)后，[可复用的平均望远镜引理](AveragePath.lean#L17)直接对最后一轴求和归纳，不需枚举排列。

### 充分性的参数与允许的互换

[每轴参数](Construction.lean#L14)满足 $`0<\theta_j\le\min_b p_j(b)`$。原字母是一个二值读数；新字母为“类型位、读数位”，两位合在一个字母中抽样，并不要求类型与读数彼此独立。[每个直接分支](Construction.lean#L26)的质量从 $`p_j(b)`$ 减到 $`p_j(b)-\theta_j`$，对应的特殊分支取得 $`\theta_j`$。直接分支允许降到零。分类按集合合并同型字母的质量，不限制同一集合如何拆成重复字母。

[环形异或](Cyclic.lean#L43)以轴集到有限序号的任一双射确定循环顺序。留一个直接位即可沿环回推，全为异或位时[整体反转位串保持读数](Cyclic.lean#L60)。[取每轴最大允许参数](Attainment.lean#L57)得到最优值。二值位可以互换 0 与 1，轴次序也可重排；具体编码未必唯一，但[各位较小概率的多重集唯一](BiasLaw.lean#L82)，包括公平位的数目。

该唯一性只用整数阶矩。令 $`\rho_j`$ 为该位较小概率除以较大概率，$`M_s=\prod_j(1+\rho_j^s)`$。[矩分解](BiasLaw.lean#L69)把 $`M_s`$ 表为各标号概率除以最大概率后的 $`s`$ 次幂和。仍有未约去的因子时，$`\rho_{\max}^s\le M_s-1\le (2^k-1)\rho_{\max}^s`$。所以两种分解的[最大剩余比值相同](Odds.lean#L27)，[逐项消去](Odds.lean#L53)就能得到所有重数，不必另分公平位或求实幂极限。

未核证文献中的其他等价描述、后续非线性开关专题或多轴修复的渐近结论。

## 独立重放

使用 Lean 4.36.0 和 [Mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，无需本卷其他 Lean 源。将环境变量 `LEAN_PROJECT_ROOT` 指向已构建该版本 Mathlib 的项目根目录，在此目录用 PowerShell 执行。命令单独创建空的输出目录，只读取 Mathlib 与其依赖既有的编译缓存。

~~~powershell
$src = (Resolve-Path .).Path
$pkg = (Resolve-Path (Join-Path $env:LEAN_PROJECT_ROOT '.lake/packages')).Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/cubecheck') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  $modules = 'AxisLaw','Midpoint','IntegerDual','Replacement','Equality','AveragePath','NoisyTransfer',
             'NoisyPath','NoisyBound','Flip','Words','Selectors','Rigidity','BinaryMarginal','SupportAtoms',
             'RawObstruction','Cyclic','Construction','Attainment','Incidence','OptimalFailure','FourTypes',
             'Biases','Switch','AnyGate','Classification','CubeOrder','Odds','BiasLaw'
  foreach ($m in $modules) {
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src -o "$m.olean" "$src/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/Check.lean"
  if ($LASTEXITCODE) {throw 'Check'}
} finally {Pop-Location}
~~~

[核查源](Check.lean)打印 75 项主要结论的类型及公理，逐项复核本目录 29 个证明模块的 546 项声明（含自动生成项）的传递公理依赖，记录 548 条指向本地定理或选定 Mathlib 定理的直接引用。核查程序本身不计作证明模块。[机器可读回执](verification.json)含源码哈希、依赖版本、两次冷编及内核重放结果和逐项清单。
