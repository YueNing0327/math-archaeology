# 固定分表的剥离锐界与加性探针

这里证明[二选一篇 §6–7](../../13/PairOracle.md)式 (6) 的两条下界、式 (8) 的恒等式和下界取等判据。还给出一个**不求最大熵拼表就能算出严格改进量**的证书。证明只用有限概率表和自然对数，不假设不同资料独立。

## 只保留两项汇总量时，能保证多少？

给定各张分表 $`B_j(i,a)=p_iP_{ji}(a)`$，令 $`M`$ 为保住所有分表的联合律中 $`H(X\mid C)`$ 的最大值，$`\eta=H(p)-\sum_j I(X;C_j)`$。把同一标号下的资料按条件独立拼成 $`q_i(c)=p_i\prod_j P_{ji}(c_j)`$，记 $`u=\sum_i q_i`$，并记 $`\nu`$ 为各份资料的边际律之积。$`u`$ 是拼表得到的律，不是对实际联合资料律的假设。令

```math
\epsilon_i=\min_c\frac{q_i(c)}{\nu(c)},\qquad
\epsilon=\sum_i\epsilon_i,\qquad
\rho=\frac{u-\epsilon\nu}{1-\epsilon}.
```

若 $`\epsilon=1`$，约定 $`\rho=\nu`$。可行拼表 $`R^*_i=q_i-\epsilon_i\nu+\epsilon_i\rho`$ 满足

```math
D(u\Vert\nu)\le(1-\epsilon)D(\rho\Vert\nu)
\le H_{R^*}(X\mid C)-\eta\le M-\eta.
```

**[中间量正是固定 u 和 ε 时 M−η 的最小值](PeelTheorem.lean#L40)。** 候选集合允许任意有限标号集和任意正的先验，既不固定原分表，也不额外固定 $`\nu`$：[仅 u 就能恢复它](PeelTheorem.lean#L22)。这个最小值由[空白标号加逐格揭示的构造](LiveLabels.lean#L129)达到。空白标号的概率为 $`\epsilon`$，该层的资料按 $`\nu`$ 抽；其余时候，资料按 $`\rho`$ 抽，直接以资料为标号。在保持分表不变的前提下，把空白层也改成 $`\rho`$，就使空白事件和资料独立。[新问题的最大条件熵正好是二元熵](SharpEntropy.lean#L61) $`h_2(\epsilon)`$。[删除零先验行](LiveLabels.lean#L87)不改变最优值。

### 主要核证入口

- [输入](Marginals.lean#L15)以 $`p`$ 和各张表的条件律表示，要求删掉各轴零边际读数，但允许个别单元格为零、先验有零行。[可行性](Marginals.lean#L116)与逐格保分表及逐标号保质量等价。[最大值的存在性](Maximum.lean#L66)由紧性和熵连续性推出。
- [任意可行表的式 (8)](Ledger.lean#L42)使用[支撑包含关系](Marginals.lean#L141)。[逐层最大可剥系数](Extraction.lean#L47)可由[各轴单独求最小比值](Extraction.lean#L56)，相乘后再乘该行先验 $`p_i`$。[重新放回不改分表](Reinsert.lean#L18)，且[资料联合律变为 ρ](Reinsert.lean#L28)。
- [保留公共部分的对数和不等式](LogSum.lean#L66)允许零项，导出[联合 KL 上界](Reinsert.lean#L46)及[完整下界链](PeelTheorem.lean#L50)。$`\epsilon>0`$ 且 $`u\ne\nu`$ 时[第一步严格](Reinsert.lean#L110)。[完全剥离](Maximum.lean#L89)时 $`u=\nu`$ 且 $`M=\eta=H(p)`$。

## 对原分表，何时取等？

[正先验、至少一条轴时的判据](Direct.lean#L77)和原稿相同。$`\epsilon_i>0`$ 的行在 $`\rho(c)\ne\nu(c)`$ 的格上必须满足 $`q_i(c)=\epsilon_i\nu(c)`$；$`\epsilon_i=0`$ 的行，在其支撑矩形上 $`\log(\rho/\nu)`$ 必须是各轴函数之和。两者合起来也充分。[一般版本](Criterion.lean#L103)允许零行和常数项。[直接拼表是否最优](Direct.lean#L33)在 $`\epsilon>0`$ 时只问 $`u=\nu`$，[零剥离时](Direct.lean#L41)只问可加性。

充分性来自[次概率列证书](Certificate.lean#L111)与[固定交叉熵](Certificate.lean#L140)。必要性则直接给出能动的方向。任选未剥行支撑中的锚点 $`x`$ 和同一行支撑中的 $`y`$，写

```math
d=\delta_y-\delta_x-\sum_j(\delta_{x[j\gets y_j]}-\delta_x).
```

[每个单轴边际都为零](Criterion.lean#L40)，[探针没有跳出支撑](Criterion.lean#L49)。在 $`R^*`$ 的该行上沿 $`d`$ 正反轻推均可行。[最优时导数为零](Variations.lean#L91)，由此[直接写出单轴加性分解](Criterion.lean#L88)。对零项只用常值函数的导数。

## 新的定量证书

$`S`$ 表示已知的对数和余量。写 $`k(a,b)=a\log(a/b)`$，以 $`k(0,b)=0`$ 处理零项，只在 $`a>0\Rightarrow b>0`$ 时使用。由[逐格分账](Diagnostic.lean#L24)及[非负性](Diagnostic.lean#L21)，

```math
S=\sum_{i,c}\big[\epsilon_i k(\rho(c),\nu(c))-k(R_i^*(c),q_i(c))\big]\ge0.
```

若未剥行 $`i`$ 有任意保持各单轴边际、总量为零并支撑在 $`q_i>0`$ 内的方向 $`d`$，只在该支撑上计算

```math
G=\sum_c d(c)\log\frac{\rho(c)}{q_i(c)},\quad K=\sum_c\frac{d(c)^2}{q_i(c)},\quad
L=\max_c\frac{|d(c)|}{q_i(c)},\quad A=\max\{2K,|G|L\}.
```

$`G\ne0`$ 时，[在原始分表上有更强的下界](Diagnostic.lean#L41)：

```math
M-\eta\ \ge\ (1-\epsilon)D(\rho\Vert\nu)+S+\frac{G^2}{2A}.
```

沿 $`d`$ 移动 $`s`$ 的收益[至少为](Gain.lean#L63) $`sG-s^2K`$。这是因为对列用 $`k(a,b)\ge a-b`$，对行用[二次上界](Gain.lean#L13) $`k(a,b)\le a-b+(a-b)^2/b`$。[选择 s=G/A](SafeStep.lean#L40)保证各格非负。[若可加性失败，任意锚点都能找到带正增益的探针](Diagnostic.lean#L86)。即使不知道最优拼表，也能用这一对格子作证。

**范围。** 不包含二选一排序上界、原稿式 (7) 的空标号几何律构造、Pinsker 估计或有限样本表长的渐近分析。这里证明的是有限概率模型中最大条件熵的下界、锐性和取等，不是每一种拼法都满足同一下界。

## 独立重放

仅依赖 Lean 4.36.0 和 [Mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，不依赖上一辑的 Lean 源。入口为 `Diagnostic.lean`。将环境变量 `LEAN_PROJECT_ROOT` 指向已构建该版本 Mathlib 的项目根目录，在本目录用 PowerShell 执行。每次为本套证明新建空输出目录，复用 Mathlib 的构建缓存。

~~~powershell
$src = (Resolve-Path .).Path
$pkg = (Resolve-Path (Join-Path $env:LEAN_PROJECT_ROOT '.lake/packages')).Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/peellean') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  $modules = 'LogSum','Marginals','Ledger','Extraction','Reinsert','Maximum','Certificate','Blank',
             'Variations','Criterion','Direct','SharpEntropy','LiveLabels','PeelTheorem','Gain','SafeStep','Diagnostic'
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

[核查源](Check.lean)核对 79 个关键声明的签名及公理，并逐项检查 17 个证明模块中的 341 项声明（含自动生成项）的传递公理依赖。[回执](verification.json)包含两遍冷编和内核重放记录、源码哈希、依赖版本、公理清单，以及 546 条指向本地定理或指定 Mathlib 定理的直接引用。核查程序不计作证明模块。
