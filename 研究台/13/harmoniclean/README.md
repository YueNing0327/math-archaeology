# 调和包络：有限逆变换证明

Lean 已证明[调和包络原稿](../Harmonic.md)的式 (1)、(2)、(3)。[主定理](Envelope.lean#L102)取遍有限个正权记录、任意非空合法名单和任意有限标号集。设 $`F`$ 为合法随机分配的最小互信息，$`M`$ 为合法确定分配的最小输出熵。用自然对数，$`h_i=\sum_{k=1}^i1/k`$，$`h_0=0`$。则对所有 $`t\ge0`$，

```math
\sup_{F=t}M
=\mathcal C(t)
=\inf_{\lambda>1}\left(\lambda t+\log\sum_{i=0}^\infty e^{-\lambda h_i}\right).
```

$`t>0`$ 时[有限系统严格取不到](Envelope.lean#L23)。但给定 $`\varepsilon>0`$，对**每一个充分大的标号数** $`n`$，都有正权有限模型恰好满足 $`F=t`$ 且 $`\mathcal C(t)-\varepsilon<M<\mathcal C(t)`$，见[精确预算逼近](Envelope.lean#L27)。$`F=0`$ 时[存在公共标号且 $`M=0`$](Fractional.lean#L261)。

## 上界：将随机首达改成确定次序

1. [合法信道与目标](Fractional.lean#L88)中，原有行分布仅证明名单非空。最小化时另取任意合法条件分布，不固定输出概率。令 $`s_c=q(A_c)`$，用连续乘积 $`\prod_c s_c^{w_c}`$ 处理零边界，再以对数得分比较，[同时达到](Fractional.lean#L230) $`F=\min_{q\,\mid\,\forall c,\ s_c>0}\sum_c w_c(-\log s_c)`$ 和信道最小值。
2. 位置从零起算，$`i`$ 表示先前失败次数。[有限独立抽取的首达事件](HitCost.lean#L56)给出概率 $`s(1-s)^i`$；其[调和均值](HarmonicMean.lean#L105)正是 $`-\log s`$，含 $`s=1`$。若已失败 $`i`$ 次，记未来终值的条件均值为 $`V_s(i)`$。它满足
   $`V_s(i)=s h_i+(1-s)V_s(i+1)`$ 且 $`V_s(i)<V_s(i+1)`$。
3. 对尚未命中的记录，试一个标号：命中就计 $`h_i`$，否则计 $`V_s(i+1)`$。按 $`q`$ 平均恰为原账。取使新账最小的标号，它必命中某条剩余记录，因而此前未用过。由此[构造一个排列](HitCost.lean#L191)，首达的平均调和费不超过 $`F`$。对这个排列直接用[有限 Gibbs 界](GibbsUpper.lean#L115)，得 $`M\le\lambda F+\log Z_n(\lambda)`$，$`Z_n`$ 为前 $`n`$ 项之和，任意 $`\lambda\ge0`$ 均可。与无限配分函数的[严格差额](GibbsUpper.lean#L51)不假定最优参数已经存在。

## 锐性：直接反解有限名单，不需先造连续混合律

给定 $`n\ge1,\lambda\ge0`$，令 $`v_i=e^{-\lambda h_i}/Z_n(\lambda)`$，$`0\le i<n`$，记 $`\Delta f(i)=f(i)-f(i+1)`$。取名单大小 $`k+1`$ 的概率为

```math
\alpha_{k+1}=\binom n{k+1}\Delta^k v(n-1-k),\qquad 0\le k<n.
```

- [完全单调性](CompleteDifferences.lean#L140)保证每个系数非负：调和增量的各阶差分有正的阶乘公式，有限区间上充分大的欧拉近似 $`(1-\lambda h_i/m)^m`$ 逐阶保号，再取极限。[牛顿反演](FiniteInverse.lean#L49)给出原名次核的精确逆式，故总质量为一，且[最早名次律就是 $`v`$](FiniteInverse.lean#L107)，不是近似。
- 在每种大小内均匀抽取名单并去掉零质量记录。[两个价格](SymmetricPrice.lean#L107)恰为 $`F_n=\mathbb E_\alpha\log(n/K)`$ 与 $`M_n=H(v)`$。两条[首达矩公式](RankMoments.lean#L65)由帕斯卡递推得到，给出
  $`0\le F_n-\mathbb E_v h_i\le 2\mathbb E_v(i+1)/(n+1)`$。右侧对所有预算有界的混合[一致趋零](RankMoments.lean#L166)。
- 逆变换随斜率连续。由[介值定理](Calibration.lean#L78)选择 $`F_n=t`$ 的斜率，无需假定它唯一。正预算时由熵上界及上述矩估计控制斜率，再用[紧区间上的统一截断下界](Partition.lean#L132)，得到 $`M_n\to\mathcal C(t)`$。这里不先把 $`F_n\le t`$ 视为等号。

## 可数分布及范围

[配分函数](Partition.lean#L84)恰在 $`\lambda>1`$ 收敛。[可数 Gibbs 定理](CountableGibbs.lean#L55)从有限调和均值推出熵级数收敛、精确相对熵差和唯一取等律。[唯一参数](Parameter.lean#L131)由均值连续性与严格对数比较推出，[最优值](Parameter.lean#L142)等于相应无限 Gibbs 熵。上面的有限证明没有调用原稿式 (5) 的随机量构造；本目录不声称形式化式 (4)、(5)、(6) 或小、大端渐近式。

## 重放

保持相邻 [layerslean](../layerslean/README.md)、[ranklean](../ranklean/README.md) 源目录。依赖 Lean 4.36.0 和 [Mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。[检查源](Check.lean)审查声明、公理与实际引用；[核验记录](verification.json)含源码摘要、依赖、命题和逐模块内核回放。将环境变量 `LEAN_PROJECT_ROOT` 指向已构建该 Mathlib 的项目根目录，在本目录用 PowerShell 执行：

~~~powershell
$src = (Resolve-Path .).Path
$layers = (Resolve-Path '../layerslean').Path
$rank = (Resolve-Path '../ranklean').Path
$pkg = (Resolve-Path (Join-Path $env:LEAN_PROJECT_ROOT '.lake/packages')).Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/harmoniccheck') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  $prior = 'FiniteLaw','RankReading','Priority','SortedLayer','Experiment','RankTheorem','SharpRank','Extrema'
  $current = 'Fractional','HarmonicMean','HitCost','Partition','GibbsUpper','CompleteDifferences',
             'FiniteInverse','SymmetricPrice','RankMoments','Calibration','Envelope','CountableGibbs','Parameter'
  foreach ($m in (@('PrefixLayers') + $prior + $current)) {
    $base = if ($m -eq 'PrefixLayers') {$layers} elseif ($m -in $prior) {$rank} else {$src}
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $base -o "$m.olean" "$base/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/Check.lean"
  if ($LASTEXITCODE) {throw 'Check'}
} finally {Pop-Location}
~~~

共重放 22 个模块（本目录新增 13 个），不重编 Mathlib。声明总数含定义和编译器生成项。
