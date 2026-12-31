# 完整猜中率曲线的精确熵差：Lean 证明

[《名次换算》§1–2 式 (1)](../Rank.md) 在任意有限记录集、任意 $`n\ge1`$ 上成立。[主定理](Extrema.lean#L60) 与[同时取等的正权模型](Extrema.lean#L121)分别给出

```math
0\le D(b\Vert u_n)=\log n-H(b)\le H(X)-H^*\le H(X)-M
```

和一个具有**同一整条猜中率曲线**的系统，其每条记录权重严格为正、边际均匀，且 $`M=H^*=H(b)`$。因此两个差的最小值都恰好是 $`\log n-H(b)`$。取等例允许换系统；未证明原稿 §3 的全部等号分类或 §4 的稳定性估计。

## 读证明

- **输入与曲线。** [Model](Experiment.lean#L29) 指定记录权重、逐行输出分布及合法名单，唯一相容条件是每个正质量格合法。用自然对数，零质量格贡献为零。[Q_best](Experiment.lean#L46) 证明每条记录至多猜 $`j`$ 次的真正最大值为 $`Q_j`$。[Q_mixture](Experiment.lean#L55) 和 [b_formula](Experiment.lean#L73) 从这条曲线读出 $`\alpha`$ 与 $`b`$，均为概率律。`Fin n` 的下标 $`k,j`$ 从零起；组合数对应原稿的第 $`k+1`$ 层、第 $`j+1`$ 名。
- **共用优先次序。** [标签均匀](Priority.lean#L119)由交换两个候选标签得到，[名次概率](Priority.lean#L191)由删去最小位置的双射得到。逐行用[层分解](SortedLayer.lean#L73)；[同一份种子](RankTheorem.lean#L34)同时保留所有行的原分布，且[输出名次恰服从 $`b`$](RankTheorem.lean#L70)。
- **信息差。** [rank_reading](RankReading.lean#L63) 只要求每个固定标号的随机名次均匀。将参考质量取为 $`n p_x b_{\mathrm{rank}(x)}`$，逐种子用[对数得分](FiniteLaw.lean#L197)，再用平均总质量为一。允许零格，不用除以零质量。
- **极值与任意种子。** [固定分配最小值](Experiment.lean#L86) 和[种子最小值](Extrema.lean#L41) 都可达。对任意概率空间上的独立种子，若每个格子的事件可测，按相同分配[合并种子](SeedCompression.lean#L74)后，所有行概率和平均熵完全不变；反过来[有限原子概率空间](SeedCompression.lean#L98)达到同一最小值。独立性用所有行共用同一个概率测度表示。
- **锐例的短证。** [improve](SharpRank.lean#L31) 证明：按旧分配的输出频率，把每条记录改给频率不低的标号，熵不会上升。给定任意合法分配，按其输出频率降序定优先级；在[对称模型](SharpRank.lean#L120)上，新的熵恰是 $`H(b)`$。这替代了主序论证。再删去零质量记录，得到上面的正权锐例。

## 来源与重放

实际导入并从源码重编同辑 [PrefixLayers.lean](../layerslean/PrefixLayers.lean)，其余证明为本辑撰写。依赖 Lean 4.36.0、[Mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。[核验记录](verification.json)含版本、源码摘要、依赖、关键命题、公理及内核回放；[Check.lean](Check.lean)核对证明实际使用的引理，不参与数学推导。

保留相邻的 `layerslean` 目录。将环境变量 `LEAN_PROJECT_ROOT` 指向已用上述提交构建 Mathlib 的 Lean 项目根目录，在本目录用 PowerShell 执行：

~~~powershell
$src = (Resolve-Path .).Path
$prior = (Resolve-Path '../layerslean').Path
$pkg = (Resolve-Path (Join-Path $env:LEAN_PROJECT_ROOT '.lake/packages')).Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/rankcheck') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  $modules = 'PrefixLayers','FiniteLaw','RankReading','Priority','SortedLayer',
             'Experiment','RankTheorem','SharpRank','Extrema','SeedCompression'
  foreach ($m in $modules) {
    $base = if ($m -eq 'PrefixLayers') {$prior} else {$src}
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $base -o "$m.olean" "$base/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/Check.lean"
  if ($LASTEXITCODE) {throw 'Check'}
} finally {Pop-Location}
~~~

重放对象是十个证明模块（含 `PrefixLayers`），不重编 Mathlib。声明数含定义和自动生成项；`Finset` 求和及组合双射是带全称量词的证明，并非枚举样本。
