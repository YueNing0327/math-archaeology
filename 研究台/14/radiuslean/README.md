# 整数半径：一个显式相位和有理分支的统一计数

对应[正文](../IntegerRadii.md) §3、§4。这里把逆跳点的渐近展开作为输入；不把产生 $`\kappa`$ 的极值方程、无理相位等分布或不含分母的常数界算作机器证明。

## 一个严格落在内部的相位

设 $`1/10<\beta<1/8`$。取 $`d=\lfloor9\beta\rfloor+1`$、$`j=d+2`$。[显式见证](RadiusPhase.lean#L80)给出正文要求的两个正整数，实际证明了[更强的界](RadiusPhase.lean#L62)：

```math
0<d-\beta j^2
 \le \min\{2/9,\ 4/3-10\beta\}
 <11/8-10\beta .
```

证明不查余数表。令 $`u=\lfloor9\beta\rfloor`$，由 $`0\le u\le1`$ 与 $`u\le u^2`$ 得[幂等式](RadiusPhase.lean#L28) $`u^2=u`$。相位等于 $`(1-u)(u+1-9\beta)+u(2-16\beta)`$。对两个上界作差也都能写成[非负乘积之和](RadiusPhase.lean#L41)。

**两个常数都不能再减小。** 在 $`\beta=1/9`$，任何正相位都[至少为 $`2/9`$](RadiusSharp.lean#L25)：否则 $`9d-j^2=1`$。令 $`k=\lfloor(j+1)/3\rfloor`$，$`1+(j-3k)^2`$ 就是介于 1 和 2 之间的 3 的倍数，[矛盾](RadiusSharp.lean#L11)。这同时证明[统一常数](RadiusSharp.lean#L48)以及[固定斜率 $`-10`$ 时的最小截距](RadiusSharp.lean#L42)最优；不是说每个 $`\beta`$ 的见证都最优。

## 第一层：不要求尾差定号

给定 $`\beta=P/Q`$，$`P,Q`$ 为自然数，$`Q>0`$，不要求约分。对每个 $`\ell\ge0`$ 取

```math
 n=j+Q\ell,\qquad N=d+P\ell(2j+Q\ell).
```

[相位不变](RadiusProgression.lean#L24)：$`N-\beta n^2=d-\beta j^2`$，且 $`N`$ 正是[严格大于 $`\beta n^2`$ 的第一个整数](RadiusProgression.lean#L62)。

设 $`R_n=\beta n^2+\lambda+o(1)`$，$`\lambda`$ 严格大于上述两个上界的较小值。则沿此子列，$`N`$ 最终离两端都有[固定正余量](RadiusTail.lean#L36)，故严格开区间 $`\beta n^2<N<R_n`$ 内有[无穷多个不同整数半径](RadiusTail.lean#L76)。[这一子列](RadiusFamily.lean#L53)对每个 $`(X,Y]`$ 的贡献是 $`(\sqrt Y-\sqrt X)/(Q\sqrt\beta)+O(1)`$，因此[全体命中量](RadiusFamily.lean#L64)至少是这个主项减常数。无需 $`\lambda<1`$；[差值充分大的每个窗口](RadiusFamily.lean#L79)都能容纳任意预先指定数目的见证。

## 第二层：计入所有余类和上端点

现在计左开右闭的 $`\beta n^2<N\le R_n`$。若 $`R_n-\beta n^2-\lambda`$ 是否非负[最终确定](RadiusClasses.lean#L14)，记此判断为 `keep`。在 $`x>0`$，`rounded keep x` 取 $`\lfloor x\rfloor`$；若 `keep` 为假且 $`x`$ 为整数，则[减一](RadiusRounding.lean#L27)。因此恒为零的尾项保留端点。

对 $`\beta=\kappa^{-2}`$、$`\kappa>0`$，置

```math
r=\frac1Q\sum_{j=0}^{Q-1}
  \operatorname{rounded}\bigl(\{\beta j^2\}+\lambda\bigr).
```

[相位平均](IntegerRadii.lean#L17)就是每周期可取的余类与高度对数量除以 $`Q`$。[反射](RadiusReflection.lean#L35)给出两个不同余类 $`\pm j`$，所以 $`r\ge2/Q`$。[完整计数](RadiusAsymptotic.lean#L46)先按余类与高度[双向还原见证](RadiusLift.lean#L81)，再证明高处[不同见证不重复计算同一半径](RadiusDisjoint.lean#L63)。

若还给出阶梯 $`D(N)`$ 与上述端点的[远端逆关系](RadiusStairs.lean#L20)，即对充分大的 $`n,N`$ 有 $`D(N)\le n\iff N\le R_n`$，则[阶梯版主定理](IntegerRadii.lean#L52)为

```math
 \#\{N\in(X,Y]: D(N)<\lceil\kappa\sqrt N\rceil\}
 =\kappa r(\sqrt Y-\sqrt X)+O(1).
```

余项对所有充分大的 $`X`$ 和一切 $`Y\ge X`$ 一致；每个降阶最终[恰为一级](RadiusStairs.lean#L80)。这里只用远端逆关系，不另假定 $`D`$ 单调或先有降阶。正文的共同加数 2 已约去。[无限次降阶](RadiusStairs.lean#L63)不需要 `keep`。

## 重放

使用 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在本目录启动 PowerShell，令 `LEAN_PROJECT_ROOT` 指向已编译该依赖的项目根目录；只读依赖缓存，不需要其他研究台的文件。

~~~powershell
$src = (Resolve-Path .).Path
$pkg = (Resolve-Path (Join-Path $env:LEAN_PROJECT_ROOT '.lake/packages')).Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/radiuslean') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  $modules = 'RadiusPhase','RadiusSharp','RadiusProgression','RadiusTail',
             'RadiusCounting','RadiusFamily','RadiusClasses','RadiusLift',
             'RadiusDisjoint','RadiusAsymptotic','RadiusReflection',
             'RadiusRounding','RadiusStairs','IntegerRadii'
  foreach ($m in $modules) {
    lean -j1 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src -o "$m.olean" "$src/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j1 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/Check.lean"
  if ($LASTEXITCODE) {throw 'Check'}
} finally {Pop-Location}
~~~

[检查源](Check.lean)打印全部 82 个命题的类型和传递公理，核查 14 个证明模块的 161 个声明（含定义和自动生成项），并记录 247 条对本地定理或所列 Mathlib 定理的直接引用。[核验记录](verification.json)另含源码和依赖指纹、内核重放与逐项清单。
