# 两列缺口、等号与多位置补全

[《一张公共补全表必须漏掉多少？》](../Completion.md)第 2、3 节的 Lean 证明。表以列为先：`T : I → U → A`，列数 $`s`$，行数 $`m`$，字母数 $`r`$。行是带索引的，可以重复。$`b_{ij}`$ 直接数两列联合取值的像集，不假定任何一列均衡或用齐符号。

[主界](PairBound.lean#L96)：若 $`m\ge r\ge2,\ s\ge2`$，均匀抽取相异列，则

```math
\mathbb E_{i\ne j}(m-b_{ij})
\ \ge\ \frac{\max\{0,\ s(m-r)^2/[r(m-1)]-(m-r)\}}{s-1}.
```

[平均预算版](PairBound.lean#L87)只要求各列实际取值数之和不超过 $`sr`$，无须公共字母表有限；允许实数 $`0<r\le m`$，$`m>1`$。[所有行数版](PairCurve.lean#L91)在 $`m\le r`$ 给出零界，包括空表。

- [等号判据](PairEquality.lean#L79)：在 $`s(m-r)\ge r(m-1)`$ 时，取等当且仅当所有块大小为 $`m/r`$、相异行对同值次数恒为 $`s(m/r-1)/(m-1)`$，且有两行重合的两块必须完全相同。包括临界点，不包括截断为零的整段。[整性障碍](PairObstructions.lean#L30)为 $`r\mid m`$ 及 $`r(m-1)\mid s(m-r)`$；[超过平方行数](PairObstructions.lean#L68)时主界严格。
- [平方表](PairSquare.lean#L47)：$`m=r^2`$ 时界为 $`r(r-1)(s-r-1)/[(r+1)(s-1)]`$ 与零取大。$`s\ge r+1`$ 时[取等结构](PairDesign.lean#L83)恰为 $`r+1`$ 类两两正交的分割、每类重复 $`s/(r+1)`$ 次，允许重命名。[可选出原表代表列](PairDesign.lean#L123)；[任意有限域](PairSharp.lean#L100)上的 $`x`$ 与 $`y+ax`$ 取任意相同的正重复数即可达到。
- [固定前缀](PairFibers.lean#L72)允许空纤维。[有序标记对双计数](PairMarking.lean#L86)把结果提升到[均匀选取无序位置集](PairProjection.lean#L86)：对 $`N`$ 列、$`k=n+2\le N`$，平均不同投影数至多 $`m-r^n f_{r,N-n}(m/r^n)`$，$`f`$ 为上文带截断的界。[缺失比例](PairProjection.lean#L117)对应正文式 (5)。未形式化后续熵积分或渐近结论。

**如何定位损失。** [精确差额式](PairLedger.lean#L109)可以单独使用。令 $`B=\sum_{i\ne j}(m-b_{ij})`$，$`S=\sum_i(m-b_{ii})`$，$`t=s(m-r)`$，$`q=r(m-1)`$，$`c=\sqrt{m/r}`$。记行对总负荷 $`F=\sum_iY_i`$，$`R=\sum_{u\ne v}F(u,v)-cS`$。则

```math
 B-(t^2/q-t)=
 \underbrace{B+S-\|F\|^2}_{\text{联合块的损失}}
 +\underbrace{\sum_{u\ne v}(F(u,v)-\bar F)^2}_{\text{负荷不均}}
 +\frac{R(2cS+R)}{m(m-1)}+\frac{(S-t)(S+t-q)}{q}.
```

当 $`q\le t`$ 且满足字母预算时，四项均非负。[逐行切线恒等式](PairWeights.lean#L70)将 $`R`$ 拆为未用足的预算与块大小偏离两部分。

**重放。** Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已编译依赖的项目下打开 PowerShell，`$src` 指向本目录绝对路径：

~~~powershell
$pkg = (Resolve-Path '.lake/packages').Path
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$tmp = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$env:LEAN_PATH = (@($tmp.FullName) + @($libs)) -join [IO.Path]::PathSeparator
$modules = @(
  'PairCounts','PairWeights','PairMoment','PairBound','PairSquare'
  'PairLedger','PairRigidity','PairEquality','PairPartitions'
  'PairDesign','PairObstructions','PairSharp','PairCurve'
  'PairFibers','PairMarking','PairProjection'
)
Push-Location $tmp.FullName
try {
  foreach ($m in $modules) {
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src -o "$m.olean" "$src/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/CheckPair.lean"
  if ($LASTEXITCODE) {throw 'CheckPair'}
} finally {Pop-Location}
~~~

[检查源](CheckPair.lean) · [核验记录](verification.json)：源码指纹、公开命题、内核重放、逐声明公理表及 207 条证明直接引用。声明数包括定义和编译器生成项。
