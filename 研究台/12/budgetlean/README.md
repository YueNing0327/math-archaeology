# 混合差的两笔预算

本目录证明[《把四角差读成信息》§1 式 (1)](../Entropy.md) 的**必要性**。固定一个列步，令 $`Y\subseteq Y'`$、$`Z'\subseteq Z`$，行链 $`A_0\subseteq\cdots\subseteq A_m`$。旧、新两列分别读 $`F_{0,i}=H(A_i\cup Y\cup Z)`$、$`F_{1,i}=H(A_i\cup Y'\cup Z')`$。对 $`M_i=F_{1,i+1}-F_{1,i}-F_{0,i+1}+F_{0,i}`$，

```math
 \sum_{i=0}^{m-1}(M_i)_+\le H(Z)-H(Z'),\qquad
 \sum_{i=0}^{m-1}(-M_i)_+\le H(Y')-H(Y).
```

[一般定理](MonotoneBudget.lean#L78)适用于任意格上的单调次模函数，集合并换成上确界。以 $`B_i=A_i\cup Y\cup Z'`$ 为底，令 $`g_i(T)=H(B_i\cup T)-H(B_i)`$。由[边际递减](MonotoneBudget.lean#L27)，$`M_i`$ 是 $`g_i(Z)`$ 的下降量减去 $`g_i(Y')`$ 的下降量。两项均非负，[各自求和](MonotoneBudget.lean#L51)便得结论。允许块重叠、行步重复，不要求独立。

- [联合熵](BudgetModels.lean#L44)：在任意有限联合分布上直接调用[信息不等式台的次模性](Conjectures/InfoInequalities/Submodular.lean#L123)。[单调性](BudgetModels.lean#L32)由格子细化、质量递减和对数递增推出；零概率项单独消去。与外给预算比较见 [entropy_necessary](BudgetModels.lean#L54)。
- [并集基数](BudgetModels.lean#L83)：通过[中心组题的有限分支](Conjectures/CenterManuscripts/ComponentClassification.lean#L3)把集合并改写为有限名单并，再用基数容斥与包含关系应用同一定理。重复列出的点只计一次。

两份原件逐字取自 [goldbach-proofs 固定提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f6a71f16f0bab7e2fb9b14af044f50450665b81e/lean/Conjectures)，沿用[原许可](../../licenses/Apache-2.0.txt)。未形式化反向构造、精确投影的充分性或后文的代价公式。

## 重放

在已构建 Mathlib（提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842）的项目根目录，PowerShell 中将路径替换为本目录。

~~~powershell
$src = (Resolve-Path 'PATH_TO_BUDGETLEAN').Path
$pkg = (Resolve-Path '.lake/packages').Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/budgetcheck') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  $mods = 'Conjectures.InfoInequalities.Submodular','Conjectures.CenterManuscripts.ComponentClassification','MonotoneBudget','BudgetModels'
  foreach ($m in $mods) {
    $file = $m.Replace('.','/')
    New-Item -ItemType Directory -Path (Split-Path -Parent "$($build.FullName)/$file.olean") -Force | Out-Null
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src -o "$file.olean" "$src/$file.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/Check.lean"
  if ($LASTEXITCODE) {throw 'Check'}
} finally {Pop-Location}
~~~

[检查源](Check.lean) · [核验记录](verification.json)：含原件 Git blob、源码摘要、命题、公理表、14 条直接证明引用与四模块内核回放。声明数含原件、定义和生成项。
