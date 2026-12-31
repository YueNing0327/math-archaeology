# 从行图填充到同边际读数上界

[《局部与整体的换算》](../Transfer.md) §4 与[《同一个构造的两个封口》](../Amplifier.md) §6 的上界。沿用[合法格、概率表和四角](../lean/BalancedLaws.lean)，读数 $`f`$ 任意，不要求乘积形。只要每个合法四角的**原值交错和**满足 $`|\Delta f|\le w`$，且行图上每个闭流 $`b`$ 都能拆成列内闭流之和 $`b=\sum_F z_F`$，$`\sum_F |z_F|\le L|b|`$，则对任意同边际概率表 $`P,Q`$，$`w,L\ge0`$：

```math
 |\mathbb E_P f-\mathbb E_Q f|
 \le \tfrac{w(1+L)}2\,\mathrm{TV}(P,Q)
 \le \tfrac{w(1+L)}2 .
```

- [列内运输](FlowTransport.lean)：取 $`h=P-Q`$，每列按 $`h^-(u)h^+(v)/\sum h^+`$ 搬运，零分母列不搬。反对称存两向、绝对值和除二，故每条无向边只付一次，运输总长恰为 $`\mathrm{TV}(P,Q)`$。
- [逐边居中](FlowEstimate.lean)与[换算](FlowTransfer.lean)：总流由行边际相同而闭合；逐列扣掉填充，保留列内散度，使每条边的跨列系数和为零。对应读数增量的振幅至多 $`w`$，居中只费 $`w/2`$。另证了按边给价、扣除反向抵消的加权上界。
- [三角面版](FlowTriangles.lean)：若用带标号的三角面填充，面系数绝对值之和至多 $`A|b|`$，则取 $`L=3A`$。三个顶点必须有同列见证，允许多面归入同列。不假定专用边列；未证明逆向、最佳性或某个具体复形的面积界。

**重放**：Lean 4.36.0，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已编译依赖的项目中用 PowerShell，令 `$src` 指向本目录绝对路径：

~~~powershell
$pkg = (Resolve-Path '.lake/packages').Path
$lib = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$tmp = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$env:LEAN_PATH = (@($tmp.FullName) + @($lib)) -join [IO.Path]::PathSeparator
Push-Location $tmp.FullName
try {
  foreach ($m in 'ThresholdChain','BalancedLaws','FlowData','FlowTransport','FlowEstimate','FlowTransfer','FlowTriangles') {
    $d = if ($m.StartsWith('Flow')) {$src} else {(Resolve-Path "$src/../lean").Path}
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $d -o "$m.olean" "$d/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/CheckFlow.lean"
  if ($LASTEXITCODE) {throw 'CheckFlow'}
} finally {Pop-Location}
~~~

[检查源](CheckFlow.lean) · [核验记录](verification.json)：源码指纹、命题、直接证明引用、内核重放和逐声明公理表。声明数含定义、编译器生成项及两个复用模块。
