# 同边际概率表：单乘积读数的四角界

[主定理 `RectangleTransfer.product_bound`](ProductExpectation.lean#L80) 对任意有限行列、任意合法关系 E、任意同边际概率表 P、Q 和固定合法四角集 B 成立。假设**对每个合法域上的实读数**，B 内各四角差全零都推出两表期望相同。则对任意实函数 u、v 和 f(i,j)=u(i)v(j)，

> |E_P f − E_Q f| ≤ (1/2) ∑_{b∈B} |Δ_b f| ≤ (|B|/2) max_{b∈B}|Δ_b f|。

[最大值式](ProductExpectation.lean#L113)要求 B 非空。[给定统一上界式](ProductExpectation.lean#L101)和总和式允许空 B，此时期望差为零。概率与读数[直接定义在合法格上](BalancedLaws.lean#L16)，四角差是四个原值交错相加，不先除以二。结论不是对任意读数的定量界。

**证明。** 两因子均为指示时，同边际允许各减 1/2；乘积逐格绝对值为 1/4，故[两表期望差至多 1/2](BalancedLaws.lean#L126)。若差非零，由原假设必有某个合法四角跨越两阈值，差的绝对值[恰为一](ProductExpectation.lean#L46)。对一般因子，减去最小值，逐层剥去最小正高度乘当前正支撑指示。支撑严格缩小，且每条边的绝对差逐层精确相加。[有限剥层引理](ThresholdChain.lean#L105)先用在行因子，再用在列因子；没有取样或枚举方向。

**重放。** Lean 4.36.0，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在已编译该依赖的项目下，用 PowerShell 把本目录路径传给下列命令。临时空目录只用来放编译产物。

~~~powershell
$src = (Resolve-Path 'PATH_TO_THIS_LEAN_FOLDER').Path
$pkg = (Resolve-Path '.lake/packages').Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/leancheck') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  foreach ($m in 'ThresholdChain','BalancedLaws','ProductExpectation') {
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src -o "$m.olean" "$src/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/Check.lean"
  if ($LASTEXITCODE) {throw 'Check'}
} finally {Pop-Location}
~~~

[检查源](Check.lean)打印三个公开命题和六个定理的公理依赖，另逐项查验全部模块声明及 19 条直接证明引用。[核验记录](verification.json)包含源文件 SHA-256、命题、内核回放和公理表；声明计数含定义及编译器生成项。
