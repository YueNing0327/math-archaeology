# 随机性定价：全局检验与独立设计的失优证书

对应[原稿 §1–2](../Soft.md)。任意有限记录及标号，记录权重严格为正、名单非空。自然对数，零质量项按零计。对合法条件律 $`r_c`$ 记 $`p=\sum_c w_c r_c`$，令

```math
P(\theta)=\min_r\{H(p)-(1-\theta)\sum_c w_c H(r_c)\}.
```

[定义和极值存在性](SoftChannel.lean#L47)不要求最优解唯一，也不要求边际各坐标都正。[前辑端点](Endpoints.lean#L73)在同一模型上逐项核对 $`P(0)=F,\ P(1)=M`$。本目录不涉及原稿 §3 的 Gamma 界或右端渐近式。

## 变分与频谱

- [变分式 (1)](Variational.lean#L141)：令 $`\varepsilon=1-\theta`$。$`P(\theta)`$ 等于对一份全局标号律 $`q`$ 最小化各名单的负对数范数均值；$`\varepsilon>0`$ 时取 $`\ell^{1/\varepsilon}`$，$`\varepsilon=0`$ 时取最大坐标。整张名单质量为零的 $`q`$ 费用无穷，故不参加最小化。
- [固定点](Endpoints.lean#L16)：将任意最优 $`q`$ 的 $`q_x^{1/\varepsilon}`$ 限制到名单并归一化，所得各行平均恰好还是 $`q`$。反过来，[每个最优信道](Variational.lean#L160)都必须是自身边际的这一幂次分配。另证了[单调、凹性](SoftChannel.lean#L152)及[可微处的导数](SoftChannel.lean#L173)。
- [全局指数检验](ExponentialTilt.lean#L75)：不必只考察小扰动。对每个最优信道、任意实读数 $`z`$ 及任意实数 $`t`$，都有
  ```math
  \varepsilon\sum_c w_c\log\mathbb E_{r_c} e^{t z}
       \le \log\mathbb E_p e^{\varepsilon t z}.
  ```
  证明将 $`p_xe^{\varepsilon t z_x}`$ 归一化后代回变分式，零坐标不变。在零处比较二阶导数便得到[频谱式 (2)](Spectral.lean#L131)：
  $`\operatorname{Var}_w(\mathbb E_{r_c}z)\ge\theta\operatorname{Var}_p z`$。
- $`0<\theta<1`$ 时，[正质量标号的原名单关联列线性无关](ActiveColumns.lean#L35)，因此正质量标号数不超过记录数。这里的列是零一关联列，不仅仅是一个归一化矩阵的列。

## 一个无需找遍最优解的统一阈值

设 $`0<\theta<1`$ 且 $`P(\theta)<M`$。记 $`m`$ 为记录数与标号数中较小者，

```math
g=\frac{M-P(\theta)}{1-\theta},\qquad
\rho_0=1-\frac{g}{2(1+\log(2m/g))}.
```

[统一证书](Failure.lean#L84)：若 $`N\ge1`$ 且 $`\rho_0^N<\theta`$，从任意 $`N`$ 份单次最优信道独立拼成的设计，费用均为 $`NP(\theta)`$，而[联合最优价格严格更低](Endpoints.lean#L59)。各位置可以选择不同的最优信道。$`\rho_0\in[0,1)`$，所以[对所有充分长的块都成立](Failure.lean#L97)。这是充分条件，不声称是最早失优的块长。

**阈值从何而来。** 每个最优信道满足 $`H(X\mid C)\ge g`$。取 $`d=g/(2m)`$，把[标量界](Signal.lean#L14)

```math
-x\log x\le d+(1-\log d)x(1-x)
```

只对用到的标号求和。由支撑数界，$`d`$ 的总贡献至多 $`g/2`$，故
$`\sum_x\mathbb E_c[r_c(x)(1-r_c(x))]\ge1-\rho_0`$。某个正质量标号的这一项至少为 $`(1-\rho_0)p_x`$，因而其[中心化指示函数](Signal.lean#L148)的条件均值方差与总方差之比不超过 $`\rho_0`$。[乘积读数](IndependentBlocks.lean#L85)使方差比相乘，再用式 (2) 即得。若已有单次实测或理论方差比，[异质乘积判据](IndependentBlocks.lean#L109)可直接比较它们的积与 $`\theta`$，不要求单次最优；[单个随机最优信道](Failure.lean#L56)的重复失优也不要求 $`P(\theta)<M`$。

## 重放

依赖 Lean 4.36.0、[固定版 Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，保留同级 [layerslean](../layerslean/README.md)、[ranklean](../ranklean/README.md) 和 [harmoniclean](../harmoniclean/README.md)。[检查源](Check.lean)核实命题、公理和证明实际使用的引理；[核验记录](verification.json)含源码摘要、依赖及内核回放。将环境变量 `LEAN_PROJECT_ROOT` 指向已用上述版本构建 Mathlib 的项目根目录，在本目录用 PowerShell 执行：

~~~powershell
$src = (Resolve-Path .).Path
$layers = (Resolve-Path '../layerslean').Path
$rank = (Resolve-Path '../ranklean').Path
$harm = (Resolve-Path '../harmoniclean').Path
$pkg = (Resolve-Path (Join-Path $env:LEAN_PROJECT_ROOT '.lake/packages')).Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/softcheck') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  $prior = 'FiniteLaw','RankReading','Priority','SortedLayer','Experiment','RankTheorem','SharpRank','Extrema'
  $current = 'SoftChannel','PowerRows','Variational','ExponentialTilt','Spectral',
             'ActiveColumns','Signal','IndependentBlocks','Failure','Endpoints'
  foreach ($m in (@('PrefixLayers') + $prior + @('Fractional') + $current)) {
    $base = if ($m -eq 'PrefixLayers') {$layers} elseif ($m -in $prior) {$rank} elseif ($m -eq 'Fractional') {$harm} else {$src}
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $base -o "$m.olean" "$base/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/Check.lean"
  if ($LASTEXITCODE) {throw 'Check'}
} finally {Pop-Location}
~~~

重放共 20 个证明模块（其中新增 10 个），不重编 Mathlib。声明总数包括定义和编译器生成项。
