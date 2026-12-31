# 层分解与顶端猜中率

设 $`r_1\ge\cdots\ge r_n\ge r_{n+1}=0`$，前 $`n`$ 项和为 $`1`$。令 $`G_j(r)=\sum_{i=1}^{\min(j,n)}r_i`$。Lean 改用零起点，`r n` 是补零项，`weight r k` 对应下文的 $`\lambda_{k+1}`$；补零后的取值不受约束。

**一个可直接使用的判据。** [discovery_floor_iff](GuessCertificate.lean#L42) 证明，对任意 $`n,j`$ 及 $`s,b\ge0`$，记 $`D_s(r)=\sum_i r_i(1-e^{-s/r_i})`$（零项贡献为零），则

```math
 \big[\ \forall r,\ G_j(r)\ge c-bD_s(r)\ \big]
 \quad\Longleftrightarrow\quad
 \big[\ \forall\,1\le k\le n,\ c\le\min(j/k,1)+b(1-e^{-ks})\ \big].
```

右边每个条件都有实际见证：前 $`k`$ 项均匀、其后为零的分布 $`u^{(k)}`$。若一个条件失败，该分布直接推翻候选界。这是对固定斜率的精确判据，不声称给定 $`D_s`$ 时每个值都能由单层实现。[support_iff](GuessCertificate.lean#L14) 还允许 $`G_j`$ 的系数取任意实数，并把 $`D_s`$ 换成一般凹读数之和。

## 证明链

1. 令 $`\lambda_k=k(r_k-r_{k+1})`$。[逐项望远镜](PrefixLayers.lean#L66)得 $`r=\sum_k\lambda_k u^{(k)}`$，[权重非负且和为一](PrefixLayers.lean#L94)。由[前缀恒等式](PrefixLayers.lean#L82)，$`G_j=\sum_k\lambda_k\min(j/k,1)`$；[最优性](PrefixLayers.lean#L111)说明任意至多 $`j`$ 个位置的总质量都不超过它。允许 $`j=0`$、$`j>n`$、相等项和零项。
2. 任意 $`f`$ 在 $`[0,1]`$ 凹且 $`f(0)=0`$，逐坐标用 [Jensen](PrefixLayers.lean#L134) 得 $`\sum_i f(r_i)\ge\sum_k\lambda_k k f(1/k)`$。
3. 对 $`[0,\infty)`$ 上任意非减凹函数 $`\varphi`$，[透视](Discovery.lean#L27) $`x\mapsto x\varphi(s/x)`$ 在 $`x=0`$ 取零后仍凹。证明直接用 $`x(s/x)\le s`$，无需在零点求导。于是[下界](Discovery.lean#L78)为 $`\sum_k\lambda_k\varphi(ks)`$。取 $`\varphi(t)=1-e^{-t}`$ 得[指数特例](Discovery.lean#L111)，包括 $`s=0`$。

## 来源与重放

本辑直接写成 Lean 证明，无外部题库公理。使用 Lean 4.36.0 和 [Mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，关键调用：[有限 Jensen](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Jensen.lean#L72)、[指数凸性](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean#L62)。[核验记录](verification.json)含版本、源码摘要、声明、公理、证明引用及重放结果；[检查源](Check.lean)只审查编译结果，不参与数学证明。

将环境变量 `LEAN_PROJECT_ROOT` 指向已用该提交构建 Mathlib 的 Lean 项目根目录。在本目录用 PowerShell 执行：

~~~powershell
$src = (Resolve-Path .).Path
$pkg = (Resolve-Path (Join-Path $env:LEAN_PROJECT_ROOT '.lake/packages')).Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/layerscheck') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  foreach ($m in 'PrefixLayers','Discovery','GuessCertificate') {
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src -o "$m.olean" "$src/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/Check.lean"
  if ($LASTEXITCODE) {throw 'Check'}
} finally {Pop-Location}
~~~

`leanchecker` 重放三个证明模块；依赖使用已编译的 Mathlib，不重编整个库。声明数含定义及编译器生成项。
