# 双钟对偶：有限证书、连续钟与精确预算

本目录证明[原稿](../Duality.md)的三种锐界。给定互信息 $`t\ge0`$，[不限标号数式 (1)](Unrestricted.lean#L63)为

```math
\sup H^*=J^{-1}(t)=\inf_{0<s<1}\frac{t+\log\Gamma(1-s)-s\gamma}{s}.
```

正 $`t`$ 时[有限模型严格不可达](Unrestricted.lean#L27)，但[每个充分大的标号数](Unrestricted.lean#L37)都可用正权有限模型、均匀输出边际、**精确** $`t`$ 逼近。逆函数在非负数上[唯一](GlobalInverse.lean#L81)。

[固定边际式 (4)](Legendre.lean#L99)同时给出两个极值：对给定 $`p`$，固定 $`d=H(X\mid C)`$ 时 $`H-H^*`$ 的下确界为 $`J_p(d)`$；固定 $`t=I(C;X)`$ 时 $`H^*`$ 的上确界为 $`J_p^{-1}(t)`$。这里 $`p`$ 的零坐标已删除，$`H=H(p)`$。对任意标号数 $`n\ge1`$，[式 (2)](FixedAlphabet.lean#L108)允许边际不均匀、甚至有零坐标，上下确界均由均匀边际给出。

[有限逼近](ExactFrontier.lean#L148)只放宽费用，不放宽任一边际坐标和指定的 $`d`$；[固定互信息版本](Legendre.lean#L122)也保持 $`t`$ 精确。两端点[有有限见证](StrictGap.lean#L87)，内部预算在固定正边际下[有限模型严格不可达](StrictGap.lean#L74)。

## 从有限得分到两钟互换

- [有限得分检验](ScoreTest.lean#L36)只把 $`q_i>0`$ 的坐标纳入最大值。若 $`\mathbb E_c\max_i(\log q_i+Y_{ci})\le0`$ 对所有概率 $`q`$ 成立，则 $`\mathbb E Y_{C,X}\le H^*`$。[反向也精确](ExactScore.lean#L104)：对每个有限正权系统，存在通过检验的有界得分表，使收益恰为 $`H^*`$。证明分离有限分配图的凸包，再按行平移、截断，得到紧盒上的最大值。
- [有限两侧证书](GibbsLedger.lean#L131)保留交换前后的相对熵余量，区间宽度等于种子超支与得分缺口之和。可直接代入指定的 $`p,d`$，无须输入最优配平点。
- [实际的连续钟](MaxStable.lean#L40)来自分布函数 $`\exp(-e^{-x})`$ 的有限独立乘积，按自身均值居中。由尾界证明可积，再由盒子概率得到[最大稳定性](MaxStable.lean#L111)。把样本按每条记录的胜者划分，条件均值仍通过检验；交叉熵取等给出[胜者的精确边际](FiniteClock.lean#L121)。[最大值和胜者公式](Corollaries.lean#L18)同时给出。由此得到[连续分账式 (8)](ClockLedger.lean#L145)。
- **不取闭包就能交换两笔预算。** [有限互换定理](ExactBudget.lean#L127)：$`d,b\ge0`$ 时，存在正权有限模型，边际为 $`p`$、条件熵为 $`d`$、$`H^*\ge b`$，当且仅当同边际下存在条件熵为 $`b`$、$`H^*\ge d`$ 的模型。互换先产生一侧不等式；再将部分记录细分到显示标号的程度，保留全部得分并准确回调条件熵。

## 为什么没有丢失锐性

记 $`L(z,s)=\mathbb E\log\sum_i e^{z_i+sG_i}`$。由有限种子与相对熵分账，任何系统都满足
$`\langle p,z\rangle+H^*+sd\le L(z,s)`$。反向在一个可数稠密的 softmax 族中取有限前缀的最佳响应，用控制收敛证明[其上确界正是这个连续支撑函数](Support.lean#L105)。与有限互换结合，得到[倒数恒等式](Support.lean#L139)。

为锁定边际，给概率坐标加一条共同平移方向，使[证书凸域](BoundaryRegion.lean#L44)有内部。分离后将平移量归零，就得到[固定 $`p,d`$ 无隙](ExactFrontier.lean#L136)。[配平点存在](Balanced.lean#L126)、[零和归一后唯一](TiltGeometry.lean#L141)，且[满足指定边际](Balanced.lean#L135)。[参数式 (5) 与 (7)](ParametricDual.lean#L84)由积分余量和一阶导数给出，正斜率唯一，不假定配平点对参数的光滑性。

[式 (6) 的配平值](Balanced.lean#L115)与[零和截距 $`z_{1/s}=z_s/s`$](EverySlope.lean#L14)分别给出。[每个 $`s>0`$ 的推论](Corollaries.lean#L61)在 $`n\ge2`$、$`p_i>0`$ 时证明 $`0<F'_p(s)<H`$ 且

```math
J_p(F'_p(s))=sF'_p(s)-F_p(s)=H-F'_p(1/s).
```

## 放开标号数

1. 由变换后的指数密度和 Gamma 导数，证明[钟的均值就是欧拉常数](ClockMoment.lean#L53)，并计算[完整指数矩](ClockMoment.lean#L72)，不是另设矩公式。
2. [严格 Jensen](StrictJensen.lean#L55)与[收敛](ClockLimit.lean#L52)覆盖整个 $`0<s<1`$。当 $`s\ge1/2`$ 时，不能直接依赖原指数变量的有限二阶矩。本证只在偏差项中作上截断，保留真实样本均值作分母。以负二阶矩控制倒数，得到[定量单侧估计](ClockLimit.lean#L15)，再先放大标号数、后解除截断。
3. [斜率控制](SlopeControl.lean#L64)先用配分值的缩放性控制所有大斜率，再用有限子覆盖控制有界区间；没有把极限直接移入共轭上确界。[Gamma 递推](GammaEdge.lean#L35)把对数 Gamma 分成凸项和严格凸的负对数，给出正 $`t`$ 时[唯一参数及导数公式](GlobalInverse.lean#L119)。

**覆盖边界。** 上述是式 (1)–(8) 的主要定理与端点、(10) 的得分检验。证明走有限转置和凸分离，不依赖文稿 (9)–(11) 的全部中间步骤。未核证 §5 的弱收敛分类、二阶 Hessian 公式或渐近展开。

## 重放

保留同级 [layerslean](../layerslean/README.md)、[ranklean](../ranklean/README.md)、[harmoniclean](../harmoniclean/README.md)、[softlean](../softlean/README.md) 四个源码目录。依赖 Lean 4.36.0 及 [Mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。[检查源](Check.lean)和[核验记录](verification.json)列明实际引用、逐声明公理、依赖与内核回放。将环境变量 `LEAN_PROJECT_ROOT` 指向按此版本构建的 Mathlib 项目根目录，在此目录用 PowerShell 执行：

~~~powershell
$src = (Resolve-Path .).Path
$layers = (Resolve-Path '../layerslean').Path
$rank = (Resolve-Path '../ranklean').Path
$harm = (Resolve-Path '../harmoniclean').Path
$soft = (Resolve-Path '../softlean').Path
$pkg = (Resolve-Path (Join-Path $env:LEAN_PROJECT_ROOT '.lake/packages')).Path
$lab = New-Item -ItemType Directory -Path (Join-Path $src '../lab/dualcheck') -Force
$build = New-Item -ItemType Directory -Path (Join-Path $lab.FullName ([guid]::NewGuid().ToString()))
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
$libs = Get-ChildItem $pkg -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'} | Where-Object {Test-Path $_}
$env:LEAN_PATH = (@($build.FullName) + @($libs)) -join [IO.Path]::PathSeparator
Push-Location $build.FullName
try {
  $r = 'FiniteLaw','RankReading','Priority','SortedLayer','Experiment','RankTheorem','SharpRank','Extrema','SeedCompression'
  $u = 'SoftChannel','PowerRows'
  $d = 'ScoreTest','Separation','ExactScore','GibbsLedger','MaxStable','FiniteClock','Swap','ExactBudget',
       'ClockLedger','Support','BoundaryRegion','ExactFrontier','ClockTangent','EdgeValues','Balanced',
       'Legendre','StrictGap','TiltGeometry','ParametricDual','Uniform','FixedAlphabet','EverySlope','ClockMoment',
       'SampleMean','StrictJensen','Truncation','ClockLimit','GammaEdge','GlobalInverse','SlopeControl',
       'Unrestricted','Corollaries'
  foreach ($m in (@('PrefixLayers') + $r + @('Fractional') + $u + $d)) {
    $base = if ($m -eq 'PrefixLayers') {$layers} elseif ($m -in $r) {$rank} elseif ($m -eq 'Fractional') {$harm} elseif ($m -in $u) {$soft} else {$src}
    lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $base -o "$m.olean" "$base/$m.lean"
    if ($LASTEXITCODE) {throw $m}
    leanchecker -v $m
    if ($LASTEXITCODE) {throw $m}
  }
  lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -R $src "$src/Check.lean"
  if ($LASTEXITCODE) {throw 'Check'}
} finally {Pop-Location}
~~~

共重放 45 个模块，其中本目录 32 个，不重编 Mathlib。声明数含自动生成项。
