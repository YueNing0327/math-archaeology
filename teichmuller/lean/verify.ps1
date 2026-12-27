#requires -Version 7.0
param(
    [string]$Packages = (Join-Path $PSScriptRoot ".lake/packages"),
    [string]$LeanBin = '',
    [ValidateRange(1,8)][int]$Jobs = 1,
    [string]$Resume = ''
)
$ErrorActionPreference = 'Stop'
$arguments = @('-B', '-X', 'utf8', (Join-Path $PSScriptRoot 'verify.py'),
    '--packages', $Packages, '--jobs', $Jobs)
if ($LeanBin) { $arguments += @('--bin', $LeanBin) }
if ($Resume) { $arguments += @('--resume', $Resume) }
& python @arguments
if ($LASTEXITCODE -ne 0) { throw "Lean verification failed: exit $LASTEXITCODE" }
