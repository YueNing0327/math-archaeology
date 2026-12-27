#requires -Version 7.0
param(
    [string]$Packages = '',
    [string]$LeanBin = '',
    [ValidateRange(1,8)][int]$Jobs = 4,
    [ValidateSet('A','B','Both')][string]$Route = 'Both',
    [string]$Resume = ''
)
$ErrorActionPreference = 'Stop'
$arguments = @('-B', '-X', 'utf8', (Join-Path $PSScriptRoot 'verify.py'),
    '--jobs', $Jobs)
if ($Packages) { $arguments += @('--packages', $Packages) }
if ($LeanBin) { $arguments += @('--bin', $LeanBin) }
if ($Route -ne 'Both') { $arguments += ('--' + $Route.ToLowerInvariant()) }
if ($Resume) { $arguments += @('--resume', $Resume) }
& python @arguments
if ($LASTEXITCODE -ne 0) { throw "Lean verification failed: exit $LASTEXITCODE" }
