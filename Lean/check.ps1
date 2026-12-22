$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot
$localBin = Join-Path $PSScriptRoot "../tmp/lean/lean-4.36.0-windows/bin"
if (Test-Path -LiteralPath $localBin) {
  $env:Path = (Resolve-Path $localBin).Path + ";" + $env:Path
}
$env:LEAN_NUM_THREADS = '2'
& lake build
if ($LASTEXITCODE -ne 0) { throw "lake build failed ($LASTEXITCODE)" }
$env:LEAN_PATH = (& lake env powershell.exe -NoProfile -Command '$env:LEAN_PATH')
if ($LASTEXITCODE -ne 0 -or !$env:LEAN_PATH) { throw "Missing LEAN_PATH" }
$modules = Get-ChildItem -LiteralPath Ribbon -File -Filter '*.lean' | Sort-Object Name
foreach ($src in $modules) {
  $module = "Ribbon." + $src.BaseName
  & leanchecker --verbose $module
  if ($LASTEXITCODE -ne 0) { throw "$module failed ($LASTEXITCODE)" }
  Write-Output "PASS $module"
}
Write-Output "Replayed $($modules.Count) proof modules in separate processes."

