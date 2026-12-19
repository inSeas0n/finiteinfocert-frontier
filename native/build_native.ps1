#!/usr/bin/env pwsh
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

$repoRoot = Split-Path -Parent $PSScriptRoot
$src = Join-Path $repoRoot 'native\finiteinfo_core.cpp'
$outDir = Join-Path $repoRoot 'artifacts'
New-Item -ItemType Directory -Force -Path $outDir | Out-Null
$outDll = Join-Path $outDir 'finiteinfo_core.dll'

$vcvarsCandidates = @(
  'C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat',
  'C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat',
  'C:\Program Files\Microsoft Visual Studio\2022\Professional\VC\Auxiliary\Build\vcvars64.bat',
  'C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat'
)
$vcvars = $vcvarsCandidates | Where-Object { Test-Path $_ } | Select-Object -First 1
if (-not $vcvars) {
  throw 'MSVC vcvars64.bat not found on this machine.'
}

$tmpObjDir = Join-Path $env:TEMP ('fic_native_build_' + [System.Guid]::NewGuid().ToString('N').Substring(0, 8))
New-Item -ItemType Directory -Force -Path $tmpObjDir | Out-Null
try {
  $objPath = Join-Path $tmpObjDir 'finiteinfo_core.obj'
  $expPath = Join-Path $tmpObjDir 'finiteinfo_core.exp'
  $libPath = Join-Path $tmpObjDir 'finiteinfo_core.lib'
  $cmd = "`"$vcvars`" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /EHsc /W3 /MT /LD /Fo`"$objPath`" `"$src`" /Fe:`"$outDll`" /link /IMPLIB:`"$libPath`""
  cmd /c $cmd
  if ($LASTEXITCODE -ne 0) {
    throw "MSVC build failed with exit code $LASTEXITCODE"
  }
  $hash = (Get-FileHash -Algorithm SHA256 -Path $outDll).Hash.ToLowerInvariant()
  Write-Host "Built $outDll (sha256=$hash)"
} finally {
  Remove-Item -Recurse -Force $tmpObjDir -ErrorAction SilentlyContinue
}
