# SPDX-License-Identifier: MIT
[CmdletBinding()]
param(
    [string] $LeanBootstrap,
    [switch] $KeepBuild
)

$ErrorActionPreference = 'Stop'
if ($LeanBootstrap) { . (Resolve-Path -LiteralPath $LeanBootstrap).Path }
$lean = (Get-Command lean -CommandType Application).Source
$version = @(& $lean --version)
if ($LASTEXITCODE -ne 0 -or ($version -join ' ') -notmatch '^Lean \(version 4\.14\.0(?:,|\))') {
    throw 'Lean 4.14.0 is required.'
}
Write-Output $version

$modules = @('Finite','Counting','Enumeration','Circle','PairedCircle','Seats','Model',
             'Compression','Projection','Symmetry','Templates','Layer','OrbitCounting',
             'Theorem','Graph')
$sources = @($modules | ForEach-Object { "Spider/$_.lean" }) + @('Audit.lean')
$allowedImports = @('Init') + @($modules | ForEach-Object { "Spider.$_" })
$banned = '\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by)\b'
$standard = @('propext','Classical.choice','Quot.sound')
$auditNames = @('Config.independent_iff_edge','rank_vertexCard','normalize','endpoint_intersection',
    'Circle.count_intervals','Circle.paired_template_bound','sample_bound','paired_layer_bound',
    'orbit_rooted_star','orbit_unrooted_star','endpoint_family_bound','vertexStar_mem',
    'vertexStar_nodup','leaf_star_maximum','graph_holroydTalbot','minimum_maximal_independent_rank') |
    ForEach-Object { "Spider.$_" }

Push-Location -LiteralPath $PSScriptRoot
$previous = [Environment]::GetEnvironmentVariable('LEAN_PATH', 'Process')
$buildName = '.verify-' + [Guid]::NewGuid().ToString('N')
$build = Join-Path $PSScriptRoot $buildName
try {
    foreach ($source in $sources) {
        $text = Get-Content -Raw -LiteralPath $source
        if ($text -cmatch $banned) { throw "Forbidden token '$($Matches[1])' in $source." }
        foreach ($line in (Get-Content -LiteralPath $source)) {
            if ($line -match '^\s*import\s+(.+)$') {
                foreach ($dependency in ($Matches[1] -split '\s+')) {
                    if ($dependency -notin $allowedImports) { throw "Unexpected import '$dependency' in $source." }
                }
            }
        }
    }
    $allLean = @(Get-ChildItem -LiteralPath 'Spider' -File -Filter '*.lean' |
        ForEach-Object { 'Spider/' + $_.Name }) + @('Audit.lean')
    if (Compare-Object -ReferenceObject ($allLean | Sort-Object) -DifferenceObject ($sources | Sort-Object)) {
        throw 'The Lean source inventory differs from the module build list.'
    }
    $null = New-Item -ItemType Directory -Path $build
    $null = New-Item -ItemType Directory -Path (Join-Path $build 'Spider')
    [Environment]::SetEnvironmentVariable('LEAN_PATH', $build, 'Process')
    $timer = [Diagnostics.Stopwatch]::StartNew()
    foreach ($source in $sources) {
        $relativeOlean = [IO.Path]::ChangeExtension($source, '.olean')
        $olean = "$buildName/$relativeOlean"
        $lines = @(& $lean --trust=0 -j1 -M256 -o $olean $source 2>&1)
        $code = $LASTEXITCODE
        $diagnostic = $lines -join [Environment]::NewLine
        if ($code -ne 0 -or $diagnostic -match '(?im)\bwarning:') {
            throw "$source failed the clean build (exit $code). $diagnostic"
        }
        Write-Output "$source OK"
        if ($source -eq 'Audit.lean') {
            $seen = @()
            foreach ($line in $lines) {
                if ($line -match "^'([^']+)' depends on axioms: \[(.*)\]$") {
                    $seen += $Matches[1]
                    foreach ($axiomName in ($Matches[2] -split ',\s*')) {
                        if ($axiomName -notin $standard) { throw "Unexpected axiom: $axiomName" }
                    }
                    Write-Output $line
                } elseif ($line -match "^'([^']+)' does not depend on any axioms$") {
                    $seen += $Matches[1]
                    Write-Output $line
                }
            }
            if (Compare-Object -ReferenceObject ($auditNames | Sort-Object) -DifferenceObject ($seen | Sort-Object)) {
                throw 'The output has an incomplete or unexpected axiom inventory.'
            }
        }
    }
    & (Join-Path $PSScriptRoot 'verify-controls.ps1') -Lean $lean -OutputDirectory $buildName
    Write-Output ("Clean Lean build and controls passed in {0:N1} s." -f $timer.Elapsed.TotalSeconds)
    if ($KeepBuild) { Write-Output "Output retained in $buildName" }
} finally {
    [Environment]::SetEnvironmentVariable('LEAN_PATH', $previous, 'Process')
    if (!$KeepBuild -and (Test-Path -LiteralPath $build -PathType Container)) {
        $resolvedBuild = (Resolve-Path -LiteralPath $build).Path
        $resolvedRoot = (Resolve-Path -LiteralPath $PSScriptRoot).Path.TrimEnd('\')
        if ([IO.Path]::GetDirectoryName($resolvedBuild) -eq $resolvedRoot -and
            [IO.Path]::GetFileName($resolvedBuild) -match '^\.verify-[a-f0-9]{32}$') {
            Remove-Item -LiteralPath $resolvedBuild -Recurse -Force
        }
    }
    Pop-Location
}
