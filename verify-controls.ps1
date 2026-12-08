# SPDX-License-Identifier: MIT
[CmdletBinding()]
param(
    [Parameter(Mandatory)] [string] $Lean,
    [Parameter(Mandatory)] [string] $OutputDirectory
)

$ErrorActionPreference = 'Stop'
$positive = @'
import Spider.Graph
open Spider
example (F : List (VertexSet 5)) (h : F.Nodup)
    (hi : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = 3)
    (hm : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) :
    F.length ≤ (vertexStar 3 (.leaf (0 : Fin 5))).length :=
  graph_holroydTalbot (by decide) (by decide) (by decide) F h hi hm 0
'@
$negative = $positive.Replace('VertexSet 5', 'VertexSet 4').Replace('Fin 5', 'Fin 4')

foreach ($test in @(@{Name='Positive'; Source=$positive; ShouldPass=$true},
                    @{Name='Negative'; Source=$negative; ShouldPass=$false})) {
    $file = Join-Path $OutputDirectory ($test.Name + '.lean')
    Set-Content -LiteralPath $file -Value $test.Source -Encoding utf8NoBOM
    $lines = @(& $Lean --trust=0 -j1 -M256 $file 2>&1)
    $code = $LASTEXITCODE
    if ($test.ShouldPass) {
        if ($code -ne 0) { throw "The positive control failed: $($lines -join ' ')" }
        Write-Output 'Positive control accepted (m=5, r=3).'
    } else {
        if ($code -eq 0 -or ($lines -join ' ') -notmatch 'is false') {
            throw "The negative control did not reject the false rank proof: $($lines -join ' ')"
        }
        Write-Output 'Negative control rejected (m=4, r=3, outside the rank range).'
    }
}
