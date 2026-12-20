param([switch]$Independent)

$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $lake = if (Get-Command lake -ErrorAction SilentlyContinue) { 'lake' }
            else { Join-Path $HOME '.elan/bin/lake' }
    & $lake build
    if ($LASTEXITCODE) { throw 'Could not build the rulebook and driver.' }

    function Check-Book($spec, $subject) {
        & $spec laws
        if ($LASTEXITCODE) { throw 'The rules broke a law.' }
        & $spec run $subject
        if ($LASTEXITCODE) { throw 'Reglur disagreed with its rulebook.' }
        & $spec laws $subject
        if ($LASTEXITCODE) { throw 'Reglur broke a law.' }
    }

    $bin = Join-Path $PSScriptRoot '.lake/build/bin'
    $ext = if ($IsWindows) { '.exe' } else { '' }
    & "$bin/spec$ext" report reglur.html
    if ($LASTEXITCODE) { throw 'Could not publish the HTML rulebook.' }
    Check-Book "$bin/spec$ext" "$bin/subject$ext"
    $files = Get-ChildItem ../examples/*/*.rulebook.json -File
    & "$bin/compatibility$ext" "$bin/spec$ext" "$bin/subject$ext" @($files.FullName)
    if ($LASTEXITCODE) { throw 'Compatibility checks failed.' }
    & "$bin/compatibility$ext" --tally "$bin/tally$ext"
    if ($LASTEXITCODE) { throw 'Tally interoperability failed.' }
    if ($Independent) {
        & $lake -d independent build
        if ($LASTEXITCODE) { throw 'Could not build independent executables.' }
        $other = Join-Path $PSScriptRoot 'independent/.lake/build/bin'
        & "$bin/compatibility$ext" "$other/candidate$ext" "$bin/subject$ext"
        if ($LASTEXITCODE) { throw 'Independent rulebook interoperability failed.' }
        & "$bin/compatibility$ext" --tally "$other/candidateTally$ext"
        if ($LASTEXITCODE) { throw 'Independent Tally interoperability failed.' }
    }
    $conflict = & "$bin/spec$ext" laws --only 'Report a conflict' "$bin/subject$ext" --first-only
    if ($LASTEXITCODE -ne 1 -or !($conflict -match 'the law: Report a conflict')) {
        throw "Expected a conflict when the driver ignored the second requirement. Got: $conflict"
    }
    Write-Host 'Negative check passed: Reglur caught a resolver that ignores later requirements.'
    Check-Book "$bin/shop$ext" "$bin/shopDriver$ext"

    # A broken driver must give a specific counterexample, not just a nonzero exit.
    $bad = & "$bin/shop$ext" laws --only 'twenty lines' "$bin/shopDriver$ext" --ignore-bounds
    if ($LASTEXITCODE -ne 1 -or !($bad -match '^BROKEN  twenty lines fit;')) {
        throw "Expected a failure on the twenty-first line. Got: $bad"
    }
    Write-Host 'Negative check passed: Reglur caught the missing upper bound.'
    # The last driver is expected to return 1. Do not expose it as the suite's exit status.
    exit 0
} finally {
    Pop-Location
}
