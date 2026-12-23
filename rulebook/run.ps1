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
    if (Get-Command typst -ErrorAction SilentlyContinue) {
        & "$bin/spec$ext" report --typst .lake/build/reglur.typ
        if ($LASTEXITCODE) { throw 'Could not generate the Typst rulebook.' }
        typst compile --ignore-system-fonts .lake/build/reglur.typ reglur.pdf
        if ($LASTEXITCODE) { throw 'Could not publish the PDF rulebook.' }
    } else {
        Write-Warning 'Typst is unavailable. The PDF will not be refreshed.'
    }
    & "$bin/spec$ext" report reglur.html
    if ($LASTEXITCODE) { throw 'Could not publish the HTML rulebook.' }
    Check-Book "$bin/spec$ext" "$bin/subject$ext"
    # Keep an independent deadline so a regression cannot hang this check.
    foreach ($case in @(
        @('run', '--stall-on-stop', 'did not exit within 1500 ms'),
        @('laws', '--fail-on-stop', 'driver exited with status')
    )) {
        $start = [Diagnostics.ProcessStartInfo]::new("$bin/spec$ext")
        $start.UseShellExecute = $false
        $start.RedirectStandardError = $true
        foreach ($arg in @($case[0], "$bin/subject$ext", $case[1])) { $start.ArgumentList.Add($arg) }
        $child = [Diagnostics.Process]::Start($start)
        try {
            $errors = $child.StandardError.ReadToEndAsync()
            if (!$child.WaitForExit(10000)) {
                $child.Kill($true)
                throw "Runner hung during $($case[1])"
            }
            if ($child.ExitCode -ne 2 -or !$errors.Result.Contains($case[2])) {
                throw "Unexpected shutdown result for $($case[1]): $($errors.Result)"
            }
        } finally { $child.Dispose() }
    }
    Write-Host 'Shutdown checks passed: bounded wait and nonzero driver exit.'
    $files = Get-ChildItem ../examples/*/*.rulebook.json -File
    & "$bin/compatibility$ext" "$bin/spec$ext" "$bin/subject$ext" @($files.FullName)
    if ($LASTEXITCODE) { throw 'Compatibility checks failed.' }
    & "$bin/compatibility$ext" --tally "$bin/tally$ext"
    if ($LASTEXITCODE) { throw 'Tally interoperability failed.' }
    $conflict = & "$bin/spec$ext" laws --only 'report a conflict' "$bin/subject$ext" --first-only
    if ($LASTEXITCODE -ne 1 -or !($conflict -match 'the law: .*must report a conflict\.')) {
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
