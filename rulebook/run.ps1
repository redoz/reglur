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
    $site = Join-Path $PSScriptRoot '.lake/build/site'
    New-Item -ItemType Directory -Force $site | Out-Null
    if (Get-Command typst -ErrorAction SilentlyContinue) {
        & "$bin/spec$ext" report --typst .lake/build/reglur.typ
        if ($LASTEXITCODE) { throw 'Could not generate the Typst rulebook.' }
        typst compile --ignore-system-fonts .lake/build/reglur.typ reglur.pdf
        if ($LASTEXITCODE) { throw 'Could not publish the PDF rulebook.' }
        Copy-Item reglur.pdf "$site/index.pdf"
    } else {
        Remove-Item "$site/index.pdf" -ErrorAction SilentlyContinue
        Write-Warning 'Typst is unavailable. The PDF will not be refreshed.'
    }
    & "$bin/spec$ext" report reglur.html
    if ($LASTEXITCODE) { throw 'Could not publish the HTML rulebook.' }
    Check-Book "$bin/spec$ext" "$bin/subject$ext"
    & "$bin/audit$ext" $site "$bin/subject$ext"
    if ($LASTEXITCODE) { throw 'Conformance audit failed.' }
    $report = Get-Content -Raw "$site/audit.json" | ConvertFrom-Json
    $total = $report.requirements | Where-Object id -eq 'ReglurSpec.Commands.differsFromTotal'
    if ($total.modelChecks -ne 2 -or $total.evaluations.Count -ne 2 -or
        ($total.evaluations.expected -ne 'scenarioFailed') -or
        ($total.modelResults.scenario -join ',') -ne ($total.evaluations.scenario -join ',')) {
        throw 'Only the two incorrect totals should test the rule for an incorrect total.'
    }
    $fault = Join-Path $PSScriptRoot '.lake/build/fault'
    Remove-Item "$fault/audit.json" -ErrorAction SilentlyContinue
    $null = & "$bin/audit$ext" $fault "$bin/subject$ext" --first-only
    if ($LASTEXITCODE -ne 1) { throw 'Expected the audit to catch the faulty resolver.' }
    $report = Get-Content -Raw "$fault/audit.json" | ConvertFrom-Json
    $conflicts = $report.requirements | Where-Object id -eq 'ReglurSpec.Decisions.conflict'
    $broken = @($conflicts.evaluations | Where-Object result -eq 'broken')
    if ($report.driverStatus -ne 1 -or $broken.Count -ne 1 -or
        $broken[0].step -ne 1 -or $broken[0].expected -ne 'conflict' -or $broken[0].actual -ne 'includeChapter') {
        throw 'The audit lost the conflicting requirements or the actual response.'
    }
    $model = @($conflicts.modelResults | Where-Object {
        $_.scenario -eq $broken[0].scenario -and $_.step -eq $broken[0].step -and $_.check -eq $broken[0].check
    })
    if ($model.Count -ne 1 -or $model[0].result -ne 'kept') {
        throw 'The faulty resolver must not change the result of the corresponding model check.'
    }
    Write-Host 'Negative check passed: audit traced the faulty resolver to its requirement and responses.'
    $interrupted = Join-Path $PSScriptRoot '.lake/build/interrupted'
    $null = & "$bin/audit$ext" $interrupted "$bin/compatibility$ext" --mixed
    if ($LASTEXITCODE -ne 2) { throw 'Expected an incomplete audit for unreadable replies.' }
    $report = Get-Content -Raw "$interrupted/audit.json" | ConvertFrom-Json
    $results = @($report.requirements.evaluations | Where-Object { $_ })
    if ($report.driverStatus -ne 2 -or $results.Count -ne 3 -or ($results.result -ne 'unreadable')) {
        throw 'The audit must distinguish unreadable replies from completed checks.'
    }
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
    & "$bin/courses$ext" laws
    if ($LASTEXITCODE) { throw 'The online course model broke a law.' }
    & "$bin/compatibility$ext" --exchange "$bin/exchange$ext"
    if ($LASTEXITCODE) { throw 'Online course interoperability failed.' }
    $conflict = & "$bin/spec$ext" laws --only 'report a conflict' "$bin/subject$ext" --first-only
    if ($LASTEXITCODE -ne 1 -or !($conflict -match 'the law: .*must report a conflict\.')) {
        throw "Expected a conflict when the driver ignored the second requirement. Got: $conflict"
    }
    Write-Host 'Negative check passed: Reglur caught a resolver that ignores later requirements.'
    Check-Book "$bin/validation$ext" "$bin/validator$ext"

    # A broken driver must give a specific counterexample, not just a nonzero exit.
    $bad = & "$bin/validation$ext" laws --only 'twenty seats' "$bin/validator$ext" --ignore-bounds
    if ($LASTEXITCODE -ne 1 -or !($bad -match '^BROKEN  Twenty seats fit;')) {
        throw "Expected a failure on the twenty-first seat. Got: $bad"
    }
    Write-Host 'Negative check passed: Reglur caught the missing upper bound.'
    # The last driver is expected to return 1. Do not expose it as the suite's exit status.
    exit 0
} finally {
    Pop-Location
}
