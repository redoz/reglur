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
    $controls = "$bin/conformance$ext"
    $controlDriver = "$bin/compatibility$ext"
    $output = '.lake/build/controls'
    function Audit-Control($expected, $mode, [string[]]$selection) {
        $log = & $controls audit $output @selection $controlDriver --control $mode
        if ($LASTEXITCODE -ne $expected) { throw "Unexpected audit status $LASTEXITCODE for $mode. $log" }
        Get-Content -Raw "$output/audit.json" | ConvertFrom-Json
    }
    $race = @('--scenario', 'Admission.race', '--mode', 'compare')
    $log = & $controls run --scenario Admission.single --only Competing $controlDriver --control double
    if ($LASTEXITCODE -ne 0 -or !($log -match '1 scenarios, 1 passed')) {
        throw "The other scenario with the same title ran: $log"
    }
    $log = & $controls run --tag race $controlDriver --control double
    if ($LASTEXITCODE -ne 1 -or !($log -match '-001\)')) { throw "Missing race failure: $log" }
    $log = & $controls laws --seed 1 --law Admission.unwind
    if ($LASTEXITCODE -ne 0 -or !($log -match '1 laws, 1 scenarios')) { throw "Incorrect model selection: $log" }
    $log = & $controls laws --law Admission.unwind --seed 1 $controlDriver --control wrong
    if ($LASTEXITCODE -ne 1 -or !($log -match '-L4\)') -or !($log -match '1 laws, 1 scenarios')) {
        throw "The law run lost the seed's original position: $log"
    }
    $log = & $controls reach --exclude-tag race --models 0
    if ($LASTEXITCODE -ne 0 -or !($log -match '1 selected scenarios')) { throw "Incorrect model baseline: $log" }
    $places = '.lake/build/selected-places.txt'
    $log = & $controls reach --tries 0 --exclude-tag race --places $places --with $controlDriver --control probes
    if ($LASTEXITCODE -ne 0 -or !($log -match '1 written scenarios') -or !($log -match '40 random scenarios') -or
        (Get-Content $places -Raw).Trim() -ne 'single') { throw "Excluded race reached the driver: $log" }
    $log = & $controls reach --tag race --tries 0 --places $places --with $controlDriver --control probes
    if ($LASTEXITCODE -ne 0 -or !($log -match '0 random scenarios') -or
        ((Get-Content $places) -join ',') -ne 'group,single') { throw "The race did not reach both probes: $log" }
    foreach ($command in 'run','laws','reach') {
        $with = @(if ($command -eq 'reach') { '--with' })
        $log = & $controls $command --tag race --exclude-tag race @with $controlDriver --control first 2>&1
        if ($LASTEXITCODE -ne 2 -or !($log -match 'no cases selected')) { throw "Empty selection for ${command}: $log" }
    }
    $identity = @('--implementation-revision','release-3','--dependency-digest','sha256:example')
    $identified = Audit-Control 0 first ($race + $identity)
    $record = ".reglur/runs/$($identified.run)/$($identified.attempts[0].run).json"
    $manifest = Get-Content -Raw (Join-Path (Split-Path $record) 'manifest.json') | ConvertFrom-Json
    $savedEdition = (Get-Content -Raw $record | ConvertFrom-Json).recording.edition
    foreach ($edition in $identified.edition,$manifest.edition,$savedEdition) {
        if ($edition.implementation.revision -ne 'release-3' -or $edition.implementation.dependencyDigest -ne 'sha256:example') {
            throw 'SUT identity missing from the audit, manifest, or recording.'
        }
    }
    $page = Get-Content -Raw "$output/audit.html"
    if (!$page.Contains('release-3') -or !$page.Contains('sha256:example') -or $identified.revision -eq 'release-3') {
        throw 'SUT identity missing or confused with the generator revision.'
    }
    $log = & $controls replay $record @identity $controlDriver --control first
    if ($LASTEXITCODE -ne 0 -or $log[-1] -ne 'reproduced') { throw "Same implementation rejected: $log" }
    foreach ($change in @(@('--implementation-revision','release-4'), @('--dependency-digest','new'))) {
        $log = & $controls replay $record @identity @change $controlDriver --control first 2>&1
        if ($LASTEXITCODE -ne 2 -or !($log -match 'dependency digest changed')) { throw "Drift accepted: $log" }
    }
    $log = & $controls replay $record $controlDriver --control first 2>&1
    if ($LASTEXITCODE -ne 2 -or !($log -match 'dependency digest changed')) { throw "Missing identity accepted: $log" }
    $log = & $controls replay $record --against-current --implementation-revision release-4 $controlDriver --control first
    if ($LASTEXITCODE -ne 0 -or !($log -match 'Regression check')) { throw "Regression check failed: $log" }
    $log = & $controls replay $record --dependency-digest ' ' @identity $controlDriver --control first 2>&1
    if ($LASTEXITCODE -ne 2 -or !($log -match 'blank dependency digest')) { throw "Blank digest accepted: $log" }
    Write-Host 'Selection and replay checks passed: original positions, search probes, SUT revision, and dependency drift.'
    $family = @('--family','Admission.competitions','--param','count=2')
    $log = & $controls run @family $controlDriver --control second
    if ($LASTEXITCODE -or !($log -match '1 scenarios, 1 passed, 0 failed, 4 steps')) { throw "Row selection: $log" }
    $log = & $controls reach @family --models 0
    if ($LASTEXITCODE -or !($log -match '1 reached by the 1 selected scenarios') -or
        !($log -match 'Run registered callbacks')) { throw "Goal selection: $log" }
    $log = & $controls reach @family --tries 0 --with $controlDriver --control probes
    if ($LASTEXITCODE -or !($log -match '1 family rows')) { throw "Driver baseline: $log" }
    foreach ($pass in 'compare','laws') {
        $options = $family + @('--mode',$pass)
        if ($pass -eq 'laws') { $options += @('--law','Admission.oneWinner') }
        $audit = Audit-Control 1 double $options
        $attempt = $audit.attempts[0]
        if ($attempt.position -ne 44 -or $attempt.origin.row.family -ne 'Admission.competitions' -or
            $attempt.origin.row.parameters[0][1] -ne '2' -or $attempt.observations.Count -ne 3 -or
            (Get-Content -Raw "$output/index.html").Contains('Admission.competitions (count=')) {
            throw 'Lost the position or parameters of a family row, or printed it as a scenario.'
        }
        $file = ".reglur/runs/$($audit.run)/$($attempt.run).json"
        $digest = (Get-FileHash $file).Hash
        $log = & $controls replay $file --reduce $controlDriver --control double
        if ($LASTEXITCODE -ne 1 -or !($log -match '1 of 3 steps retained') -or
            !($log -match 'quickly do') -or !($log -match 'together do') -or
            @($log -match '^ +acquire ').Count -ne 2 -or ($log -match '^ +register ') -or
            (Get-FileHash $file).Hash -ne $digest) { throw "Lost the race while reducing $pass`: $log" }
        $log = & $controls replay $file --reduce $controlDriver --control first
        if ($LASTEXITCODE -ne 0 -or ($log -match 'steps retained')) { throw 'Reduced an absent disagreement.' }
    }
    Write-Host 'Family selection, semantic goals and reduction of both kinds of race failure passed.'
    $outside = '.lake/build/outside.json'
    $clause = @{ target='Admission.oneWinner'; title='One ticket'; statement='Only one grant.'; suite='UI'; groups=@('claims') }
    $test = @{ suite='UI'; group='claims'; name='A < B'; outcome='passed'; source='https://example.org/claims#L1' }
    function Write-Outside($results) {
        @{ clauses=@($clause); results=@($results) } | ConvertTo-Json -Depth 6 | Set-Content $outside
    }
    $attached = $race + @('--external',$outside)
    foreach ($case in @(@('passed',0), @('skipped',2), @('failed',1))) {
        $test.outcome = $case[0]
        Write-Outside @($test)
        $report = Audit-Control $case[1] first $attached
        $html = Get-Content -Raw "$output/audit.html"
        if ($report.driverStatus -ne 0 -or $report.externalStatus -ne $case[1] -or
            $report.external.results[0].name -ne $test.name -or !$html.Contains('A &lt; B') -or
            !$html.Contains($test.source) -or ($report.requirements | Where-Object { $_.evaluations -or $_.inspections })) {
            throw 'External results must be published separately from SUT checks and output inspections.'
        }
    }
    $test.outcome = 'passed'
    Write-Outside @(($test + @{id='left'}), ($test + @{id='right'}))
    $gap = Audit-Control 2 first ($attached + @('--require-evidence','Admission.oneWinner'))
    if ($gap.external.results.Count -ne 2 -or !($gap.problems -match 'Admission.oneWinner')) {
        throw 'Parameterised tests lost their identities or concealed a gap.'
    }
    # Keep the wildcard quoted at the native call. On Unix a splatted * expands to file names.
    $log = & $controls audit $output @attached --require-driver '*' $controlDriver --control double
    if ($LASTEXITCODE -ne 1) { throw "A missing driver check hid the disagreement: $log" }
    $failed = Get-Content -Raw "$output/audit.json" | ConvertFrom-Json
    foreach ($requirement in $failed.requirements) {
        if (!($failed.problems -match [regex]::Escape($requirement.id))) {
            throw "Missing evidence obligation for $($requirement.id)"
        }
    }
    $null = Audit-Control 0 first @('--tag','race','--law','Admission.oneWinner','--require-driver','Admission.oneWinner')
    $digest = (Get-FileHash "$output/audit.json").Hash
    $unsafe = $test.Clone()
    $unsafe.source = 'javascript:void(0)'
    $unmapped = $test.Clone()
    $unmapped.group = 'other'
    foreach ($invalid in @(@(), @($test,$test), @($test + @{id=''}), @($unsafe), @($unmapped))) {
        Write-Outside $invalid
        $log = & $controls audit $output @attached $controlDriver --control first 2>&1
        if ($LASTEXITCODE -ne 2 -or (Get-FileHash "$output/audit.json").Hash -ne $digest) {
            throw "Accepted an invalid attachment: $log"
        }
    }
    Write-Host 'External test identities, source links, outcomes and evidence obligations passed.'
    $first = Audit-Control 0 first $race
    $attempt = $first.attempts[0]
    if ($attempt.observations.Count -ne 2 -or $attempt.observations[0].request.Count -ne 2 -or
        !$attempt.observations[0].together -or $attempt.observations[1].together) {
        throw 'The race lost its group boundary.'
    }
    $saved = ".reglur/runs/$($first.run)/$($attempt.run).json"
    $private = Split-Path $saved
    $journal = @(Get-Content "$private/events.jsonl" | ConvertFrom-Json)
    $ranges = @(Get-Content "$private/index.json" -Raw | ConvertFrom-Json)
    $marker = Get-Content "$private/complete.json" -Raw | ConvertFrom-Json
    $acquired = $journal[2].event.observed
    if ($ranges.Count -ne 1 -or $ranges[0].run -ne $attempt.run -or $ranges[0].first -ne 1 -or
        $ranges[0].last -ne $journal.Count -or $marker.events.checksum -ne $journal[-1].cursor.checksum -or
        $acquired.after.execution -ne $journal[4].event.observed.before.execution -or
        $acquired.snapshots[$acquired.after.execution].ticket -ne "ticket-$($attempt.run)") {
        throw 'Private evidence lost the attempt range or a shared snapshot.'
    }
    foreach ($case in @(@('second',0), @('double',1), @('late',1))) {
        $log = & $controls replay $saved $controlDriver --control $case[0]
        if ($LASTEXITCODE -ne $case[1]) { throw "Incorrect replay of $($case[0]): $log" }
    }
    $late = Audit-Control 1 late $race
    if ($late.attempts[0].observations[1].returned -ne $true) { throw 'Missing second response after race.' }
    $single = Audit-Control 0 first @('--scenario', 'Admission.single', '--law', 'Admission.unique')
    foreach ($attempt in $single.attempts) {
        $saved = ".reglur/runs/$($single.run)/$($attempt.run).json"
        $log = & $controls replay $saved --repeat 2 $controlDriver --control first
        if ($LASTEXITCODE -ne 0 -or $log[-1] -ne 'reproduced') { throw "Ticket was not rebound: $log" }
    }
    foreach ($mode in 'missing','duplicate','stale') {
        $invalid = Audit-Control 2 $mode $race
        if ($invalid.attempts[0].observations.Count -ne 0) { throw "Accepted an invalid $mode report." }
    }
    $history = Audit-Control 1 mixed @('--seed','1','--seed','2')
    $row = $history.requirements | Where-Object id -eq 'Admission.unwind'
    $broken = @($row.evaluations | Where-Object result -eq 'broken')
    $law = $history.attempts | Where-Object run -eq $broken[0].run
    $step = $law.observations[3]
    if ($broken.Count -ne 1 -or $broken[0].step -ne 4 -or $broken[0].scenario -ne 'Seed 1' -or
        $broken[0].actual -ne $true -or $broken[0].expected -ne $true -or
        $step.request -ne 'schedule' -or $step.unvisited[0] -ne 'C03' -or
        ($step.after.execution.callbacks -join ',') -ne '2,3,1' -or
        ($step.prediction.sightings.execution.callbacks -join ',') -ne '3,2,1' -or
        $law.unobservedSteps -ne 1 -or $history.attempts[3].outcome -ne 'interrupted') {
        throw 'Missing observer-only violation, skipped tail, or later interruption.'
    }
    $saved = ".reglur/runs/$($history.run)/$($law.run).json"
    $page = Get-Content -Raw "$output/audit.html"
    if (!$page.Contains("href=`"#$($law.run)-4`"") -or $page.Contains('index.html#step-eed')) {
        throw 'A generated check did not link to its observation.'
    }
    $log = & $controls replay $saved --repeat 2 $controlDriver --control wrong
    if ($LASTEXITCODE -ne 1 -or $log[-1] -ne 'reproduced') { throw "Violation did not replay: $log" }
    $log = & $controls replay $saved --repeat 2 $controlDriver --control flaky
    if ($LASTEXITCODE -ne 1 -or $log[-1] -ne 'intermittent') { throw "Expected intermittent violation: $log" }
    $focused = Audit-Control 1 wrong @('--mode','laws','--seed','1','--law','Admission.unwind','--redact','callbacks')
    if ($focused.checks[1].selected -ne 1 -or $focused.checks[1].code -ne 'C02' -or
        $null -ne $focused.attempts[0].observations[3].after.execution.callbacks) {
        throw 'Incorrect original check number or disclosure of a private field.'
    }
    $null = Audit-Control 2 first @('--tag','race','--require-specific')
    $groupSelection = @('--tag','race','--mode','laws','--require-group','--law')
    $uncovered = Audit-Control 2 first ($groupSelection + 'Admission.unique')
    if (!($uncovered.problems -match 'no readable group check')) { throw 'An invariant covered a group.' }
    foreach ($case in @(@('first',0), @('second',0), @('double',1))) {
        $group = Audit-Control $case[1] $case[0] ($groupSelection + 'Admission.oneWinner')
        $steps = $group.attempts[0].observations
        $rule = $group.requirements | Where-Object id -eq 'Admission.oneWinner'
        if (($steps[0].groupChecks -join ',') -ne 'C04' -or $rule.modelChecks -ne 1 -or
            $rule.evaluations.Count -ne 1 -or $rule.evaluations[0].step -ne 1 -or
            !((Get-Content -Raw "$output/audit.html").Contains('Group checks: C04'))) {
            throw 'The audit lost the group check or attributed it to a later request.'
        }
    }
    $many = Audit-Control 1 series @('--mode','laws')
    $private = ".reglur/runs/$($many.run)"
    $page = Get-Content -Raw "$output/audit.html"
    $violations = @($many.attempts | Where-Object outcome -eq 'violation')
    if ($violations.Count -ne 40 -or (Test-Path "$private/rows") -or !$page.Contains('First three passes')) {
        throw 'Expected a sampled audit of forty violations and no temporary files.'
    }
    foreach ($check in $many.checks) {
        $row = $many.requirements | Where-Object id -eq $check.requirement
        $expected = foreach ($attempt in $many.attempts) {
            foreach ($step in $attempt.observations) {
                foreach ($evaluation in $step.results) {
                    if ($evaluation.check -eq $check.code) {
                        "$($attempt.run):$($step.step):$($evaluation.result)"
                    }
                }
            }
        }
        foreach ($entry in $check,$row) {
            $saved = $entry.evaluations | ForEach-Object { "$($_.run):$($_.step):$($_.result)" }
            if (($saved -join ',') -ne ($expected -join ',')) {
                throw "Exported results lost or reordered observations for $($check.code)."
            }
        }
    }
    foreach ($attempt in $violations) {
        $anchor = "$($attempt.run)-4"
        if (!$page.Contains("href=`"#$anchor`"") -or !$page.Contains("id=`"$anchor`"") -or
            !(Test-Path "$private/$($attempt.run).json")) {
            throw "Missing violation or replay for $anchor."
        }
    }
    foreach ($case in @(@('first',2), @('double',1))) {
        $log = & $controls audit "$output/audit.json" @race $controlDriver --control $case[0] 2>&1
        if ($LASTEXITCODE -ne $case[1] -or !($log -match 'Audit incomplete')) {
            throw "An export failure changed the verdict: $log"
        }
    }
    Write-Host 'Conformance checks passed: grouped replay, observer-only fault, partial run, selection, redaction, and streamed export.'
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
