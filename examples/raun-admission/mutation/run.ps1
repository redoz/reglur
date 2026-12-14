<#
.SYNOPSIS
Mutation-tests Raun's admission logic with Stryker.NET, with the rulebook check as the only test.

.DESCRIPTION
See README.md beside this script. Nothing is written to either repository except build output
(bin, obj). Everything else goes to the scratch folder.

.PARAMETER RaunRoot
Where Raun is checked out. Nothing there is changed, and nothing is built there: its sources are
copied to the scratch folder and mutated there.

.PARAMETER Laws
Check with the laws alone (admission.exe laws) instead of comparing every answer (admission.exe run).

.PARAMETER Scratch
Where Stryker's output, the copy of Raun and the trace go.

.PARAMETER Concurrency
How many mutants Stryker tests at once. Each check starts four driver processes of its own.
#>
[CmdletBinding()]
param(
    [string] $RaunRoot = (Join-Path $PSScriptRoot '..\..\..\..\raun-admission'),
    [switch] $Laws,
    [string] $Scratch = (Join-Path $env:TEMP 'reglur-stryker'),
    [int] $Concurrency = 0
)

$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest

$check = if ($Laws) { 'laws' } else { 'run' }
$RaunRoot = (Resolve-Path $RaunRoot).Path
$example = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$testProject = Join-Path $PSScriptRoot 'Admission.Mutation\Admission.Mutation.csproj'
$config = Join-Path $PSScriptRoot 'stryker-config.json'
$copy = Join-Path $Scratch 'raun'
$output = Join-Path $Scratch $check
$trace = Join-Path $Scratch "$check-trace.txt"
$started = Get-Date

function Step([string] $text) { Write-Host "== $text" -ForegroundColor Cyan }

# --- The checker -------------------------------------------------------------------------------

$checker = Join-Path $example '.lake\build\bin\admission.exe'
if (-not (Test-Path $checker)) {
    Step 'Building admission.exe'
    Push-Location $example
    try { & (Join-Path $env:USERPROFILE '.elan\bin\lake.exe') build; if ($LASTEXITCODE -ne 0) { throw 'lake build failed.' } }
    finally { Pop-Location }
}

# --- A copy of Raun's sources ------------------------------------------------------------------
#
# Stryker compiles every mutant into one assembly. When one of them does not compile and Stryker
# cannot tell which, it gives up on the whole method ("safe mode") and marks all its mutants as
# compile errors. LaunchAsync has such a mutant: removing the `continue;` that ends its catch block
# leaves the local `refusedBy` unassigned (CS0165). Giving that local an initial value makes the
# mutant compile, and changes nothing else. Raun's own files are not to be touched, so the change
# is made in a copy, and the copy is what is mutated.

Step "Copying Raun's sources from $RaunRoot to $copy"
New-Item -ItemType Directory -Force $Scratch | Out-Null
robocopy (Join-Path $RaunRoot 'src') (Join-Path $copy 'src') /MIR /XD bin obj /NFL /NDL /NJH /NJS /NP | Out-Null
if ($LASTEXITCODE -ge 8) { throw "robocopy failed ($LASTEXITCODE)." }
foreach ($name in 'Directory.Build.props', 'Directory.Build.targets', 'Directory.Packages.props', 'nuget.config', 'global.json', '.editorconfig', 'README.md') {
    $from = Join-Path $RaunRoot $name
    if (Test-Path $from) { Copy-Item $from (Join-Path $copy $name) -Force }
}
New-Item -ItemType Directory -Force (Join-Path $copy '.config') | Out-Null
Copy-Item (Join-Path $RaunRoot '.config\dotnet-tools.json') (Join-Path $copy '.config\dotnet-tools.json') -Force

$runLoop = Join-Path $copy 'src\Raun\Running\RunLoop.cs'
$source = [IO.File]::ReadAllText($runLoop)
$declared = [regex]::Matches($source, '(?m)^(\s*)Type\? refusedBy;')
if ($declared.Count -eq 1) {
    # Same length in lines, so every line number in the report is a line number in Raun.
    $source = $source.Remove($declared[0].Index, $declared[0].Length).Insert($declared[0].Index, $declared[0].Groups[1].Value + 'Type? refusedBy = null;')
    [IO.File]::WriteAllText($runLoop, $source)
}
else {
    Write-Warning "Did not find 'Type? refusedBy;' exactly once in RunLoop.cs. Nothing was changed in the copy. Look below for LaunchAsync's mutants all being compile errors."
}

# Where LaunchAsync starts and ends. Stryker's spans count characters, not lines.
$head = [regex]::Match($source, '(?m)^    private async ValueTask LaunchAsync\(')
if (-not $head.Success) { throw 'RunLoop.cs has no "private async ValueTask LaunchAsync(".' }
$tail = [regex]::Match($source.Substring($head.Index), '(?m)^    \}\r?$')
if (-not $tail.Success) { throw 'Could not find where LaunchAsync ends.' }
$from = $head.Index
$to = $head.Index + $tail.Index + 5
$firstLine = ($source.Substring(0, $from) -split "`n").Count
$lastLine = ($source.Substring(0, $to) -split "`n").Count
Write-Host "LaunchAsync is lines $firstLine to $lastLine of RunLoop.cs (characters $from to $to)."

# --- Stryker -----------------------------------------------------------------------------------

Get-Process 'Admission.Driver' -ErrorAction SilentlyContinue | Where-Object { $_.Path -like (Join-Path $PSScriptRoot '*') } | Stop-Process -Force
Remove-Item $output -Recurse -Force -ErrorAction SilentlyContinue
Remove-Item $trace -Force -ErrorAction SilentlyContinue

# Read by the test (RulebookCheck.cs), and RaunRoot by both project files.
$kept = @{}
foreach ($name in 'RaunRoot', 'ADMISSION_CHECKER', 'ADMISSION_CHECK', 'ADMISSION_MUTATION_TRACE') { $kept[$name] = [Environment]::GetEnvironmentVariable($name) }
$env:RaunRoot = $copy
$env:ADMISSION_CHECKER = $checker
$env:ADMISSION_CHECK = $check
$env:ADMISSION_MUTATION_TRACE = $trace

Push-Location (Join-Path $copy 'src\Raun')
try {
    Step 'Restoring the Stryker.NET that Raun pins'
    dotnet tool restore | Out-Host
    if ($LASTEXITCODE -ne 0) { throw 'dotnet tool restore failed.' }

    Step "Running Stryker with the check '$check'"
    $arguments = @(
        'stryker', '-f', $config, '-tp', $testProject, '-O', $output,
        '-m', '**/Scheduling/ContentionGate.cs',
        '-m', "**/Running/RunLoop.cs{$from..$to}")
    if ($Concurrency -gt 0) { $arguments += @('-c', "$Concurrency") }
    dotnet @arguments | Out-Host
    $strykerExit = $LASTEXITCODE
}
finally {
    Pop-Location
    # Left set, RaunRoot would point every later build of the driver at the copy.
    foreach ($name in $kept.Keys) { [Environment]::SetEnvironmentVariable($name, $kept[$name]) }
}

$left = @(Get-Process 'Admission.Driver' -ErrorAction SilentlyContinue | Where-Object { $_.Path -like (Join-Path $PSScriptRoot '*') })
if ($left.Count -gt 0) {
    Write-Warning "$($left.Count) driver process(es) were still running and have been stopped."
    $left | Stop-Process -Force
}

$reportFile = Join-Path $output 'reports\mutation-report.json'
if (-not (Test-Path $reportFile)) { throw "Stryker wrote no report (exit code $strykerExit). Its log is above." }

# --- Summary -----------------------------------------------------------------------------------

$report = Get-Content $reportFile -Raw | ConvertFrom-Json -AsHashtable

# What the check said for each mutant, as the test wrote it down: "exit 0", "exit 1", ...
$said = @{}
$drivers = @{}
if (Test-Path $trace) {
    foreach ($line in Get-Content $trace) {
        $part = $line -split "`t"
        if ($part[0] -eq 'check') { $said[$part[1] -replace '^mutant=', ''] = @{ Verdict = $part[3]; Last = $part[4] } }
        elseif ($part[0] -eq 'driver') {
            $id = $part[4] -replace '^said=', ''
            if (-not $drivers.ContainsKey($id)) { $drivers[$id] = @{ Agree = 0; Differ = 0 } }
            $seen = $part[2] -replace '^mutant=', ''
            # -2 is a driver in which no mutated code ran at all, so it never asked which mutant is on.
            # "none" is a Raun.dll with no mutants in it: Stryker's first run of the test, before it mutates.
            if ($seen -eq $id -or $seen -eq '-2' -or ($seen -eq 'none' -and $id -eq '-1')) { $drivers[$id].Agree++ } else { $drivers[$id].Differ++ }
        }
    }
}

function Original($text, $location) {
    $lines = $text -split "`n"
    $s = $location.start; $e = $location.end
    if ($s.line -eq $e.line) { return $lines[$s.line - 1].Substring($s.column - 1, $e.column - $s.column) }
    $picked = @($lines[$s.line - 1].Substring($s.column - 1))
    for ($i = $s.line; $i -lt $e.line - 1; $i++) { $picked += $lines[$i] }
    $picked += $lines[$e.line - 1].Substring(0, $e.column - 1)
    return ($picked -join "`n")
}

function OneLine([string] $text) {
    $flat = ($text -replace '\s+', ' ').Trim()
    if ($flat.Length -gt 150) { $flat.Substring(0, 147) + '...' } else { $flat }
}

$mutants = foreach ($path in $report.files.Keys) {
    $file = $report.files[$path]
    foreach ($mutant in $file.mutants) {
        $reason = if ($mutant.ContainsKey('statusReason')) { $mutant.statusReason } else { '' }
        # Only the code asked for. Stryker reports compile errors for the whole project.
        $line = $mutant.location.start.line
        $asked = $path -like '*\Scheduling\ContentionGate.cs' -or ($path -like '*\Running\RunLoop.cs' -and $line -ge $firstLine -and $line -le $lastLine)
        if (-not $asked -or ($mutant.status -eq 'Ignored' -and $reason -like '*mutate filter*')) { continue }
        $heard = $said["$($mutant.id)"]
        [pscustomobject]@{
            Id       = $mutant.id
            File     = $path.Replace($copy, $RaunRoot)
            Line     = $mutant.location.start.line
            Column   = $mutant.location.start.column
            Mutator  = $mutant.mutatorName
            Status   = $mutant.status
            Reason   = $reason
            Original = OneLine (Original $file.source $mutant.location)
            Mutated  = OneLine $mutant.replacement
            Check    = if ($heard) { $heard.Verdict } else { '' }
            Last     = if ($heard) { $heard.Last } else { '' }
        }
    }
}
$mutants = @($mutants | Sort-Object File, Line, Column, Id)

Write-Host ''
Step "Summary (check: $check)"
Write-Host "Mutants in ContentionGate.cs and in LaunchAsync: $($mutants.Count)"
$mutants | Group-Object Status | Sort-Object Name | ForEach-Object { Write-Host ('  {0,-13} {1,4}' -f $_.Name, $_.Count) }

$killed = @($mutants | Where-Object Status -eq 'Killed').Count
$timedOut = @($mutants | Where-Object Status -eq 'Timeout').Count
$survived = @($mutants | Where-Object Status -eq 'Survived')
$noCoverage = @($mutants | Where-Object Status -eq 'NoCoverage').Count
$tested = $killed + $timedOut + $survived.Count + $noCoverage
if ($tested -gt 0) { Write-Host ('Mutation score: {0:0.00} % ({1} of {2})' -f (100.0 * ($killed + $timedOut) / $tested), ($killed + $timedOut), $tested) }

Write-Host ''
Write-Host 'How the killed ones were killed, as admission.exe ended:'
$mutants | Where-Object Status -eq 'Killed' | Group-Object Check | Sort-Object Name | ForEach-Object {
    $meaning = switch ($_.Name) {
        'exit 1' { 'some scenario failed' }
        'exit 2' { 'some scenario could not be finished (the driver ended, or a step was not answered)' }
        'no end' { 'the check did not end in time and was stopped' }
        default { 'the test wrote nothing down: look at this' }
    }
    Write-Host ('  {0,-7} {1,4}  {2}' -f $_.Name, $_.Count, $meaning)
}

# Every mutant that was tested must have been seen switched on by the drivers themselves.
# A driver says so as it ends. One that hangs is stopped by the checker and says nothing, so a
# killed mutant may have no word from any driver. A survivor always must.
$unseen = @($survived | Where-Object { -not $drivers.ContainsKey("$($_.Id)") })
$silent = @($mutants | Where-Object { $_.Status -in 'Killed', 'Timeout' } | Where-Object { -not $drivers.ContainsKey("$($_.Id)") })
$differ = @($drivers.Keys | Where-Object { $drivers[$_].Differ -gt 0 })
$odd = @($survived | Where-Object { $_.Check -ne 'exit 0' })
if ($unseen.Count -gt 0) { Write-Warning "No driver process reported for surviving mutants: $($unseen.Id -join ', ')" }
if ($silent.Count -gt 0) { Write-Host "Killed with every driver process stopped from outside (the loop hung): mutants $($silent.Id -join ', ')" }
if ($differ.Count -gt 0) { Write-Warning "Driver processes had a different mutant switched on than the test told them, for: $($differ -join ', ')" }
if ($odd.Count -gt 0) { Write-Warning "Survivors for which the check did not end with exit 0: $($odd.Id -join ', ')" }
if ($unseen.Count + $differ.Count + $odd.Count -eq 0) { Write-Host 'Every other tested mutant was reported switched on by the driver processes themselves.' }

$launch = @($mutants | Where-Object { $_.File -like '*RunLoop.cs' })
if ($launch.Count -gt 0 -and @($launch | Where-Object Status -ne 'CompileError').Count -eq 0) {
    Write-Warning 'Every mutant in LaunchAsync is a compile error: Stryker gave up on the method. See the comment in run.ps1.'
}

Write-Host ''
Write-Host "Survivors: $($survived.Count)"
foreach ($mutant in $survived) {
    Write-Host ('  {0}:{1}  [{2}] (mutant {3})' -f (Split-Path $mutant.File -Leaf), $mutant.Line, $mutant.Mutator, $mutant.Id) -ForegroundColor Yellow
    Write-Host "      was: $($mutant.Original)"
    Write-Host "      now: $($mutant.Mutated)"
}

$summaryFile = Join-Path $output 'mutants.json'
$mutants | ConvertTo-Json -Depth 4 | Set-Content $summaryFile
Write-Host ''
Write-Host "Took $([int]((Get-Date) - $started).TotalSeconds) seconds."
Write-Host "Every mutant:  $summaryFile"
Write-Host "Stryker's report: $(Join-Path $output 'reports\mutation-report.html')"
Write-Host "Trace:         $trace"
