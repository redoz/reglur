$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $lake = if (Get-Command lake -ErrorAction SilentlyContinue) { 'lake' } else { "$HOME/.elan/bin/lake" }
    & $lake build banking
    if ($LASTEXITCODE) { exit 2 }
    $ext = if ($IsWindows) { '.exe' } else { '' }
    $book = "./.lake/build/bin/banking$ext"
    & $book vocabulary --check banking.rulebook.json
    if ($LASTEXITCODE) { exit 2 }
    & $book report banking.html
    if ($LASTEXITCODE) { exit 2 }
    dotnet build csharp/Banking.Driver --nologo -v quiet
    if ($LASTEXITCODE) { exit 2 }
    $driver = "./csharp/Banking.Driver/bin/Debug/net11.0/Banking.Driver$ext"
    & $book laws
    if ($LASTEXITCODE) { exit $LASTEXITCODE }
    & $book run $driver
    if ($LASTEXITCODE) { exit $LASTEXITCODE }
    & $book laws $driver
    if ($LASTEXITCODE) { exit $LASTEXITCODE }

    # Moving too little still conserves money. Require the precise rule to catch it.
    $report = & $book laws $driver --short-transfer
    if ($LASTEXITCODE -ne 1 -or !($report -match 'the law: Debit and credit exactly')) {
        throw "Unexpected result for a short transfer: $report"
    }
    Write-Host 'Negative check passed: Reglur caught a transfer short by 10 cents.'

    $report = & $book laws $driver --omit-history
    if ($LASTEXITCODE -ne 1 -or !($report -match 'the law: ledger: A receipt has a matching transaction')) {
        throw "Unexpected result for a missing transaction: $report"
    }
    Write-Host 'Negative check passed: Reglur caught a missing transaction despite correct balances.'

    $report = & $book laws $driver --pay-twice
    if ($LASTEXITCODE -ne 1 -or !($report -match 'the law: Return the original response')) {
        throw "Unexpected result for a duplicate payment: $report"
    }
    Write-Host 'Negative check passed: Reglur caught a retry treated as a new payment.'
    foreach ($fault in @('--lose-cent', '--truncate-history')) {
        foreach ($scenario in @('Four payments', 'random 0')) {
            $report = & $book run --only $scenario $driver $fault
            if ($LASTEXITCODE -ne 1 -or !($report -match "^FAIL  $scenario ")) {
                throw "$scenario missed $fault`: $report"
            }
        }
        $law = if ($fault -eq '--lose-cent') { 'Debit and credit exactly' } else { 'ledger: A receipt has a matching transaction' }
        $report = & $book laws $driver $fault
        if ($LASTEXITCODE -ne 1 -or !($report -match "the law: $law")) {
            throw "Expected $fault to break '$law': $report"
        }
        Write-Host "Negative check passed: written and generated transfers and law checks caught $fault."
    }
    exit 0
}
finally {
    Pop-Location
}
