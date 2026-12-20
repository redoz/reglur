$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $lake = if (Get-Command lake -ErrorAction SilentlyContinue) { 'lake' } else { "$env:USERPROFILE\.elan\bin\lake.exe" }
    & $lake build banking
    if ($LASTEXITCODE) { exit 2 }
    $book = '.\.lake\build\bin\banking.exe'
    & $book vocabulary --check banking.rulebook.json
    if ($LASTEXITCODE) { exit 2 }
    & $book report banking.html
    if ($LASTEXITCODE) { exit 2 }
    dotnet build csharp\Banking.Driver --nologo -v quiet
    if ($LASTEXITCODE) { exit 2 }
    $driver = '.\csharp\Banking.Driver\bin\Debug\net11.0\Banking.Driver.exe'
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
    exit 0
}
finally {
    Pop-Location
}
