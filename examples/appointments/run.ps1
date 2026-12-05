# Checks the appointments API against the rulebook.
#
# Starts one API server, runs every scenario against it through the driver,
# several at a time, and stops the server again. Every scenario gets a calendar
# of its own on that one server.
#
#     .\run.ps1                 # every scenario, 8 at a time
#     .\run.ps1 -Jobs 1 -Only reminder

param(
    [int] $Jobs = 8,
    [string] $Only,
    [int] $Port = 5199
)

$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    dotnet build csharp\Appointments.Api --nologo -v quiet
    if ($LASTEXITCODE -ne 0) { exit 2 }
    dotnet build csharp\Appointments.Driver --nologo -v quiet
    if ($LASTEXITCODE -ne 0) { exit 2 }

    $address = "http://localhost:$Port"
    $log = Join-Path ([IO.Path]::GetTempPath()) "appointments-api-$Port"
    $server = Start-Process -FilePath 'csharp\Appointments.Api\bin\Debug\net11.0\Appointments.Api.exe' `
        -ArgumentList '--urls', $address -PassThru -WindowStyle Hidden `
        -RedirectStandardOutput "$log.log" -RedirectStandardError "$log.err"
    try {
        # Wait until the server answers.
        foreach ($attempt in 1..50) {
            try { Invoke-WebRequest "$address/calendars" -Method Post | Out-Null; break }
            catch { Start-Sleep -Milliseconds 200 }
        }

        $lake = if (Get-Command lake -ErrorAction SilentlyContinue) { 'lake' } else { "$env:USERPROFILE\.elan\bin\lake.exe" }
        $options = @('--jobs', $Jobs)
        if ($Only) { $options += @('--only', $Only) }
        & $lake exe appointments run @options csharp\Appointments.Driver\bin\Debug\net11.0\Appointments.Driver.exe $address
        exit $LASTEXITCODE
    }
    finally {
        Stop-Process -Id $server.Id -Force
    }
}
finally {
    Pop-Location
}
