$ErrorActionPreference = 'Stop'
$lean = if (Get-Command lean -ErrorAction SilentlyContinue) { 'lean' } else { "$HOME/.elan/bin/lean" }
$oldPath = $env:LEAN_PATH
$target = Join-Path $PSScriptRoot '../.lake/independent'
New-Item -ItemType Directory -Force $target | Out-Null
Push-Location $PSScriptRoot
try {
    $env:LEAN_PATH = @((Resolve-Path '../.lake/build/lib/lean').Path,
        (Resolve-Path '../../.lake/build/lib/lean').Path) -join [IO.Path]::PathSeparator
    $vectors = & $lean Vectors.lean
    if ($LASTEXITCODE) { throw "Build the rulebook first: $vectors" }
    @($vectors)[-1] | Set-Content "$target/vectors.json" -Encoding utf8NoBOM
    $env:LEAN_PATH = $target
    & $lean Second.lean -o "$target/Second.olean"
    if ($LASTEXITCODE) { throw 'Second compiler failed' }
    $stock = Get-Content Stock.lean -Raw
    $journal = Get-Content Journal.lean -Raw
    $cases = [ordered]@{
        Tally = Get-Content ../Fixtures/Tally.lean -Raw
        Stock = $stock
        Journal = $journal
        Board = Get-Content ../Fixtures/Board.lean -Raw
        'Stock/repeated titles' = $stock.Replace('Sell while available','Fresh shelf')
        'Stock/explicit start' = $stock.Replace('declare_actions','declare_actions starting from { left := 10 }').Replace('units = 9','units = 10')
        'Journal/acronym' = $journal.Replace('WriteLine','URLLine').Replace('writeLine','uRLLine')
    }
    foreach ($case in $cases.Keys) {
        $name = $case.Split('/')[0]
        $source = $cases[$case]
        $env:LEAN_PATH = $target
        $second = $source.Replace('import Reglur', 'import Second') + "`n#eval do IO.println (← $name.rulebook.exportJson).compress"
        $actual = $second | & $lean --stdin
        if ($LASTEXITCODE) { throw "$case (second):`n$($actual -join "`n")" }
        $env:LEAN_PATH = (Resolve-Path '../../.lake/build/lib/lean').Path
        $reference = $source + @"

open Lean
#eval show IO Unit from do
  let book := $name.rulebook
  let vocabulary ← IO.ofExcept (Json.parse book.vocabulary.get!)
  let mut scripts := #[]
  for script in book.scripts do
    let mut model := book.start
    let mut steps := #[]
    for step in script.steps do
      let (_,response,notices,next) := book.foresee {model, names := []} step (List.range step.actions.length)
      let views := book.observers.filterMap fun v =>
        if v.slow && !step.thorough then none else
          some (Json.mkObj [("observer",v.name),("view",v.sees next)])
      steps := steps.push (Json.mkObj [("actions",toJson step.actions),("thorough",toJson step.thorough),
        ("setup",toJson (step.actions.any book.isFixture)),("returned",response),("announced",notices),("sightings",toJson views)])
      model := next
    scripts := scripts.push (Json.mkObj [("name",script.name),("steps",.arr steps)])
  IO.println (Json.mkObj [("vocabulary",vocabulary),("scripts",.arr scripts),
    ("broken",toJson (!book.rulesBreakLaws.isEmpty))]).compress
"@
        $expected = $reference | & $lean --stdin
        if ($LASTEXITCODE) { throw "$case (reference):`n$($expected -join "`n")" }
        $a = @($actual)[-1]
        $b = @($expected)[-1]
        if ($a -cne $b) { throw "$case differs`nSecond: $a`nReference: $b" }
        $data = $a | ConvertFrom-Json
        Write-Host "$case $($data.vocabulary.fingerprint): $($data.scripts.Count) scripts, $($data.scripts.steps.Count) steps, broken=$($data.broken)"
    }
    $adapters = @{
        Second = @'
def scriptsForBoard := rulebook.scenarios.mapM fun (_,body) =>
  Array.toList <$> rulebook.record body
def rejected (body : Scenario Unit) := !(rulebook.record body).isOk
def advance := rulebook.advance
'@
        Reglur = @'
def scriptsForBoard : Except String (List (List (Reglur.Step Action))) :=
  .ok (rulebook.scripts.map (·.steps))
def rejected (body : Scenario Unit) :=
  let book := {rulebook with scenarios := [("Invalid",body)]}
  book.recorded.any fun (_,r) => !r.isOk
def advance (models : List Model) (step : Reglur.Step Action) (reply : Json) :
    Except String (List Model) := do
  let mut found := []
  for model in models do
    let p : Reglur.Possibility Model := {model, names := []}
    if step.actions.length > 1 then
      for way in ← rulebook.waysTogether p step reply do
        found := way.model :: found
    else
      let (_,response,notices,next) := rulebook.foresee p step [0]
      let views := rulebook.observers.filterMap fun v =>
        if v.slow && !step.thorough then none else some (v.name,v.sees next)
      let (_, mismatch) ← Reglur.checkAnswer [] response notices views reply
      if mismatch.isNone then found := next :: found
  return found.eraseDups
'@
    }
    foreach ($module in 'Second','Reglur') {
        $env:LEAN_PATH = if ($module -eq 'Second') { $target } else { (Resolve-Path '../../.lake/build/lib/lean').Path }
        $checks = (Get-Content BoardChecks.lean.inc -Raw).Replace('-- ADAPTER',$adapters[$module])
        $result = ($cases.Board.Replace('import Reglur',"import $module") + "`n" + $checks) | & $lean --stdin
        if ($LASTEXITCODE) { throw "$module concurrency:`n$($result -join "`n")" }
        Write-Host "$module $result"
        $invalid = $stock.Replace('import Reglur',"import $module").Replace('buyer','buyer?')
        $errors = $invalid | & $lean --stdin
        if (!$LASTEXITCODE -or !($errors -match 'buyer\?')) { throw "$module failed to reject buyer?: $errors" }
        Write-Host "$module rejected buyer?"
    }
} finally {
    $env:LEAN_PATH = $oldPath
    Pop-Location
}
