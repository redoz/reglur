import Reglur

namespace ReglurTests.Formatting

open Lean

private def render (source : String) : Elab.Command.CommandElabM String := do
  let env ← getEnv
  let stx ← ofExcept (Parser.runParserCategory env `command source)
  let ctx : Fmt.Context := {
    env
    text := FileMap.ofString source
    lineInfos := Fmt.collectSyntaxLineInfos stx
    resolveChoiceNode := fun _ => none
    opts := ← getOptions
  }
  match Fmt.commandMain ctx stx (fatal := true) with
  | .error e => throwError "{toString e}"
  | .ok result => return result.rendering.trimAscii.toString

run_cmd
  let source :=
    r#"@[scenario   "Two customers compete for the same appointment slot at the same time",illustrates [capacity,availability]]
def sameSlot : Scenario Unit := do
    together do
      book   "Jane"
      book "Omar"
    -- Exactly one booking survives.
    expect    (← see calendar).bookings.length=1"#
  let expected :=
    r#"@[scenario "Two customers compete for the same appointment slot at the same time",
  illustrates [capacity, availability]]
def sameSlot : Scenario Unit := do
  together do
    book "Jane"
    book "Omar"
  -- Exactly one booking survives.
  expect (← see calendar).bookings.length = 1"#
  for input in [source, expected] do
    let result ← render input
    unless result == expected do
      throwError "Unexpected scenario layout:\
        \n{result}"

end ReglurTests.Formatting
