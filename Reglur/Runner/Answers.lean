import Reglur.Definition
import Reglur.Wire

/-! Decode the driver report and compare it with a prediction, learning handle names in order. -/

namespace Reglur

open Lean

/-- One place where the SUT and the rulebook disagree. -/
structure Mismatch where
  what : String -- which of the checked things differs
  observer : Option String -- who saw it, when an observer did
  expected : Json
  actual : Json
deriving ToJson

/-- A script that failed, and where. -/
structure Failure where
  script : String
  run : String -- the run's own text, to search the SUT's logs for
  step : Nat
  steps : Nat
  action : String -- how the action reads: its title, or else its JSON
  mismatch : Mismatch
  /--
  Whether the step was several actions taken together. Then no order of
  them gives what the SUT shows, and the mismatch is from the order they were
  written in.
  -/
  together : Bool := false
deriving ToJson

def Failure.describe (failure : Failure) : String :=
  let seenBy :=
    match failure.mismatch.observer with
    | some observer => s!", as seen by {observer}"
    | none => ""
  s!"FAIL  {failure.script}   (run {failure.run})\n"
    ++ s!"      step {failure.step} of {failure.steps}: {failure.action}\n"
    ++ s!"      {failure.mismatch.what}{seenBy}\n"
    ++ s!"        the rulebook says: {failure.mismatch.expected.compress}\n"
    ++ s!"        the SUT shows:     {failure.mismatch.actual.compress}"
    ++ (if failure.together then
          "\n      in no order do the rules give what the SUT shows; the one above is the order as \
            written"
        else
          "")

/--
Where what an observer reported differs from what it should see. When both
are made of named parts, this is the first part that differs.
-/
def difference (observer : String) (expected actual : Json) : Option Mismatch :=
  if sameJson expected actual then
    none
  else
    let whole : Mismatch := {
      what := "what it sees"
      observer := some observer
      expected := expected
      actual := actual
    }
    match expected.getObj?, actual.getObj? with
    | .ok expectedParts, .ok actualParts =>
      let names := (expectedParts.toList.map (·.1) ++ actualParts.toList.map (·.1)).eraseDups
      let differing :=
        names.find? fun name => ! sameJson (expected.getObjValD name) (actual.getObjValD name)
      match differing with
      | some name =>
        some {
          what := name
          observer := some observer
          expected := expected.getObjValD name
          actual := actual.getObjValD name
        }
      | none => some whole
    | _, _ => some whole

/--
What the rules expect, with every handle replaced by the SUT's name for
it, after learning whatever names the SUT shows here for the first time.
-/
def settle (names : Names) (expected actual : Json) : Names × Option Json :=
  let names := names.learn expected actual
  (names, names.fill? (fun _ _ => none) expected)

structure DriverReport where
  returned : Json
  announced : Json
  sightings : List (String × Json)
deriving ToJson

/-- Validate the envelope before comparing values or applying outside laws. -/
def readReport
    (expected : List String) (answer : Json) (key : String) (groupSize : Option Nat := none)
    : Except String DriverReport := do
  let performed ← answer.getObjVal? key
  let returned ← performed.getObjVal? "returned"
  if let some count := groupSize then
    let responses ← returned.getArr?
    if responses.size != count then
      throw s!"{responses.size} things handed back for {count} actions"
  let announced := performed.getObjValD "announced"
  unless announced.isNull || announced.getArr?.isOk do
    throw "expected an array or null for announced"
  let mut reported : List (String × Json) := []
  for sighting in ← (← performed.getObjVal? "sightings").getArr? do
    let observer ← sighting.getObjValAs? String "observer"
    unless expected.contains observer do
      throw s!"a sighting from \"{observer}\", which is not one of the observers expected here"
    if reported.any (·.1 == observer) then throw s!"duplicate sighting from \"{observer}\""
    reported := (observer, ← sighting.getObjVal? "view") :: reported
  for observer in expected do
    unless reported.any (·.1 == observer) do
      throw s!"no sighting from \"{observer}\""
  return ⟨returned, announced, reported.reverse⟩

def compareReport
    (names : Names) (returned announced : Json) (sightings : List (String × Json))
    (report : DriverReport)
    : Except String (Names × Option Mismatch) := do
  let ⟨actualReturned, actualAnnounced, reported⟩ := report
  let (names, response) := settle names returned actualReturned
  if ! response.any (sameJson actualReturned) then
    return (
      names,
      some {
        what := "what it handed back"
        observer := none
        expected := response.getD (names.fill Names.yetToBeNamed returned)
        actual := actualReturned
      }
    )
  let (names, notices) := settle names announced actualAnnounced
  if !actualAnnounced.isNull && ! notices.any (sameJson actualAnnounced) then
    return (
      names,
      some {
        what := "what it announced"
        observer := none
        expected := notices.getD (names.fill Names.yetToBeNamed announced)
        actual := actualAnnounced
      }
    )
  let mut names := names
  for (observer, expected) in sightings do
    match reported.lookup observer with
    | none => throw s!"no sighting from \"{observer}\""
    | some actual =>
      let (learned, resolved) := settle names expected actual
      names := learned
      let some expected := resolved
        | return (
            names,
            some {
              what := observer
              observer := some observer
              expected := names.fill Names.yetToBeNamed expected
              actual
            }
          )
      if let some mismatch := difference observer expected actual then
        return (names, some mismatch)
  return (names, none)

/-- Return the names learned on the way and the first disagreement, if any. -/
def checkAnswer
    (names : Names) (returned announced : Json) (sightings : List (String × Json)) (answer : Json)
    (key : String := "performed")
    : Except String (Names × Option Mismatch) := do
  let groupSize :=
    if key == "performedTogether" then returned.getArr?.toOption.map (·.size) else none
  compareReport names returned announced sightings
    (← readReport (sightings.map Prod.fst) answer key groupSize)

end Reglur
