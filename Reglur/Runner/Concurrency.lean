import Reglur.Runner.Answers

/-! Predict a step and retain all orders consistent with a simultaneous response. -/

namespace Reglur

open Lean

variable {Model Action Returned Announced : Type}
variable [BEq Model] [ToJson Action] [ToJson Returned] [ToJson Announced]

/-- A model and its handle bindings, consistent with the responses seen so far. -/
structure Possibility (Model : Type) where
  model : Model
  names : Names

def Step.requestJson (step : Step Action) (run : String) : Json :=
  let request :=
    match step.actions with
    | [action] => Request.perform action step.thorough
    | actions => Request.together actions step.thorough
  markOwnNames run (toJson request)

def Step.reportKey (step : Step Action) : String :=
  if step.isTogether then "performedTogether" else "performed"

def Rulebook.expectedSightings
    (book : Rulebook Model Action Returned Announced) (step : Step Action) (model : Model)
    (run : String)
    : List (String × Json) :=
  let observers := book.observers.filter fun observer => step.thorough || !observer.slow
  observers.map fun observer => (observer.name, markOwnNames run (observer.sees model))

private def responsesInWrittenOrder (count : Nat) (responses : List (Nat × Json)) : Json :=
  let ordered := (List.range count).map fun index => (responses.lookup index).getD Json.null
  .arr ordered.toArray

/-- Predict the request, responses, announcements and final model for one execution order. -/
def Rulebook.foresee
    (book : Rulebook Model Action Returned Announced) (possibility : Possibility Model)
    (step : Step Action) (order : List Nat)
    (run : String := "")
    : Json × Json × Json × Model := Id.run do
  let request := step.requestJson run
  let written := markOwnNames run
  if let [action] := step.actions then
    let outcome := book.perform possibility.model action
    return (
      request,
      written (toJson outcome.returned),
      written (toJson outcome.announced),
      outcome.model
    )

  let mut model := possibility.model
  let mut responses := []
  let mut announcements := #[]
  for index in order do
    let some action := step.actions[index]?
      | continue
    let outcome := book.perform model action
    model := outcome.model
    responses := (index, toJson outcome.returned) :: responses
    for item in outcome.announced do
      announcements := announcements.push (toJson item)
  let returned := responsesInWrittenOrder step.actions.length responses
  return (request, written returned, written (.arr announcements), model)

/-- How a step reads in a report. -/
def Rulebook.describeStep (book : Rulebook Model Action Returned Announced) (step : Step Action)
    : String :=
  let each :=
    step.actions.map fun action =>
      let text := (book.title action).getD (shown action)
      match book.stepKind action with
      | .fixture => "setup: " ++ text
      | .event => if step.isTogether then "event: " ++ text else text
      | .action => text
  match each with
  | [one] => one
  | several => "together: " ++ " | ".intercalate several

def sameNames (a b : Names) : Bool := a.length == b.length && a.all b.contains

def Possibility.same (a b : Possibility Model) : Bool :=
  a.model == b.model && sameNames a.names b.names

/-- A partial execution of a group of simultaneous actions. -/
structure Partway (Model : Type) where
  model : Model
  names : Names
  /-- Indices in the written step. -/
  remaining : List Nat
  handedBack : List (Nat × Json)
  announced : List Json

private def Partway.sameFuture (left right : Partway Model) : Bool :=
  left.remaining == right.remaining && left.announced.length == right.announced.length
    && left.model == right.model && sameNames left.names right.names

private def learnIfMatching (names : Names) (expected actual : Json) : Option Names := do
  let (learned, resolved) := settle names expected actual
  guard (resolved.any (sameJson actual))
  return learned

private structure GroupReply where
  responses : Array Json
  announcements : Option (Array Json)

private def GroupReply.read (answer : Json) (count : Nat) : Except String GroupReply := do
  let performed ← answer.getObjVal? "performedTogether"
  let responses ← (← performed.getObjVal? "returned").getArr?
  if responses.size != count then
    throw s!"{responses.size} things handed back for {count} actions"
  return { responses, announcements := (performed.getObjValD "announced").getArr?.toOption }

-- Responses follow the written order. Announcements follow the candidate execution order.
private def Partway.advance
    (state : Partway Model) (reply : GroupReply) (run : String) (index : Nat)
    (outcome : Outcome Model Returned Announced)
    : Option (Partway Model) := do
  let expected := markOwnNames run (toJson outcome.returned)
  let mut names ← learnIfMatching state.names expected (← reply.responses[index]?)
  let announced := outcome.announced.map fun item => markOwnNames run (toJson item)
  if let some known := reply.announcements then
    for (item, position) in announced.zipIdx state.announced.length do
      names ← learnIfMatching names item (← known[position]?)
  return {
    model := outcome.model
    names
    remaining := state.remaining.erase index
    handedBack := (index, expected) :: state.handedBack
    announced := if announced.isEmpty then state.announced else state.announced ++ announced
  }

private def Rulebook.checkOrder
    (book : Rulebook Model Action Returned Announced) (step : Step Action) (run : String)
    (answer : Json) (state : Partway Model)
    : Except String (Option (Possibility Model)) := do
  let responses := responsesInWrittenOrder step.actions.length state.handedBack
  let sightings := book.expectedSightings step state.model run
  let (names, mismatch) ←
    checkAnswer state.names responses (.arr state.announced.toArray) sightings answer
      "performedTogether"
  if mismatch.isSome then return none
  return some { model := state.model, names }

/--
Keep every distinct result consistent with the driver's reply.
The budget counts distinct partial executions, so equivalent orders share it.
-/
def Rulebook.waysTogether
    (book : Rulebook Model Action Returned Announced) (possibility : Possibility Model)
    (step : Step Action) (answer : Json)
    (run : String := "") (budget : Nat := 3000)
    : Except String (List (Possibility Model)) := do
  let reply ← GroupReply.read answer step.actions.length
  let initial : Partway Model := {
    model := possibility.model
    names := possibility.names
    remaining := List.range step.actions.length
    handedBack := []
    announced := []
  }
  let mut todo := [initial]
  let mut seen : Array (Partway Model) := #[]
  let mut found : List (Possibility Model) := []
  while let state :: pending := todo do
    todo := pending
    if state.remaining.isEmpty then
      let some result ← book.checkOrder step run answer state
        | continue
      unless found.any result.same do
        found := found ++ [result]
      continue
    if seen.any (·.sameFuture state) then continue
    seen := seen.push state
    if seen.size > budget then
      throw
        (s!"what the SUT answered leaves more than {budget} ways the steps taken together "
          ++ "could have gone: take fewer together")

    let candidates :=
      state.remaining.filterMap fun index =>
        step.actions[index]?.map fun action => (index, book.perform state.model action)
    let orderIndependent :=
      candidates.all fun (_, outcome) => outcome.model == state.model && outcome.announced.isEmpty
    if orderIndependent then
      let finished :=
        candidates.foldlM
          (fun current (index, outcome) => current.advance reply run index outcome)
          state
      if let some result := finished then
        todo := { result with model := state.model } :: todo
    else
      for (index, outcome) in candidates do
        if let some next := state.advance reply run index outcome then
          todo := next :: todo
  return found

end Reglur
