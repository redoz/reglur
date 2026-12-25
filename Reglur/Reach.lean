import Std.Data.HashMap
import Reglur.Plan
import Reglur.Wire

/-!
# Finding scenarios that reach what the written ones do not

A rulebook can hand back, announce and show a known set of things: each
refusal, each kind of result, each notice, a light that is on or off, a list
that is empty or not. The vocabulary lists them.

`reach` asks three questions:

1. Which of those do the written scenarios reach?
2. For each of the rest, what is the shortest list of actions that gets there?
3. Which can no list of actions get to, as far as the search went?

The search runs against the rules alone. It starts from a fresh model and tries
the actions the rulebook's own picker suggests, nearest models first, so what
it finds first is the shortest. Each find is written out as a scenario, with
what the rules hand back at the end as its expectation.

Those expectations come from the rules, so they prove nothing about the rules.
They are for a person to read and say "yes, that is what I meant", and they
then run against the system under test like any other scenario.

What is never reached is either something the rules cannot do, which is worth
knowing, or something the search did not go far enough to find.
-/

namespace Reglur

open Lean

namespace Reach

/--
One thing that can be reached, as it reads in the report: who shows it,
and what. Such as `handed back: reason is tubeFull`.
-/
def label (who path what : String) : String :=
  if path.isEmpty then s!"{who}: {what}" else s!"{who}: {path} is {what}"

def extend (path part : String) : String := if path.isEmpty then part else s!"{path}.{part}"

/--
Everything of one type that can be reached, read from the vocabulary:
each case of a choice, both values of a true-or-false, a list empty and not,
an optional value there and missing.
-/
partial def everything (types : Json) (inside : List String) (who path : String) (shape : Json)
    : List String :=
  match shape with
  | .str "bool" => [label who path "true", label who path "false"]
  | .str _ => []
  | _ =>
    if let .ok item := shape.getObjVal? "list" then
      [label who path "empty", label who path "not empty"]
        ++ everything types inside who s!"{path}[]" item
    else if let .ok item := shape.getObjVal? "option" then
      [label who path "missing", label who path "there"] ++ everything types inside who path item
    else if let .ok (.str name) := shape.getObjVal? "ref" then
      if inside.contains name then
        []
      else
        let described := types.getObjValD name
        let ofFields (path : String) (fields : Array Json) : List String :=
          fields.toList.flatMap fun field =>
            everything types (name :: inside) who
              (extend path ((field.getObjValAs? String "name").toOption.getD ""))
              (field.getObjValD "type")
        if let .ok (.arr fields) := described.getObjVal? "record" then
          ofFields path fields
        else if let .ok (.arr cases) := described.getObjVal? "choice" then
          cases.toList.flatMap fun case =>
            -- What a case holds is named after the case: `refused.reason`.
            let caseName := (case.getObjValAs? String "name").toOption.getD ""
            label who path caseName :: ofFields (extend path caseName)
              ((case.getObjValD "fields").getArr?.toOption.getD #[])
        else
          []
    else
      []

/-- What one value reaches: the same walk, over a value of that type. -/
partial def reached (types : Json) (who path : String) (shape value : Json) : List String :=
  match shape with
  | .str "bool" => [label who path value.compress]
  | .str _ => []
  | _ =>
    if let .ok item := shape.getObjVal? "list" then
      match value with
      | .arr items =>
        label who path (if items.isEmpty then "empty" else "not empty")
          :: items.toList.flatMap (reached types who s!"{path}[]" item)
      | _ => []
    else if let .ok item := shape.getObjVal? "option" then
      if value.isNull then
        [label who path "missing"]
      else
        label who path "there" :: reached types who path item value
    else if let .ok (.str name) := shape.getObjVal? "ref" then
      let described := types.getObjValD name
      let ofFields (path : String) (fields : Array Json) (holder : Json) : List String :=
        fields.toList.flatMap fun field =>
          let fieldName := (field.getObjValAs? String "name").toOption.getD ""
          reached types who (extend path fieldName) (field.getObjValD "type")
            (holder.getObjValD fieldName)
      if let .ok (.arr fields) := described.getObjVal? "record" then
        ofFields path fields value
      else if let .ok (.arr cases) := described.getObjVal? "choice" then
        match value with
        | .str caseName => [label who path caseName]
        | .obj parts =>
          match parts.toList with
          | [(caseName, holder)] =>
            let fields :=
              (cases.toList.find? fun case =>
                  (case.getObjValAs? String "name").toOption == some caseName).map fun case =>
                (case.getObjValD "fields").getArr?.toOption.getD #[]
            label who path caseName :: ofFields (extend path caseName) (fields.getD #[]) holder
          | _ => []
        | _ => []
      else
        []
    else
      []

/-! ## Writing a value the way a scenario would -/

/--
Whether a piece of Lean needs brackets round it when it is one of several
things in a row.
-/
def needsBrackets (term : String) : Bool :=
  (term.contains ' ' || term.startsWith "-")
    && !(term.startsWith "[" || term.startsWith "{" || term.startsWith "\"")

mutual

/-- A value as Lean, read from the JSON that would be sent for it. -/
partial def term (types : Json) (shape value : Json) : String :=
  if let some (_, index) := handleIn value then
    toString index
  else if let some text := ownNameIn value then
    (repr text).pretty
  else
    match shape with
    | .str _ => value.compress
    | _ =>
      if let .ok item := shape.getObjVal? "list" then
        match value with
        | .arr items => "[" ++ ", ".intercalate (items.toList.map (term types item)) ++ "]"
        | _ => value.compress
      else if let .ok item := shape.getObjVal? "option" then
        if value.isNull then "none" else s!"some {inBrackets types item value}"
      else if let .ok (.str name) := shape.getObjVal? "ref" then
        let described := types.getObjValD name
        if let .ok (.arr fields) := described.getObjVal? "record" then
          let parts :=
            fields.toList.map fun field =>
              let fieldName := (field.getObjValAs? String "name").toOption.getD ""
              s!"{fieldName} := {term types (field.getObjValD "type") (value.getObjValD fieldName)}"
          "{ " ++ ", ".intercalate parts ++ " }"
        else if let .ok (.arr cases) := described.getObjVal? "choice" then
          match value with
          | .str caseName => s!".{caseName}"
          | .obj parts =>
            match parts.toList with
            | [(caseName, holder)] =>
              let fields :=
                ((cases.toList.find? fun case =>
                    (case.getObjValAs? String "name").toOption == some caseName).map fun case =>
                  (case.getObjValD "fields").getArr?.toOption.getD #[]).getD #[]
              let inputs :=
                fields.toList.map fun field =>
                  inBrackets types (field.getObjValD "type")
                    (holder.getObjValD ((field.getObjValAs? String "name").toOption.getD ""))
              " ".intercalate (s!".{caseName}" :: inputs)
            | _ => value.compress
          | _ => value.compress
        else
          value.compress
      else
        value.compress

partial def inBrackets (types : Json) (shape value : Json) : String :=
  let written := term types shape value
  if needsBrackets written then s!"({written})" else written

end

/--
An action as the step a scenario takes: `insert .dime`, or with more than
one input, `restock (slot := 1) (count := 2)`.
-/
def step (vocabulary : Json) (action : Json) : String :=
  let types := vocabulary.getObjValD "types"
  let (name, holder) :=
    match action with
    | .str name => (name, Json.null)
    | .obj parts =>
      match parts.toList with
      | [(name, holder)] => (name, holder)
      | _ => ("", Json.null)
    | _ => ("", Json.null)
  let inputs :=
    ((((vocabulary.getObjValD "actions").getArr?.toOption.getD #[]).toList.find? fun entry =>
        (entry.getObjValAs? String "name").toOption == some name).map fun entry =>
      (entry.getObjValD "inputs").getArr?.toOption.getD #[]).getD #[]
  match inputs.toList with
  | [] => name
  | [only] =>
    s!"{name} \
      {inBrackets types (only.getObjValD "type")
        (holder.getObjValD ((only.getObjValAs? String "name").toOption.getD ""))}"
  | several =>
    " ".intercalate
      (name :: several.map fun input =>
        let inputName := (input.getObjValAs? String "name").toOption.getD ""
        s!"({inputName} := {term types (input.getObjValD "type") (holder.getObjValD inputName)})")

/-- A name for a definition, made from a title: `reachesHandedBackRefused`. -/
def definitionName (title : String) : String :=
  let words :=
    (title.map fun character => if character.isAlphanum then character else ' ').splitOn " "
  let capitalised := words.filter (!·.isEmpty) |>.map fun word => word.capitalize
  "reaches" ++ String.join capitalised

end Reach

variable {Model Action Returned Announced : Type}
variable [BEq Model] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

/-- The vocabulary, read back from the rulebook. -/
def Rulebook.vocabularyJson (book : Rulebook Model Action Returned Announced) : Json :=
  ((book.vocabulary.map Json.parse).bind Except.toOption).getD Json.null

/-- Everything this rulebook can hand back, announce or show. -/
def Rulebook.everythingToReach (book : Rulebook Model Action Returned Announced) : List String :=
  if !book.goals.isEmpty then
    book.goals.map (·.title)
  else
    let vocabulary := book.vocabularyJson
    let types := vocabulary.getObjValD "types"
    let observers := ((vocabulary.getObjValD "observers").getArr?.toOption.getD #[]).toList
    (Reach.everything types [] "handed back" "" (vocabulary.getObjValD "returned")
      ++ Reach.everything types [] "announced" "" (vocabulary.getObjValD "announced")
      ++ observers.flatMap fun observer =>
        Reach.everything types [] ((observer.getObjValAs? String "shownAs").toOption.getD "") ""
          (observer.getObjValD "view")).eraseDups

/-- What the observers show of one model. -/
def Rulebook.reachedByModel (book : Rulebook Model Action Returned Announced) (model : Model)
    : List String :=
  if !book.goals.isEmpty then
    []
  else
    let vocabulary := book.vocabularyJson
    let types := vocabulary.getObjValD "types"
    let observers := ((vocabulary.getObjValD "observers").getArr?.toOption.getD #[]).toList
    book.observers.flatMap fun observer =>
      match observers.find? fun entry =>
        (entry.getObjValAs? String "shownAs").toOption == some observer.name with
      | some entry =>
        Reach.reached types observer.name "" (entry.getObjValD "view") (observer.sees model)
      | none => []

/--
What one action reaches from one model: what it hands back, what it
announces, and what the observers show afterwards.
-/
def Rulebook.reachedByAction
    (book : Rulebook Model Action Returned Announced) (model : Model) (action : Action)
    : List String × Model :=
  let outcome := book.perform model action
  if book.isFixture action then
    ([], outcome.model)
  else if !book.goals.isEmpty then
    ((book.goals.filter (·.reached model action outcome)).map (·.title), outcome.model)
  else
    let vocabulary := book.vocabularyJson
    let types := vocabulary.getObjValD "types"
    (
      Reach.reached types "handed back" "" (vocabulary.getObjValD "returned")
          (toJson outcome.returned)
        ++ outcome.announced.flatMap (fun notice =>
          Reach.reached types "announced" "" (vocabulary.getObjValD "announced") (toJson notice))
        ++ book.reachedByModel outcome.model,
      outcome.model
    )

/--
Everything a list of scripts reaches, from a fresh model each. Steps taken
together are taken in the order they are written.
-/
def Rulebook.reachedByScripts
    (book : Rulebook Model Action Returned Announced) (scripts : List (Script Action))
    : List String := Id.run do
  let mut found := book.reachedByModel book.start
  for script in scripts do
    let mut model := book.start
    for step in script.steps do
      for action in step.actions do
        let (reached, next) := book.reachedByAction model action
        model := next
        for one in reached do
          if ! found.contains one then found := one :: found
  return found

/--
A cheap number that two equal models share, to keep the search from
comparing every model with every other.
-/
def Rulebook.sketch (book : Rulebook Model Action Returned Announced) (model : Model) : UInt64 :=
  hash (book.observers.map fun observer => (observer.sees model).compress)

/--
Search for the shortest list of actions that reaches each wanted thing.

It works outward from a fresh model, nearest first. At each model it tries the
actions the rulebook's picker suggests there, `draws` of them. It stops when
everything is found or when it has looked at `models` different models.
Returns what it found, each with its actions, and how many models it looked
at.

Nearest first cannot get to what takes the same action many times over, such
as a coin tube that is full after ten coins: too many other lists are as
short. So near the start it also tries each action `repeats` times in a row.
-/
def Rulebook.search
    (book : Rulebook Model Action Returned Announced) (pick : Model → Gen Action)
    (wanted : List String)
    (models : Nat := 5000) (draws : Nat := 40) (repeats : Nat := 60)
    : List (String × List Action) × Nat := Id.run do
  let mut wanted := wanted
  let mut found : List (String × List Action) := []
  -- Each model to look at, with the actions that led to it, latest first.
  let mut queue : Array (Model × List Action) := #[(book.start, [])]
  let mut seen : Std.HashMap UInt64 (List Model) := {}
  seen := seen.insert (book.sketch book.start) [book.start]
  let mut next := 0
  while next < queue.size && next < models && !wanted.isEmpty do
    let some (model, taken) := queue[next]?
      | break
    let mut tried : List Action := []
    for draw in [0:draws] do
      let action := Gen.run (pick model) (next * draws + draw)
      if tried.contains action then continue
      tried := action :: tried
      let (reached, after) := book.reachedByAction model action
      for one in reached do
        if wanted.contains one then
          wanted := wanted.erase one
          found := found ++ [(one, (action :: taken).reverse)]
      let sketch := book.sketch after
      let alike := seen.getD sketch []
      if ! alike.contains after then
        seen := seen.insert sketch (after :: alike)
        queue := queue.push (after, action :: taken)
      -- The same action again and again, from the models nearest the start.
      if next < 50 then
        let mut repeated := after
        let mut path := action :: taken
        for _ in [1:repeats] do
          let (more, further) := book.reachedByAction repeated action
          path := action :: path
          for one in more do
            if wanted.contains one then
              wanted := wanted.erase one
              found := found ++ [(one, path.reverse)]
          if further == repeated then break
          repeated := further
    next := next + 1
  return (found, next)

/--
A found list of actions written out as a scenario. Actions repeated in a
row become `times`. The last one is asked what it hands back.
-/
def Reach.scenario (vocabulary : Json) (title name : String) (steps : List String) (response : Json)
    : String := Id.run do
  let types := vocabulary.getObjValD "types"
  let mut lines : List String := []
  -- Everything but the last step, with repeats folded.
  let mut pending : Option (String × Nat) := none
  for written in steps.dropLast do
    match pending with
    | some (same, count) =>
      if same == written then
        pending := some (same, count + 1)
      else
        lines := lines ++ [if count == 1 then s!"  {same}" else s!"  times {count} ({same})"]
        pending := some (written, 1)
    | none => pending := some (written, 1)
  if let some (same, count) := pending then
    lines := lines ++ [if count == 1 then s!"  {same}" else s!"  times {count} ({same})"]
  if let some lastStep := steps.getLast? then
    lines :=
      lines ++ [
        s!"  let result ← {lastStep}",
        s!"  expect result = {Reach.term types (vocabulary.getObjValD "returned") response}"
      ]
  return s!"@[scenario {(repr title).pretty}]\n" ++ s!"def {name} : Scenario Unit := do\n"
    ++ "\n".intercalate lines

def Rulebook.writeScenario
    (book : Rulebook Model Action Returned Announced) (reaches : List String)
    (actions : List Action)
    : String := Id.run do
  let vocabulary := book.vocabularyJson
  let steps := actions.map fun action => Reach.step vocabulary (toJson action)
  let model :=
    (actions.dropLast).foldl (fun model action => (book.perform model action).model) book.start
  let response := actions.getLast?.map fun action => toJson (book.perform model action).returned
  let listed := "\n".intercalate (reaches.map fun one => s!"* {one}")
  return s!"/-- Found by `reach`. It reaches:\
      \n\
      \n{listed} -/\n"
    ++ Reach.scenario vocabulary s!"reaches {reaches.headD ""}"
      (Reach.definitionName (reaches.headD "")) steps (response.getD .null)

/-- Write requests exactly as recorded, without adding expectations. -/
def Rulebook.writeRequests
    (book : Rulebook Model Action Returned Announced) (title : String) (steps : List (Step Action))
    : String := Id.run do
  let mut lines :=
    [s!"@[scenario {reprStr title}]", s!"def {Reach.definitionName title} : Scenario Unit := do"]
  for step in steps do
    let mut indent := "  "
    unless step.thorough do
      lines := lines ++ [indent ++ "Reglur.Scenario.quickly do"]
      indent := indent ++ "  "
    if step.isTogether then
      lines := lines ++ [indent ++ "Reglur.Scenario.together do"]
      indent := indent ++ "  "
    for action in step.actions do
      lines := lines ++ [indent ++ Reach.step book.vocabularyJson (toJson action)]
  return "\n".intercalate lines

/-- A concurrent path has no single predicted last response. -/
def Rulebook.writeSteps
    (book : Rulebook Model Action Returned Announced) (reaches : List String)
    (steps : List (Step Action))
    : String :=
  if steps.all (fun s => s.thorough && !s.isTogether) then
    book.writeScenario reaches (steps.flatMap (·.actions))
  else
    book.writeRequests (reaches.headD "") steps

/--
The `reach` command: say what the written scenarios reach, search for the
rest, and write a scenario for each thing found. With `everything` it searches
as if no scenario had been written yet.
-/
def Rulebook.reach
    (book : Rulebook Model Action Returned Announced) (models draws : Nat)
    (everything : Bool := false) (selection : Selection := {})
    : IO UInt32 := do
  if book.vocabulary.isNone then
    IO.eprintln "this rulebook has no vocabulary: it was not made with `declare_rulebook`"
    return 2
  let some pick := book.pickAction
    | IO.eprintln "this rulebook has no `pickAction`, so there is nothing to search with"
      return 2
  IO.ofExcept book.validateGoals
  let all := book.everythingToReach
  let baseline ← IO.ofExcept (book.searchBaseline selection everything false)
  let reached := book.reachedByScripts (baseline.map PlannedCase.script)
  let wanted := all.filter (! reached.contains ·)
  let (found, looked) := book.search pick wanted models draws
  let missing := wanted.filter fun one => ! found.any (·.1 == one)
  IO.println s!"rulebook \"{book.name}\": {all.length} things to reach"
  IO.println
    (if everything then
       s!"  {all.length - wanted.length} there from the start"
     else if selection.hasCases then
       s!"  {all.length - wanted.length} reached by the {baseline.length} selected scenarios"
     else
       s!"  {all.length - wanted.length} reached by the written scenarios")
  IO.println s!"  {found.length} more found by searching {looked} models"
  IO.println s!"  {missing.length} not found"
  if !missing.isEmpty then
    -- A random scenario may get to what the nearest-first search did not.
    let random := if selection.hasCases then [] else book.scripts.drop book.scenarios.length
    IO.println ""
    IO.println "Not found. Either the rules cannot do it, or the search did not go far enough:"
    for one in missing do
      let reachedBy := random.find? fun script => (book.reachedByScripts [script]).contains one
      let note :=
        match reachedBy with
        | some script => s!"   (the scenario \"{script.name}\" reaches it)"
        | none => ""
      IO.println s!"  {one}{note}"
  if !found.isEmpty then
    -- One scenario for each list of actions, naming everything it reaches.
    let mut groups : List (List Action × List String) := []
    for (one, actions) in found do
      match groups.find? (·.1 == actions) with
      | some _ =>
        groups :=
          groups.map fun (same, reaches) =>
            if same == actions then (same, reaches ++ [one]) else (same, reaches)
      | none => groups := groups ++ [(actions, [one])]
    IO.println ""
    IO.println "Scenarios for what was found:"
    for (actions, reaches) in groups do
      IO.println ""
      IO.println (book.writeScenario reaches actions)
  return 0

end Reglur
