import ReglurTests.Events

namespace ReglurTests.UseCases
open Reglur ReglurTests.Events

def reader : Actor := { role := "Reader" }
def keeper : Actor := { role := "Timekeeper", specializes := [reader] }
def referee : Actor := { role := "Referee", specializes := [keeper, reader] }

def readClock : UseCase where
  title := "Read the clock"
  actors := [reader, keeper]
  intent := "Find out how much time is left."

def countdown : UseCase where
  title := "Count down"
  guarantees := [``countsDown]
  includes := [readClock]

def timeRace : UseCase where
  title := "Time a race"
  actors := [referee]
  includes := [countdown]
  extensionPoints := ["finish"]

def signalFinish : UseCase where
  title := "Signal the finish"
  actors := [keeper, referee]
  includes := [countdown]
  intent := "Tell everyone the race is over."
  extendsAt := [⟨timeRace, "finish", "the timer expires"⟩]

def timer := {
  rulebook with
  participants := none
  processes := []
  useCases := [timeRace, signalFinish]
}

#eval timer.check
#guard timer.fingerprint == rulebook.fingerprint
#guard reader.participant "Jo" == ⟨"Reader", "Jo"⟩

#guard Id.run do
  let .ok data := timer.reportData
    | return false
  let index := Reader.Book.index data
  let groups := Reader.entries data "useCases"
  let goals := fun role =>
    groups.toList.flatMap fun group =>
      if Reader.text group "role" == role then
        (Reader.entries group "requests").toList.map (Reader.text · "action")
      else
        []
  let html := (Reader.useCases index).render
  let svg := Reader.text (Reader.field data "useCaseMap") "svg"
  unless html.contains svg && (html.splitOn "<svg xmlns=").length == 2
      && html.contains "data-goals=\"U01 U02 U03 U04\"" && ! html.contains "case-index"
      && (html.splitOn "class=\"case-panel\"").length == 8
      && (Reader.entries (Reader.field data "useCaseMap") "goalBounds").size == 4
      && (svg.splitOn "data-goal=").length == 5 && (svg.splitOn "data-actor=").length == 4
      && (svg.splitOn "data-pursues=").length == 6 && (svg.splitOn "data-specializes=").length == 4
      && (svg.splitOn "data-include=").length == 4 && svg.contains "data-extend=\"1 0\"" do
    return false
  return (index.items "useCase").size == 4 && index.codes[(``countdown).toString]? == some "U03"
    && goals "Reader" == ["Read the clock"]
    && goals "Timekeeper" == ["Signal the finish", "Read the clock"]
    && goals "Referee" == ["Time a race", "Signal the finish", "Read the clock"]
    && html.contains "«include»" && html.contains "«extend»"
    && html.contains "at finish when the timer expires" && html.contains readClock.intent
    && ! html.contains "Illustrated by" && ! html.contains "href=\"#E01\""
    && ! html.contains "href=\"#A01\""
    && ["U01", "U03", "U04", "L01"].all fun code => html.contains s!"href=\"#{code}\""

#guard Id.run do
  let actor : Actor := { role := "Timekeeper for the final race" }
  let goal := {
    timeRace with
    title := "Time the race for the <junior> & senior teams"
    actors := [actor]
  }
  let system := "The official timing system for all championship events"
  let [group] := Diagram.useCases system #[] ⟨[goal], [actor]⟩
    | return false
  let svg := Reader.text group "svg"
  let title := "<title>Time the race for the &lt;junior&gt; &amp; senior teams</title>"
  let extension := { signalFinish with extendsAt := [⟨goal, "finish", "the timer expires"⟩] }
  let links := Reader.entries (Diagram.goalEntry extension) "links"
  return svg.contains (title ++ "Time the race for the…")
    && svg.contains s!"<title>{actor.role}</title>" && svg.contains s!"<title>{system}</title>"
    && (svg.splitOn "…</text>").length == 4
    && Reader.text (Reader.entries group "requests")[0]! "action" == goal.title
    && (Reader.text (Reader.entries (Diagram.goalEntry goal) "links")[0]! "svg").contains title
    && (Reader.text links[1]! "svg").contains title
    && (Reader.text links[1]! "svg").contains ">Signal the finish</text>"

#guard Id.run do
  let goals :=
    (List.range 10).map fun i => { readClock with id := .mkSimple s!"read{i}", actors := [reader] }
  let overview := Diagram.UseCases.overview "Time" #[] ⟨goals, [reader]⟩
  let svg := Reader.text overview "svg"
  let lone := { readClock with actors := [] }
  let shared := Diagram.UseCases.overview "Time" #[] ⟨[lone], []⟩
  return (svg.splitOn "data-goal=").length == 11 && (svg.splitOn "data-pursues=").length == 11
    && (Reader.text shared "svg").contains "Read the clock"
    && (Diagram.UseCases.overview "Time" #[] ⟨[], []⟩).isNull

private def rejects (goals : List UseCase) (message : String) : Bool :=
  match { timer with useCases := goals }.reportData with
  | .error problem => problem.contains message
  | .ok _ => false

#guard rejects [{ readClock with intent := "  " }] "needs intent"
#guard rejects [{ readClock with preconditions := [``Model.prepare] }] "in this book"
#guard rejects [{ readClock with success := [``Nat.succ] }] "in this book"
#guard rejects [{ readClock with requirements := [``Model.readTimer] }] "not a requirement"
#guard rejects [{ readClock with guarantees := [``expires] }] "not a requirement"
#guard rejects [{ readClock with success := [``Elapsed] }] "not a requirement"
#guard rejects [{ timeRace with includes := [timeRace] }] "conflicting declarations"
#guard rejects [{ signalFinish with extendsAt := [⟨timeRace, "start", "time is up"⟩] }]
  "no extension point"
#guard rejects [{ signalFinish with extendsAt := [⟨timeRace, "finish", " "⟩] }] "state when"
#guard rejects [{ readClock with actors := [reader, { reader with specializes := [reader] }] }]
  "conflicting declarations"

end ReglurTests.UseCases

namespace ReglurTests.Illustrations
open Reglur.Scenario

structure Model where
  ticks : Nat := 0
deriving DecidableEq

abbrev Outcome := Reglur.Outcome Model Nat Reglur.Silent

@[fixture]
def Model.start (_ : Model) : Outcome := ⟨0, [], {}⟩
@[action]
def Model.readTime (m : Model) : Outcome := ⟨m.ticks, [], m⟩
@[event]
def Model.tick (m : Model) : Outcome := ⟨m.ticks, [], ⟨m.ticks + 1⟩⟩

declare_actions

@[rule "Read the current time"]
def accurate (m : Model) (reading : Nat) : Prop := reading = m.ticks

def readClock : Reglur.UseCase where
  title := "Read the clock"
  actors := [UseCases.reader]
  success := [``accurate]

def trackTime : Reglur.UseCase where
  title := "Track time"
  includes := [readClock]

#fails_with "the rules do not meet the scenario"
  @[scenario]
  def incorrect : Scenario.Example where
    title := "Wrong time"
    steps := do expect (← readTime) = 2
#end

#fails_with "expected a rule, law or use case"
  @[scenario]
  def wrongTarget : Scenario.Example where
    title := "An action is not a goal"
    illustrates := [``Model.readTime]
    steps := pure ()
#end

#fails_with "set `illustrates` in the example"
  @[scenario, illustrates [readClock]]
  def mixed : Scenario.Example where
    title := "Two sources"
    steps := pure ()
#end

@[scenario]
def togetherAtStart : Scenario.Example where
  title := "Time"
  illustrates := [``readClock, ``trackTime, ``readClock]
  steps := do
    start
    together do
      tick
      readTime
    expect (← readTime) = 1

@[scenario "Time", illustrates [trackTime, accurate]]
def later : Scenario Unit := do tick

declare_rulebook "Clock" where
  useCases := [trackTime]

#eval rulebook.check
#guard match { rulebook with useCases := [] }.reportData with
  | .error problem => problem.contains "outside this book"
  | _ => false

open Reglur.Reader in
#guard Id.run do
  let .ok data := rulebook.reportData
    | return false
  let index := Book.index data
  let #[track, read] := index.items "useCase"
    | return false
  let #[first, second] := index.items "scenario"
    | return false
  let ids := fun (names : List Lean.Name) => Lean.toJson (names.map Lean.Name.toString)
  let html := (useCases index).render
  return field track "scenarios" == ids [``togetherAtStart, ``later]
    && field read "scenarios" == ids [``togetherAtStart]
    && field read "actions" == ids [``Model.readTime] && field read "events" == ids [``Model.tick]
    && field first "targets" == ids [] && field second "targets" == ids [``accurate]
    && ["S01", "S02", "A01", "E01", "R01"].all fun code => html.contains s!"href=\"#{code}\""

end ReglurTests.Illustrations
