import ReglurTests.Events

namespace ReglurTests.UseCases
open Reglur ReglurTests.Events

def reader : Actor := { role := "Reader" }
def keeper : Actor := { role := "Timekeeper", specializes := [reader] }
def referee : Actor := { role := "Referee", specializes := [keeper, reader] }

def readClock : UseCase where
  title := "Read the clock"
  actors := [reader, keeper]
  behaviour := [``Model.readTimer]

def countdown : UseCase where
  title := "Count down"
  behaviour := [``Elapsed, ``countsDown]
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
  behaviour := [``expires]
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
    && html.contains "at finish when the timer expires"
    && ["U01", "U03", "U04", "A01", "E01", "L01", "S01"].all fun code =>
      html.contains s!"href=\"#{code}\""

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

#guard rejects [{ readClock with behaviour := [] }] "needs behaviour"
#guard rejects [{ readClock with behaviour := [``Model.prepare] }] "in this book"
#guard rejects [{ readClock with behaviour := [``Nat.succ] }] "in this book"
#guard rejects [{ timeRace with includes := [timeRace] }] "conflicting declarations"
#guard rejects [{ signalFinish with extendsAt := [⟨timeRace, "start", "time is up"⟩] }]
  "no extension point"
#guard rejects [{ signalFinish with extendsAt := [⟨timeRace, "finish", " "⟩] }] "state when"
#guard rejects [{ readClock with actors := [reader, { reader with specializes := [reader] }] }]
  "conflicting declarations"

end ReglurTests.UseCases
