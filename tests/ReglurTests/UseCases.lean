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
  return (index.items "useCase").size == 4 && index.codes[(``countdown).toString]? == some "U03"
    && goals "Reader" == ["Read the clock"]
    && goals "Timekeeper" == ["Signal the finish", "Read the clock"]
    && goals "Referee" == ["Time a race", "Signal the finish", "Read the clock"]
    && html.contains "«include»" && html.contains "«extend»"
    && html.contains "at finish when the timer expires"
    && ["U01", "U03", "U04", "A01", "E01", "L01", "S01"].all fun code =>
      html.contains s!"href=\"#{code}\""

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
