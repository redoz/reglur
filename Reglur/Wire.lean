import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import Reglur.Outcome
import Reglur.Handle
import Reglur.OwnName

/-!
# What travels between the runner and a driver

The runner and a driver are separate programs. They exchange one line of JSON
per message: the runner asks, the driver answers.

A rulebook's own types travel in the form Lean derives for them:

* a structure is an object with one entry per field;
* a choice with no inputs, such as `undo`, is its name as a string;
* a choice with inputs, such as `movePart`, is an object with the name as its
  only key and the inputs inside;
* a missing optional value is `null`.

The driver must write nothing but its answers to standard output. Anything
else it wants to say goes to standard error.

Before anything else the two greet each other. The runner sends
`{"hello": {"protocol": 2, "fingerprint": ".."}}` and the driver answers in
the same shape. The fingerprint names the vocabulary each side was built from;
either may send `null` if it does not know. The runner refuses a driver whose
protocol or fingerprint differs from its own.
-/

namespace Reglur

open Lean

/--
What the runner asks of a driver.

* `start`: let go of whatever the previous scenario had, and get ready for a
  new one. `scenario` is the scenario's name. `run` is a short text that no
  other run of any scenario shares; a driver uses it to make names of its own
  that cannot collide with anyone else's, and it is what to search the SUT's
  logs for afterwards. The driver answers `"started"`.
* `perform`: carry out one action, then report. `thorough` says whether to
  consult the slow observers too. The driver answers with
  `{"performed": {"returned": .., "announced": .., "sightings": [..]}}`, where
  `announced` is the list of announcements since the previous action, or `null`
  if this driver cannot tell, and each sighting is
  `{"observer": "its name", "view": {..}}`. There must be one sighting for
  each of the rulebook's observers, leaving out the slow ones unless `thorough`
  is set, and each holds everything that observer sees.
* `together`: carry out several actions at the same moment, then report. The
  driver answers with `{"performedTogether": {"returned": [..], "announced":
  .., "sightings": [..]}}`, where `returned` has what each action handed back,
  in the order the actions were listed, `announced` is everything announced
  meanwhile, and the sightings are taken once all of them are done.
* `stop`: the run is over. The driver exits without answering.
-/
inductive Request (Action : Type) where
  | start (scenario : String) (run : String)
  | perform (action : Action) (thorough : Bool)
  | together (actions : List Action) (thorough : Bool)
  | stop
deriving ToJson

instance : ToJson Silent where
  toJson nothing := nomatch nothing

/-- The version of the conversation between runner and driver described here. -/
def protocol : Nat := 2

/--
A value as it reads in a report: the way it is sent to a driver, without
the quotes around text. So a coin is `dime` and a slot is `1`. A handle reads
as the rules count it: the first booking is `1`. An own name reads as the
scenario wrote it: `Jane`.
-/
def shown {α : Type} [ToJson α] (value : α) : String :=
  match Names.fill [] (fun _ index => toJson index) (markOwnNames "" (toJson value)) with
  | .str text => text
  | other => other.compress

/-- Whether two pieces of JSON say the same thing. -/
def sameJson (a b : Json) : Bool := a.compress == b.compress

end Reglur
