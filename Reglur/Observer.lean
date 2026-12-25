import Lean.Data.Json

/-!
# Observers

What a system under test (SUT) remembers cannot be seen from outside. An
observer says what can: the customer display shows the credit, the service
panel shows the stock, and so on. In the rulebook an observer takes the model
and gives what should be seen.

Every driver has to report what each observer sees after each step, and the
runner compares that with what the rulebook says the observer should see.
-/

namespace Reglur

open Lean

/--
Someone or something that sees part of what the SUT remembers, from
outside. `View` is what it sees: usually a structure with one field for each
thing. `sees` works that out from the model.
-/
structure Observer (Model View : Type) where
  /-- Shown in reports: "as seen by the customer display". -/
  name : String
  /--
  A slow observer, such as one that saves and reloads first, is skipped
  during steps taken `quickly`.
  -/
  slow : Bool := false
  sees : Model → View

def Observer.readView
    {Model View : Type} [FromJson View]
    (observer : Observer Model View) (views : List (String × Json))
    : Except String View := do
  let some json := views.lookup observer.name
    | throw s!"missing observation: {observer.name}"
  fromJson? json

/--
An observer as the runner uses it, with what it sees written as JSON, so
that observers with different views fit in one list.
-/
structure AnyObserver (Model : Type) where
  name : String
  slow : Bool
  sees : Model → Json

instance {Model View : Type} [ToJson View] : CoeOut (Observer Model View) (AnyObserver Model) where
  coe observer := {
    name := observer.name
    slow := observer.slow
    sees := fun model => toJson (observer.sees model)
  }

end Reglur
