import Lean.Data.Json

/-!
# Observers

The world a rulebook describes cannot be seen from outside. An observer says
what can: the customer display shows the credit, the service panel shows the
stock, and so on.

Every driver has to report what each observer sees after each step, and the
runner compares that with what the rulebook says the observer should see.
-/

namespace Reglur

open Lean

/-- Someone or something that sees part of the world from outside. `View` is
what it sees: usually a structure with one field for each thing. -/
structure Observer (World View : Type) where
  /-- Shown in reports: "as seen by the customer display". -/
  name : String
  /-- A slow observer, such as one that saves and reloads first, is skipped
  during steps taken `quickly`. -/
  slow : Bool := false
  sees : World → View

/-- An observer as the runner uses it, with what it sees written as JSON, so
that observers with different views fit in one list. -/
structure AnyObserver (World : Type) where
  name : String
  slow : Bool
  sees : World → Json

instance {World View : Type} [ToJson View] : CoeOut (Observer World View) (AnyObserver World) where
  coe observer :=
    { name := observer.name, slow := observer.slow,
      sees := fun world => toJson (observer.sees world) }

end Reglur
