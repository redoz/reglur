namespace Reglur

/-- Why a step occurs, independently of how the driver carries it out. -/
inductive StepKind where
  | fixture
  | action
  | event
deriving DecidableEq, Inhabited, Repr

def StepKind.label : StepKind → String
  | .fixture => "fixture"
  | .action => "action"
  | .event => "event"

end Reglur
