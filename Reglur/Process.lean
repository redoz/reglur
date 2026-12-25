namespace Reglur

/--
A request selects its continuation from the model's response. The flow
does not compute a second response or inspect the history of the run.
-/
inductive Flow (Model Action Returned : Type) where
  | finish
  | inputs (select : Model → List (String × Action))
  | request (label : String) (action : Action) (next : Returned → Flow Model Action Returned)
  | either (left right : Flow Model Action Returned)
  | andThen (first second : Flow Model Action Returned)
  | many (body : Flow Model Action Returned)

structure Process (Model Action Returned : Type) where
  title : String
  flow : Flow Model Action Returned

variable {Model Action Returned : Type}

/-- Explore inputs afresh at every state, without prescribing a journey. -/
def Process.explore (title : String) (select : Model → List (String × Action))
    : Process Model Action Returned :=
  ⟨title, .many (.inputs select)⟩

namespace Flow

def step (label : String) (action : Action) : Flow Model Action Returned :=
  .request label action fun _ => .finish

def optional (body : Flow Model Action Returned) : Flow Model Action Returned :=
  .either body .finish

structure Choice (Model Action Returned : Type) where
  label : String
  action : Action
  next : Returned → Flow Model Action Returned

structure Position (Model Action Returned : Type) where
  canEnd : Bool
  choices : List (Choice Model Action Returned)

private def beforeFlow
    (choices : List (Choice Model Action Returned)) (tail : Flow Model Action Returned) :=
  choices.map fun c => { c with next := fun response => (c.next response).andThen tail }

/--
Only unfold a repetition after consuming an action. In particular,
repeating an optional flow cannot spin while skipping empty occurrences.
-/
def position (model : Model) : Flow Model Action Returned → Position Model Action Returned
  | .finish => ⟨true, []⟩
  | .inputs select =>
    ⟨false, (select model).map fun (label, action) => ⟨label, action, fun _ => .finish⟩⟩
  | .request label action next =>
    ⟨false, [⟨label, action, next⟩]⟩
  | .either left right =>
    let a := left.position model
    let b := right.position model
    ⟨a.canEnd || b.canEnd, a.choices ++ b.choices⟩
  | .andThen first second =>
    let a := first.position model
    let choices := beforeFlow a.choices second
    if a.canEnd then
      let b := second.position model
      ⟨b.canEnd, choices ++ b.choices⟩
    else
      ⟨false, choices⟩
  | .many body => ⟨true, beforeFlow (body.position model).choices (.many body)⟩

end Flow
end Reglur
