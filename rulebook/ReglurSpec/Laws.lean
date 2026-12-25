import ReglurSpec.Chapters

namespace ReglurSpec.Composition

@[invariant "Chapter names must be unique."]
def uniqueNames (contents : Contents) : Prop := (contents.map (·.name)).Nodup

@[evidence "Correct placement guarantees unique chapter names."]
theorem placement_implies_unique_names
    (input : Assembly) (contents : Contents) (placed : placeChapters input contents)
    : uniqueNames contents := by
  simp only [placeChapters, wellFormed, Bool.and_eq_true, decide_eq_true_eq] at placed
  exact placed.1

def table : Reglur.Observer Contents Contents where
  name := "table of contents"
  sees := id

def assemblyLaws := laws_for% table [uniqueNames, preservesTitles]

def checkAssembly (before after : Contents) : Except String (List String) := do
  let seen : Reglur.Seen := {
    action := none
    returned := .null
    announced := .null
    before := [(table.name, Lean.toJson before)]
    after := [(table.name, Lean.toJson after)]
  }
  let mut broken := []
  for law in assemblyLaws do
    match ← law.check seen with
    | some true => pure ()
    | some false => broken := law.title :: broken
    | none => throw s!"{law.title} skipped the assembly"
  return broken.reverse

end ReglurSpec.Composition
