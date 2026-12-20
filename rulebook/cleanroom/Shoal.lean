import Reglur

namespace Shoal

structure Model where
  samples : Nat := 0

@[action] def Model.sample (m : Model) (depth : Nat) : Reglur.Outcome Model Nat String :=
  ⟨depth, [], ⟨m.samples + 1⟩⟩

declare_actions

structure Depth where
  metres : Nat

instance : Inhabited Depth := ⟨⟨12⟩⟩

def chooseStep (m : Model) : Reglur.Gen Action := do
  let choices : List Depth := if m.samples = 0 then [] else [⟨3⟩]
  let depth ← Reglur.Gen.oneOf choices
  let adjustment ← Reglur.Gen.weighted [(0, Reglur.Gen.below 5)]
  let offset ← Reglur.Gen.below 97
  return .sample (depth.metres + adjustment + offset)

declare_rulebook "Shoal" where
  pickAction := chooseStep
  randomScenarios := 2
  shortest := 2
  longest := 2
end Shoal
