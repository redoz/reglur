import Reglur

namespace Canal

structure Model where
  level : Nat := 0

@[action "Raise by {amount}"]
def Model.raiseBy (m : Model) (amount : Nat) : Reglur.Outcome Model Nat String :=
  ⟨amount, [], ⟨m.level + amount⟩⟩

@[action] structure Lower where
  depth : Nat

@[handler] def Model.lowerBy (m : Model) (request : Lower) : Reglur.Outcome Model Nat String :=
  ⟨request.depth, [], ⟨m.level - request.depth⟩⟩

declare_actions

structure Gauge where
  depth : Nat

@[observer] def upstream : Reglur.Observer Model Gauge where
  name := "upper"
  sees m := ⟨m.level⟩

@[observer] def downstream : Reglur.Observer Model Gauge where
  name := "lower"
  slow := true
  sees m := ⟨m.level⟩

declare_rulebook "Canal" where
  longest := 8
  laws := []
  shortest := 2
end Canal
