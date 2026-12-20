import Reglur

namespace Routes

inductive Path (α : Type) where
  | stop
  | via (point : α) (rest : Path α)
deriving DecidableEq, Repr, Inhabited

structure Plan (α β : Type) where
  outward : Path α
  home : Path β
  alternative : Path α
deriving DecidableEq, Repr, Inhabited

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.submit (m : Model) (item : Plan Nat (Option String)) :
    Reglur.Outcome Model (Plan Nat (Option String)) (Plan Nat (Option String)) :=
  ⟨item, [item], m⟩

declare_actions
declare_rulebook "Routes"

def samples : List (Plan Nat (Option String)) :=
  [⟨.stop, .stop, .stop⟩,
   ⟨.via 2 (.via 3 .stop), .via none (.via (some "port") .stop), .via 0 .stop⟩]
end Routes
